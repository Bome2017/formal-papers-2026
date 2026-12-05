module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "Last-Iterate Convergence of
   Frank--Wolfe for Nonlinear Variational Inequalities on Polytopes", arXiv:2610.17127,
   https://arxiv.org/abs/2610.17127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2610_17127.DiffInclusion
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weighted Perceptron Cycling, Tolerance Absorption, and Tangential Reduction

This module formalizes the weighted perceptron cycling bound, finite-horizon state-dependent
tolerance absorption, and tangential orthogonal-projection shift reduction for `arXiv:2610.17127`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_17127.tangentialOp`, `Papers.arxiv_2610_17127.coercive_tangentialOp`,
  `Papers.arxiv_2610_17127.tangentialEquiv`,
  `Papers.arxiv_2610_17127.norm_tangentialEquiv_symm_le`,
  `Papers.arxiv_2610_17127.inner_tangentialOp_shift_eq`,
  `Papers.arxiv_2610_17127.linearized_oracle_perturbation_le`: restricted tangential operator,
  coercivity, continuous linear invertibility, inverse norm bound, and constant-shift score
  identity.
- `Papers.arxiv_2610_17127.exists_weighted_cycling_bound`,
  `Papers.arxiv_2610_17127.weighted_cycling_horizon_max_bound`,
  `Papers.arxiv_2610_17127.weighted_cycling_sup_bound`,
  `Papers.arxiv_2610_17127.exists_weighted_cycling_sup_bound`: uniform norm bounds for finite and
  infinite weighted perceptron recursions driven by coercive linear operators over finite sets with
  zero in their convex hull.
- `Papers.arxiv_2610_17127.norm_le_of_state_dependent_tolerance`: finite-horizon absorption of
  state-dependent linear minimization tolerances.

## Source correspondence

- `fw_nonlinear_polytopes.tex`, `sec:cycling` (L798–869) and `sec:rate-proofs` (L891–932).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17127

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Tangential Projection and Shift Reduction -/

section TangentialReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compression $A_* = P_{T_*} L|_{T_*}$ of a continuous linear operator `L : E →L[ℝ] E` to a
submodule `TStar` possessing an orthogonal projection. -/
noncomputable def tangentialOp (TStar : Submodule ℝ E) [TStar.HasOrthogonalProjection]
    (L : E →L[ℝ] E) : TStar →L[ℝ] TStar :=
  TStar.orthogonalProjectionOnto.comp (L.comp TStar.subtypeL)

/-- Definitional equality for `tangentialOp`. -/
theorem tangentialOp_def (TStar : Submodule ℝ E) [TStar.HasOrthogonalProjection]
    (L : E →L[ℝ] E) :
    tangentialOp TStar L = TStar.orthogonalProjectionOnto.comp (L.comp TStar.subtypeL) := by rfl

/-- Evaluation formula for `tangentialOp`. -/
@[simp, grind =]
theorem tangentialOp_apply (TStar : Submodule ℝ E) [TStar.HasOrthogonalProjection]
    (L : E →L[ℝ] E) (h : TStar) :
    tangentialOp TStar L h = TStar.orthogonalProjectionOnto (L h) := by rfl

/-- Inner product identity $\langle A_* h, u \rangle = \langle L h, u \rangle$ for $h, u \in T_*$.
-/
theorem inner_tangentialOp_eq (TStar : Submodule ℝ E) [TStar.HasOrthogonalProjection]
    (L : E →L[ℝ] E) (h u : TStar) :
    ⟪tangentialOp TStar L h, u⟫_ℝ = ⟪L h, (u : E)⟫_ℝ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u (L h)

/-- Coercivity of `tangentialOp TStar L` inherited from subspace coercivity of `L` on `TStar`. -/
theorem coercive_tangentialOp (TStar : Submodule ℝ E) [TStar.HasOrthogonalProjection]
    (L : E →L[ℝ] E) {μStar : ℝ}
    (hL : ∀ h ∈ TStar, μStar * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (h : TStar) :
    μStar * ‖h‖ ^ 2 ≤ ⟪tangentialOp TStar L h, h⟫_ℝ := by
  rw [inner_tangentialOp_eq]; simpa using hL h h.2

/-- Lower norm bound $\mu_* \|h\| \le \|A_* h\|$ for coercive `tangentialOp TStar L`. -/
theorem norm_tangentialOp_ge (TStar : Submodule ℝ E) [TStar.HasOrthogonalProjection]
    (L : E →L[ℝ] E) {μStar : ℝ} (hL : ∀ h ∈ TStar, μStar * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (h : TStar) :
    μStar * ‖h‖ ≤ ‖tangentialOp TStar L h‖ := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have h1 : μStar * ‖h‖ * ‖h‖ ≤ ‖tangentialOp TStar L h‖ * ‖h‖ :=
      ((by ring : μStar * ‖h‖ * ‖h‖ = μStar * ‖h‖ ^ 2).trans_le
        (coercive_tangentialOp TStar L hL h)).trans (real_inner_le_norm _ _)
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hh)

/-- Invertibility of the coercive tangential operator $A_* = P_{T_*} L|_{T_*}$ as a continuous
linear equivalence on `TStar` in finite dimensions. -/
noncomputable def tangentialEquiv [FiniteDimensional ℝ E] (TStar : Submodule ℝ E)
    (L : E →L[ℝ] E) {μStar : ℝ} (hμ : 0 < μStar)
    (hL : ∀ h ∈ TStar, μStar * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) : TStar ≃L[ℝ] TStar := by
  have hinj : Function.Injective (tangentialOp TStar L).toLinearMap := fun x y hxy ↦ by
    have h0 : tangentialOp TStar L (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have hle := norm_tangentialOp_ge TStar L hL (x - y)
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hμ))
  exact (LinearEquiv.ofBijective (tangentialOp TStar L).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

/-- Forward evaluation of `tangentialEquiv` agrees with `tangentialOp`. -/
@[simp, grind =]
theorem tangentialEquiv_apply [FiniteDimensional ℝ E] (TStar : Submodule ℝ E)
    (L : E →L[ℝ] E) {μStar : ℝ} (hμ : 0 < μStar)
    (hL : ∀ h ∈ TStar, μStar * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (h : TStar) :
    tangentialEquiv TStar L hμ hL h = tangentialOp TStar L h := by rfl

/-- Right-inverse identity for `tangentialEquiv`. -/
theorem tangentialOp_tangentialEquiv_symm [FiniteDimensional ℝ E] (TStar : Submodule ℝ E)
    (L : E →L[ℝ] E) {μStar : ℝ} (hμ : 0 < μStar)
    (hL : ∀ h ∈ TStar, μStar * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (v : TStar) :
    tangentialOp TStar L ((tangentialEquiv TStar L hμ hL).symm v) = v :=
  (tangentialEquiv TStar L hμ hL).apply_symm_apply v

/-- Left-inverse identity for `tangentialEquiv`. -/
theorem tangentialEquiv_symm_tangentialOp [FiniteDimensional ℝ E] (TStar : Submodule ℝ E)
    (L : E →L[ℝ] E) {μStar : ℝ} (hμ : 0 < μStar)
    (hL : ∀ h ∈ TStar, μStar * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (h : TStar) :
    (tangentialEquiv TStar L hμ hL).symm (tangentialOp TStar L h) = h :=
  (tangentialEquiv TStar L hμ hL).symm_apply_apply h

/-- Pointwise norm bound $\|(A_*)^{-1} v\| \le \mu_*^{-1} \|v\|$ for the inverse tangential
operator. -/
theorem norm_tangentialEquiv_symm_le [FiniteDimensional ℝ E] (TStar : Submodule ℝ E)
    (L : E →L[ℝ] E) {μStar : ℝ} (hμ : 0 < μStar)
    (hL : ∀ h ∈ TStar, μStar * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) (v : TStar) :
    ‖(tangentialEquiv TStar L hμ hL).symm v‖ ≤ μStar⁻¹ * ‖v‖ := by
  have hge := norm_tangentialOp_ge TStar L hL ((tangentialEquiv TStar L hμ hL).symm v)
  rw [tangentialOp_tangentialEquiv_symm] at hge
  exact (inv_mul_cancel_left₀ hμ.ne' _).symm.trans_le
    (mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hμ.le))

/-- Tangential shift identity: if $z = y + q$ with $y \in T_*$ and $q \in E$ (in particular for
$q \in T_*^\perp$), and $\widetilde y = y + A_*^{-1} P_{T_*}(L q)$, then
$\langle A_* \widetilde y, u \rangle = \langle L z, u \rangle$ for every $u \in T_*$. -/
theorem inner_tangentialOp_shift_eq [FiniteDimensional ℝ E] (TStar : Submodule ℝ E)
    (L : E →L[ℝ] E) {μStar : ℝ} (hμ : 0 < μStar)
    (hL : ∀ h ∈ TStar, μStar * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ)
    {z : E} (y : TStar) (q : E) (hz : z = TStar.subtype y + q) (u : TStar) :
    ⟪tangentialOp TStar L
        (y + (tangentialEquiv TStar L hμ hL).symm (TStar.orthogonalProjectionOnto (L q))), u⟫_ℝ =
      ⟪L z, (u : E)⟫_ℝ := by
  rw [map_add, tangentialOp_tangentialEquiv_symm, inner_add_left, inner_tangentialOp_eq,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ← inner_add_left, ← map_add, hz]
  rfl

/-- Perturbation bound transferring an approximate minimization inequality for `p + r` over a set
of directions bounded by `RStar` to an approximate minimization inequality for `p` with additional
score tolerance `2 * RStar * ‖r‖`. -/
theorem linearized_oracle_perturbation_le {UStar : Set E} {RStar δ : ℝ} {p r u₀ v : E}
    (hR : ∀ u ∈ UStar, ‖u‖ ≤ RStar) (hu₀ : u₀ ∈ UStar) (hv : v ∈ UStar)
    (horacle : ⟪p + r, u₀⟫_ℝ ≤ ⟪p + r, v⟫_ℝ + δ) :
    ⟪p, u₀⟫_ℝ ≤ ⟪p, v⟫_ℝ + (2 * RStar * ‖r‖ + δ) := by
  have h1 : ⟪r, v - u₀⟫_ℝ ≤ ‖r‖ * (2 * RStar) := (real_inner_le_norm r _).trans <|
    (mul_le_mul_of_nonneg_left ((norm_sub_le v u₀).trans (add_le_add (hR v hv) (hR u₀ hu₀)))
      (norm_nonneg r)).trans_eq (by ring)
  rw [inner_add_left, inner_add_left] at horacle; rw [inner_sub_right] at h1; linarith

end TangentialReduction

/-! ### Weighted Perceptron Cycling -/

section WeightedCycling

private lemma mem_approxLmoSet_convexHull {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : Set F} {ε : ℝ} {p u : F} (hu : u ∈ S) (hle : ∀ v ∈ S, ⟪p, u⟫_ℝ ≤ ⟪p, v⟫_ℝ + ε) :
    u ∈ approxLmoSet (convexHull ℝ S) ε p :=
  mem_approxLmoSet_iff.mpr ⟨subset_convexHull ℝ S hu, fun y hy ↦ by
    have hle' : ⟪p, u⟫_ℝ - ε ≤ ⟪p, y⟫_ℝ := convexHull_min
      (fun w hw ↦ sub_le_iff_le_add.mpr (hle w hw))
      ((convex_Ici (⟪p, u⟫_ℝ - ε)).linear_preimage (innerSL ℝ p).toLinearMap) hy
    linarith⟩

private lemma exists_pos_weight_subtrajectory {F : Type*} [AddCommGroup F] [Module ℝ F]
    (P : F → ℝ → F → Prop) (m : ℕ) (z : ℕ → F) (w : ℕ → ℝ) (u : ℕ → F)
    (hstep : ∀ k < m, z (k + 1) = z k + w k • u k)
    (hw_nn : ∀ k < m, 0 ≤ w k) (hP : ∀ k < m, P (z k) (w k) (u k)) :
    ∃ (m' : ℕ) (z' : ℕ → F) (w' : ℕ → ℝ) (u' : ℕ → F),
      z' 0 = z 0 ∧ z' m' = z m ∧ (∀ j ≤ m', ∃ k ≤ m, z' j = z k) ∧
      (∀ j < m', z' (j + 1) = z' j + w' j • u' j) ∧
      (∀ j < m', 0 < w' j ∧ P (z' j) (w' j) (u' j)) ∧
      ∑ j ∈ Finset.range m', w' j = ∑ k ∈ Finset.range m, w k := by
  induction m with
  | zero => exact ⟨0, z, w, u, rfl, rfl, fun j hj ↦ ⟨j, hj, rfl⟩, by simp, by simp, rfl⟩
  | succ m ih =>
    obtain ⟨m', z', w', u', hz0, hzm, hsub1, hstep', hpos', hsum⟩ := ih
      (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hw_nn k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hP k (Nat.lt_succ_of_lt hk))
    by_cases hwm : w m = 0
    · exact ⟨m', z', w', u', hz0,
        hzm.trans (by rw [hstep m (Nat.lt_succ_self m), hwm, zero_smul, add_zero]),
        fun j hj ↦ let ⟨k, hk, heq⟩ := hsub1 j hj; ⟨k, Nat.le_succ_of_le hk, heq⟩,
        hstep', hpos', by rw [Finset.sum_range_succ, hwm, add_zero, hsum]⟩
    · refine ⟨m' + 1, fun j ↦ if j ≤ m' then z' j else z (m + 1),
        fun j ↦ if j < m' then w' j else w m, fun j ↦ if j < m' then u' j else u m,
        by simp [hz0], by simp, fun j _ ↦ by
          dsimp only; split_ifs with hle
          · obtain ⟨k, hk, heq⟩ := hsub1 j hle; exact ⟨k, Nat.le_succ_of_le hk, heq⟩
          · exact ⟨m + 1, le_rfl, rfl⟩,
        (fun j hj ↦ by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
          · simp [h, h.le, show j + 1 ≤ m' from h, hstep' j h]
          · simp [hzm, hstep m (Nat.lt_succ_self m)]),
        (fun j hj ↦ by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
          · simp [h, h.le, hpos' j h]
          · simp [hzm, (hw_nn m (Nat.lt_succ_self m)).lt_of_ne' hwm, hP m (Nat.lt_succ_self m)]),
        ?_⟩
      simp only [Finset.sum_range_succ, lt_irrefl, ↓reduceIte, ← hsum]
      exact congrArg (· + w m) (Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj])

private lemma exists_subseq_limit_of_finite_approxLmo
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {K₀ : Set F} (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hK₀_norm : ∀ v ∈ K₀, ‖v‖ ≤ R₀) (B_op : F →L[ℝ] F)
    {L R_init ε_bar : ℝ} (hL : 0 ≤ L) (hε_bar : 0 ≤ ε_bar) (N_idx : ℕ → ℕ)
    (x₀ d₀ : ℕ → ℕ → F) (dt₀ : ℕ → ℕ → ℝ) (τ ε : ℕ → ℝ) (hx0 : ∀ n, ‖x₀ n 0‖ ≤ R_init)
    (hstep₀ : ∀ n i, i < N_idx n → x₀ n (i + 1) = x₀ n i + dt₀ n i • d₀ n i)
    (hd₀ : ∀ n i, i < N_idx n → d₀ n i ∈ approxLmoSet K₀ (ε n) (B_op (x₀ n i)))
    (hdt₀ : ∀ n i, i < N_idx n → 0 < dt₀ n i ∧ dt₀ n i ≤ τ n) (hτ_pos : ∀ n, 0 < τ n)
    (hτ_le1 : ∀ n, τ n ≤ 1) (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hε_nn : ∀ n, 0 ≤ ε n) (hε_le : ∀ n, ε n ≤ ε_bar) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    let σ₀ : ℕ → ℕ → ℝ := fun n k ↦ ∑ i ∈ Finset.range k, dt₀ n i
    ∃ (f : ℕ → ℝ → F) (φ : ℕ → ℕ) (Z : ℝ → F),
      (∀ n k, k ≤ N_idx n → σ₀ n k ≤ L + 1 / 2 → f n (σ₀ n k) = x₀ n k) ∧
      (∀ n t, t ∈ Set.Icc 0 L → t < σ₀ n (N_idx n) → ∃ k < N_idx n, ‖f n t - x₀ n k‖ ≤ τ n * R₀) ∧
      StrictMono φ ∧ LipschitzOnWith (Real.toNNReal R₀) Z (Set.Icc 0 L) ∧
      TendstoUniformlyOn (fun j ↦ f (φ j)) Z atTop (Set.Icc 0 L) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 L)), deriv Z t ∈ lmoSet K₀ (B_op (Z t)) := by
  intro σ₀
  choose vMin hvMin using fun z : F ↦ lmoSet_nonempty hK₀_comp hK₀_ne (B_op z)
  let xTail : ℕ → ℕ → F := fun n ↦ Nat.rec (x₀ n (N_idx n)) fun _ xr ↦ xr + τ n • vMin xr
  let x : ℕ → ℕ → F := fun n i ↦ if i ≤ N_idx n then x₀ n i else xTail n (i - N_idx n)
  let dt : ℕ → ℕ → ℝ := fun n i ↦ if i < N_idx n then dt₀ n i else τ n
  let d : ℕ → ℕ → F := fun n i ↦ if i < N_idx n then d₀ n i else vMin (xTail n (i - N_idx n))
  let M_idx : ℕ → ℕ := fun n ↦ N_idx n + (⌊(L + 1) / τ n⌋₊ + 1)
  have hx_tail : ∀ n r, x n (N_idx n + r) = xTail n r := fun n ↦ by
    rintro (_ | r) <;> simp [x, xTail]
  have hstep : ∀ n i, x n (i + 1) = x n i + dt n i • d n i := fun n i ↦ by
    rcases lt_or_ge i (N_idx n) with hi | hi
    · simp [x, dt, d, hi, hi.le, Nat.succ_le_of_lt hi, hstep₀ n i hi]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_assoc, hx_tail, hx_tail]; simp [dt, d, xTail]
  have hd_lmo : ∀ n i, d n i ∈ approxLmoSet K₀ (ε n) (B_op (x n i)) := fun n i ↦ by
    rcases lt_or_ge i (N_idx n) with hi | hi
    · simpa [x, d, hi, hi.le] using hd₀ n i hi
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
      simpa [d, hx_tail, hi.not_gt] using lmoSet_subset_approxLmoSet (hε_nn n) _ (hvMin _)
  have hdt : ∀ n i, 0 < dt n i ∧ dt n i ≤ τ n := fun n i ↦ by
    dsimp [dt]; split_ifs with hi; exacts [hdt₀ n i hi, ⟨hτ_pos n, le_rfl⟩]
  have hM_cov : ∀ n, L + 1 < ∑ i ∈ Finset.range (M_idx n), dt n i := fun n ↦ by
    rw [Finset.sum_range_add]
    have h1 : 0 ≤ ∑ i ∈ Finset.range (N_idx n), dt n i :=
      Finset.sum_nonneg fun i _ ↦ (hdt n i).1.le
    have h2 : ∑ j ∈ Finset.range (⌊(L + 1) / τ n⌋₊ + 1), dt n (N_idx n + j) =
        ((⌊(L + 1) / τ n⌋₊ + 1 : ℕ) : ℝ) * τ n := by simp [dt]
    have h3 : (L + 1) / τ n < ((⌊(L + 1) / τ n⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ (hτ_pos n)).mp h3]
  let σ : ℕ → ℕ → ℝ := fun n k ↦ ∑ i ∈ Finset.range k, dt n i
  have hσ_pre : ∀ n k, k ≤ N_idx n → σ n k = σ₀ n k := fun n k hk ↦
    Finset.sum_congr rfl fun i hi ↦ by simp [dt, (Finset.mem_range.mp hi).trans_le hk]
  have hσ_mono : ∀ n, StrictMono (σ n) := fun n ↦ strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [σ]; rw [Finset.sum_range_succ]; linarith [(hdt n k).1]
  let S_set : ℕ → ℝ → Finset ℕ := fun n t ↦ (Finset.range (M_idx n)).filter fun k ↦ σ n k ≤ t
  have h0_S : ∀ n {t : ℝ}, 0 ≤ t → 0 ∈ S_set n t := fun n {t} ht ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by positivity), by simp [σ, ht]⟩
  let idx : ℕ → ℝ → ℕ := fun n t ↦ if ht : 0 ≤ t then (S_set n t).max' ⟨0, h0_S n ht⟩ else 0
  have hidx_spec : ∀ n {t : ℝ}, 0 ≤ t → t < σ n (M_idx n) →
      idx n t < M_idx n ∧ σ n (idx n t) ≤ t ∧ t < σ n (idx n t + 1) := fun n {t} ht _ ↦ by
    have hm : idx n t ∈ S_set n t := by dsimp [idx]; split_ifs; exact Finset.max'_mem _ _
    rcases Finset.mem_filter.mp hm with ⟨hr, hle⟩
    refine ⟨Finset.mem_range.mp hr, hle, ?_⟩
    by_cases hk1 : idx n t + 1 < M_idx n
    · by_contra hge
      have hmax := Finset.le_max' (S_set n t) (idx n t + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, not_lt.mp hge⟩)
      have heq : idx n t = (S_set n t).max' ⟨0, h0_S n ht⟩ := by simp [idx, ht]
      omega
    · rwa [show idx n t + 1 = M_idx n by have := Finset.mem_range.mp hr; omega]
  have hidx_eq : ∀ n k {t : ℝ}, k < M_idx n → σ n k ≤ t → t < σ n (k + 1) → idx n t = k :=
    fun n k {t} hk hle hlt ↦ by
      obtain ⟨_, h1, h2⟩ := hidx_spec n ((Finset.sum_nonneg fun i _ ↦ (hdt n i).1.le).trans hle)
        (hlt.trans_le ((hσ_mono n).monotone (Nat.succ_le_of_lt hk)))
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> linarith [(hσ_mono n).monotone (Nat.succ_le_of_lt h)]
  let f : ℕ → ℝ → F := fun n t ↦ x n (idx n t) + (t - σ n (idx n t)) • d n (idx n t)
  have hsmul_norm : ∀ n {a : ℝ} (k : ℕ), 0 ≤ a → ‖a • d n k‖ ≤ R₀ * a := fun n a k ha ↦ by
    rw [norm_smul, Real.norm_of_nonneg ha, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK₀_norm _ (approxLmoSet_subset K₀ _ _ (hd_lmo n k))) ha
  have hx_diff_le : ∀ n i j, i ≤ j → ‖x n j - x n i‖ ≤ R₀ * (σ n j - σ n i) := fun n i j hij ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij; induction m with
    | zero => simp
    | succ m ih =>
      rw [show x n (i + (m + 1)) - x n i = (x n (i + m) - x n i) + dt n (i + m) • d n (i + m) by
          rw [← Nat.add_assoc, hstep n (i + m)]; abel,
        show σ n (i + (m + 1)) - σ n i = (σ n (i + m) - σ n i) + dt n (i + m) by
          dsimp [σ]; rw [← Nat.add_assoc, Finset.sum_range_succ]; ring]
      exact ((norm_add_le _ _).trans (add_le_add (ih (Nat.le_add_right i m))
        (hsmul_norm n _ (hdt n _).1.le))).trans_eq (by ring)
  have hf_lip : ∀ n, LipschitzOnWith (Real.toNNReal R₀) (f n) (Set.Icc 0 L) := fun n ↦ by
    have hstep_le : ∀ {s t}, s ∈ Set.Icc 0 L → t ∈ Set.Icc 0 L → s ≤ t →
        ‖f n t - f n s‖ ≤ R₀ * (t - s) := fun {s t} hs ht hst ↦ by
      obtain ⟨_, _, hs_lt⟩ := hidx_spec n hs.1 (by linarith [hs.2, hM_cov n])
      obtain ⟨_, hσj_le, _⟩ := hidx_spec n ht.1 (by linarith [ht.2, hM_cov n])
      let i := idx n s; let j := idx n t
      have hij : i ≤ j := by_contra fun hji ↦ by
        linarith [(hσ_mono n).monotone (Nat.succ_le_of_lt (not_le.mp hji))]
      rcases eq_or_lt_of_le hij with heq | hlt_ij
      · rw [show f n t - f n s = (t - s) • d n i by
          change (x n j + (t - σ n j) • d n j) - (x n i + (s - σ n i) • d n i) = _
          rw [← heq, add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring]
        exact hsmul_norm n i (sub_nonneg.mpr hst)
      · have hx1 : x n (i + 1) = x n i + (σ n (i + 1) - σ n i) • d n i := by
          dsimp [σ]; rw [Finset.sum_range_succ, add_sub_cancel_left]; exact hstep n i
        rw [show f n t - f n s =
            (t - σ n j) • d n j + (x n j - x n (i + 1)) + (σ n (i + 1) - s) • d n i by
          dsimp [f]; rw [hx1]; simp only [sub_smul]; abel]
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          ((add_le_add (add_le_add (hsmul_norm n j (sub_nonneg.mpr hσj_le))
            (hx_diff_le n (i + 1) j hlt_ij))
            (hsmul_norm n i (sub_nonneg.mpr hs_lt.le))).trans_eq (by ring))
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_
    rw [Real.coe_toNNReal R₀ hR₀]; rcases le_total s t with hst | hts
    · rw [dist_comm (f n s), dist_eq_norm, Real.dist_eq, abs_of_nonpos (by linarith)]
      simpa using hstep_le hs ht hst
    · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hstep_le ht hs hts
  have hf_err_le : ∀ n t, t ∈ Set.Icc 0 L →
      σ n (idx n t) ≤ t ∧ ‖f n t - x n (idx n t)‖ ≤ τ n * R₀ := fun n t ht ↦ by
    obtain ⟨_, hσ_le, ht_lt⟩ := hidx_spec n ht.1 (by linarith [ht.2, hM_cov n])
    have hdt_le : t - σ n (idx n t) ≤ τ n := by
      have h1 : σ n (idx n t + 1) = σ n (idx n t) + dt n (idx n t) := Finset.sum_range_succ _ _
      linarith [(hdt n (idx n t)).2]
    refine ⟨hσ_le, ?_⟩
    rw [show f n t - x n (idx n t) = (t - σ n (idx n t)) • d n (idx n t) by dsimp [f]; abel]
    exact (hsmul_norm n _ (sub_nonneg.mpr hσ_le)).trans
      ((mul_le_mul_of_nonneg_left hdt_le hR₀).trans_eq (mul_comm _ _))
  have hx_in_X₀ : ∀ n, MapsTo (fun t ↦ x n (idx n t)) (Set.Icc 0 L)
      (closedBall 0 (R_init + R₀ * L)) := fun n t ht ↦ mem_closedBall_zero_iff.mpr <| by
    have hdiff := hx_diff_le n 0 (idx n t) (Nat.zero_le _)
    rw [show σ n 0 = 0 from Finset.sum_range_zero _, sub_zero] at hdiff
    have hn : ‖x n (idx n t)‖ ≤ ‖x₀ n 0‖ + ‖x n (idx n t) - x n 0‖ := by
      simpa [x] using norm_add_le (x n 0) (x n (idx n t) - x n 0)
    exact hn.trans (add_le_add (hx0 n)
      (hdiff.trans (mul_le_mul_of_nonneg_left ((hf_err_le n t ht).1.trans ht.2) hR₀)))
  let P := WithLp 2 (F × ℝ)
  have : FiniteDimensional ℝ P := (WithLp.linearEquiv 2 ℝ (F × ℝ)).symm.finiteDimensional
  let inlP : F →L[ℝ] P :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ F ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ F ℝ)
  let X : Set P := WithLp.toLp 2 '' (closedBall (0 : F) (R_init + R₀ * L + R₀) ×ˢ Set.Icc 0 ε_bar)
  have hX_comp : IsCompact X := ((isCompact_closedBall (0 : F) (R_init + R₀ * L + R₀)).prod
    isCompact_Icc).image (WithLp.prod_continuous_toLp 2 F ℝ)
  let G : P → Set P := fun p ↦
    (fun w ↦ WithLp.toLp 2 (w, (0 : ℝ))) '' approxLmoSet K₀ (max 0 p.snd) (B_op p.fst)
  have hG_usc : IsUpperSemicontinuousSetValued X G := by
    refine isUpperSemicontinuousSetValued_of_closedGraph_compact
      (hK₀_comp.image inlP.continuous) (fun p _ ↦ image_mono (approxLmoSet_subset K₀ _ _)) ?_
    intro ps vs p v _ _ hps_lim hvs_mem hvs_lim; choose ws hws_lmo hws_eq using hvs_mem
    have hw_lim : Tendsto ws atTop (𝓝 v.fst) :=
      (show ws = fun n ↦ (vs n).fst from funext fun n ↦ by rw [← hws_eq n]; rfl) ▸
        ((WithLp.continuous_fst 2 F ℝ).tendsto v).comp hvs_lim
    have hfst_lim := ((WithLp.continuous_fst 2 F ℝ).tendsto p).comp hps_lim
    have hv_snd0 : v.snd = 0 := tendsto_nhds_unique (((WithLp.continuous_snd 2 F ℝ).tendsto v).comp
      hvs_lim) (by simp [Function.comp_def, fun n ↦ show (vs n).snd = 0 by rw [← hws_eq n]; rfl])
    refine ⟨v.fst, mem_approxLmoSet_iff.mpr ⟨hK₀_comp.isClosed.mem_of_tendsto hw_lim
        (Filter.Eventually.of_forall fun n ↦ approxLmoSet_subset K₀ _ _ (hws_lmo n)),
       fun u hu ↦ le_of_tendsto_of_tendsto
         ((B_op.continuous.tendsto p.fst |>.comp hfst_lim).inner (𝕜 := ℝ) hw_lim)
         (((B_op.continuous.tendsto p.fst |>.comp hfst_lim).inner (𝕜 := ℝ)
           tendsto_const_nhds).add (continuous_const.max continuous_id |>.tendsto p.snd |>.comp
             (((WithLp.continuous_snd 2 F ℝ).tendsto p).comp hps_lim)))
         (Filter.Eventually.of_forall fun n ↦ (mem_approxLmoSet_iff.mp (hws_lmo n)).2 u hu)⟩,
      (WithLp.equiv 2 (F × ℝ)).injective (Prod.ext rfl hv_snd0.symm)⟩
  let FP : ℕ → ℝ → P := fun n t ↦ inlP (f n t)
  let FHatP : ℕ → ℝ → P := fun n t ↦ WithLp.toLp 2 (x n (idx n t), ε n)
  have hFP_mem : ∀ n, MapsTo (FP n) (Set.Icc 0 L) X := fun n t ht ↦
    ⟨(f n t, 0), ⟨mem_closedBall_zero_iff.mpr <|
      (norm_add_le (x n (idx n t)) (f n t - x n (idx n t))).trans' (by simp) |>.trans <|
        add_le_add (mem_closedBall_zero_iff.mp (hx_in_X₀ n ht)) ((hf_err_le n t ht).2.trans
          ((mul_le_mul_of_nonneg_right (hτ_le1 n) hR₀).trans_eq (one_mul R₀))),
      le_rfl, hε_bar⟩, rfl⟩
  have hFHatP_mem : ∀ n, MapsTo (FHatP n) (Set.Icc 0 L) X := fun n t ht ↦
    ⟨(x n (idx n t), ε n), ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp
      (hx_in_X₀ n ht)).trans (le_add_of_nonneg_right hR₀)), hε_nn n, hε_le n⟩, rfl⟩
  have herr_P : Tendsto (fun n ↦ sSup ((fun t ↦ ‖FP n t - FHatP n t‖) '' Set.Icc 0 L))
      atTop (𝓝 0) := by
    rw [tendsto_sSup_norm_sub_zero_iff_forall (Set.nonempty_Icc.mpr hL) hX_comp.isBounded
      (Filter.Eventually.of_forall hFP_mem) (Filter.Eventually.of_forall hFHatP_mem)]
    intro η hη; let unitR : P := WithLp.toLp 2 ((0 : F), (1 : ℝ))
    have hlim0 : Tendsto (fun n ↦ ‖inlP‖ * (τ n * R₀) + ‖unitR‖ * ε n) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := ‖inlP‖)).mul (hτ_lim.mul_const R₀)).add
        ((tendsto_const_nhds (x := ‖unitR‖)).mul hε_lim)
    filter_upwards [(tendsto_order.mp hlim0).2 η hη] with n hn t ht
    have hsub : FP n t - FHatP n t = inlP (f n t - x n (idx n t)) - ε n • unitR := by
      change WithLp.toLp 2 (f n t, (0 : ℝ)) - WithLp.toLp 2 (x n (idx n t), ε n) =
        WithLp.toLp 2 (f n t - x n (idx n t), (0 : ℝ)) - ε n • WithLp.toLp 2 ((0 : F), (1 : ℝ))
      rw [← WithLp.toLp_sub, ← WithLp.toLp_smul, ← WithLp.toLp_sub]; congr 1; ext <;> simp
    rw [dist_eq_norm, hsub]; exact (norm_sub_le _ _).trans_lt ((add_le_add
      ((inlP.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf_err_le n t ht).2 (norm_nonneg _)))
      (by rw [norm_smul, Real.norm_of_nonneg (hε_nn n), mul_comm])).trans_lt hn)
  have hincl_P : ∀ n, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 L)), deriv (FP n) t ∈ G (FHatP n t) :=
    fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.mpr
        (((Finset.finite_toSet (Finset.range (M_idx n + 1))).image (σ n)).measure_zero volume))]
        with t ht ht_not
      obtain ⟨hk_lt, hσ_le, ht_lt⟩ := hidx_spec n ht.1 (by linarith [ht.2, hM_cov n])
      let k := idx n t
      have heq_nhds : FP n =ᶠ[𝓝 t] fun s ↦ inlP (x n k) + (s - σ n k) • inlP (d n k) := by
        filter_upwards [Ioo_mem_nhds (hσ_le.lt_of_ne fun heq ↦
          ht_not ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), heq⟩)
          (lt_min (by linarith [ht.2]) ht_lt)] with s hs
        dsimp only [FP, f]
        rw [hidx_eq n k hk_lt hs.1.le (hs.2.trans_le (min_le_right _ _)), map_add, map_smul]
      have hd_aff : HasDerivAt (fun s : ℝ ↦ inlP (x n k) + (s - σ n k) • inlP (d n k))
          (inlP (d n k)) t := by
        simpa using (((hasDerivAt_id t).sub_const (σ n k)).smul_const (inlP (d n k))).const_add
          (inlP (x n k))
      rw [heq_nhds.deriv_eq, hd_aff.deriv]
      exact ⟨d n k, by simpa [FHatP, max_eq_right (hε_nn n)] using hd_lmo n k, rfl⟩
  obtain ⟨φ, FLim, hφ_mono, hFLim_mem, hFLim_ac, _, hFLim_ssup, hFLim_incl⟩ :=
    exists_subseq_tendsto_approx_diffInclusion_Icc hX_comp hG_usc (fun p _ ↦
      ⟨(approxLmoSet_nonempty hK₀_comp hK₀_ne (le_max_left 0 _) _).image _,
       (isCompact_approxLmoSet hK₀_comp _ _).image inlP.continuous,
       (convex_approxLmoSet hK₀_conv _ _).linear_image inlP.toLinearMap⟩) hL
      hFP_mem (fun n ↦ inlP.lipschitzWith.comp_lipschitzOnWith (hf_lip n)) hFHatP_mem herr_P hincl_P
  have hFLim_unif : TendstoUniformlyOn (fun j ↦ FP (φ j)) FLim atTop (Set.Icc 0 L) :=
    (tendsto_sSup_norm_sub_iff_tendstoUniformlyOn (Set.nonempty_Icc.mpr hL) hX_comp.isBounded
      (Filter.Eventually.of_forall fun j ↦ hFP_mem (φ j)) hFLim_mem).mp hFLim_ssup
  let fstP : P →L[ℝ] F := WithLp.fstL 2 ℝ F ℝ; let Z : ℝ → F := fun t ↦ (FLim t).fst
  have hf_unif : TendstoUniformlyOn (fun j ↦ f (φ j)) Z atTop (Set.Icc 0 L) :=
    (fstP.uniformContinuous.comp_tendstoUniformlyOn hFLim_unif).congr
      (Filter.Eventually.of_forall fun j t _ ↦ rfl)
  have hZ_lip : LipschitzOnWith (Real.toNNReal R₀) Z (Set.Icc 0 L) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ le_of_tendsto
      ((hf_unif.tendsto_at hs).dist (hf_unif.tendsto_at ht))
      (Filter.Eventually.of_forall fun j ↦
        (lipschitzOnWith_iff_dist_le_mul.mp (hf_lip (φ j))) s hs t ht)
  have hFLim_snd0 : ∀ t ∈ Set.Icc 0 L, (FLim t).snd = 0 := fun t ht ↦ tendsto_nhds_unique
    (((WithLp.continuous_snd 2 F ℝ).tendsto (FLim t)).comp (hFLim_unif.tendsto_at ht))
    (by simp [Function.comp_def, FP, inlP])
  obtain ⟨vFLim, _, hvF_rep⟩ := hFLim_ac
  have hZ_incl : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 L)), deriv Z t ∈ lmoSet K₀ (B_op (Z t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hL ‹_› hvF_rep, hFLim_incl] with
      t ht hdF ⟨w, hw_lmo, hw_eq⟩
    rw [show deriv Z t = fstP (vFLim t) from (fstP.hasFDerivAt.comp_hasDerivAt t hdF).deriv,
      show fstP (vFLim t) = w by rw [← hdF.deriv, ← hw_eq]; rfl]
    simpa [Z, hFLim_snd0 t ht] using hw_lmo
  refine ⟨f, φ, Z, fun n k hk hle ↦ ?_, fun n t ht hlt ↦ ?_, hφ_mono, hZ_lip, hf_unif, hZ_incl⟩
  · rw [← hσ_pre n k hk] at hle ⊢
    have hk_lt : k < M_idx n := by_contra fun hge ↦ by
      have := (hσ_mono n).monotone (not_lt.mp hge); linarith [hM_cov n]
    have hidx_k := hidx_eq n k hk_lt le_rfl (hσ_mono n (Nat.lt_succ_self k))
    dsimp only [f]
    rw [hidx_k, sub_self, zero_smul, add_zero]
    simp [x, hk]
  · have hidx_lt : idx n t < N_idx n := by_contra fun hge ↦ by
      have hge' := (hσ_mono n).monotone (not_lt.mp hge)
      rw [hσ_pre n (N_idx n) le_rfl] at hge'; linarith [(hf_err_le n t ht).1]
    exact ⟨idx n t, hidx_lt, by simpa [x, hidx_lt.le] using (hf_err_le n t ht).2⟩

private lemma exists_lipschitzWith_sInf_inner_comp
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K₀ : Set F} (hK₀_comp : IsCompact K₀) (hK₀_ne : K₀.Nonempty) (B_op : F →L[ℝ] F) :
    ∃ C : ℝ≥0, 0 < C ∧ LipschitzWith C (fun z : F ↦ sInf ((fun v ↦ ⟪B_op z, v⟫_ℝ) '' K₀)) := by
  obtain ⟨D, hD0, hD⟩ := hK₀_comp.isBounded.exists_pos_norm_le
  let c : ℝ := D * ‖B_op‖ + 1; have hc : 0 < c := by positivity
  refine ⟨Real.toNNReal c, Real.toNNReal_pos.mpr hc,
    lipschitzWith_iff_dist_le_mul.mpr fun z₁ z₂ ↦ ?_⟩
  have hhalf : ∀ a b : F,
      sInf ((fun v ↦ ⟪B_op a, v⟫_ℝ) '' K₀) - sInf ((fun v ↦ ⟪B_op b, v⟫_ℝ) '' K₀) ≤
        c * ‖a - b‖ := fun a b ↦ by
    obtain ⟨s, hs⟩ := lmoSet_nonempty hK₀_comp hK₀_ne (B_op b)
    have ha : sInf ((fun v ↦ ⟪B_op a, v⟫_ℝ) '' K₀) ≤ ⟪B_op a, s⟫_ℝ :=
      csInf_le (hK₀_comp.image ((continuous_const (y := B_op a)).inner (𝕜 := ℝ)
        continuous_id)).bddBelow (mem_image_of_mem _ (lmoSet_subset K₀ _ hs))
    have hb := sInf_inner_eq_of_mem_lmoSet hs
    have h1 : ⟪B_op (a - b), s⟫_ℝ ≤ (‖B_op‖ * ‖a - b‖) * D := (real_inner_le_norm _ _).trans
      (mul_le_mul (B_op.le_opNorm (a - b)) (hD s (lmoSet_subset K₀ _ hs))
        (norm_nonneg _) (by positivity))
    rw [map_sub, inner_sub_left] at h1; dsimp [c]; nlinarith [norm_nonneg (a - b)]
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal c hc.le, abs_le]
  have h21 := hhalf z₂ z₁; rw [norm_sub_rev] at h21; exact ⟨by linarith, hhalf z₁ z₂⟩

private lemma envelope_dissipation_on_Icc
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {K₀ : Set F} (hK₀_comp : IsCompact K₀) (hK₀_ne : K₀.Nonempty) (B_op : F →L[ℝ] F) {μ : ℝ}
    (hB : ∀ h : F, μ * ‖h‖ ^ 2 ≤ ⟪B_op h, h⟫_ℝ) {a b : ℝ} (hab : a ≤ b) {Lx : ℝ≥0} {Z : ℝ → F}
    (hZ_lip : LipschitzOnWith Lx Z (Set.Icc a b))
    (hZ_incl : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv Z t ∈ lmoSet K₀ (B_op (Z t))) :
    ∃ (vZ : ℝ → F) (vg : ℝ → ℝ),
      IntervalIntegrable vZ volume a b ∧ IntervalIntegrable vg volume a b ∧
      (∀ t ∈ Set.Icc a b, Z t = Z a + ∫ s in a..t, vZ s) ∧
      sInf ((fun v ↦ ⟪B_op (Z b), v⟫_ℝ) '' K₀) - sInf ((fun v ↦ ⟪B_op (Z a), v⟫_ℝ) '' K₀) =
        ∫ t in a..b, vg t ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
        vZ t = deriv Z t ∧ vZ t ∈ lmoSet K₀ (B_op (Z t)) ∧ μ * ‖vZ t‖ ^ 2 ≤ vg t := by
  obtain ⟨vZ, hvZ_int, hvZ_rep, hvZ_ae⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab hZ_lip
  obtain ⟨Cq, _, hCq⟩ := exists_lipschitzWith_sInf_inner_comp hK₀_comp hK₀_ne B_op
  obtain ⟨vg, hvg_int, hvg_rep, hvg_ae⟩ :=
    ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab (hCq.comp_lipschitzOnWith hZ_lip)
  refine ⟨vZ, vg, hvZ_int, hvg_int, hvZ_rep, ?_, ?_⟩
  · have hrep := hvg_rep b (right_mem_Icc.mpr hab); dsimp only [Function.comp_def] at hrep; linarith
  · filter_upwards [hvZ_ae, hvg_ae, hZ_incl] with t ⟨hdZ, _⟩ ⟨hdg, _⟩ hincl_t
    have hvZ_eq : vZ t = deriv Z t := hdZ.deriv.symm; rw [← hvZ_eq] at hincl_t
    exact ⟨hvZ_eq, hincl_t, (hasDerivAt_inf_inner_eq_of_differentiable hK₀_comp
      (B_op.hasFDerivAt.comp_hasDerivAt t hdZ) hdg hincl_t) ▸ hB (vZ t)⟩

private lemma envelope_growth_on_Icc
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {K₀ : Set F} (hK₀_comp : IsCompact K₀) (hK₀_ne : K₀.Nonempty) (B_op : F →L[ℝ] F) {μ ν : ℝ}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hB : ∀ h : F, μ * ‖h‖ ^ 2 ≤ ⟪B_op h, h⟫_ℝ) {a b : ℝ} (hab : a ≤ b)
    {Lx : ℝ≥0} {Z : ℝ → F} (hZ_lip : LipschitzOnWith Lx Z (Set.Icc a b))
    (hZ_incl : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv Z t ∈ lmoSet K₀ (B_op (Z t)))
    (hν_le : ∀ t ∈ Set.Icc a b, ∀ v ∈ lmoSet K₀ (B_op (Z t)), ν ≤ ‖v‖) :
    sInf ((fun v ↦ ⟪B_op (Z a), v⟫_ℝ) '' K₀) + μ * ν ^ 2 * (b - a) ≤
      sInf ((fun v ↦ ⟪B_op (Z b), v⟫_ℝ) '' K₀) := by
  obtain ⟨vZ, vg, _, hvg_int, _, hdiff, hae⟩ :=
    envelope_dissipation_on_Icc hK₀_comp hK₀_ne B_op hB hab hZ_lip hZ_incl
  have hae_const : (fun _ : ℝ ↦ μ * ν ^ 2) ≤ᵐ[volume.restrict (Set.Icc a b)] vg := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with t ht ⟨_, hincl, hle⟩
    exact (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (vZ t)]) (hν_le t ht _ hincl)) hμ).trans hle
  have hint : μ * ν ^ 2 * (b - a) ≤ ∫ t in a..b, vg t := by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, mul_comm (b - a)] using
      intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const hvg_int hae_const
  linarith

private lemma eq_zero_of_lmoSet_sol_zero_mem
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {K₀ : Set F} (hK₀_comp : IsCompact K₀) (h0_mem : (0 : F) ∈ K₀) (B_op : F →L[ℝ] F) {μ : ℝ}
    (hμ : 0 < μ) (hB : ∀ h : F, μ * ‖h‖ ^ 2 ≤ ⟪B_op h, h⟫_ℝ) {T : ℝ} (hT : 0 ≤ T) {Lx : ℝ≥0}
    {Q : ℝ → F} (hQ_lip : LipschitzOnWith Lx Q (Set.Icc 0 T))
    (hQ_incl : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), deriv Q t ∈ lmoSet K₀ (B_op (Q t)))
    (hQ0 : Q 0 = 0) : Q T = 0 := by
  obtain ⟨vQ, vg, _, hvg_int, hvQ_rep, hdiff, hae⟩ :=
    envelope_dissipation_on_Icc hK₀_comp ⟨0, h0_mem⟩ B_op hB hT hQ_lip hQ_incl
  have hq0 : sInf ((fun v ↦ ⟪B_op (Q 0), v⟫_ℝ) '' K₀) = 0 := by
    rw [hQ0, map_zero]
    exact le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩ ⟨0, h0_mem, inner_zero_left _⟩)
      (le_csInf (Set.Nonempty.image _ ⟨0, h0_mem⟩) <| by rintro _ ⟨_, _, rfl⟩; simp)
  have hqT_le : sInf ((fun v ↦ ⟪B_op (Q T), v⟫_ℝ) '' K₀) ≤ 0 :=
    (csInf_le (hK₀_comp.image ((continuous_const (y := B_op (Q T))).inner (𝕜 := ℝ)
      continuous_id)).bddBelow (mem_image_of_mem _ h0_mem)).trans (by simp)
  have hvg_nn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 T)] vg :=
    hae.mono fun t ⟨_, _, hle⟩ ↦ (mul_nonneg hμ.le (sq_nonneg _)).trans hle
  have hint0 : ∫ t in (0 : ℝ)..T, vg t = 0 :=
    le_antisymm (by linarith) (intervalIntegral.integral_nonneg_of_ae_restrict hT hvg_nn)
  have hvQ_ae0 : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), vQ t = 0 := by
    have hvg_ae0 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hvg_nn) hvg_int).mp hint0
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae, hvg_ae0]
      with t ⟨_, _, hle⟩ (hvg0 : vg t = 0)
    exact norm_le_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right
      (hle.trans hvg0.le) hμ) (sq_nonneg _))).le
  rw [hvQ_rep T (right_mem_Icc.mpr hT), hQ0, zero_add]
  exact intervalIntegral.integral_zero_ae
    (by rw [Set.uIoc_of_le hT]; exact ae_imp_of_ae_restrict hvQ_ae0)

private lemma tendsto_eval_of_tendstoUniformlyOn {F : Type*} [NormedAddCommGroup F]
    {S : Set ℝ} {f : ℕ → ℝ → F} {Z : ℝ → F} {t : ℕ → ℝ} {t₀ : ℝ}
    (hunif : TendstoUniformlyOn f Z atTop S) (hZ : ContinuousOn Z S)
    (ht_mem : ∀ m, t m ∈ S) (ht₀ : t₀ ∈ S) (ht_lim : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun m ↦ f m (t m)) atTop (𝓝 (Z t₀)) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2)
    (half_pos hε))
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp ((hZ.continuousWithinAt ht₀).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Filter.Eventually.of_forall ht_mem⟩)) (ε / 2) (half_pos hε)
  refine ⟨max M₁ M₂, fun m hm ↦ (dist_triangle _ (Z (t m)) _).trans_lt ?_⟩
  rw [dist_comm (f m (t m))]
  exact (add_lt_add (hM₁ m ((le_max_left _ _).trans hm) _ (ht_mem m))
    (hM₂ m ((le_max_right _ _).trans hm))).trans_eq (add_halves ε)

private lemma exists_lmoSet_norm_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U_fin : Finset E) (hu_nz : ∃ u ∈ U_fin, u ≠ 0) (A_clm : E →L[ℝ] E) :
    ∃ νStar > 0, ∀ z : E, sInf ((fun v ↦ ⟪A_clm z, v⟫_ℝ) '' convexHull ℝ (U_fin : Set E)) < 0 →
      ∀ v ∈ lmoSet (convexHull ℝ (U_fin : Set E)) (A_clm z), νStar ≤ ‖v‖ := by
  classical
  let F_sets : Finset (Finset E) :=
    U_fin.powerset.filter fun S ↦ S.Nonempty ∧ (0 : E) ∉ convexHull ℝ (S : Set E)
  obtain ⟨u₀, hu₀_mem, hu₀_nz⟩ := hu_nz
  have hF_ne : F_sets.Nonempty := ⟨{u₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.singleton_subset_iff.mpr hu₀_mem), Finset.singleton_nonempty u₀,
    fun h0 ↦ hu₀_nz (by simpa [eq_comm] using h0)⟩⟩
  have hex_S : ∀ S ∈ F_sets, ∃ ν > 0, ∀ w ∈ convexHull ℝ (S : Set E), ν ≤ ‖w‖ := fun S hS ↦ by
    rcases (Finset.mem_filter.mp hS).2 with ⟨hS_ne, h0_not⟩
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).exists_isMinOn
      (Finset.coe_nonempty.mpr hS_ne).convexHull continuous_norm.continuousOn
    exact ⟨‖w₀‖, norm_pos_iff.mpr fun hw0 ↦ h0_not (hw0 ▸ hw₀_mem), fun _ hw ↦ hw₀_min hw⟩
  choose ν_map hν_map using fun S : {S // S ∈ F_sets} ↦ hex_S S.1 S.2
  refine ⟨F_sets.attach.inf' hF_ne.attach ν_map,
    (Finset.lt_inf'_iff hF_ne.attach).mpr fun S _ ↦ (hν_map S).1, fun z hqz_neg v hv ↦ ?_⟩
  let qz := sInf ((fun w ↦ ⟪A_clm z, w⟫_ℝ) '' convexHull ℝ (U_fin : Set E))
  have hv_qz : ⟪A_clm z, v⟫_ℝ = qz := (sInf_inner_eq_of_mem_lmoSet hv).symm
  obtain ⟨c, hc_nn, hc_sum, hc_cm⟩ :=
    ((Finset.convexHull_eq (R := ℝ) U_fin).subset (mem_lmoSet_iff.mp hv).1)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hc_sum] at hc_cm
  let S := U_fin.filter fun u ↦ c u ≠ 0
  have hS_sub : S ⊆ U_fin := Finset.filter_subset _ _
  have hc_sum_S : ∑ u ∈ S, c u = 1 := (Finset.sum_subset hS_sub fun u hu hnot ↦
    by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)).trans hc_sum
  have hS_ne : S.Nonempty := by_contra fun hemp ↦ by simp_all
  have hgap0 : ∑ u ∈ U_fin, c u * (⟪A_clm z, u⟫_ℝ - qz) = 0 := by
    have h1 : ∑ u ∈ U_fin, c u * ⟪A_clm z, u⟫_ℝ = ⟪A_clm z, v⟫_ℝ := by
      rw [← hc_cm, inner_sum]; exact Finset.sum_congr rfl fun u _ ↦ by simp [inner_smul_right]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, ← Finset.sum_mul, hc_sum, one_mul, hv_qz,
      sub_self]
  have h0_not_S : (0 : E) ∉ convexHull ℝ (S : Set E) := fun h0_mem ↦ by
    have hle := convexHull_min (fun u hu ↦ by
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨hu_U, hcu_ne⟩
      have hall_nn : ∀ w ∈ U_fin, 0 ≤ c w * (⟪A_clm z, w⟫_ℝ - qz) := fun w hw ↦
        mul_nonneg (hc_nn w hw) <| sub_nonneg.mpr <|
          hv_qz ▸ (mem_lmoSet_iff.mp hv).2 w (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
      exact (sub_eq_zero.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hall_nn).mp
        hgap0 u hu_U)).resolve_left hcu_ne)).le)
      ((convex_Iic qz).linear_preimage (innerSL ℝ (A_clm z)).toLinearMap) h0_mem
    change ⟪A_clm z, 0⟫_ℝ ≤ qz at hle; rw [inner_zero_right] at hle; exact hqz_neg.not_ge hle
  have hS_in_F : S ∈ F_sets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hS_ne, h0_not_S⟩
  refine (Finset.inf'_le ν_map (Finset.mem_attach _ ⟨S, hS_in_F⟩)).trans
    ((hν_map ⟨S, hS_in_F⟩).2 v ?_)
  rw [Finset.convexHull_eq]; refine ⟨c, fun u hu ↦ hc_nn u (hS_sub hu), hc_sum_S, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hc_sum_S, ← hc_cm]
  exact Finset.sum_subset hS_sub fun u hu hnot ↦ by
    simp [show c u = 0 from by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)]

private lemma tendsto_min_envelope_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U_fin : Finset E) (h0 : (0 : E) ∈ convexHull ℝ (U_fin : Set E)) (hu_nz : ∃ u ∈ U_fin, u ≠ 0)
    {R_U : ℝ} (hR_U_pos : 0 < R_U) (hR_U : ∀ u ∈ U_fin, ‖u‖ ≤ R_U) (A_clm : E →L[ℝ] E) {μ : ℝ}
    (hμ : 0 < μ) (hA : ∀ h : E, μ * ‖h‖ ^ 2 ≤ ⟪A_clm h, h⟫_ℝ) (m_seq : ℕ → ℕ) (M_seq : ℕ → ℝ)
    (zHat u_seq : ℕ → ℕ → E) (wHat : ℕ → ℕ → ℝ) (hM_pos : ∀ n, 1 ≤ M_seq n)
    (hM_inv_lim : Tendsto (fun n ↦ (M_seq n)⁻¹) atTop (𝓝 0))
    (hz0_le : ∀ n, ‖zHat n 0‖ ≤ (M_seq n)⁻¹) (hz_norm : ∀ n k, k ≤ m_seq n → ‖zHat n k‖ ≤ 1)
    (hstep : ∀ n k, k < m_seq n → zHat n (k + 1) = zHat n k + wHat n k • u_seq n k)
    (hu_mem : ∀ n k, k < m_seq n → u_seq n k ∈ U_fin)
    (hw_pos : ∀ n k, k < m_seq n → 0 < wHat n k ∧ wHat n k ≤ (M_seq n)⁻¹)
    (horacle : ∀ n k, k < m_seq n → ∀ v ∈ U_fin,
      ⟪A_clm (zHat n k), u_seq n k⟫_ℝ ≤ ⟪A_clm (zHat n k), v⟫_ℝ + (M_seq n)⁻¹) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ k ≤ m_seq n,
      -δ < sInf ((fun v ↦ ⟪A_clm (zHat n k), v⟫_ℝ) '' convexHull ℝ (U_fin : Set E)) := by
  classical
  let K_U : Set E := convexHull ℝ (U_fin : Set E)
  have hK_U_comp : IsCompact K_U := U_fin.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hK_U_norm : ∀ v ∈ K_U, ‖v‖ ≤ R_U := fun v hv ↦ mem_closedBall_zero_iff.mp <|
    convexHull_min (fun u hu ↦ mem_closedBall_zero_iff.mpr (hR_U u (Finset.mem_coe.mp hu)))
      (convex_closedBall 0 R_U) hv
  let q : E → ℝ := fun z ↦ sInf ((fun v ↦ ⟪A_clm z, v⟫_ℝ) '' K_U)
  have hq_nonpos : ∀ z, q z ≤ 0 := fun z ↦
    (csInf_le (hK_U_comp.image ((continuous_const (y := A_clm z)).inner (𝕜 := ℝ)
      continuous_id)).bddBelow (mem_image_of_mem _ h0)).trans (by simp)
  obtain ⟨Cq, hCq_pos, hq_lip⟩ := exists_lipschitzWith_sInf_inner_comp hK_U_comp ⟨0, h0⟩ A_clm
  obtain ⟨νStar, hνStar_pos, hν_bound⟩ := exists_lmoSet_norm_lower_bound U_fin hu_nz A_clm
  intro δ hδ; by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨ψ, hψ_mono, hψ_bad⟩ := Filter.extraction_of_frequently_atTop
    (hnot.mono fun n hn ↦ by push Not at hn; exact hn)
  have hq0_lim : Tendsto (fun j ↦ q (zHat (ψ j) 0)) atTop (𝓝 0) := by
    have hq0_eq : q 0 = 0 := le_antisymm (hq_nonpos 0)
      (le_csInf (Set.Nonempty.image _ ⟨0, h0⟩) <| by rintro _ ⟨_, _, rfl⟩; simp)
    rw [← hq0_eq]
    exact (hq_lip.continuous.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by simpa using hz0_le (ψ j))
        (hM_inv_lim.comp hψ_mono.tendsto_atTop))
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp <|
    ((tendsto_order.mp hq0_lim).1 (-δ / 4) (by linarith)).and
      ((tendsto_order.mp (hM_inv_lim.comp hψ_mono.tendsto_atTop)).2
        (δ / (8 * (Cq : ℝ) * R_U)) (by positivity))
  let idxJ : ℕ → ℕ := fun r ↦ ψ (r + J₀)
  let k₂ : ℕ → ℕ := fun r ↦ Nat.find (hψ_bad (r + J₀))
  have hk2_spec : ∀ r, k₂ r ≤ m_seq (idxJ r) ∧ q (zHat (idxJ r) (k₂ r)) ≤ -δ :=
    fun r ↦ Nat.find_spec (hψ_bad (r + J₀))
  have hk2_pos : ∀ r, 0 < k₂ r := fun r ↦ by_contra fun h0 ↦ by
    have hq_le := (hk2_spec r).2; rw [Nat.eq_zero_of_not_pos h0] at hq_le
    linarith [(hJ₀ (r + J₀) (Nat.le_add_left _ _)).1]
  let S₁ : ℕ → Finset ℕ := fun r ↦ (Finset.range (k₂ r)).filter fun k ↦ -δ / 2 ≤ q (zHat (idxJ r) k)
  have h0_S₁ : ∀ r, 0 ∈ S₁ r := fun r ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hk2_pos r), by linarith [(hJ₀ (r + J₀) (Nat.le_add_left _ _)).1]⟩
  let k₁ : ℕ → ℕ := fun r ↦ (S₁ r).max' ⟨0, h0_S₁ r⟩
  have hk1_lt : ∀ r, k₁ r < k₂ r := fun r ↦
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (S₁ r) _)).1
  have hk1_ge : ∀ r, -δ / 2 ≤ q (zHat (idxJ r) (k₁ r)) := fun r ↦
    (Finset.mem_filter.mp (Finset.max'_mem (S₁ r) _)).2
  have hmul_inv_lt : ∀ r, (Cq : ℝ) * ((M_seq (idxJ r))⁻¹ * R_U) < δ / 8 := fun r ↦ by
    have hlt := mul_lt_mul_of_pos_right (hJ₀ (r + J₀) (Nat.le_add_left _ _)).2
      (by positivity : 0 < (Cq : ℝ) * R_U)
    have h_lhs : ((fun n ↦ (M_seq n)⁻¹) ∘ ψ) (r + J₀) * ((Cq : ℝ) * R_U) =
        (Cq : ℝ) * ((M_seq (idxJ r))⁻¹ * R_U) := by simp [idxJ]; ring
    have h_rhs : δ / (8 * (Cq : ℝ) * R_U) * ((Cq : ℝ) * R_U) = δ / 8 := by
      field_simp [hCq_pos.ne', hR_U_pos.ne']
    linarith
  have hk_mid_le : ∀ r k, k₁ r ≤ k → k ≤ k₂ r → q (zHat (idxJ r) k) ≤ -3 * δ / 8 :=
    fun r k hk1 hk2 ↦ by
    have h_after : ∀ j, k₁ r < j → j ≤ k₂ r → q (zHat (idxJ r) j) ≤ -δ / 2 := fun j hj1 hj2 ↦ by
      rcases eq_or_lt_of_le hj2 with rfl | hj_lt
      · linarith [(hk2_spec r).2]
      · exact by_contra fun hgt ↦ hj1.not_ge (Finset.le_max' (S₁ r) j
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, (not_le.mp hgt).le⟩))
    rcases eq_or_lt_of_le hk1 with rfl | hlt
    · have hnext := h_after (k₁ r + 1) (Nat.lt_succ_self _) (hk1_lt r)
      have hk1_m := (hk1_lt r).trans_le (hk2_spec r).1
      have hstep_norm :
          ‖zHat (idxJ r) (k₁ r + 1) - zHat (idxJ r) (k₁ r)‖ ≤ (M_seq (idxJ r))⁻¹ * R_U := by
        rw [hstep (idxJ r) (k₁ r) hk1_m, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hw_pos (idxJ r) (k₁ r) hk1_m).1.le]
        exact mul_le_mul (hw_pos (idxJ r) (k₁ r) hk1_m).2 (hR_U _ (hu_mem _ _ hk1_m))
          (norm_nonneg _) (inv_nonneg.mpr (by linarith [hM_pos (idxJ r)]))
      have hq_diff := (lipschitzWith_iff_dist_le_mul.mp hq_lip)
        (zHat (idxJ r) (k₁ r)) (zHat (idxJ r) (k₁ r + 1))
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hq_diff
      linarith [(le_abs_self _).trans
        (hq_diff.trans (mul_le_mul_of_nonneg_left hstep_norm Cq.coe_nonneg)), hmul_inv_lt r]
    · linarith [h_after k hlt hk2]
  let N_r : ℕ → ℕ := fun r ↦ k₂ r - k₁ r
  let L' : ℝ := 2 * δ / (μ * νStar ^ 2) + 1 / 2; let L : ℝ := L' + 1 / 2
  have hk_lt : ∀ r i, i < N_r r → k₁ r + i < m_seq (idxJ r) := fun r i hi ↦ by
    have := (hk2_spec r).1; dsimp [N_r] at hi; omega
  obtain ⟨f, φ, Z, hf_node, hf_near, hφ_mono, hZ_lip, hf_unif, hZ_incl⟩ :=
    exists_subseq_limit_of_finite_approxLmo ⟨0, h0⟩ hK_U_comp (convex_convexHull ℝ _) hR_U_pos.le
      hK_U_norm A_clm (by positivity : 0 ≤ L) zero_le_one N_r (fun r i ↦ zHat (idxJ r) (k₁ r + i))
      (fun r i ↦ u_seq (idxJ r) (k₁ r + i)) (fun r i ↦ wHat (idxJ r) (k₁ r + i))
      (fun r ↦ (M_seq (idxJ r))⁻¹) (fun r ↦ (M_seq (idxJ r))⁻¹)
      (fun r ↦ by rw [Nat.add_zero]; exact hz_norm _ _ ((hk1_lt r).le.trans (hk2_spec r).1))
      (fun r i hi ↦ by simpa [Nat.add_assoc] using hstep (idxJ r) (k₁ r + i) (hk_lt r i hi))
      (fun r i hi ↦ mem_approxLmoSet_convexHull
        (Finset.mem_coe.mpr (hu_mem (idxJ r) (k₁ r + i) (hk_lt r i hi)))
        fun v hv ↦ horacle (idxJ r) (k₁ r + i) (hk_lt r i hi) v (Finset.mem_coe.mp hv))
      (fun r i hi ↦ hw_pos (idxJ r) (k₁ r + i) (hk_lt r i hi))
      (fun r ↦ inv_pos.mpr (by linarith [hM_pos (idxJ r)]))
      (fun r ↦ inv_le_one_of_one_le₀ (hM_pos (idxJ r)))
      ((hM_inv_lim.comp hψ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat J₀))
      (fun r ↦ (inv_pos.mpr (by linarith [hM_pos (idxJ r)])).le)
      (fun r ↦ inv_le_one_of_one_le₀ (hM_pos (idxJ r)))
      ((hM_inv_lim.comp hψ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat J₀))
  let ΔT : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.range (N_r r), wHat (idxJ r) (k₁ r + i)
  have hqZ0_ge : -δ / 2 ≤ q (Z 0) := by
    refine ge_of_tendsto ((hq_lip.continuous.tendsto (Z 0)).comp
      (hf_unif.tendsto_at (left_mem_Icc.mpr (by positivity : 0 ≤ L))))
      (Filter.Eventually.of_forall fun j ↦ ?_)
    have hn0 := hf_node (φ j) 0 (Nat.zero_le _) (by simp only [Finset.sum_range_zero]; positivity)
    simp only [Finset.sum_range_zero, Nat.add_zero] at hn0
    change -δ / 2 ≤ q (f (φ j) 0); rw [hn0]; exact hk1_ge (φ j)
  by_cases hfreq_long : ∃ᶠ j in atTop, L ≤ ΔT (φ j)
  · obtain ⟨α, hα_mono, hα_long⟩ := Filter.extraction_of_frequently_atTop hfreq_long
    have hqZ_neg : ∀ t ∈ Set.Icc 0 L', q (Z t) ≤ -δ / 4 := fun t ht ↦ by
      refine le_of_tendsto' ((hq_lip.continuous.tendsto (Z t)).comp
        ((hf_unif.tendsto_at ⟨ht.1, ht.2.trans (by dsimp [L]; linarith)⟩).comp
          hα_mono.tendsto_atTop)) fun m ↦ ?_
      let r := φ (α m)
      obtain ⟨k, hk_N, hk_err⟩ := hf_near r t ⟨ht.1, ht.2.trans (by dsimp [L]; linarith)⟩
        (ht.2.trans_lt ((by dsimp [L]; linarith : L' < L).trans_le (hα_long m)))
      have hq_node : q (zHat (idxJ r) (k₁ r + k)) ≤ -3 * δ / 8 :=
        hk_mid_le r _ (Nat.le_add_right _ _) (by dsimp [N_r] at hk_N; omega)
      have hq_diff := (lipschitzWith_iff_dist_le_mul.mp hq_lip) (f r t) (zHat (idxJ r) (k₁ r + k))
      rw [Real.dist_eq, dist_eq_norm] at hq_diff; change q (f r t) ≤ -δ / 4
      linarith [(le_abs_self _).trans
        (hq_diff.trans (mul_le_mul_of_nonneg_left hk_err Cq.coe_nonneg)), hmul_inv_lt r]
    have hgrowth := envelope_growth_on_Icc hK_U_comp ⟨0, h0⟩ A_clm hμ.le hνStar_pos.le hA
      (by positivity : 0 ≤ L') (hZ_lip.mono (Set.Icc_subset_Icc_right (by dsimp [L]; linarith)))
      (ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Icc_right (by dsimp [L]; linarith)) hZ_incl)
      fun t ht v hv ↦ hν_bound (Z t) ((hqZ_neg t ht).trans_lt (by linarith)) v hv
    have hL'_val : μ * νStar ^ 2 * (L' - 0) = 2 * δ + μ * νStar ^ 2 / 2 := by
      dsimp [L']; field_simp [hμ.ne', hνStar_pos.ne']; ring
    change q (Z 0) + μ * νStar ^ 2 * (L' - 0) ≤ q (Z L') at hgrowth
    linarith [hq_nonpos (Z L'), mul_pos hμ (sq_pos_of_pos hνStar_pos)]
  · rw [Filter.not_frequently] at hfreq_long
    obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp (hfreq_long.mono fun j hj ↦ (not_le.mp hj).le)
    have hΔT_mem : ∀ m, ΔT (φ (m + J₁)) ∈ Set.Icc 0 L := fun m ↦
      ⟨Finset.sum_nonneg fun i hi ↦ (hw_pos _ _ (hk_lt _ i (Finset.mem_range.mp hi))).1.le,
        hJ₁ (m + J₁) (Nat.le_add_left _ _)⟩
    obtain ⟨TStar, hTStar_mem, β, hβ_mono, hTStar_lim⟩ :=
      (isCompact_Icc (a := 0) (b := L)).tendsto_subseq hΔT_mem
    have hqZT_le : q (Z TStar) ≤ -δ := by
      refine le_of_tendsto ((hq_lip.continuous.tendsto (Z TStar)).comp
        (tendsto_eval_of_tendstoUniformlyOn
          (hf_unif.seq_tendstoUniformlyOn (fun m ↦ β m + J₁) (hβ_mono.add_const J₁).tendsto_atTop)
          hZ_lip.continuousOn (fun m ↦ hΔT_mem (β m)) hTStar_mem hTStar_lim))
        (Filter.Eventually.of_forall fun m ↦ ?_)
      let r := φ (β m + J₁)
      have hnode := hf_node r (N_r r) le_rfl (by linarith [(hΔT_mem (β m)).2])
      rw [Function.comp_apply, hnode, Nat.add_sub_of_le (hk1_lt r).le]; exact (hk2_spec r).2
    have hsub_Icc : Set.Icc 0 TStar ⊆ Set.Icc 0 L := fun t ht ↦ ⟨ht.1, ht.2.trans hTStar_mem.2⟩
    have hmono := envelope_growth_on_Icc hK_U_comp ⟨0, h0⟩ A_clm hμ.le le_rfl hA hTStar_mem.1
      (hZ_lip.mono hsub_Icc) (ae_restrict_of_ae_restrict_of_subset hsub_Icc hZ_incl)
      fun _ _ _ _ ↦ norm_nonneg _
    change q (Z 0) + μ * 0 ^ 2 * (TStar - 0) ≤ q (Z TStar) at hmono; linarith

private lemma continuous_finset_inf_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Submodule ℝ E} (S : Finset E) (hS : S.Nonempty) :
    Continuous (fun y : V ↦ S.inf' hS fun u ↦ ⟪(y : E), u⟫_ℝ) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton u => simpa using (V.subtypeL.continuous.inner (𝕜 := ℝ) (continuous_const (y := u)))
  | cons u s hus hs ih =>
    have heq : (fun y : V ↦ (Finset.cons u s hus).inf' (Finset.cons_nonempty hus)
        fun w ↦ ⟪(y : E), w⟫_ℝ) =
        fun y : V ↦ min ⟪(y : E), u⟫_ℝ (s.inf' hs fun w ↦ ⟪(y : E), w⟫_ℝ) := by
      ext y; exact Finset.inf'_cons (f := fun w : E ↦ ⟪(y : E), w⟫_ℝ) hs
    rw [heq]; exact (V.subtypeL.continuous.inner (𝕜 := ℝ) continuous_const).min ih

private lemma exists_zero_support_subfinset
    {E : Type*} [DecidableEq E] [AddCommGroup E] [Module ℝ E]
    (U_fin : Finset E) (h0 : (0 : E) ∈ convexHull ℝ (U_fin : Set E)) :
    ∃ (U₀ : Finset E) (wBar : E → ℝ), U₀ ⊆ U_fin ∧ U₀.Nonempty ∧ (∀ u ∈ U₀, 0 < wBar u) ∧
      (∑ u ∈ U₀, wBar u = 1) ∧ (∑ u ∈ U₀, wBar u • u = 0) ∧
      ∀ (α_w : E → ℝ) (x : E), (∀ y ∈ U_fin \ U₀, 0 ≤ α_w y) → (∑ y ∈ U_fin \ U₀, α_w y = 1) →
        (∑ y ∈ U_fin \ U₀, α_w y • y = x) → -x ∈ Submodule.span ℝ (U₀ : Set E) → False := by
  classical
  let U₀ := U_fin.filter fun u ↦
    ∃ c : E → ℝ, (∀ v ∈ U_fin, 0 ≤ c v) ∧ ∑ v ∈ U_fin, c v = 1 ∧ ∑ v ∈ U_fin, c v • v = 0 ∧ 0 < c u
  have hU₀_sub : U₀ ⊆ U_fin := Finset.filter_subset _ _
  have hU₀_ne : U₀.Nonempty := by
    obtain ⟨c₀, hc₀_nn, hc₀_sum, hc₀_cm⟩ := (Finset.convexHull_eq (R := ℝ) U_fin).subset h0
    rw [Finset.centerMass_eq_of_sum_1 _ _ hc₀_sum] at hc₀_cm
    obtain ⟨u, hu_U, hu_pos⟩ : ∃ u ∈ U_fin, 0 < c₀ u := by_contra fun hall ↦ by
      push Not at hall
      linarith [Finset.sum_eq_zero fun v hv ↦ le_antisymm (hall v hv) (hc₀_nn v hv)]
    exact ⟨u, Finset.mem_filter.mpr ⟨hu_U, c₀, hc₀_nn, hc₀_sum, hc₀_cm, hu_pos⟩⟩
  choose c_wit hc_wit using fun u : {u // u ∈ U₀} ↦ (Finset.mem_filter.mp u.2).2
  have hc_zero : ∀ (u : {u // u ∈ U₀}) {v : E}, v ∈ U_fin → v ∉ U₀ → c_wit u v = 0 :=
    fun u {v} hv hnot ↦ by_contra fun hne ↦ hnot <| Finset.mem_filter.mpr
      ⟨hv, c_wit u, (hc_wit u).1, (hc_wit u).2.1, (hc_wit u).2.2.1,
        ((hc_wit u).1 v hv).lt_of_ne' hne⟩
  let N_card : ℝ := (U₀.card : ℝ)
  have hN_pos : 0 < N_card := Nat.cast_pos.mpr hU₀_ne.card_pos
  let wBar : E → ℝ := fun v ↦ N_card⁻¹ * ∑ u ∈ U₀.attach, c_wit u v
  have hw_pos : ∀ v ∈ U₀, 0 < wBar v := fun v hv ↦ mul_pos (inv_pos.mpr hN_pos)
    (Finset.sum_pos' (fun u _ ↦ (hc_wit u).1 v (hU₀_sub hv))
      ⟨⟨v, hv⟩, Finset.mem_attach _ _, (hc_wit ⟨v, hv⟩).2.2.2⟩)
  have hw_zero : ∑ v ∈ U₀, wBar v • v = 0 := by
    dsimp [wBar]; simp_rw [mul_smul, Finset.sum_smul, ← Finset.smul_sum]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun u _ ↦ (Finset.sum_subset hU₀_sub fun v hv hn ↦
      by simp [hc_zero u hv hn]).trans (hc_wit u).2.2.1), Finset.sum_const_zero, smul_zero]
  refine ⟨U₀, wBar, hU₀_sub, hU₀_ne, hw_pos, ?_, hw_zero, fun α_w x hα_nn hα_sum hα_cm hx_span ↦ ?_⟩
  · dsimp [wBar]; rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl (fun u _ ↦
      (Finset.sum_subset hU₀_sub fun v hv hn ↦ hc_zero u hv hn).trans (hc_wit u).2.1),
      Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN_pos.ne']
  · let U_rem := U_fin \ U₀
    obtain ⟨c, _, hc_sum⟩ := Submodule.mem_span_finset.mp hx_span
    obtain ⟨u_star, hu_star_rem, hα_star_pos⟩ : ∃ u ∈ U_rem, 0 < α_w u := by_contra fun hall ↦ by
      push Not at hall
      linarith [Finset.sum_eq_zero fun y hy ↦ le_antisymm (hall y hy) (hα_nn y hy)]
    let K_big : ℝ := max 1 (U₀.sup' hU₀_ne fun u ↦ |c u| / wBar u)
    have hcK_nn : ∀ u ∈ U₀, 0 ≤ c u + K_big * wBar u := fun u hu ↦ by
      have h1 : |c u| / wBar u ≤ K_big :=
        (Finset.le_sup' (fun w ↦ |c w| / wBar w) hu).trans (le_max_right 1 _)
      have h2 := neg_le_of_abs_le ((div_le_iff₀ (hw_pos u hu)).mp h1)
      linarith
    let S_tot : ℝ := (∑ u ∈ U₀, (c u + K_big * wBar u)) + 1
    have hS_pos : 0 < S_tot := add_pos_of_nonneg_of_pos (Finset.sum_nonneg hcK_nn) zero_lt_one
    let γ_w : E → ℝ := fun v ↦
      if v ∈ U₀ then S_tot⁻¹ * (c v + K_big * wBar v) else S_tot⁻¹ * α_w v
    have hU_split : U₀ ∪ U_rem = U_fin := Finset.union_sdiff_of_subset hU₀_sub
    have hγ_nn : ∀ v ∈ U_fin, 0 ≤ γ_w v := fun v hv ↦ by
      rw [← hU_split] at hv; rcases Finset.mem_union.mp hv with hv0 | hvr
      · simpa [γ_w, hv0] using mul_nonneg (inv_nonneg.mpr hS_pos.le) (hcK_nn v hv0)
      · simpa [γ_w, (Finset.mem_sdiff.mp hvr).2] using
          mul_nonneg (inv_nonneg.mpr hS_pos.le) (hα_nn v hvr)
    have hγ0 : ∀ v ∈ U₀, γ_w v = S_tot⁻¹ * (c v + K_big * wBar v) := fun v hv ↦ by simp [γ_w, hv]
    have hγr : ∀ v ∈ U_rem, γ_w v = S_tot⁻¹ * α_w v := fun v hv ↦ by
      simp [γ_w, (Finset.mem_sdiff.mp hv).2]
    have hγ_sum : ∑ v ∈ U_fin, γ_w v = 1 := by
      rw [← hU_split, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_congr rfl hγ0,
        Finset.sum_congr rfl hγr, ← Finset.mul_sum, ← Finset.mul_sum, hα_sum, mul_one,
        show S_tot⁻¹ * ∑ i ∈ U₀, (c i + K_big * wBar i) + S_tot⁻¹ = S_tot⁻¹ * S_tot by
          dsimp [S_tot]; ring, inv_mul_cancel₀ hS_pos.ne']
    have hγ_zero : ∑ v ∈ U_fin, γ_w v • v = 0 := by
      have h0_part : ∑ v ∈ U₀, γ_w v • v = S_tot⁻¹ • (-x) := by
        calc ∑ v ∈ U₀, γ_w v • v
            = ∑ v ∈ U₀, S_tot⁻¹ • (c v • v + K_big • (wBar v • v)) :=
                Finset.sum_congr rfl fun v hv ↦ by rw [hγ0 v hv, mul_smul, add_smul, mul_smul]
          _ = S_tot⁻¹ • ((∑ v ∈ U₀, c v • v) + K_big • (∑ v ∈ U₀, wBar v • v)) := by
                rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum]
          _ = S_tot⁻¹ • (-x) := by rw [hc_sum, hw_zero, smul_zero, add_zero]
      have hr_part : ∑ v ∈ U_rem, γ_w v • v = S_tot⁻¹ • x := by
        rw [← hα_cm, Finset.smul_sum, Finset.sum_congr rfl fun v hv ↦ by rw [hγr v hv, mul_smul]]
      rw [← hU_split, Finset.sum_union Finset.disjoint_sdiff, h0_part, hr_part, ← smul_add,
        neg_add_cancel, smul_zero]
    rcases Finset.mem_sdiff.mp hu_star_rem with ⟨hu_U, hu_not0⟩
    exact hu_not0 (Finset.mem_filter.mpr ⟨hu_U, γ_w, hγ_nn, hγ_sum, hγ_zero,
      by simpa [γ_w, hu_not0] using mul_pos (inv_pos.mpr hS_pos) hα_star_pos⟩)

private lemma exists_r0_neg_of_pos_span
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U₀ : Finset E) (hU₀_ne : U₀.Nonempty) (wBar : E → ℝ) (hw_pos : ∀ u ∈ U₀, 0 < wBar u)
    (hw_zero : ∑ u ∈ U₀, wBar u • u = 0) :
    let V₀ := Submodule.span ℝ (U₀ : Set E)
    ∃ r₀ > 0, ∀ y : V₀, ∃ u ∈ U₀, ⟪(y : E), u⟫_ℝ ≤ -r₀ * ‖y‖ := by
  intro V₀
  by_cases htriv : ∀ y : V₀, y = 0
  · obtain ⟨u₀, hu₀⟩ := hU₀_ne; exact ⟨1, zero_lt_one, fun y ↦ ⟨u₀, hu₀, by rw [htriv y]; simp⟩⟩
  push Not at htriv; obtain ⟨y₀, hy₀⟩ := htriv
  let φ_inf : V₀ → ℝ := fun y ↦ U₀.inf' hU₀_ne fun u ↦ ⟪(y : E), u⟫_ℝ
  obtain ⟨y_max, hy_mem, hy_ge⟩ := (isCompact_sphere (0 : V₀) 1).exists_isMaxOn
    ⟨‖y₀‖⁻¹ • y₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)⟩
    (continuous_finset_inf_inner U₀ hU₀_ne).continuousOn
  have hφ_neg : φ_inf y_max < 0 := by_contra fun hge ↦ by
    have hall_nn : ∀ u ∈ U₀, 0 ≤ ⟪(y_max : E), u⟫_ℝ := fun u hu ↦
      (not_lt.mp hge).trans (Finset.inf'_le _ hu)
    have hsum0 : ∑ u ∈ U₀, wBar u * ⟪(y_max : E), u⟫_ℝ = 0 := by
      simpa [inner_sum, inner_smul_right] using congrArg (fun v : E ↦ ⟪(y_max : E), v⟫_ℝ) hw_zero
    have hu_orth : ∀ u ∈ U₀, ⟪(y_max : E), u⟫_ℝ = 0 := fun u hu ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
        mul_nonneg (hw_pos v hv).le (hall_nn v hv)).mp hsum0 u hu)).resolve_left (hw_pos u hu).ne'
    have hy_self0 : ⟪(y_max : E), (y_max : E)⟫_ℝ = 0 := Submodule.span_induction
      (p := fun z _ ↦ ⟪(y_max : E), z⟫_ℝ = 0) (fun u hu ↦ hu_orth u (Finset.mem_coe.mp hu))
      (inner_zero_right _) (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun r _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) y_max.2
    have hnorm1 : ‖y_max‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hy_mem
    simp [Submodule.coe_eq_zero.mp (inner_self_eq_zero.mp hy_self0)] at hnorm1
  refine ⟨-φ_inf y_max, neg_pos.mpr hφ_neg, fun y ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · obtain ⟨u₀, hu₀⟩ := hU₀_ne; exact ⟨u₀, hu₀, by simp⟩
  · have hy_pos := norm_pos_iff.mpr hy
    have hle_max : φ_inf (‖y‖⁻¹ • y) ≤ φ_inf y_max := hy_ge <| by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hy_pos.ne'
    obtain ⟨u, hu_mem, hu_eq⟩ :=
      Finset.exists_mem_eq_inf' hU₀_ne fun w ↦ ⟪((‖y‖⁻¹ • y : V₀) : E), w⟫_ℝ
    have hsm : ⟪((‖y‖⁻¹ • y : V₀) : E), u⟫_ℝ = ‖y‖⁻¹ * ⟪(y : E), u⟫_ℝ := by
      change ⟪‖y‖⁻¹ • (y : E), u⟫_ℝ = _; rw [inner_smul_left, RCLike.conj_to_real]
    refine ⟨u, hu_mem, (mul_le_mul_of_nonneg_left (by linarith [hu_eq] :
      ‖y‖⁻¹ * ⟪(y : E), u⟫_ℝ ≤ -(-φ_inf y_max)) hy_pos.le).trans_eq' ?_ |>.trans_eq (by ring)⟩
    rw [mul_inv_cancel_left₀ hy_pos.ne']

private lemma exists_normalized_cycling_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU_ne : U.Nonempty) (hU_fin : U.Finite) (h0 : (0 : E) ∈ convexHull ℝ U)
    (A : E →ₗ[ℝ] E) {μ : ℝ} (hμ : 0 < μ) (hA : ∀ h : E, μ * ‖h‖ ^ 2 ≤ ⟪A h, h⟫_ℝ) :
    ∃ C_w : ℝ, 1 ≤ C_w ∧ ∀ (m : ℕ) (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
      ‖z 0‖ ≤ 1 → (∀ k < m, z (k + 1) = z k + w k • u k) →
      (∀ k < m, u k ∈ U) → (∀ k < m, 0 ≤ w k ∧ w k ≤ 1) →
      (∀ k < m, ∀ v ∈ U, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + 1) → ∀ k ≤ m, ‖z k‖ ≤ C_w := by
  classical
  by_cases hU_zero : ∀ u ∈ U, u = 0
  · refine ⟨1, le_rfl, fun m z w u hz0 hstep hu _ _ k hk ↦ ?_⟩
    have hconst : ∀ j ≤ m, z j = z 0 := fun j hj ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hlt := Nat.lt_of_succ_le hj
        rw [hstep j hlt, hU_zero _ (hu j hlt), smul_zero, add_zero, ih hlt.le]
    rwa [hconst k hk]
  push Not at hU_zero
  let U_fin := hU_fin.toFinset
  have hU_coe : (U_fin : Set E) = U := hU_fin.coe_toFinset
  have hU_fin_ne : U_fin.Nonempty := hU_fin.toFinset_nonempty.mpr hU_ne
  obtain ⟨u_nz, hu_nz_U, hu_nz⟩ := hU_zero
  let R_U := U_fin.sup' hU_fin_ne fun u ↦ ‖u‖
  have hR_U_pos : 0 < R_U :=
    (norm_pos_iff.mpr hu_nz).trans_le (Finset.le_sup' _ (hU_fin.mem_toFinset.mpr hu_nz_U))
  have hR_U_le : ∀ u ∈ U_fin, ‖u‖ ≤ R_U := fun u hu ↦ Finset.le_sup' (fun w ↦ ‖w‖) hu
  let A_clm := A.toContinuousLinearMap; by_contra hno_C
  have hex_rescaled : ∀ n : ℕ, ∃ (m : ℕ) (M : ℝ) (zHat u : ℕ → E) (wHat : ℕ → ℝ),
      (n : ℝ) + 1 < M ∧ ‖zHat 0‖ ≤ M⁻¹ ∧ ‖zHat m‖ = 1 ∧ (∀ k ≤ m, ‖zHat k‖ ≤ 1) ∧
      (∀ k < m, zHat (k + 1) = zHat k + wHat k • u k) ∧ (∀ k < m, u k ∈ U_fin) ∧
      (∀ k < m, 0 < wHat k ∧ wHat k ≤ M⁻¹) ∧
      (∀ k < m, ∀ v ∈ U_fin, ⟪A_clm (zHat k), u k⟫_ℝ ≤ ⟪A_clm (zHat k), v⟫_ℝ + M⁻¹) := fun n ↦ by
    have hex_n : ∃ (m : ℕ) (z u : ℕ → E) (w : ℕ → ℝ) (k : ℕ), ‖z 0‖ ≤ 1 ∧
        (∀ i < m, z (i + 1) = z i + w i • u i) ∧ (∀ i < m, u i ∈ U_fin) ∧
        (∀ i < m, 0 ≤ w i ∧ w i ≤ 1) ∧
        (∀ i < m, ∀ v ∈ U_fin, ⟪A_clm (z i), u i⟫_ℝ ≤ ⟪A_clm (z i), v⟫_ℝ + 1) ∧
        k ≤ m ∧ (n : ℝ) + 1 < ‖z k‖ := by
      by_contra hall; push Not at hall
      exact hno_C ⟨(n : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) n],
        fun m z w u hz0 hstep hu hw hor k hk ↦ hall m z u w k hz0 hstep
          (fun i hi ↦ hU_fin.mem_toFinset.mpr (hu i hi)) hw
          (fun i hi v hv ↦ hor i hi v (hU_fin.mem_toFinset.mp hv)) hk⟩
    obtain ⟨m₀, z₀, u₀, w₀, k₀, hz0, hstep0, hu0, hw0, hor0, hk0, hgt0⟩ := hex_n
    obtain ⟨m₁, hm₁_mem, hm₁_max⟩ := Finset.exists_max_image (Finset.range (m₀ + 1))
      (fun j ↦ ‖z₀ j‖) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m₀))
    have hm₁_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁_mem)
    let M := ‖z₀ m₁‖
    have hM_gt : (n : ℝ) + 1 < M :=
      hgt0.trans_le (hm₁_max k₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk0)))
    have hM_pos : 0 < M := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hMi : 0 ≤ M⁻¹ := inv_nonneg.mpr hM_pos.le
    obtain ⟨m', z', w', u', hz'0, hz'm, hsub1, hstep', hpos', _⟩ :=
      exists_pos_weight_subtrajectory
        (fun z w u ↦ u ∈ U_fin ∧ w ≤ M⁻¹ ∧ ∀ v ∈ U_fin, ⟪A_clm z, u⟫_ℝ ≤ ⟪A_clm z, v⟫_ℝ + M⁻¹)
        m₁ (fun k ↦ M⁻¹ • z₀ k) (fun k ↦ M⁻¹ * w₀ k) u₀
        (fun k hk ↦ by rw [hstep0 k (hk.trans_le hm₁_le), smul_add, smul_smul])
        (fun k hk ↦ mul_nonneg hMi (hw0 k (hk.trans_le hm₁_le)).1) fun k hk ↦ by
          have hk₀ := hk.trans_le hm₁_le
          refine ⟨hu0 k hk₀, (mul_le_mul_of_nonneg_left (hw0 k hk₀).2 hMi).trans_eq (mul_one _),
            fun v hv ↦ ?_⟩
          rw [map_smul, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
          exact (mul_le_mul_of_nonneg_left (hor0 k hk₀ v hv) hMi).trans_eq (by ring)
    refine ⟨m', M, z', u', w', hM_gt, ?_, ?_, ?_, hstep', fun k hk ↦ (hpos' k hk).2.1,
      fun k hk ↦ ⟨(hpos' k hk).1, (hpos' k hk).2.2.1⟩, fun k hk ↦ (hpos' k hk).2.2.2⟩
    · rw [hz'0, norm_smul, Real.norm_of_nonneg hMi]
      exact (mul_le_mul_of_nonneg_left hz0 hMi).trans_eq (mul_one _)
    · rw [hz'm, norm_smul, Real.norm_of_nonneg hMi, inv_mul_cancel₀ hM_pos.ne']
    · intro k hk; obtain ⟨j, hj, hjk⟩ := hsub1 k hk; rw [hjk, norm_smul, Real.norm_of_nonneg hMi]
      exact (mul_le_mul_of_nonneg_left (hm₁_max j (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hj.trans hm₁_le)))) hMi).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  choose m_seq M_seq zHat u_seq wHat hM_gt hz0_le hzm_eq1 hz_norm hstep hu_mem hw_pos horacle
    using hex_rescaled
  have hM_ge1 : ∀ n, 1 ≤ M_seq n := fun n ↦ by linarith [hM_gt n, Nat.cast_nonneg (α := ℝ) n]
  have hM_inv_lim : Tendsto (fun n ↦ (M_seq n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun n ↦ (hM_gt n).le)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have h0_fin : (0 : E) ∈ convexHull ℝ (U_fin : Set E) := by rwa [hU_coe]
  have hclaimA := tendsto_min_envelope_zero U_fin h0_fin
    ⟨u_nz, hU_fin.mem_toFinset.mpr hu_nz_U, hu_nz⟩
    hR_U_pos hR_U_le A_clm hμ hA m_seq M_seq zHat u_seq wHat hM_ge1 hM_inv_lim hz0_le hz_norm hstep
    hu_mem hw_pos horacle
  obtain ⟨U₀, wBar, hU₀_sub, hU₀_ne, hwBar_pos, hwBar_sum, hwBar_zero, hno_span_bar⟩ :=
    exists_zero_support_subfinset U_fin h0_fin
  let V₀ := Submodule.span ℝ (U₀ : Set E)
  let P₀ := V₀.orthogonalProjectionOnto; let Q₀ := V₀ᗮ.orthogonalProjectionOnto
  have hPQ_add : ∀ z : E, (P₀ z : E) + (Q₀ z : E) = z := fun z ↦ by
    simpa only [Submodule.starProjection_apply] using
      Submodule.starProjection_add_starProjection_orthogonal (K := V₀) z
  have hQ₀_zero : ∀ v ∈ V₀, Q₀ v = 0 := fun _ hv ↦
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (Submodule.le_orthogonal_orthogonal V₀ hv)
  let d_map : V₀ᗮ →L[ℝ] V₀ :=
    (tangentialEquiv V₀ A_clm hμ (fun h _ ↦ hA h)).symm.toContinuousLinearMap.comp
      (P₀.comp (A_clm.comp V₀ᗮ.subtypeL))
  let T_map : E →L[ℝ] V₀ := P₀ + d_map.comp Q₀
  have hA_perp_mem : ∀ q : V₀ᗮ, A_clm ((q : E) - (d_map q : E)) ∈ V₀ᗮ := fun q ↦ by
    rw [Submodule.mem_orthogonal]; intro v hv
    have hd_eq : P₀ (A_clm (d_map q : E)) = P₀ (A_clm q) := by
      simpa [d_map, tangentialOp_apply] using
        tangentialOp_tangentialEquiv_symm V₀ A_clm hμ (fun h _ ↦ hA h) (P₀ (A_clm q))
    rw [real_inner_comm, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (⟨v, hv⟩ : V₀),
      show V₀.orthogonalProjectionOnto = P₀ from rfl,
      show P₀ (A_clm ((q : E) - (d_map q : E))) = 0 by rw [map_sub, map_sub, hd_eq, sub_self],
      inner_zero_left]
  let A_tilde : V₀ᗮ →L[ℝ] V₀ᗮ := Q₀.comp (A_clm.comp (V₀ᗮ.subtypeL - V₀.subtypeL.comp d_map))
  have hA_tilde_coe : ∀ q : V₀ᗮ, (A_tilde q : E) = A_clm ((q : E) - (d_map q : E)) := fun q ↦
    congrArg Subtype.val <| Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨A_clm ((q : E) - (d_map q : E)), hA_perp_mem q⟩ : V₀ᗮ)
  have hA_tilde_coercive : ∀ q : V₀ᗮ, μ * ‖q‖ ^ 2 ≤ ⟪A_tilde q, q⟫_ℝ := fun q ↦ by
    have hsub_in :
        ⟪A_clm ((q : E) - (d_map q : E)), (q : E) - (d_map q : E)⟫_ℝ = ⟪A_tilde q, q⟫_ℝ := by
      rw [inner_sub_right, (real_inner_comm _ _).trans ((hA_perp_mem q) (d_map q) (d_map q).2),
        sub_zero, ← hA_tilde_coe]; rfl
    have hnorm_ge : ‖q‖ ^ 2 ≤ ‖(q : E) - (d_map q : E)‖ ^ 2 := by
      rw [norm_sub_sq_real, show ⟪(q : E), (d_map q : E)⟫_ℝ = 0 from
        (real_inner_comm _ _).trans (q.2 _ (d_map q).2), mul_zero, sub_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact hsub_in ▸ (mul_le_mul_of_nonneg_left hnorm_ge hμ.le).trans (hA _)
  have hSchur_inner :
      ∀ z v : E, ⟪A_clm z, v⟫_ℝ = ⟪A_tilde (Q₀ z), Q₀ v⟫_ℝ + ⟪A_clm (T_map z), v⟫_ℝ :=
    fun z v ↦ by
      have hz_eq : z = (T_map z : E) + ((Q₀ z : E) - (d_map (Q₀ z) : E)) := by
        change z = ((P₀ z : E) + (d_map (Q₀ z) : E)) + ((Q₀ z : E) - (d_map (Q₀ z) : E))
        nth_rw 1 [← hPQ_add z]; abel
      have horth_P : ⟪(A_tilde (Q₀ z) : E), (P₀ v : E)⟫_ℝ = 0 :=
        (real_inner_comm _ _).trans ((A_tilde (Q₀ z)).2 (P₀ v) (P₀ v).2)
      nth_rw 1 [hz_eq]; rw [map_add, inner_add_left, ← hA_tilde_coe]
      nth_rw 2 [← hPQ_add v]; rw [inner_add_right, horth_P, zero_add, add_comm, Submodule.coe_inner]
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_r0_neg_of_pos_span U₀ hU₀_ne wBar hwBar_pos hwBar_zero
  let supT : ℕ → ℝ := fun n ↦ (Finset.range (m_seq n + 1)).sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) fun k ↦ ‖T_map (zHat n k)‖
  have hsupT_nn : ∀ n, 0 ≤ supT n := fun n ↦ (norm_nonneg _).trans
    (Finset.le_sup' (fun k ↦ ‖T_map (zHat n k)‖) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  have hsupT_lim : Tendsto supT atTop (𝓝 0) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
    filter_upwards [hclaimA _ (show 0 < r₀ * μ * (ε / 2) by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsupT_nn n)]
    refine (Finset.sup'_le _ _ fun k hk ↦ ?_).trans_lt (half_lt_self hε)
    have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨u, hu_U₀, hu_le⟩ := hr₀ (tangentialOp V₀ A_clm (T_map (zHat n k)))
    have hu_V₀ : u ∈ V₀ := Submodule.subset_span (Finset.mem_coe.mpr hu_U₀)
    have hinner_eq :
        ⟪A_clm (zHat n k), u⟫_ℝ = ⟪(tangentialOp V₀ A_clm (T_map (zHat n k)) : E), u⟫_ℝ := by
      rw [hSchur_inner, hQ₀_zero u hu_V₀, inner_zero_right, zero_add]
      exact (inner_tangentialOp_eq V₀ A_clm (T_map (zHat n k)) ⟨u, hu_V₀⟩).symm
    have hq_le : sInf ((fun v ↦ ⟪A_clm (zHat n k), v⟫_ℝ) '' convexHull ℝ (U_fin : Set E)) ≤
        ⟪A_clm (zHat n k), u⟫_ℝ :=
      csInf_le ((U_fin.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image
        ((continuous_const (y := A_clm (zHat n k))).inner (𝕜 := ℝ) continuous_id)).bddBelow
        (mem_image_of_mem _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hU₀_sub hu_U₀))))
    have hnorm_A₀ := norm_tangentialOp_ge V₀ A_clm (fun h _ ↦ hA h) (T_map (zHat n k))
    have hlt_mul : r₀ * μ * ‖T_map (zHat n k)‖ < r₀ * μ * (ε / 2) := by
      have h_op :
          -r₀ * ‖tangentialOp V₀ A_clm (T_map (zHat n k))‖ ≤ -r₀ * (μ * ‖T_map (zHat n k)‖) := by
        nlinarith
      linarith [hn k hk_le]
    exact (lt_of_mul_lt_mul_left hlt_mul (mul_pos hr₀_pos hμ).le).le
  let c₁ : ℝ := (2 * (1 + ‖d_map‖))⁻¹; have hc₁_pos : 0 < c₁ := by positivity
  have hz_norm_le_TQ : ∀ z : E, ‖z‖ ≤ ‖T_map z‖ + (1 + ‖d_map‖) * ‖Q₀ z‖ := fun z ↦ by
    have hz_eq : z = (T_map z : E) + ((Q₀ z : E) - (d_map (Q₀ z) : E)) := by
      change z = ((P₀ z : E) + (d_map (Q₀ z) : E)) + ((Q₀ z : E) - (d_map (Q₀ z) : E))
      nth_rw 1 [← hPQ_add z]; abel
    have hnorm := norm_add_le (T_map z : E) ((Q₀ z : E) - (d_map (Q₀ z) : E)); rw [← hz_eq] at hnorm
    linarith [norm_sub_le (Q₀ z : E) (d_map (Q₀ z) : E), d_map.le_opNorm (Q₀ z),
      show ‖(T_map z : E)‖ = ‖T_map z‖ from rfl, show ‖(Q₀ z : E)‖ = ‖Q₀ z‖ from rfl,
      show ‖(d_map (Q₀ z) : E)‖ = ‖d_map (Q₀ z)‖ from rfl]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp <|
    ((tendsto_order.mp hsupT_lim).2 (1 / 2) (by positivity)).and
      ((tendsto_order.mp hM_inv_lim).2 (c₁ / 2) (half_pos hc₁_pos))
  have hQ_end_ge : ∀ n ≥ N₁, c₁ ≤ ‖Q₀ (zHat n (m_seq n))‖ := fun n hn ↦ by
    have h1 := hz_norm_le_TQ (zHat n (m_seq n)); rw [hzm_eq1 n] at h1
    have hT_le := (Finset.le_sup' (fun k ↦ ‖T_map (zHat n k)‖)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans (hN₁ n hn).1.le
    calc c₁ = (1 / 2) / (1 + ‖d_map‖) := by dsimp [c₁]; field_simp
      _ ≤ ‖Q₀ (zHat n (m_seq n))‖ := (div_le_iff₀' (by positivity)).mpr (by linarith)
  have hQ0_le_inv : ∀ n, ‖Q₀ (zHat n 0)‖ ≤ (M_seq n)⁻¹ := fun n ↦ (Q₀.le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_right (Submodule.orthogonalProjectionOnto_norm_le V₀ᗮ)
      (norm_nonneg _)).trans (by simpa using hz0_le n)
  let U_rem := U_fin \ U₀
  have hU_rem_ne : U_rem.Nonempty := by_contra fun hemp ↦ by
    have hsub_all := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hQ_const : ∀ k ≤ m_seq N₁, Q₀ (zHat N₁ k) = Q₀ (zHat N₁ 0) := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hlt := Nat.lt_of_succ_le hk
        rw [hstep N₁ k hlt, map_add, map_smul,
          hQ₀_zero _ (Submodule.subset_span (Finset.mem_coe.mpr (hsub_all (hu_mem N₁ k hlt)))),
          smul_zero, add_zero, ih hlt.le]
    have hQ_eq := congrArg norm (hQ_const (m_seq N₁) le_rfl)
    linarith [hQ_end_ge N₁ le_rfl, hQ0_le_inv N₁, (hN₁ N₁ le_rfl).2]
  have h0_not_hull_bar : (0 : V₀ᗮ) ∉ convexHull ℝ (⇑Q₀ '' (U_rem : Set E)) := by
    change (0 : V₀ᗮ) ∉ convexHull ℝ (Q₀.toLinearMap '' (U_rem : Set E))
    rw [← Q₀.toLinearMap.image_convexHull]; rintro ⟨x, hx_hull, hQ0x⟩
    have hx_V₀ : x ∈ V₀ := by
      have h1 := hPQ_add x; rw [show (Q₀ x : E) = 0 from congrArg Subtype.val hQ0x, add_zero] at h1
      exact h1 ▸ (P₀ x).2
    obtain ⟨α_w, hα_nn, hα_sum, hα_cm⟩ := (Finset.convexHull_eq (R := ℝ) U_rem).subset hx_hull
    rw [Finset.centerMass_eq_of_sum_1 _ _ hα_sum] at hα_cm
    exact hno_span_bar α_w x hα_nn hα_sum hα_cm (V₀.neg_mem hx_V₀)
  let S_hull := convexHull ℝ (⇑Q₀ '' (U_rem : Set E))
  have hS_ne : S_hull.Nonempty := ((U_rem.coe_nonempty.mpr hU_rem_ne).image Q₀).convexHull
  have hS_comp : IsCompact S_hull := (U_rem.finite_toSet.image Q₀).isCompact_convexHull (𝕜 := ℝ)
  let z_proj :=
    GameTheory.hilbertProjection S_hull hS_ne hS_comp.isComplete (convex_convexHull ℝ _) 0
  have hz_sq_pos : 0 < ‖z_proj‖ ^ 2 := sq_pos_of_pos <| norm_pos_iff.mpr fun h0_eq ↦
    h0_not_hull_bar (h0_eq ▸
      GameTheory.hilbertProjection_mem S_hull hS_ne hS_comp.isComplete (convex_convexHull ℝ _) 0)
  let pStar : E := (((‖z_proj‖ ^ 2)⁻¹ • z_proj : V₀ᗮ) : E)
  have hpStar_zero : ∀ u ∈ U₀, ⟪pStar, u⟫_ℝ = 0 := fun u hu ↦
    (real_inner_comm _ _).trans
      (((‖z_proj‖ ^ 2)⁻¹ • z_proj).2 u (Submodule.subset_span (Finset.mem_coe.mpr hu)))
  have hpStar_ge1 : ∀ u ∈ U_fin, u ∉ U₀ → 1 ≤ ⟪pStar, u⟫_ℝ := fun u hu_U hu_not0 ↦ by
    have hob := GameTheory.inner_hilbertProjection_le_zero hS_ne hS_comp.isComplete
      (convex_convexHull ℝ _) 0 (subset_convexHull ℝ _ (mem_image_of_mem Q₀ (Finset.mem_coe.mpr
        (Finset.mem_sdiff.mpr ⟨hu_U, hu_not0⟩))))
    change ⟪0 - z_proj, Q₀ u - z_proj⟫_ℝ ≤ 0 at hob
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hob
    have hp_perp_ge : 1 ≤ ⟪(‖z_proj‖ ^ 2)⁻¹ • z_proj, Q₀ u⟫_ℝ := by
      rw [inner_smul_left, RCLike.conj_to_real]
      exact (inv_mul_cancel₀ hz_sq_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (by linarith : ‖z_proj‖ ^ 2 ≤ ⟪z_proj, Q₀ u⟫_ℝ))
        (inv_nonneg.mpr hz_sq_pos.le))
    have horth_Pu : ⟪pStar, (P₀ u : E)⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (((‖z_proj‖ ^ 2)⁻¹ • z_proj).2 _ (P₀ u).2)
    rw [← hPQ_add u, inner_add_right, horth_Pu, zero_add]
    simpa [pStar, Submodule.coe_inner] using hp_perp_ge
  let wt_rem : ℕ → ℕ → ℝ := fun n k ↦ if u_seq n k ∈ U₀ then 0 else wHat n k
  have hsum_wt_rem_le : ∀ n, ∑ k ∈ Finset.range (m_seq n), wt_rem n k ≤ 2 * ‖pStar‖ := fun n ↦ by
    have hdiff_sum :
        ∀ k ≤ m_seq n, zHat n k - zHat n 0 = ∑ i ∈ Finset.range k, wHat n i • u_seq n i :=
      fun k hk ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have hlt := Nat.lt_of_succ_le hk
          rw [Finset.sum_range_succ, ← ih hlt.le, hstep n k hlt]; abel
    have hpair_eq : ⟪pStar, zHat n (m_seq n) - zHat n 0⟫_ℝ =
        ∑ k ∈ Finset.range (m_seq n), wHat n k * ⟪pStar, u_seq n k⟫_ℝ := by
      rw [hdiff_sum (m_seq n) le_rfl, inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [inner_smul_right]
    calc ∑ k ∈ Finset.range (m_seq n), wt_rem n k
        ≤ ⟪pStar, zHat n (m_seq n) - zHat n 0⟫_ℝ := by
          rw [hpair_eq]; refine Finset.sum_le_sum fun k hk ↦ ?_
          have hlt := Finset.mem_range.mp hk; dsimp [wt_rem]; split_ifs with hin
          · rw [hpStar_zero _ hin, mul_zero]
          · exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
              (hpStar_ge1 _ (hu_mem n k hlt) hin) (hw_pos n k hlt).1.le)
      _ ≤ ‖pStar‖ * (‖zHat n (m_seq n)‖ + ‖zHat n 0‖) :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
      _ ≤ 2 * ‖pStar‖ := by
          have hz0_1 : ‖zHat n 0‖ ≤ 1 := (hz0_le n).trans (inv_le_one_of_one_le₀ (hM_ge1 n))
          nlinarith [hzm_eq1 n, norm_nonneg pStar]
  let K_bar := convexHull ℝ (insert 0 (⇑Q₀ '' (U_rem : Set E)))
  have h0_K_bar : (0 : V₀ᗮ) ∈ K_bar := subset_convexHull ℝ _ (mem_insert 0 _)
  have hK_bar_comp : IsCompact K_bar :=
    ((U_rem.finite_toSet.image Q₀).insert 0).isCompact_convexHull (𝕜 := ℝ)
  have hK_bar_norm : ∀ w ∈ K_bar, ‖w‖ ≤ R_U := fun w hw ↦
    mem_closedBall_zero_iff.mp <| convexHull_min
      (by
        rintro y (rfl | ⟨u, hu_rem, rfl⟩)
        · simp [hR_U_pos.le]
        · rw [mem_closedBall_zero_iff]
          exact (Q₀.le_opNorm u).trans ((mul_le_mul_of_nonneg_right
            (Submodule.orthogonalProjectionOnto_norm_le V₀ᗮ) (norm_nonneg u)).trans
            (by simpa using hR_U_le u (hU_fin.mem_toFinset.mpr
              (hU_coe ▸ Finset.mem_coe.mpr (Finset.sdiff_subset hu_rem))))))
      (convex_closedBall 0 R_U) hw
  let ε_B : ℕ → ℝ := fun n ↦ 2 * ‖A_clm‖ * R_U * supT n + (M_seq n)⁻¹
  have hε_B_nn : ∀ n, 0 ≤ ε_B n := fun n ↦
    add_nonneg (mul_nonneg (by positivity) (hsupT_nn n)) (inv_nonneg.mpr (by linarith [hM_ge1 n]))
  have hε_B_lim : Tendsto ε_B atTop (𝓝 0) := by
    simpa [ε_B] using (tendsto_const_nhds.mul hsupT_lim).add hM_inv_lim
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hε_B_lim 1 zero_lt_one
  let idxB : ℕ → ℕ := fun r ↦ r + max N₁ N₂
  let L_B : ℝ := 2 * ‖pStar‖ + 1; have hL_B_pos : 0 < L_B := by positivity
  have hex_comp : ∀ r, ∃ (s_len : ℕ) (q₀ d₀ : ℕ → V₀ᗮ) (wt₀ : ℕ → ℝ),
      q₀ 0 = Q₀ (zHat (idxB r) 0) ∧ q₀ s_len = Q₀ (zHat (idxB r) (m_seq (idxB r))) ∧
      (∑ i ∈ Finset.range s_len, wt₀ i ≤ 2 * ‖pStar‖) ∧
      (∀ i < s_len, q₀ (i + 1) = q₀ i + wt₀ i • d₀ i) ∧
      (∀ i < s_len, d₀ i ∈ approxLmoSet K_bar (ε_B (idxB r)) (A_tilde (q₀ i))) ∧
      (∀ i < s_len, 0 < wt₀ i ∧ wt₀ i ≤ (M_seq (idxB r))⁻¹) := fun r ↦ by
    let n := idxB r
    have hP_step : ∀ k < m_seq n, wt_rem n k = 0 ∨ (wt_rem n k ≤ (M_seq n)⁻¹ ∧
        Q₀ (u_seq n k) ∈ approxLmoSet K_bar (ε_B n) (A_tilde (Q₀ (zHat n k)))) := fun k hk ↦ by
      dsimp [wt_rem]; split_ifs with h_in
      · exact Or.inl rfl
      · refine Or.inr ⟨(hw_pos n k hk).2, mem_approxLmoSet_convexHull (mem_insert_of_mem _
          (mem_image_of_mem Q₀ (Finset.mem_coe.mpr
            (Finset.mem_sdiff.mpr ⟨hu_mem n k hk, h_in⟩)))) ?_⟩
        have hq_cmp : ∀ v ∈ U_fin,
            ⟪A_tilde (Q₀ (zHat n k)), Q₀ (u_seq n k)⟫_ℝ ≤
              ⟪A_tilde (Q₀ (zHat n k)), Q₀ v⟫_ℝ + ε_B n :=
          fun v hv_U ↦ by
            have horth_AT : ∀ w : E,
                ⟪A_tilde (Q₀ (zHat n k)), Q₀ w⟫_ℝ = ⟪(A_tilde (Q₀ (zHat n k)) : E), w⟫_ℝ :=
              fun w ↦ by
                nth_rw 2 [← hPQ_add w]
                rw [inner_add_right, (real_inner_comm _ _).trans ((A_tilde _).2 _ (P₀ w).2),
                  zero_add, Submodule.coe_inner]
            have hor : ⟪(A_tilde (Q₀ (zHat n k)) : E) + A_clm (T_map (zHat n k)), u_seq n k⟫_ℝ ≤
                ⟪(A_tilde (Q₀ (zHat n k)) : E) + A_clm (T_map (zHat n k)), v⟫_ℝ + (M_seq n)⁻¹ := by
              rw [inner_add_left, inner_add_left, ← horth_AT, ← horth_AT,
                ← hSchur_inner, ← hSchur_inner]
              exact horacle n k hk v hv_U
            have hpert := linearized_oracle_perturbation_le (UStar := (U_fin : Set E))
              (RStar := R_U) hR_U_le (hu_mem n k hk) hv_U hor
            rw [← horth_AT (u_seq n k), ← horth_AT v] at hpert
            have hnorm := (A_clm.le_opNorm (T_map (zHat n k) : E)).trans
              (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ‖T_map (zHat n j)‖)
                (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))) (norm_nonneg _))
            have hmul : 2 * R_U * ‖A_clm (T_map (zHat n k) : E)‖ ≤ 2 * ‖A_clm‖ * R_U * supT n :=
              (mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2 * R_U)).trans_eq (by ring)
            exact hpert.trans (add_le_add le_rfl (by dsimp [ε_B]; linarith))
        rintro w (rfl | ⟨v, hv_rem, rfl⟩)
        · obtain ⟨v₀, hv₀⟩ := hU₀_ne
          have h1 := hq_cmp v₀ (hU₀_sub hv₀)
          rw [hQ₀_zero v₀ (Submodule.subset_span (Finset.mem_coe.mpr hv₀)), inner_zero_right] at h1
          simpa [inner_zero_right] using h1
        · exact hq_cmp v (Finset.sdiff_subset (Finset.mem_coe.mp hv_rem))
    obtain ⟨s_len, q₀, wt₀, d₀, hq0_eq, hqs_eq, _, hstep_c, hpos_c, hsum_c⟩ :=
      exists_pos_weight_subtrajectory
        (fun q wt d ↦ wt = 0 ∨ (wt ≤ (M_seq n)⁻¹ ∧ d ∈ approxLmoSet K_bar (ε_B n) (A_tilde q)))
        (m_seq n) (fun k ↦ Q₀ (zHat n k)) (wt_rem n) (fun k ↦ Q₀ (u_seq n k))
        (fun k hk ↦ by
          rw [hstep n k hk, map_add, map_smul]; dsimp [wt_rem]; split_ifs with h_in
          · rw [hQ₀_zero _ (Submodule.subset_span (Finset.mem_coe.mpr h_in)), smul_zero, zero_smul]
          · rfl)
        (fun k hk ↦ by dsimp [wt_rem]; split_ifs; exacts [le_rfl, (hw_pos n k hk).1.le]) hP_step
    exact ⟨s_len, q₀, d₀, wt₀, hq0_eq, hqs_eq, hsum_c ▸ hsum_wt_rem_le n, hstep_c,
      fun i hi ↦ (hpos_c i hi).2.elim (fun h0 ↦ absurd h0 (hpos_c i hi).1.ne') And.right,
      fun i hi ↦ ⟨(hpos_c i hi).1,
        (hpos_c i hi).2.elim (fun h0 ↦ absurd h0 (hpos_c i hi).1.ne') And.left⟩⟩
  choose s_len q₀ d₀ wt₀ hq_0 hq_end hsum_le hstep_c hd_c hwt_c using hex_comp
  have hinv_B_lim : Tendsto (fun r ↦ (M_seq (idxB r))⁻¹) atTop (𝓝 0) :=
    hM_inv_lim.comp (tendsto_add_atTop_nat _)
  obtain ⟨f_B, φ_B, Q_lim, hfB_node, _, hφB_mono, hQ_lip, hfB_unif, hQ_incl⟩ :=
    exists_subseq_limit_of_finite_approxLmo ⟨0, h0_K_bar⟩ hK_bar_comp (convex_convexHull ℝ _)
      hR_U_pos.le hK_bar_norm A_tilde hL_B_pos.le zero_le_one s_len q₀ d₀ wt₀
      (fun r ↦ (M_seq (idxB r))⁻¹) (fun r ↦ ε_B (idxB r))
      (fun r ↦ (hq_0 r).symm ▸ (hQ0_le_inv (idxB r)).trans (inv_le_one_of_one_le₀ (hM_ge1 _)))
      hstep_c hd_c hwt_c (fun r ↦ inv_pos.mpr (by linarith [hM_ge1 (idxB r)]))
      (fun r ↦ inv_le_one_of_one_le₀ (hM_ge1 _)) hinv_B_lim (fun r ↦ hε_B_nn (idxB r))
      (fun r ↦ (hN₂ (idxB r) ((le_max_right N₁ N₂).trans (Nat.le_add_left _ _))).le.trans_eq'
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_B_nn _)]))
      (hε_B_lim.comp (tendsto_add_atTop_nat _))
  let T_end : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.range (s_len r), wt₀ r i
  have hT_end_mem : ∀ j, T_end (φ_B j) ∈ Set.Icc 0 L_B := fun j ↦
    ⟨Finset.sum_nonneg fun i hi ↦ (hwt_c _ i (Finset.mem_range.mp hi)).1.le,
      (hsum_le (φ_B j)).trans (by dsimp [L_B]; linarith)⟩
  obtain ⟨TStar, hTStar_mem, ψ_B, hψB_mono, hT_lim⟩ :=
    (isCompact_Icc (a := 0) (b := L_B)).tendsto_subseq hT_end_mem
  have hQ0_eq : Q_lim 0 = 0 := tendsto_nhds_unique
    (hfB_unif.tendsto_at (left_mem_Icc.mpr hL_B_pos.le))
    (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by
      have hn0 :=
        hfB_node (φ_B j) 0 (Nat.zero_le _) (by simp only [Finset.sum_range_zero]; linarith)
      simp only [Finset.sum_range_zero] at hn0
      rw [sub_zero, hn0, hq_0 (φ_B j)]; exact hQ0_le_inv (idxB (φ_B j)))
      (hinv_B_lim.comp hφB_mono.tendsto_atTop))
  have hQT_norm_ge : c₁ ≤ ‖Q_lim TStar‖ := by
    refine ge_of_tendsto ((continuous_norm.tendsto _).comp (tendsto_eval_of_tendstoUniformlyOn
      (hfB_unif.seq_tendstoUniformlyOn ψ_B hψB_mono.tendsto_atTop) hQ_lip.continuousOn
      (fun m ↦ hT_end_mem (ψ_B m)) hTStar_mem hT_lim)) (Filter.Eventually.of_forall fun m ↦ ?_)
    let r := φ_B (ψ_B m)
    have hnode := hfB_node r (s_len r) le_rfl (by dsimp [L_B]; linarith [hsum_le r])
    change c₁ ≤ ‖f_B r (T_end r)‖; rw [show T_end r = _ from rfl, hnode, hq_end r]
    exact hQ_end_ge (idxB r) ((le_max_left N₁ N₂).trans (Nat.le_add_left _ _))
  have hsub_T : Set.Icc 0 TStar ⊆ Set.Icc 0 L_B := fun t ht ↦ ⟨ht.1, ht.2.trans hTStar_mem.2⟩
  have hQT_zero : Q_lim TStar = 0 := eq_zero_of_lmoSet_sol_zero_mem hK_bar_comp h0_K_bar
    A_tilde hμ hA_tilde_coercive hTStar_mem.1 (hQ_lip.mono hsub_T)
    (ae_restrict_of_ae_restrict_of_subset hsub_T hQ_incl) hQ0_eq
  rw [hQT_zero, norm_zero] at hQT_norm_ge; linarith

/-- Uniform norm bound for finite weighted perceptron recursions over a nonempty finite set `U`
containing `0` in its convex hull and driven by a coercive linear operator `A` in finite
dimensions. -/
theorem exists_weighted_cycling_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU_ne : U.Nonempty) (hU_fin : U.Finite) (h0 : (0 : E) ∈ convexHull ℝ U)
    (A : E →ₗ[ℝ] E) {μ : ℝ} (hμ : 0 < μ) (hA : ∀ h : E, μ * ‖h‖ ^ 2 ≤ ⟪A h, h⟫_ℝ) :
    ∃ C_w : ℝ, 1 ≤ C_w ∧
      ∀ (m : ℕ) (W B : ℝ) (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
        0 ≤ W → 0 ≤ B →
        (∀ k < m, z (k + 1) = z k + w k • u k) →
        (∀ k < m, u k ∈ U) →
        (∀ k < m, 0 ≤ w k ∧ w k ≤ W) →
        (∀ k < m, ∀ v ∈ U, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + B) →
        ∀ k ≤ m, ‖z k‖ ≤ C_w * (W + ‖z 0‖ + B) := by
  obtain ⟨C_w, hCw1, hnorm⟩ := exists_normalized_cycling_bound hU_ne hU_fin h0 A hμ hA
  refine ⟨C_w, hCw1, fun m W B z w u hW hB hstep hu hw horacle k hk ↦ ?_⟩
  let S : ℝ := W + ‖z 0‖ + B
  rcases eq_or_lt_of_le (by positivity : 0 ≤ S) with hS0 | hS_pos
  · have hW0 : W = 0 := by linarith [norm_nonneg (z 0)]
    have hconst0 : ∀ j ≤ m, z j = 0 := fun j hj ↦ by
      induction j with
      | zero => exact norm_le_zero_iff.mp (by linarith)
      | succ j ih =>
        have hj_lt := Nat.lt_of_succ_le hj
        rw [hstep j hj_lt, ih hj_lt.le,
          le_antisymm ((hw j hj_lt).2.trans_eq hW0) (hw j hj_lt).1, zero_smul, add_zero]
    rw [hconst0 k hk, norm_zero]; positivity
  · have hSinv_nn : 0 ≤ S⁻¹ := inv_nonneg.mpr hS_pos.le
    have hmul1 : ∀ {x : ℝ}, x ≤ S → S⁻¹ * x ≤ 1 := fun hx ↦
      (mul_le_mul_of_nonneg_left hx hSinv_nn).trans_eq (inv_mul_cancel₀ hS_pos.ne')
    have hscaled := hnorm m (fun j ↦ S⁻¹ • z j) (fun j ↦ S⁻¹ * w j) u
      (by simpa [norm_smul, Real.norm_of_nonneg hSinv_nn] using hmul1 (by dsimp [S]; linarith))
      (fun j hj ↦ by rw [hstep j hj, smul_add, smul_smul]) hu
      (fun j hj ↦ ⟨mul_nonneg hSinv_nn (hw j hj).1,
        hmul1 ((hw j hj).2.trans (by dsimp [S]; linarith [norm_nonneg (z 0)]))⟩)
      (fun j hj v hv ↦ by
        rw [map_smul, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
        have h1 := mul_le_mul_of_nonneg_left (horacle j hj v hv) hSinv_nn
        have hBS : S⁻¹ * B ≤ 1 := hmul1 (by dsimp [S]; linarith [norm_nonneg (z 0)])
        linarith) k hk
    rw [norm_smul, Real.norm_of_nonneg hSinv_nn] at hscaled
    calc ‖z k‖ = (S⁻¹ * ‖z k‖) * S := by rw [mul_right_comm, inv_mul_cancel₀ hS_pos.ne', one_mul]
      _ ≤ C_w * S := mul_le_mul_of_nonneg_right hscaled hS_pos.le

/-- Running-maximum finite-horizon form of the weighted perceptron cycling bound over `0 .. m`
(`0 < m`) for arbitrary nonnegative weights `w k` and step tolerances `b k`. -/
theorem weighted_cycling_horizon_max_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {A : E →ₗ[ℝ] E} {C_w : ℝ}
    (hCw : ∀ (m : ℕ) (W B : ℝ) (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
      0 ≤ W → 0 ≤ B → (∀ k < m, z (k + 1) = z k + w k • u k) →
      (∀ k < m, u k ∈ U) → (∀ k < m, 0 ≤ w k ∧ w k ≤ W) →
      (∀ k < m, ∀ v ∈ U, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + B) →
      ∀ k ≤ m, ‖z k‖ ≤ C_w * (W + ‖z 0‖ + B))
    {m : ℕ} (hm : 0 < m) {z : ℕ → E} {w b : ℕ → ℝ} {u : ℕ → E}
    (hstep : ∀ k < m, z (k + 1) = z k + w k • u k) (hu : ∀ k < m, u k ∈ U)
    (hw : ∀ k < m, 0 ≤ w k) (hb : ∀ k < m, 0 ≤ b k)
    (horacle : ∀ k < m, ∀ v ∈ U, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + b k) :
    let hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
    ∀ j ≤ m, ‖z j‖ ≤
      C_w * ((Finset.range m).sup' hne w + ‖z 0‖ + (Finset.range m).sup' hne b) := fun j hj ↦
  hCw m ((Finset.range m).sup' _ w) ((Finset.range m).sup' _ b) z w u
    ((hw 0 hm).trans (Finset.le_sup' w (Finset.mem_range.mpr hm)))
    ((hb 0 hm).trans (Finset.le_sup' b (Finset.mem_range.mpr hm))) hstep hu
    (fun k hk ↦ ⟨hw k hk, Finset.le_sup' w (Finset.mem_range.mpr hk)⟩)
    (fun k hk v hv ↦ (horacle k hk v hv).trans
      (add_le_add le_rfl (Finset.le_sup' b (Finset.mem_range.mpr hk)))) j hj

/-- Infinite-horizon supremum bound for weighted perceptron recursions deduced from any constant
`C_w` satisfying the finite-horizon bound. -/
theorem weighted_cycling_sup_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {A : E →ₗ[ℝ] E} {C_w : ℝ}
    (hCw : ∀ (m : ℕ) (W B : ℝ) (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
      0 ≤ W → 0 ≤ B → (∀ k < m, z (k + 1) = z k + w k • u k) →
      (∀ k < m, u k ∈ U) → (∀ k < m, 0 ≤ w k ∧ w k ≤ W) →
      (∀ k < m, ∀ v ∈ U, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + B) →
      ∀ k ≤ m, ‖z k‖ ≤ C_w * (W + ‖z 0‖ + B))
    {W B : ℝ} {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E}
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hstep : ∀ k, z (k + 1) = z k + w k • u k)
    (hu : ∀ k, u k ∈ U) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ W)
    (horacle : ∀ k, ∀ v ∈ U, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + B) :
    BddAbove (Set.range fun k : ℕ ↦ ‖z k‖) ∧
      (⨆ k : ℕ, ‖z k‖) ≤ C_w * (W + ‖z 0‖ + B) ∧
      ∀ k : ℕ, ‖z k‖ ≤ C_w * (W + ‖z 0‖ + B) := by
  have hall : ∀ k : ℕ, ‖z k‖ ≤ C_w * (W + ‖z 0‖ + B) := fun k ↦
    hCw k W B z w u hW hB (fun j _ ↦ hstep j) (fun j _ ↦ hu j) (fun j _ ↦ hw j)
      (fun j _ ↦ horacle j) k le_rfl
  exact ⟨⟨C_w * (W + ‖z 0‖ + B), by rintro _ ⟨k, rfl⟩; exact hall k⟩, ciSup_le hall, hall⟩

/-- Existential infinite-horizon supremum bound for weighted perceptron recursions over a nonempty
finite set `U` containing `0` in its convex hull and driven by a coercive linear operator `A`. -/
theorem exists_weighted_cycling_sup_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU_ne : U.Nonempty) (hU_fin : U.Finite) (h0 : (0 : E) ∈ convexHull ℝ U)
    (A : E →ₗ[ℝ] E) {μ : ℝ} (hμ : 0 < μ) (hA : ∀ h : E, μ * ‖h‖ ^ 2 ≤ ⟪A h, h⟫_ℝ) :
    ∃ C_w : ℝ, 1 ≤ C_w ∧
      ∀ (W B : ℝ) (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
        0 ≤ W → 0 ≤ B → (∀ k, z (k + 1) = z k + w k • u k) →
        (∀ k, u k ∈ U) → (∀ k, 0 ≤ w k ∧ w k ≤ W) →
        (∀ k, ∀ v ∈ U, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + B) →
        BddAbove (Set.range fun k : ℕ ↦ ‖z k‖) ∧
          (⨆ k : ℕ, ‖z k‖) ≤ C_w * (W + ‖z 0‖ + B) ∧
          ∀ k : ℕ, ‖z k‖ ≤ C_w * (W + ‖z 0‖ + B) :=
  let ⟨C_w, hCw1, hCw⟩ := exists_weighted_cycling_bound hU_ne hU_fin h0 A hμ hA
  ⟨C_w, hCw1, fun _ _ _ _ _ hW hB hstep hu hw horacle ↦
    weighted_cycling_sup_bound hCw hW hB hstep hu hw horacle⟩

end WeightedCycling

/-! ### Tolerance Absorption for State-Dependent Perturbations -/

section ToleranceAbsorption

/-- Finite-horizon state-dependent tolerance absorption: if a constant `C_w` bounds finite weighted
recursions on `(E, U, A)` and a sequence `y` on indices `N .. m` (`N < m`) satisfies the
approximate minimization condition with state-dependent tolerance `b + η * ‖y k‖` where
`C_w * η < 1`, then every iterate `y k` (`N ≤ k ≤ m`) is bounded in terms of the initial norm
`‖y N‖`, the maximum step weight `W_m`, and `b`. -/
theorem norm_le_of_state_dependent_tolerance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {A : E →ₗ[ℝ] E} {C_w : ℝ}
    (hCw : ∀ (m : ℕ) (W B : ℝ) (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
      0 ≤ W → 0 ≤ B → (∀ k < m, z (k + 1) = z k + w k • u k) →
      (∀ k < m, u k ∈ U) → (∀ k < m, 0 ≤ w k ∧ w k ≤ W) →
      (∀ k < m, ∀ v ∈ U, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + B) →
      ∀ k ≤ m, ‖z k‖ ≤ C_w * (W + ‖z 0‖ + B))
    {N m : ℕ} (hNm : N < m) {y : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E} {b η : ℝ}
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hCη : C_w * η < 1)
    (hstep : ∀ k, N ≤ k → k < m → y (k + 1) = y k + w k • u k)
    (hu : ∀ k, N ≤ k → k < m → u k ∈ U) (hw : ∀ k, N ≤ k → k < m → 0 ≤ w k)
    (horacle : ∀ k, N ≤ k → k < m →
      ∀ v ∈ U, ⟪A (y k), u k⟫_ℝ ≤ ⟪A (y k), v⟫_ℝ + (b + η * ‖y k‖)) :
    ∀ k, N ≤ k → k ≤ m →
      ‖y k‖ ≤
        C_w * ((Finset.Ico N m).sup' (Finset.nonempty_Ico.mpr hNm) w + ‖y N‖ + b) /
          (1 - C_w * η) := by
  let W_m := (Finset.Ico N m).sup' (Finset.nonempty_Ico.mpr hNm) w
  let M_m := (Finset.Icc N m).sup' (Finset.nonempty_Icc.mpr hNm.le) (fun j ↦ ‖y j‖)
  have hj_le := hCw (m - N) W_m (b + η * M_m) (fun j ↦ y (N + j)) (fun j ↦ w (N + j))
    (fun j ↦ u (N + j))
    ((hw N le_rfl hNm).trans (Finset.le_sup' w (Finset.mem_Ico.mpr ⟨le_rfl, hNm⟩)))
    (add_nonneg hb (mul_nonneg hη ((norm_nonneg (y N)).trans
      (Finset.le_sup' (fun j ↦ ‖y j‖) (Finset.mem_Icc.mpr ⟨le_rfl, hNm.le⟩)))))
    (fun j hj ↦ by simpa [Nat.add_assoc] using hstep (N + j) (Nat.le_add_right N j) (by omega))
    (fun j hj ↦ hu (N + j) (Nat.le_add_right N j) (by omega))
    (fun j hj ↦ ⟨hw (N + j) (Nat.le_add_right N j) (by omega),
      Finset.le_sup' w (Finset.mem_Ico.mpr ⟨Nat.le_add_right N j, by omega⟩)⟩)
    fun j hj v hv ↦ (horacle (N + j) (Nat.le_add_right N j) (by omega) v hv).trans
      (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun i ↦ ‖y i‖) (Finset.mem_Icc.mpr ⟨Nat.le_add_right N j, by omega⟩)) hη)))
  have hMm_div : M_m ≤ C_w * (W_m + ‖y N‖ + b) / (1 - C_w * η) :=
    (le_div_iff₀ (sub_pos.mpr hCη)).mpr <| by
      have hMm_le : M_m ≤ C_w * (W_m + ‖y N‖ + b) + C_w * η * M_m :=
        Finset.sup'_le _ _ fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hNj, hjm⟩
          have h1 := hj_le (j - N) (by omega)
          rw [show N + (j - N) = j by omega, Nat.add_zero] at h1
          linarith [show C_w * (W_m + ‖y N‖ + (b + η * M_m)) =
            C_w * (W_m + ‖y N‖ + b) + C_w * η * M_m by ring]
      linarith
  exact fun k hNk hkm ↦
    (Finset.le_sup' (fun j ↦ ‖y j‖) (Finset.mem_Icc.mpr ⟨hNk, hkm⟩)).trans hMm_div

end ToleranceAbsorption

end Papers.arxiv_2610_17127
