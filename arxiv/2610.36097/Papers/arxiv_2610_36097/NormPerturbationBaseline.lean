module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2610_36097.Baselines
public import Papers.arxiv_2610_36097.SupportGeometry

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Norm-Perturbation Regularisation and General-Body Small-Loss Regret

Formalization of `lem:norm-perturbation-regulariser` (`eq:norm-smoothing-stability`) and
`prop:general-prior` from Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online Linear
Optimisation on $\ell_p$ Balls* (`arXiv:2610.36097v1`, `olo_paper_baseline_proofs.tex:102-189`),
under standard Lean axioms only:

- **Measurable support maximizer** (`exists_measurable_supportMaximizer`): Borel-measurable
  selection `a(w) ∈ argmax_{x ∈ K} ⟪x, w⟫` for any symmetric compact `K ⊆ ℝ^d`.
- **Norm-smoothing potential (`normSmoothPot`) & `lem:norm-perturbation-regulariser`**: normalizing
  volume `normDensityMass K`, moment `E[h_K(Z)] = d`, support bounds
  `h_K(y) - β d ≤ Φ_β(y) ≤ h_K(y)`, `Φ_β ≥ 0 = Φ_β(0)`, gradient `∇Φ_β(y) = E[a(y + β Z)] ∈ K`,
  bounded regulariser `normSmoothReg K = Φ_1^*` with `(β F)^* = Φ_β`, and stability
  `D_{Φ_β}(y - θ, y) ≤ (h_K(θ) / (2β)) * ℓ_K^+(∇Φ_β(y), θ)`.
- **General-body regret (`prop:general-prior`)**: deterministic causal learner
  `generalPriorBodyAction K` satisfying `Reg_T ≤ C * (d + √(d Δ_T))` (`general_prior_regret`
  and `general_prior_lpBall_regret`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Centered Symmetric Body Geometry and Support Function Properties -/

section BodySupportProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subadditivity `bodySupport K (y₁ + y₂) ≤ bodySupport K y₁ + bodySupport K y₂`. -/
theorem bodySupport_add_le {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty) (y₁ y₂ : E) :
    bodySupport K (y₁ + y₂) ≤ bodySupport K y₁ + bodySupport K y₂ := by
  rw [bodySupport_apply]; refine csSup_le (hKne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [inner_add_right]
  exact add_le_add (inner_le_bodySupport hKc hx y₁) (inner_le_bodySupport hKc hx y₂)

/-- Nonnegative homogeneity `bodySupport K (c • y) = c * bodySupport K y` for `0 ≤ c`. -/
theorem bodySupport_smul_nonneg {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (y : E) : bodySupport K (c • y) = c * bodySupport K y := by
  rcases eq_or_lt_of_le hc with rfl | _
  · simp [bodySupport_zero hKne]
  · obtain ⟨x₁, hx₁, h1⟩ := exists_inner_eq_bodySupport hKc hKne (c • y)
    obtain ⟨x₂, hx₂, h2⟩ := exists_inner_eq_bodySupport hKc hKne y
    refine le_antisymm ?_ ?_
    · rw [← h1, inner_smul_right]
      exact mul_le_mul_of_nonneg_left (inner_le_bodySupport hKc hx₁ y) hc
    · rw [← h2, ← inner_smul_right]; exact inner_le_bodySupport hKc hx₂ (c • y)

/-- Convexity of `bodySupport K` on `Set.univ` for nonempty compact `K`. -/
theorem convexOn_bodySupport {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty) :
    ConvexOn ℝ Set.univ (bodySupport K) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb _ ↦ ?_⟩
  simpa only [smul_eq_mul, bodySupport_smul_nonneg hKc hKne ha,
    bodySupport_smul_nonneg hKc hKne hb] using bodySupport_add_le hKc hKne (a • y₁) (b • y₂)

/-- Norm equivalence `c₁ * ‖y‖ ≤ bodySupport K y ≤ c₂ * ‖y‖` for compact `K` with
`0 ∈ interior K`. -/
theorem exists_bodySupport_equiv_norm {K : Set E} (hKc : IsCompact K)
    (hKint : (0 : E) ∈ interior K) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ y : E, c₁ * ‖y‖ ≤ bodySupport K y ∧ bodySupport K y ≤ c₂ * ‖y‖ := by
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hKint)
  obtain ⟨R, hR_ball⟩ := hKc.isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max R 1; have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  refine ⟨r / 2, R', by positivity, hR', fun y ↦ ⟨?_, ?_⟩⟩
  · by_cases hy : y = 0
    · subst hy; simp [bodySupport_zero hKne]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
      let x : E := ((r / 2) / ‖y‖) • y
      have hxK : x ∈ K := hr_ball <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hyn.ne']; exact half_lt_self hr
      have hle := inner_le_bodySupport hKc hxK y
      rwa [show ⟪x, y⟫_ℝ = (r / 2) * ‖y‖ by
        dsimp [x]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hyn.ne']]
        at hle
  · rw [bodySupport_apply]; refine csSup_le (hKne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR_ball hx)).trans (le_max_left R 1)
    exact ((abs_le.mp (abs_real_inner_le_norm x y)).2).trans
      (mul_le_mul_of_nonneg_right hxR (norm_nonneg y))

/-- Global Lipschitz continuity of `bodySupport K` for a symmetric compact body `K`. -/
theorem lipschitzWith_bodySupport {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsym : ∀ x ∈ K, -x ∈ K) : ∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L (bodySupport K) := by
  obtain ⟨R, hR_ball⟩ := hKc.isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max R 1; have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hupp : ∀ z : E, bodySupport K z ≤ R' * ‖z‖ := fun z ↦ by
    rw [bodySupport_apply]; refine csSup_le (hKne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR_ball hx)).trans (le_max_left R 1)
    exact ((abs_le.mp (abs_real_inner_le_norm x z)).2).trans
      (mul_le_mul_of_nonneg_right hxR (norm_nonneg z))
  refine ⟨R'.toNNReal, Real.toNNReal_pos.2 hR', LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.coe_toNNReal R' hR'.le, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 : bodySupport K y₁ ≤ bodySupport K y₂ + bodySupport K (y₁ - y₂) := by
    simpa [add_sub_cancel] using bodySupport_add_le hKc hKne y₂ (y₁ - y₂)
  have h2 : bodySupport K y₂ ≤ bodySupport K y₁ + bodySupport K (y₂ - y₁) := by
    simpa [add_sub_cancel] using bodySupport_add_le hKc hKne y₁ (y₂ - y₁)
  rw [← neg_sub y₁ y₂, bodySupport_neg hKsym] at h2
  have hbd := hupp (y₁ - y₂); exact ⟨by linarith, by linarith⟩

/-- Continuity of `bodySupport K` for a symmetric nonempty compact set `K`. -/
theorem continuous_bodySupport {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsym : ∀ x ∈ K, -x ∈ K) : Continuous (bodySupport K) :=
  let ⟨_, _, hL⟩ := lipschitzWith_bodySupport hKc hKne hKsym; hL.continuous

/-- Nonnegativity of `bodyShiftedLoss K x θ` for `x ∈ K` when `K` is compact and symmetric. -/
theorem bodyShiftedLoss_nonneg {K : Set E} (hKc : IsCompact K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {x : E} (hx : x ∈ K) (θ : E) : 0 ≤ bodyShiftedLoss K x θ := by
  rw [bodyShiftedLoss_apply]; have h := inner_le_bodySupport hKc (hKsym x hx) θ
  rw [inner_neg_left] at h; linarith

/-- Separation: if `K` is nonempty, closed, and convex and `⟪g, v⟫ ≤ h_K(v)` for all `v`,
then `g ∈ K`. -/
theorem mem_of_forall_inner_le_bodySupport [CompleteSpace E] {K : Set E} (hKconv : Convex ℝ K)
    (hKclosed : IsClosed K) (hKne : K.Nonempty) {g : E}
    (hg : ∀ v : E, ⟪g, v⟫_ℝ ≤ bodySupport K v) : g ∈ K := by
  by_contra hgK
  obtain ⟨ℓ, u, hK_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hKconv hKclosed hgK
  let v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hv : ∀ x : E, ⟪x, v⟫_ℝ = ℓ x := fun x ↦ by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]; simp [v]
  have hsup : bodySupport K v ≤ u := by
    rw [bodySupport_apply]; refine csSup_le (hKne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; exact (hv x ▸ hK_lt x hx).le
  linarith [hg v, hv g]

end BodySupportProps

/-! ### 2. Canonical Measurable Support Maximizer -/

section MeasurableMaximizer

private def symBoxSet {d : ℕ} (b : Fin d → ℝ × ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x.ofLp i ∈ Set.Icc (b i).1 (b i).2}

private lemma isClosed_symBoxSet {d : ℕ} (b : Fin d → ℝ × ℝ) : IsClosed (symBoxSet b) := by
  rw [show symBoxSet b = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) ⁻¹'
      Set.Icc (b i).1 (b i).2 by ext x; simp [symBoxSet]]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

private def splitBox {d : ℕ} (left : Bool) (i : Fin d) (b : Fin d → ℝ × ℝ) : Fin d → ℝ × ℝ :=
  fun j ↦ if j = i then
    (if left then ((b i).1, ((b i).1 + (b i).2) / 2) else (((b i).1 + (b i).2) / 2, (b i).2))
  else b j

private def dyadicBox {d : ℕ} (hd : 0 < d) (R : ℝ) : ℕ → ℕ → (Fin d → ℝ × ℝ)
  | 0, _ => fun _ ↦ (-R, R)
  | n + 1, c => splitBox (decide (c % 2 = 0)) ⟨n % d, Nat.mod_lt n hd⟩ (dyadicBox hd R n (c / 2))

private def coordHitCount (d : ℕ) (j : Fin d) : ℕ → ℕ
  | 0 => 0
  | n + 1 => coordHitCount d j n + if n % d = j.1 then 1 else 0

private lemma coordHitCount_mul {d : ℕ} (j : Fin d) (k : ℕ) :
    coordHitCount d j (k * d) = k := by
  have hadd : ∀ m r, r ≤ d → coordHitCount d j (m * d + r) =
      coordHitCount d j (m * d) + if j.1 < r then 1 else 0 := by
    intro m r hr; induction r with | zero => simp | succ r ih =>
      rw [show m * d + (r + 1) = (m * d + r) + 1 by omega, coordHitCount,
        ih (Nat.le_of_succ_le hr), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      split_ifs <;> omega
  induction k with | zero => simp [coordHitCount] | succ k ih =>
    rw [Nat.succ_mul, hadd k d le_rfl, ih]; simp [j.isLt]

private lemma dyadicBox_bounds {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) (n c : ℕ) (j : Fin d) :
    (dyadicBox hd R n c j).1 ≤ (dyadicBox hd R n c j).2 ∧
      (dyadicBox hd R n c j).2 - (dyadicBox hd R n c j).1 =
        (2 * R) / (2 : ℝ) ^ (coordHitCount d j n) := by
  induction n generalizing c with
  | zero => simp only [dyadicBox, coordHitCount, pow_zero, div_one]; exact ⟨by linarith, by ring⟩
  | succ n ih =>
    obtain ⟨ih_le, ih_eq⟩ := ih (c / 2)
    simp only [dyadicBox, splitBox, coordHitCount]
    set i : Fin d := ⟨n % d, Nat.mod_lt n hd⟩
    by_cases hj : j = i
    · have hid : n % d = j.1 := by rw [hj]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hid h), pow_add, pow_one]
      by_cases hdec : decide (c % 2 = 0) = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdec h)]; dsimp only; rw [← hj]
        exact ⟨by linarith, by rw [← div_div, ← ih_eq]; ring⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdec)]; dsimp only; rw [← hj]
        exact ⟨by linarith, by rw [← div_div, ← ih_eq]; ring⟩
    · have hjv : n % d ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjv), add_zero]
      exact ⟨ih_le, ih_eq⟩

private lemma splitBox_subset {d : ℕ} (left : Bool) (i : Fin d) (b : Fin d → ℝ × ℝ) :
    symBoxSet (splitBox left i b) ⊆ symBoxSet b := by
  intro x hx j; have hj := hx j; by_cases hji : j = i
  · subst hji; cases left
    · simp only [splitBox, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc] at hj ⊢
      exact ⟨by linarith, by linarith⟩
    · simp only [splitBox, ↓reduceIte, Set.mem_Icc] at hj ⊢
      exact ⟨by linarith, by linarith⟩
  · simpa only [splitBox, ite_eq_right_iff.mpr (fun h ↦ absurd h hji)] using hj

private lemma isClosed_argmax_inter {d : ℕ} {K C : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hCc : IsClosed C) (hcont : Continuous (bodySupport K)) :
    IsClosed {w : EuclideanSpace ℝ (Fin d) | ∃ x ∈ K ∩ C, ⟪x, w⟫_ℝ = bodySupport K w} := by
  refine IsSeqClosed.isClosed fun u w hu hlim ↦ ?_
  choose x hxK hx_eq using hu
  obtain ⟨xStar, hxStar, φ, hφ_mono, hφ_lim⟩ := (hKc.inter_right hCc).tendsto_subseq hxK
  refine ⟨xStar, hxStar, ?_⟩
  have h1 := Filter.Tendsto.inner (𝕜 := ℝ) hφ_lim (hlim.comp hφ_mono.tendsto_atTop)
  have h2 := hcont.continuousAt.tendsto.comp (hlim.comp hφ_mono.tendsto_atTop)
  have heq : (fun t ↦ ⟪(x ∘ φ) t, (u ∘ φ) t⟫_ℝ) = fun n ↦ bodySupport K (u (φ n)) :=
    funext fun n ↦ hx_eq (φ n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private def bisectCode {d : ℕ} (cond : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → Bool) :
    ℕ → EuclideanSpace ℝ (Fin d) → ℕ
  | 0, _ => 0
  | n + 1, w => 2 * bisectCode cond n w + if cond n (bisectCode cond n w) w then 0 else 1

private lemma bisectCode_div_two {d : ℕ} (cond : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → Bool)
    (n : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    bisectCode cond (n + 1) w / 2 = bisectCode cond n w := by
  rw [bisectCode]; cases cond n (bisectCode cond n w) w <;> simp; omega

/-- Constructive Borel-measurable support maximizer `a : ℝ^d → K` with `⟪a w, w⟫ = bodySupport K w`
for every `w ∈ ℝ^d`, built via coordinate-wise dyadic bisection on a bounding box of `K`. -/
theorem exists_measurable_supportMaximizer {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsym : ∀ x ∈ K, -x ∈ K) :
    ∃ a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable a ∧ ∀ w, a w ∈ K ∧ ⟪a w, w⟫_ℝ = bodySupport K w := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have ⟨x₀, hx₀⟩ := hKne
    exact ⟨fun _ ↦ x₀, measurable_const, fun w ↦
      ⟨hx₀, by rw [Subsingleton.elim w 0, inner_zero_right, bodySupport_zero hKne]⟩⟩
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hK_box : K ⊆ symBoxSet (dyadicBox hd R 0 0) := fun x hx i ↦ by
    have hx_norm : ‖x‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left R₀ 1)
    have hxi : |x.ofLp i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    simpa only [dyadicBox, Set.mem_Icc] using abs_le.mp (hxi.trans hx_norm)
  let hcont := continuous_bodySupport hKc hKne hKsym
  let condSet (n k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    {w | ∃ x ∈ K ∩ symBoxSet (splitBox true ⟨n % d, Nat.mod_lt n hd⟩ (dyadicBox hd R n k)),
      ⟪x, w⟫_ℝ = bodySupport K w}
  have hcond_meas : ∀ n k, MeasurableSet (condSet n k) := fun n k ↦
    (isClosed_argmax_inter hKc (isClosed_symBoxSet _) hcont).measurableSet
  let condBool (n k : ℕ) (w : EuclideanSpace ℝ (Fin d)) : Bool := decide (w ∈ condSet n k)
  let code := bisectCode (d := d) condBool
  have hcode_meas : ∀ n, Measurable (code n) := fun n ↦ by
    induction n with | zero => exact measurable_const | succ n ih =>
      intro s _
      rw [show code (n + 1) ⁻¹' s = ⋃ m ∈ s, code (n + 1) ⁻¹' {m} by ext w; simp]
      refine MeasurableSet.biUnion (Set.to_countable s) fun m _ ↦ ?_
      have hpre : code (n + 1) ⁻¹' {m} = code n ⁻¹' {m / 2} ∩
          (if m % 2 = 0 then condSet n (m / 2) else (condSet n (m / 2))ᶜ) := by
        ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
        change bisectCode condBool (n + 1) w = m ↔ _
        rw [bisectCode]
        by_cases hm : m % 2 = 0 <;> by_cases hw : w ∈ condSet n (bisectCode condBool n w)
        · have hcb : condBool n (bisectCode condBool n w) w = true := decide_eq_true hw
          simp only [hcb, ↓reduceIte, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
          exact ⟨fun h ↦ ⟨by change bisectCode condBool n w = m / 2; omega,
              by rwa [show bisectCode condBool n w = m / 2 by omega] at hw⟩,
            fun ⟨hc, _⟩ ↦ by change bisectCode condBool n w = m / 2 at hc; omega⟩
        · have hcb : condBool n (bisectCode condBool n w) w = false := decide_eq_false hw
          simp only [hcb, Bool.false_eq_true, ↓reduceIte, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
          exact ⟨fun h ↦ False.elim (by omega), fun ⟨hc, hw'⟩ ↦
            False.elim (hw (by change bisectCode condBool n w = m / 2 at hc; rwa [hc]))⟩
        · have hcb : condBool n (bisectCode condBool n w) w = true := decide_eq_true hw
          simp only [hcb, ↓reduceIte, add_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
          exact ⟨fun h ↦ False.elim (by omega), fun ⟨hc, hw'⟩ ↦
            False.elim (hw' (by change bisectCode condBool n w = m / 2 at hc; rwa [← hc]))⟩
        · have hcb : condBool n (bisectCode condBool n w) w = false := decide_eq_false hw
          simp only [hcb, Bool.false_eq_true, ↓reduceIte,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
          exact ⟨fun h ↦ ⟨by change bisectCode condBool n w = m / 2; omega,
              by rwa [show bisectCode condBool n w = m / 2 by omega] at hw⟩,
            fun ⟨hc, _⟩ ↦ by change bisectCode condBool n w = m / 2 at hc; omega⟩
      rw [hpre]; refine (ih (measurableSet_singleton (m / 2))).inter ?_
      split_ifs <;> [exact hcond_meas n (m / 2); exact (hcond_meas n (m / 2)).compl]
  have hbox_inv : ∀ (n : ℕ) (w : EuclideanSpace ℝ (Fin d)),
      ∃ x ∈ K ∩ symBoxSet (dyadicBox hd R n (code n w)), ⟪x, w⟫_ℝ = bodySupport K w := by
    intro n w; induction n with
    | zero =>
      obtain ⟨x, hx, hxw⟩ := exists_inner_eq_bodySupport hKc hKne w
      exact ⟨x, ⟨hx, hK_box hx⟩, hxw⟩
    | succ n ih =>
      obtain ⟨x, ⟨hxK, hx_box⟩, hxw⟩ := ih
      have hdiv : code (n + 1) w / 2 = code n w := bisectCode_div_two condBool n w
      by_cases hw : w ∈ condSet n (code n w)
      · have hmod : code (n + 1) w % 2 = 0 := by simp [code, bisectCode, condBool, hw]
        simpa [dyadicBox, hdiv, hmod, condSet] using hw
      · have hmod : code (n + 1) w % 2 = 1 := by simp [code, bisectCode, condBool, hw]
        have hfalse : decide (code (n + 1) w % 2 = 0) = false := by simp [hmod]
        refine ⟨x, ⟨hxK, ?_⟩, hxw⟩; rw [dyadicBox, hdiv, hfalse]
        intro j; by_cases hji : j = ⟨n % d, Nat.mod_lt n hd⟩
        · rw [hji]; simp only [splitBox, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc]
          have hxi := hx_box ⟨n % d, Nat.mod_lt n hd⟩; simp only [Set.mem_Icc] at hxi
          refine ⟨?_, hxi.2⟩; by_contra hlt
          exact hw ⟨x, ⟨hxK, fun k ↦ by
            by_cases hkj : k = ⟨n % d, Nat.mod_lt n hd⟩
            · rw [hkj]; simp only [splitBox, ↓reduceIte, Set.mem_Icc]
              exact ⟨hxi.1, by linarith⟩
            · simpa only [splitBox, ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)] using
                hx_box k⟩, hxw⟩
        · simpa only [splitBox, ite_eq_right_iff.mpr (fun h ↦ absurd h hji)] using hx_box j
  have hbox_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ w,
      symBoxSet (dyadicBox hd R n (code n w)) ⊆ symBoxSet (dyadicBox hd R m (code m w)) := by
    intro m n hmn w; induction n, hmn using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih =>
      refine Subset.trans (fun x hx ↦ ?_) ih
      rw [dyadicBox, bisectCode_div_two condBool k w] at hx
      exact splitBox_subset _ _ (dyadicBox hd R k (code k w)) hx
  let center : (Fin d → ℝ × ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun b ↦ WithLp.toLp 2 fun i ↦ ((b i).1 + (b i).2) / 2
  let aSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k w ↦ center (dyadicBox hd R (k * d) (code (k * d) w))
  have haSeq_meas : ∀ k, Measurable (aSeq k) := fun k ↦
    (measurable_from_top : Measurable fun c ↦ center (dyadicBox hd R (k * d) c)).comp
      (hcode_meas (k * d))
  have hdist_box : ∀ (k : ℕ) (w : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)},
      x ∈ symBoxSet (dyadicBox hd R (k * d) (code (k * d) w)) →
      ‖x - aSeq k w‖ ≤ Real.sqrt d * R / (2 : ℝ) ^ k := fun k w x hx ↦ by
    have hcoord : ∀ j : Fin d, ‖x.ofLp j - (aSeq k w).ofLp j‖ ≤ R / (2 : ℝ) ^ k := fun j ↦ by
      obtain ⟨_, hw_eq⟩ := dyadicBox_bounds hd hR.le (k * d) (code (k * d) w) j
      rw [coordHitCount_mul j k, mul_div_assoc] at hw_eq
      obtain ⟨hx1, hx2⟩ := hx j; rw [Real.norm_eq_abs, abs_le]
      simp only [aSeq, center]; constructor <;> linarith
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin d, ‖x.ofLp j - (aSeq k w).ofLp j‖ ^ 2 ≤
        (d : ℝ) * (R / (2 : ℝ) ^ k) ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2).trans_eq
        (by simp)
    exact (Real.sqrt_le_sqrt hsum).trans_eq <| by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]; ring
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ limUnder atTop (fun k ↦ aSeq k w)
  have ha_tendsto : ∀ w, Tendsto (fun k ↦ aSeq k w) atTop (𝓝 (a w)) := fun w ↦ by
    have hcauchy : CauchySeq (fun k ↦ aSeq k w) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      have htend : Tendsto (fun k : ℕ ↦ 4 * Real.sqrt d * R * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 * Real.sqrt d * R)
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
      have htail : ∀ {m : ℕ}, N ≤ m → ‖aSeq m w - aSeq N w‖ ≤ 2 * Real.sqrt d * R / (2 : ℝ) ^ N :=
        fun {m} hm ↦ by
          obtain ⟨xm, ⟨_, hxm⟩, _⟩ := hbox_inv (m * d) w
          have hdmN := hdist_box N w (hbox_mono (Nat.mul_le_mul_right d hm) w hxm)
          have hdmm := hdist_box m w hxm
          calc ‖aSeq m w - aSeq N w‖
              ≤ ‖aSeq m w - xm‖ + ‖xm - aSeq N w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ Real.sqrt d * R / (2 : ℝ) ^ m + Real.sqrt d * R / (2 : ℝ) ^ N := by
                rw [norm_sub_rev]; exact add_le_add hdmm hdmN
            _ ≤ Real.sqrt d * R / (2 : ℝ) ^ N + Real.sqrt d * R / (2 : ℝ) ^ N :=
                add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_right₀ (by norm_num) hm)) le_rfl
            _ = 2 * Real.sqrt d * R / (2 : ℝ) ^ N := by ring
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      calc dist (aSeq m w) (aSeq k w)
          ≤ dist (aSeq m w) (aSeq N w) + dist (aSeq N w) (aSeq k w) := dist_triangle _ _ _
        _ = ‖aSeq m w - aSeq N w‖ + ‖aSeq k w - aSeq N w‖ := by
            rw [dist_eq_norm, dist_comm, dist_eq_norm]
        _ ≤ 2 * Real.sqrt d * R / (2 : ℝ) ^ N + 2 * Real.sqrt d * R / (2 : ℝ) ^ N :=
            add_le_add (htail hm) (htail hk)
        _ = 4 * Real.sqrt d * R * ((1 / 2 : ℝ) ^ N) := by
            rw [one_div, inv_pow]; ring
        _ < ε := hN
    exact hcauchy.tendsto_limUnder
  refine ⟨a, measurable_of_tendsto_metrizable haSeq_meas (tendsto_pi_nhds.2 ha_tendsto), fun w ↦ ?_⟩
  choose x hx_mem hx_eq using fun k ↦ hbox_inv (k * d) w
  have hx_tendsto : Tendsto x atTop (𝓝 (a w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      (norm_sub_le_norm_sub_add_norm_sub _ (aSeq k w) _).trans
        (add_le_add (hdist_box k w (hx_mem k).2) le_rfl)) ?_
    have h1 : Tendsto (fun k : ℕ ↦ Real.sqrt d * R * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (Real.sqrt d * R)
    simpa [one_div, inv_pow, div_eq_mul_inv] using
      h1.add (tendsto_iff_norm_sub_tendsto_zero.mp (ha_tendsto w))
  refine ⟨hKc.isClosed.mem_of_tendsto hx_tendsto (Eventually.of_forall fun k ↦ (hx_mem k).1), ?_⟩
  have hinn : Tendsto (fun k ↦ ⟪x k, w⟫_ℝ) atTop (𝓝 ⟪a w, w⟫_ℝ) :=
    hx_tendsto.inner tendsto_const_nhds
  rw [show (fun k ↦ ⟪x k, w⟫_ℝ) = fun _ ↦ bodySupport K w from funext hx_eq] at hinn
  exact tendsto_nhds_unique hinn tendsto_const_nhds

end MeasurableMaximizer

/-! ### 3. Norm-Smoothing Potential, Normalization, Moments, and Bounds -/

section NormSmoothingPotential

/-- Normalizing mass `Z_K = ∫ z, exp (-bodySupport K z)` of the norm density on `ℝ^d`. -/
def normDensityMass {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K z)

/-- Pointwise unfolding of `normDensityMass`. -/
theorem normDensityMass_apply {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    normDensityMass K = ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K z) := by rfl

/-- Norm-smoothed potential `Φ_β(y) = E[h_K(y + β Z)] - β d` with `Z ∼ exp(-h_K(z)) / Z_K`. -/
def normSmoothPot {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ z : EuclideanSpace ℝ (Fin d), bodySupport K (y + β • z) * Real.exp (-bodySupport K z)) /
      normDensityMass K - β * (d : ℝ)

/-- Function-level unfolding of `normSmoothPot`. -/
theorem normSmoothPot_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (β : ℝ) :
    normSmoothPot K β = fun y ↦
      (∫ z : EuclideanSpace ℝ (Fin d),
        bodySupport K (y + β • z) * Real.exp (-bodySupport K z)) / normDensityMass K -
      β * (d : ℝ) := by rfl

/-- Pointwise unfolding of `normSmoothPot`. -/
theorem normSmoothPot_apply {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    normSmoothPot K β y =
      (∫ z : EuclideanSpace ℝ (Fin d),
        bodySupport K (y + β • z) * Real.exp (-bodySupport K z)) / normDensityMass K -
      β * (d : ℝ) := by rfl

private lemma integrable_exp_neg_mul_bodySupport {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(t * bodySupport K z))) := by
  obtain ⟨c₁, _, hc₁, _, h_eq⟩ := exists_bodySupport_equiv_norm hKc hKint
  have hc := continuous_bodySupport hKc ⟨0, interior_subset hKint⟩ hKsym
  have hcont :
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(t * bodySupport K z))) := by
    fun_prop
  refine (TauCeti.integrable_exp_neg_mul_norm volume (mul_pos ht hc₁)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]; nlinarith [(h_eq z).1]

private lemma integrable_norm_mul_exp_neg_mul_bodySupport {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ * Real.exp (-(t * bodySupport K z))) := by
  obtain ⟨c₁, _, hc₁, _, h_eq⟩ := exists_bodySupport_equiv_norm hKc hKint
  let a : ℝ := t * c₁ / 2; have ha : 0 < a := by positivity
  have hc := continuous_bodySupport hKc ⟨0, interior_subset hKint⟩ hKsym
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ * Real.exp (-(t * bodySupport K z))) := by fun_prop
  refine ((TauCeti.integrable_exp_neg_mul_norm volume ha).const_mul a⁻¹).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (Real.exp_pos _).le)]
  have hexp1 : a * ‖z‖ + 1 ≤ Real.exp (a * ‖z‖) := Real.add_one_le_exp (a * ‖z‖)
  have hexp2 : Real.exp (-(t * bodySupport K z)) ≤ Real.exp (-(2 * a * ‖z‖)) :=
    Real.exp_le_exp.2 (by dsimp [a]; nlinarith [(h_eq z).1])
  calc ‖z‖ * Real.exp (-(t * bodySupport K z))
      ≤ ‖z‖ * Real.exp (-(2 * a * ‖z‖)) := mul_le_mul_of_nonneg_left hexp2 (norm_nonneg z)
    _ = a⁻¹ * ((a * ‖z‖) * Real.exp (-(2 * a * ‖z‖))) := by field_simp [ha.ne']
    _ ≤ a⁻¹ * (Real.exp (a * ‖z‖) * Real.exp (-(2 * a * ‖z‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
          (inv_nonneg.2 ha.le)
    _ = a⁻¹ * Real.exp (-(a * ‖z‖)) := by rw [← Real.exp_add]; congr 2; ring

/-- Integrability of `exp (-bodySupport K z)` with respect to `volume`. -/
theorem integrable_exp_neg_bodySupport {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-bodySupport K z)) := by
  simpa only [one_mul] using integrable_exp_neg_mul_bodySupport hKc hKint hKsym zero_lt_one

/-- Positivity `0 < normDensityMass K` for a symmetric compact body with `0 ∈ interior K`. -/
theorem normDensityMass_pos {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) : 0 < normDensityMass K := by
  obtain ⟨_, c₂, _, hc₂, h_eq⟩ := exists_bodySupport_equiv_norm hKc hKint
  have hint := integrable_exp_neg_bodySupport hKc hKint hKsym
  have hball_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' (measure_ball_lt_top).ne
  have hset_le : Real.exp (-c₂) * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ≤
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (-bodySupport K z) := by
    have hlow : ∫ _ in ball (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (-c₂) ≤
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (-bodySupport K z) :=
      setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) hint.integrableOn
        measurableSet_ball fun z hz ↦ Real.exp_le_exp.2 (by
          rw [mem_ball_zero_iff] at hz; nlinarith [(h_eq z).2, hc₂])
    simpa [Measure.real_def, mul_comm] using hlow
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hball_pos) (hset_le.trans <| by
    rw [normDensityMass_apply]
    exact setIntegral_le_integral hint (Eventually.of_forall fun z ↦ (Real.exp_pos _).le))

/-- Integrability of `z ↦ bodySupport K (y + β • z) * Real.exp (-bodySupport K z)`. -/
theorem integrable_bodySupport_add_smul_mul_exp_neg {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    (β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      bodySupport K (y + β • z) * Real.exp (-bodySupport K z)) := by
  obtain ⟨_, c₂, _, hc₂, h_eq⟩ := exists_bodySupport_equiv_norm hKc hKint
  have hc := continuous_bodySupport hKc ⟨0, interior_subset hKint⟩ hKsym
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      bodySupport K (y + β • z) * Real.exp (-bodySupport K z)) := by fun_prop
  have hint_n : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ * Real.exp (-bodySupport K z)) := by
    simpa only [one_mul] using
      integrable_norm_mul_exp_neg_mul_bodySupport hKc hKint hKsym zero_lt_one
  have hdom := ((integrable_exp_neg_bodySupport hKc hKint hKsym).const_mul (c₂ * ‖y‖)).fun_add
    (hint_n.const_mul (c₂ * |β|))
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (bodySupport_nonneg hKc (interior_subset hKint) _)
    (Real.exp_pos _).le)]
  have htri : bodySupport K (y + β • z) ≤ c₂ * ‖y‖ + c₂ * |β| * ‖z‖ := by
    calc bodySupport K (y + β • z) ≤ c₂ * ‖y + β • z‖ := (h_eq (y + β • z)).2
      _ ≤ c₂ * (‖y‖ + ‖β • z‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hc₂.le
      _ = c₂ * ‖y‖ + c₂ * |β| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
  nlinarith [Real.exp_pos (-bodySupport K z)]

/-- Exact first moment `∫ z, bodySupport K z * Real.exp (-bodySupport K z) = d * normDensityMass K`,
proved by differentiating `t ↦ ∫ z, exp (-t * bodySupport K z) = t ^ (-d) * normDensityMass K`. -/
theorem integral_bodySupport_mul_exp_neg_bodySupport {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ∫ z : EuclideanSpace ℝ (Fin d), bodySupport K z * Real.exp (-bodySupport K z) =
      (d : ℝ) * normDensityMass K := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  obtain ⟨_, c₂, _, _, h_eq⟩ := exists_bodySupport_equiv_norm hKc hKint
  have hc := continuous_bodySupport hKc hKne hKsym
  let I : ℝ → ℝ := fun t ↦ ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(t * bodySupport K z))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ c₂ * (‖z‖ * Real.exp (-((1 / 2 : ℝ) * bodySupport K z)))
  have hF_meas : ∀ᶠ t in 𝓝 (1 : ℝ), AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(t * bodySupport K z))) volume :=
    Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun z ↦
      Real.exp (-(t * bodySupport K z))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      -(bodySupport K z * Real.exp (-(1 * bodySupport K z)))) volume :=
    (by fun_prop : Continuous fun z ↦ -(bodySupport K z *
      Real.exp (-(1 * bodySupport K z)))).aestronglyMeasurable
  have hdiff : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 2,
      HasDerivAt (fun s ↦ Real.exp (-(s * bodySupport K z)))
        (-(bodySupport K z * Real.exp (-(t * bodySupport K z)))) t :=
    Eventually.of_forall fun z t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -(s * bodySupport K z)) (-bodySupport K z) t :=
        (((hasDerivAt_id t).mul_const (bodySupport K z)).fun_neg).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp _).comp t hd1).congr_deriv (by ring)
  have hbd : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 2,
      ‖-(bodySupport K z * Real.exp (-(t * bodySupport K z)))‖ ≤ bound z :=
    Eventually.of_forall fun z t ht ↦ by
      have hz_nn : 0 ≤ bodySupport K z := bodySupport_nonneg hKc (interior_subset hKint) z
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg hz_nn (Real.exp_pos _).le)]
      have hexp : Real.exp (-(t * bodySupport K z)) ≤
          Real.exp (-((1 / 2 : ℝ) * bodySupport K z)) :=
        Real.exp_le_exp.2 (by nlinarith [ht.1])
      exact (mul_le_mul (h_eq z).2 hexp (Real.exp_pos _).le (by positivity)).trans_eq
        (by dsimp [bound]; ring)
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by norm_num)
    one_lt_two) hF_meas (integrable_exp_neg_mul_bodySupport hKc hKint hKsym zero_lt_one)
    hF'_meas hbd ((integrable_norm_mul_exp_neg_mul_bodySupport hKc hKint hKsym
      (by norm_num)).const_mul c₂) hdiff).2
  have hI_eq : ∀ t ∈ Set.Ioi (0 : ℝ), I t = (t ^ d)⁻¹ * normDensityMass K := fun t ht ↦ by
    have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(t * bodySupport K z))) =
        fun z ↦ Real.exp (-bodySupport K (t • z)) := by
      ext z; rw [bodySupport_smul_nonneg hKc hKne ht.le z]
    rw [show I t = ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K (t • z)) by
      dsimp [I]; rw [hfn],
      Measure.integral_comp_smul_of_nonneg volume (fun z ↦ Real.exp (-bodySupport K z)) t
        (hR := ht.le), finrank_euclideanSpace_fin, smul_eq_mul, normDensityMass_apply]
  have hd_pow : HasDerivAt (fun t : ℝ ↦ (t ^ d)⁻¹ * normDensityMass K)
      (-(d : ℝ) * normDensityMass K) 1 :=
    (((hasDerivAt_pow d (1 : ℝ)).inv (by norm_num)).mul_const (normDensityMass K)).congr_deriv
      (by simp)
  have heq := hd_int.unique (hd_pow.congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds zero_lt_one) hI_eq))
  simp only [one_mul, integral_neg] at heq; linarith

/-- Value at zero `normSmoothPot K β 0 = 0` for `0 ≤ β`. -/
theorem normSmoothPot_zero {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {β : ℝ} (hβ : 0 ≤ β) : normSmoothPot K β 0 = 0 := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  rw [normSmoothPot_apply]
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦
      bodySupport K (0 + β • z) * Real.exp (-bodySupport K z)) =
      fun z ↦ β * (bodySupport K z * Real.exp (-bodySupport K z)) from
    funext fun z ↦ by rw [zero_add, bodySupport_smul_nonneg hKc hKne hβ z, mul_assoc]]
  rw [integral_const_mul, integral_bodySupport_mul_exp_neg_bodySupport hKc hKint hKsym]
  field_simp [(normDensityMass_pos hKc hKint hKsym).ne']; ring

/-- Homogeneity scaling `normSmoothPot K β y = β * normSmoothPot K 1 (β⁻¹ • y)` for `0 < β`. -/
theorem normSmoothPot_smul_eq {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K)
    (hKne : K.Nonempty) {β : ℝ} (hβ : 0 < β) (y : EuclideanSpace ℝ (Fin d)) :
    normSmoothPot K β y = β * normSmoothPot K 1 (β⁻¹ • y) := by
  rw [normSmoothPot_apply, normSmoothPot_apply]
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦
      bodySupport K (y + β • z) * Real.exp (-bodySupport K z)) =
      fun z ↦ β * (bodySupport K (β⁻¹ • y + (1 : ℝ) • z) * Real.exp (-bodySupport K z)) from
    funext fun z ↦ by
      rw [show y + β • z = β • (β⁻¹ • y + (1 : ℝ) • z) by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, one_smul],
        bodySupport_smul_nonneg hKc hKne hβ.le, mul_assoc]]
  rw [integral_const_mul, mul_div_assoc]; ring

private lemma integral_bodySupport_comp_neg {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKsym : ∀ x ∈ K, -x ∈ K) (β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      bodySupport K (y + β • (-z)) * Real.exp (-bodySupport K z) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        bodySupport K (y + β • z) * Real.exp (-bodySupport K z) := by
  have hcomp := Measure.integral_comp_smul volume (fun z : EuclideanSpace ℝ (Fin d) ↦
    bodySupport K (y + β • z) * Real.exp (-bodySupport K z)) (-1)
  have h1 : |((-1 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| = 1 := by simp
  rw [h1, one_smul] at hcomp
  refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans hcomp
  rw [neg_one_smul, bodySupport_neg hKsym]

/-- Lower bound `bodySupport K y - β * d ≤ normSmoothPot K β y` by symmetry of `Z`. -/
theorem bodySupport_sub_le_normSmoothPot {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) (β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    bodySupport K y - β * (d : ℝ) ≤ normSmoothPot K β y := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  have hM := normDensityMass_pos hKc hKint hKsym
  have hint1 := integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym β y
  have hint2 := integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym (-β) y
  have hsym_int : ∫ z : EuclideanSpace ℝ (Fin d),
      bodySupport K (y + (-β) • z) * Real.exp (-bodySupport K z) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        bodySupport K (y + β • z) * Real.exp (-bodySupport K z) := by
    simpa only [neg_smul, smul_neg] using integral_bodySupport_comp_neg hKsym β y
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      2 * bodySupport K y * Real.exp (-bodySupport K z) ≤
        bodySupport K (y + β • z) * Real.exp (-bodySupport K z) +
          bodySupport K (y + (-β) • z) * Real.exp (-bodySupport K z) := fun z ↦ by
    have htri := bodySupport_add_le hKc hKne (y + β • z) (y + (-β) • z)
    rw [show (y + β • z) + (y + (-β) • z) = (2 : ℝ) • y by module,
      bodySupport_smul_nonneg hKc hKne zero_le_two] at htri
    nlinarith [(Real.exp_pos (-bodySupport K z)).le]
  have hint_mono := integral_mono ((integrable_exp_neg_bodySupport hKc hKint hKsym).const_mul _)
    (hint1.fun_add hint2) hpt
  rw [integral_const_mul, integral_add hint1 hint2, hsym_int, ← normDensityMass_apply] at hint_mono
  have hdiv : bodySupport K y ≤ (∫ z : EuclideanSpace ℝ (Fin d),
      bodySupport K (y + β • z) * Real.exp (-bodySupport K z)) / normDensityMass K := by
    rw [le_div_iff₀ hM]; linarith
  rw [normSmoothPot_apply]; linarith

/-- Upper bound `normSmoothPot K β y ≤ bodySupport K y` for `0 ≤ β`. -/
theorem normSmoothPot_le_bodySupport {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) {β : ℝ} (hβ : 0 ≤ β) (y : EuclideanSpace ℝ (Fin d)) :
    normSmoothPot K β y ≤ bodySupport K y := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  have hM := normDensityMass_pos hKc hKint hKsym
  have hint_pos := integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym β y
  have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      bodySupport K z * Real.exp (-bodySupport K z)) := by
    simpa using integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym 1 0
  have hint_mono := integral_mono hint_pos (((integrable_exp_neg_bodySupport hKc hKint
    hKsym).const_mul (bodySupport K y)).fun_add (hint_z.const_mul β)) fun z ↦ by
      have htri := (bodySupport_add_le hKc hKne y (β • z)).trans_eq
        (by rw [bodySupport_smul_nonneg hKc hKne hβ z])
      nlinarith [(Real.exp_pos (-bodySupport K z)).le]
  rw [integral_add ((integrable_exp_neg_bodySupport hKc hKint hKsym).const_mul _)
    (hint_z.const_mul β), integral_const_mul, integral_const_mul, ← normDensityMass_apply,
    integral_bodySupport_mul_exp_neg_bodySupport hKc hKint hKsym] at hint_mono
  rw [normSmoothPot_apply, sub_le_iff_le_add, div_le_iff₀ hM]; linarith

/-- Nonnegativity `0 ≤ normSmoothPot K β y` for `0 ≤ β`. -/
theorem normSmoothPot_nonneg {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) {β : ℝ} (hβ : 0 ≤ β) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ normSmoothPot K β y := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  have hM := normDensityMass_pos hKc hKint hKsym
  have hint1 := integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym β y
  have hint2 := integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym β (-y)
  have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      bodySupport K z * Real.exp (-bodySupport K z)) := by
    simpa using integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym 1 0
  have hsym_int : ∫ z : EuclideanSpace ℝ (Fin d),
      bodySupport K (-y + β • z) * Real.exp (-bodySupport K z) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        bodySupport K (y + β • z) * Real.exp (-bodySupport K z) := by
    refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans
      (integral_bodySupport_comp_neg hKsym β y)
    rw [show -y + β • z = -(y + β • (-z)) by module, bodySupport_neg hKsym]
  have hint_mono := integral_mono (hint_z.const_mul (2 * β)) (hint1.fun_add hint2) fun z ↦ by
    have htri := bodySupport_add_le hKc hKne (y + β • z) (-y + β • z)
    rw [show (y + β • z) + (-y + β • z) = (2 * β) • z by module,
      bodySupport_smul_nonneg hKc hKne (by positivity) z] at htri
    nlinarith [(Real.exp_pos (-bodySupport K z)).le]
  rw [integral_const_mul, integral_add hint1 hint2, hsym_int,
    integral_bodySupport_mul_exp_neg_bodySupport hKc hKint hKsym] at hint_mono
  rw [normSmoothPot_apply, sub_nonneg, le_div_iff₀ hM]; linarith

/-- Global convexity of `normSmoothPot K β` on `ℝ^d`. -/
theorem convexOn_normSmoothPot {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) (β : ℝ) : ConvexOn ℝ Set.univ (normSmoothPot K β) := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  have hM := normDensityMass_pos hKc hKint hKsym
  have hcv := convexOn_bodySupport hKc hKne
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hint1 := integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym β y₁
  have hint2 := integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym β y₂
  have hint12 := integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym β (a • y₁ + b • y₂)
  have hint_mono := integral_mono hint12 ((hint1.const_mul a).fun_add (hint2.const_mul b)) fun z ↦
    by
      have hcomb : (a • y₁ + b • y₂) + β • z = a • (y₁ + β • z) + b • (y₂ + β • z) := calc
        (a • y₁ + b • y₂) + β • z = (a • y₁ + b • y₂) + (a + b) • (β • z) := by
          rw [hab, one_smul]
        _ = a • (y₁ + β • z) + b • (y₂ + β • z) := by module
      have hc := hcv.2 (Set.mem_univ (y₁ + β • z)) (Set.mem_univ (y₂ + β • z)) ha hb hab
      rw [← hcomb] at hc; simp only [smul_eq_mul] at hc
      nlinarith [(Real.exp_pos (-bodySupport K z)).le]
  rw [integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul,
    integral_const_mul] at hint_mono
  simp only [normSmoothPot_apply, smul_eq_mul]
  have hdiv : (∫ z, bodySupport K (a • y₁ + b • y₂ + β • z) * Real.exp (-bodySupport K z)) /
      normDensityMass K ≤ a * ((∫ z, bodySupport K (y₁ + β • z) * Real.exp (-bodySupport K z)) /
        normDensityMass K) + b * ((∫ z, bodySupport K (y₂ + β • z) *
        Real.exp (-bodySupport K z)) / normDensityMass K) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hint_mono hM.le
  have hsub : a * (β * (d : ℝ)) + b * (β * (d : ℝ)) = β * (d : ℝ) := by
    rw [← add_mul, hab, one_mul]
  linarith

end NormSmoothingPotential

/-! ### 4. Gradient Formula, Regulariser, and Stability (`lem:norm-perturbation-regulariser`) -/

section NormPerturbationRegulariser

private lemma hasGradientAt_of_convex_subgrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {w g : E}
    (hf : DifferentiableAt ℝ f w) (hsub : ∀ v : E, f w + ⟪g, v - w⟫_ℝ ≤ f v) :
    HasGradientAt f g w := by
  have hderiv_eq : fderiv ℝ f w = InnerProductSpace.toDual ℝ E g := by
    ext u
    have hmin : IsLocalMin (fun t : ℝ ↦ f (w + t • u) - t * ⟪g, u⟫_ℝ) 0 :=
      Eventually.of_forall fun t ↦ by
        have ht := hsub (w + t • u); rw [add_sub_cancel_left, real_inner_smul_right] at ht
        simp only [zero_smul, add_zero, zero_mul, sub_zero]; linarith
    have hpath : HasDerivAt (fun t : ℝ ↦ w + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    have hf0 : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • u) := by simpa using hf.hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ f (w + t • u) - t * ⟪g, u⟫_ℝ)
        (fderiv ℝ f w u - ⟪g, u⟫_ℝ) 0 := by
      simpa [Function.comp_def, one_mul] using
        (hf0.comp_hasDerivAt 0 hpath).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const _)
    have h0 := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hd)
    rw [InnerProductSpace.toDual_apply_apply, h0]
  rw [hasGradientAt_iff_hasFDerivAt, ← hderiv_eq]; exact hf.hasFDerivAt

private lemma ae_differentiableAt_shift_smul {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsym : ∀ x ∈ K, -x ∈ K) {β : ℝ} (hβ : β ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (bodySupport K) (y + β • z) := by
  obtain ⟨_, _, hL⟩ := lipschitzWith_bodySupport hKc hKne hKsym
  have hqmp1 : QuasiMeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ β • z) volume volume :=
    ⟨(measurable_const_smul β).aemeasurable, by
      rw [Measure.map_addHaar_smul volume hβ]; exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  exact ((measurePreserving_add_left volume y).quasiMeasurePreserving.comp hqmp1).ae
    hL.ae_differentiableAt

private lemma integrable_exp_neg_smul_max {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (ha_meas : Measurable a)
    (ha_mem : ∀ w, a w ∈ K) (β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-bodySupport K z) • a (y + β • z)) := by
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R' : ℝ := max R 0
  have hc := continuous_bodySupport hKc ⟨0, interior_subset hKint⟩ hKsym
  have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-bodySupport K z)) := by
    fun_prop
  have hm2 : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ a (y + β • z)) :=
    ha_meas.comp (by fun_prop)
  refine ((integrable_exp_neg_bodySupport hKc hKint hKsym).const_mul R').mono'
    (hm1.smul hm2).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have han : ‖a (y + β • z)‖ ≤ R' :=
    (mem_closedBall_zero_iff.mp (hR (ha_mem _))).trans (le_max_left R 0)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm R']
  exact mul_le_mul_of_nonneg_left han (Real.exp_pos _).le

/-- Gradient formula `lem:norm-perturbation-regulariser`: for any measurable support maximizer `a`
and `β > 0`, `HasGradientAt (normSmoothPot K β) (Z_K⁻¹ • ∫ z, exp(-h_K z) • a (y + β z)) y`. -/
theorem normSmoothPot_hasGradientAt {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (ha_meas : Measurable a)
    (ha_spec : ∀ w, a w ∈ K ∧ ⟪a w, w⟫_ℝ = bodySupport K w)
    {β : ℝ} (hβ : 0 < β) (y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (normSmoothPot K β)
      ((normDensityMass K)⁻¹ •
        ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K z) • a (y + β • z)) y := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  obtain ⟨L, _, hL⟩ := lipschitzWith_bodySupport hKc hKne hKsym
  have hc := continuous_bodySupport hKc hKne hKsym
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x z ↦ bodySupport K (x + β • z) * Real.exp (-bodySupport K z)
  let F' : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ Real.exp (-bodySupport K z) • InnerProductSpace.toDual ℝ _ (a (y + β • z))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (L : ℝ) * Real.exp (-bodySupport K z)
  have hF_meas : ∀ᶠ x in 𝓝 y, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦
      (by fun_prop : Continuous fun z ↦ F x z).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable F' volume := by
    have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-bodySupport K z)) := by
      fun_prop
    have hm2 : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (a (y + β • z))) :=
      (InnerProductSpace.toDual ℝ _).continuous.measurable.comp (ha_meas.comp (by fun_prop))
    exact (hm1.smul hm2).aestronglyMeasurable
  have h_lip : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      LipschitzOnWith (Real.nnabs (bound z)) (F · z) Set.univ :=
    Eventually.of_forall fun z ↦ LipschitzWith.lipschitzOnWith <|
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        have hnn : 0 ≤ Real.exp (-bodySupport K z) := (Real.exp_pos _).le
        rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg L.coe_nonneg hnn), Real.dist_eq,
          show F x₁ z - F x₂ z = (bodySupport K (x₁ + β • z) - bodySupport K (x₂ + β • z)) *
            Real.exp (-bodySupport K z) by dsimp [F]; ring, abs_mul, abs_of_nonneg hnn]
        have hld := hL.dist_le_mul (x₁ + β • z) (x₂ + β • z)
        rw [Real.dist_eq, dist_add_right] at hld; nlinarith
  have hdiff : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      HasFDerivAt (F · z) (F' z) y := by
    filter_upwards [ae_differentiableAt_shift_smul hKc hKne hKsym hβ.ne' y] with z hz
    have hgrad : HasGradientAt (bodySupport K) (a (y + β • z)) (y + β • z) :=
      hasGradientAt_of_convex_subgrad hz fun v ↦ by
        have hself := (ha_spec (y + β • z)).2
        rw [inner_sub_right, hself]
        linarith [inner_le_bodySupport hKc (ha_spec (y + β • z)).1 v]
    have hadd : HasFDerivAt (fun x ↦ x + β • z) (ContinuousLinearMap.id ℝ _) y :=
      (hasFDerivAt_id y).add_const (β • z)
    have hcomp : HasFDerivAt (fun x ↦ bodySupport K (x + β • z))
        (InnerProductSpace.toDual ℝ _ (a (y + β • z))) y := by
      simpa [Function.comp_def] using hgrad.hasFDerivAt.comp y hadd
    simpa [F, F', mul_comm] using hcomp.const_mul (Real.exp (-bodySupport K z))
  have h_res := (hasFDerivAt_integral_of_dominated_loc_of_lip Filter.univ_mem hF_meas
    (integrable_bodySupport_add_smul_mul_exp_neg hKc hKint hKsym β y) hF'_meas h_lip
    ((integrable_exp_neg_bodySupport hKc hKint hKsym).const_mul (L : ℝ)) hdiff).2
  have hg_int := integrable_exp_neg_smul_max hKc hKint hKsym ha_meas (fun w ↦ (ha_spec w).1) β y
  have hdual_eq : ∫ z : EuclideanSpace ℝ (Fin d), F' z = InnerProductSpace.toDual ℝ _
      (∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K z) • a (y + β • z)) := by
    simpa [F'] using ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap).integral_comp_comm hg_int
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, normSmoothPot_def, ← hdual_eq]
  have hsc := (h_res.const_smul (normDensityMass K)⁻¹).sub_const (β * (d : ℝ))
  exact hsc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    simp [F, div_eq_inv_mul, mul_comm, smul_eq_mul])

/-- Differentiability of `normSmoothPot K β` for `0 < β`. -/
theorem differentiable_normSmoothPot {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) {β : ℝ} (hβ : 0 < β) :
    Differentiable ℝ (normSmoothPot K β) := fun y ↦ by
  obtain ⟨a, ha_meas, ha_spec⟩ :=
    exists_measurable_supportMaximizer hKc ⟨0, interior_subset hKint⟩ hKsym
  exact (normSmoothPot_hasGradientAt hKc hKint hKsym ha_meas ha_spec hβ y).differentiableAt

/-- Gradient identity `∇Φ_β(y) = Z_K⁻¹ • ∫ z, exp(-h_K z) • a (y + β z)` for any measurable
support maximizer `a` and `β > 0`. -/
theorem gradient_normSmoothPot_eq {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_meas : Measurable a) (ha_spec : ∀ w, a w ∈ K ∧ ⟪a w, w⟫_ℝ = bodySupport K w)
    {β : ℝ} (hβ : 0 < β) (y : EuclideanSpace ℝ (Fin d)) :
    gradient (normSmoothPot K β) y = (normDensityMass K)⁻¹ •
      ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K z) • a (y + β • z) :=
  (normSmoothPot_hasGradientAt hKc hKint hKsym ha_meas ha_spec hβ y).gradient

/-- Feasibility `gradient (normSmoothPot K β) y ∈ K` for `β > 0`. -/
theorem gradient_normSmoothPot_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKconv : Convex ℝ K) (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {β : ℝ} (hβ : 0 < β) (y : EuclideanSpace ℝ (Fin d)) :
    gradient (normSmoothPot K β) y ∈ K := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  have hM := normDensityMass_pos hKc hKint hKsym
  obtain ⟨a, ha_meas, ha_spec⟩ := exists_measurable_supportMaximizer hKc hKne hKsym
  rw [gradient_normSmoothPot_eq hKc hKint hKsym ha_meas ha_spec hβ y]
  refine mem_of_forall_inner_le_bodySupport hKconv hKc.isClosed hKne fun v ↦ ?_
  have hg_int := integrable_exp_neg_smul_max hKc hKint hKsym ha_meas (fun w ↦ (ha_spec w).1) β y
  have hcomm : ⟪(normDensityMass K)⁻¹ •
      ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K z) • a (y + β • z), v⟫_ℝ =
      (normDensityMass K)⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d),
        Real.exp (-bodySupport K z) * ⟪a (y + β • z), v⟫_ℝ := by
    rw [real_inner_smul_left]; congr 1
    simpa [real_inner_comm, real_inner_smul_right, smul_eq_mul] using
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).integral_comp_comm hg_int).symm
  rw [hcomm]
  have hint_le : ∫ z : EuclideanSpace ℝ (Fin d),
      Real.exp (-bodySupport K z) * ⟪a (y + β • z), v⟫_ℝ ≤
      ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K z) * bodySupport K v := by
    refine integral_mono ?_ ((integrable_exp_neg_bodySupport hKc hKint hKsym).mul_const _) fun z ↦
      mul_le_mul_of_nonneg_left (inner_le_bodySupport hKc (ha_spec _).1 v) (Real.exp_pos _).le
    simpa [real_inner_comm, real_inner_smul_right, smul_eq_mul] using
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).integrable_comp hg_int
  rw [integral_mul_const, ← normDensityMass_apply] at hint_le
  calc (normDensityMass K)⁻¹ * ∫ z, Real.exp (-bodySupport K z) * ⟪a (y + β • z), v⟫_ℝ
      ≤ (normDensityMass K)⁻¹ * (normDensityMass K * bodySupport K v) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hM.le)
    _ = bodySupport K v := inv_mul_cancel_left₀ hM.ne' _

/-- Regulariser `F = Φ_1^*` defined as the inner-product Fenchel conjugate of `normSmoothPot K 1`.
-/
def normSmoothReg {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun y ↦ (normSmoothPot K 1 y : EReal))

/-- Pointwise unfolding of `normSmoothReg`. -/
theorem normSmoothReg_apply {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    normSmoothReg K x = TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun y ↦ (normSmoothPot K 1 y : EReal)) x := by rfl

private lemma ereal_coe_mul_iSup_of_pos {α : Type*} {β : ℝ} (hβ : 0 < β) (g : α → EReal) :
    (β : EReal) * ⨆ x, g x = ⨆ x, (β : EReal) * g x := by
  refine le_antisymm ?_ (iSup_le fun x ↦ mul_le_mul_of_nonneg_left (le_iSup g x)
    (EReal.coe_nonneg.2 hβ.le))
  have h : ((β⁻¹ : ℝ) : EReal) * ⨆ x, (β : EReal) * g x ≥ ⨆ x, g x := iSup_le fun x ↦ by
    have hx := mul_le_mul_of_nonneg_left (le_iSup (fun w ↦ (β : EReal) * g w) x)
      (EReal.coe_nonneg.2 (inv_nonneg.2 hβ.le))
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hβ.ne', EReal.coe_one, one_mul] at hx
  have hm := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hβ.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hβ.ne', EReal.coe_one, one_mul] at hm

/-- Potential identity `potential (normSmoothReg K) β y = normSmoothPot K β y` for `β > 0`. -/
theorem potential_normSmoothReg_apply {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) {β : ℝ} (hβ : 0 < β) (y : EuclideanSpace ℝ (Fin d)) :
    potential (normSmoothReg K) β y = normSmoothPot K β y := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  let Φ₁ : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ (normSmoothPot K 1 z : EReal)
  have hΦ₁_gamma : VariationalAnalysis.IsGammaZero Φ₁ :=
    VariationalAnalysis.isGammaZero_coe (convexOn_normSmoothPot hKc hKint hKsym 1)
      (differentiable_normSmoothPot hKc hKint hKsym zero_lt_one).continuous
  have hF_nonneg : ∀ x, (0 : EReal) ≤ normSmoothReg K x := fun x ↦ by
    have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ _)
      (fun z ↦ (normSmoothPot K 1 z : EReal)) 0 x
    rw [← normSmoothReg_apply] at h0
    simpa [normSmoothPot_zero hKc hKint hKsym zero_le_one] using h0
  have hconj_eq : TauCeti.fenchelConjugate (innerₗ _)
      (fun x ↦ (β : EReal) * normSmoothReg K x) y =
      (β : EReal) * TauCeti.fenchelConjugate (innerₗ _) (normSmoothReg K) (β⁻¹ • y) := by
    rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply,
      ereal_coe_mul_iSup_of_pos hβ]
    refine iSup_congr fun x ↦ ?_
    cases hx : normSmoothReg K x with
    | bot => exact absurd (hx ▸ hF_nonneg x) (by simp)
    | top => simp [EReal.coe_mul_top_of_pos hβ, EReal.coe_mul_bot_of_pos hβ]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.coe_eq_coe_iff]
      simp only [innerₗ_apply_apply, real_inner_smul_right]; field_simp [hβ.ne']
  have hbiconj : TauCeti.fenchelConjugate (innerₗ _) (normSmoothReg K) (β⁻¹ • y) =
      Φ₁ (β⁻¹ • y) := by
    rw [normSmoothReg]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hΦ₁_gamma.2.1
      hΦ₁_gamma.2.2 hΦ₁_gamma.1.ne_bot) (β⁻¹ • y)
  rw [potential_apply, hconj_eq, hbiconj]; dsimp [Φ₁]
  rw [← EReal.coe_mul, EReal.toReal_coe, ← normSmoothPot_smul_eq hKc hKne hβ y]

/-- Function-level potential identity `potential (normSmoothReg K) β = normSmoothPot K β`. -/
theorem potential_normSmoothReg_def {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K)
    (hKsym : ∀ x ∈ K, -x ∈ K) {β : ℝ} (hβ : 0 < β) :
    potential (normSmoothReg K) β = normSmoothPot K β :=
  funext fun y ↦ potential_normSmoothReg_apply hKc hKint hKsym hβ y

/-- Bounded regulariser property of `normSmoothReg K` with cap `d`. -/
theorem isBoundedRegulariser_normSmoothReg {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKconv : Convex ℝ K) (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K) :
    IsBoundedRegulariser K (d : ℝ) (normSmoothReg K) := by
  classical
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  let Φ₁ : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ (normSmoothPot K 1 z : EReal)
  have hΦ₁_gamma : VariationalAnalysis.IsGammaZero Φ₁ :=
    VariationalAnalysis.isGammaZero_coe (convexOn_normSmoothPot hKc hKint hKsym 1)
      (differentiable_normSmoothPot hKc hKint hKsym zero_lt_one).continuous
  let ιK : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ if x ∈ K then 0 else ⊤
  have hh_conj : TauCeti.fenchelConjugate (innerₗ _)
      (fun y ↦ (bodySupport K y : EReal)) = ιK := by
    ext x; by_cases hx : x ∈ K
    · refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun y ↦ ?_) ?_
      · simp only [ιK, hx, ↓reduceIte, innerₗ_apply_apply]
        rw [real_inner_comm, ← EReal.coe_sub, EReal.coe_nonpos]
        linarith [inner_le_bodySupport hKc hx y]
      · simpa [ιK, hx, bodySupport_zero hKne] using
          TauCeti.sub_le_fenchelConjugate (innerₗ _) (fun y ↦ (bodySupport K y : EReal)) 0 x
    · simp only [ιK, hx, ↓reduceIte, EReal.eq_top_iff_forall_lt]; intro r
      have hnot : ¬ ∀ v : EuclideanSpace ℝ (Fin d), ⟪x, v⟫_ℝ ≤ bodySupport K v :=
        fun h ↦ hx (mem_of_forall_inner_le_bodySupport hKconv hKc.isClosed hKne h)
      obtain ⟨v, hv⟩ := not_forall.mp hnot
      have hδ : 0 < ⟪x, v⟫_ℝ - bodySupport K v := sub_pos.mpr (lt_of_not_ge hv)
      let t : ℝ := max 1 ((r + 1) / (⟪x, v⟫_ℝ - bodySupport K v))
      have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ _)
        (fun y ↦ (bodySupport K y : EReal)) (t • v) x
      have hval : r < ⟪t • v, x⟫_ℝ - bodySupport K (t • v) := by
        rw [real_inner_smul_left, real_inner_comm x v, bodySupport_smul_nonneg hKc hKne ht.le,
          ← mul_sub]
        linarith [(div_le_iff₀ hδ).mp
          (le_max_right (1 : ℝ) ((r + 1) / (⟪x, v⟫_ℝ - bodySupport K v)))]
      rw [innerₗ_apply_apply, ← EReal.coe_sub] at hle
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hval) hle
  have hlow : ιK ≤ normSmoothReg K := by
    rw [← hh_conj, normSmoothReg]
    exact TauCeti.fenchelConjugate_antitone (innerₗ _) fun y ↦ EReal.coe_le_coe_iff.2
      (normSmoothPot_le_bodySupport hKc hKint hKsym zero_le_one y)
  have hupp : normSmoothReg K ≤ fun x ↦ ιK x + ((d : ℝ) : EReal) := fun x ↦ by
    have hle_pt : (fun y ↦ (bodySupport K y : EReal) + ((-(d : ℝ) : ℝ) : EReal)) ≤ Φ₁ :=
      fun y ↦ by
        dsimp only [Φ₁]; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [bodySupport_sub_le_normSmoothPot hKc hKint hKsym 1 y]
    have h2 := TauCeti.fenchelConjugate_antitone (innerₗ _) hle_pt x
    rw [TauCeti.fenchelConjugate_add_const, hh_conj] at h2
    have hsub_eq : ιK x - ((-(d : ℝ) : ℝ) : EReal) = ιK x + ((d : ℝ) : EReal) := by
      dsimp only [ιK]; split_ifs
      · rw [← EReal.coe_zero, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
      · simp
    rw [hsub_eq] at h2
    simpa only [normSmoothReg_apply] using h2
  refine (isBoundedRegulariser_def K (d : ℝ) (normSmoothReg K)).2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; refine le_trans ?_ (hlow x); dsimp [ιK]; split_ifs <;> simp
  · exact VariationalAnalysis.isGammaZero_fenchelConjugate hΦ₁_gamma
  · intro x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hxK; exact hx (top_le_iff.mp (by simpa [ιK, hxK] using hlow x))
    · have h := hupp x; simp only [ιK, hx, ↓reduceIte, zero_add] at h
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h
  · rw [normSmoothReg_apply]; refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun y ↦ by
      simpa using EReal.coe_nonneg.2 (normSmoothPot_nonneg hKc hKint hKsym zero_le_one y)) ?_
    simpa [normSmoothPot_zero hKc hKint hKsym zero_le_one] using
      TauCeti.sub_le_fenchelConjugate (innerₗ _) (fun y ↦ (normSmoothPot K 1 y : EReal)) 0 0
  · intro x hx; have h := hupp x; simp only [ιK, hx, ↓reduceIte, zero_add] at h; exact h
  · intro β hβ; rw [potential_normSmoothReg_def hKc hKint hKsym hβ]
    exact differentiable_normSmoothPot hKc hKint hKsym hβ

/-- Differential shifted-loss Bregman stability (`eq:norm-smoothing-stability`):
`D_{Φ_β}(y - θ, y) ≤ (h_K(θ) / (2β)) * ℓ_K^+(∇Φ_β(y), θ)`. -/
theorem bregmanDiv_normSmoothPot_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKconv : Convex ℝ K) (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {β : ℝ} (hβ : 0 < β) (y θ : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv (normSmoothPot K β) (y - θ) y ≤
      (bodySupport K θ / (2 * β)) * bodyShiftedLoss K (gradient (normSmoothPot K β) y) θ := by
  have hKne : K.Nonempty := ⟨0, interior_subset hKint⟩
  have hM := normDensityMass_pos hKc hKint hKsym
  obtain ⟨a, ha_meas, ha_spec⟩ := exists_measurable_supportMaximizer hKc hKne hKsym
  let s : ℝ := bodySupport K θ
  let z : ℝ → ℝ := fun t ↦ s + ⟪gradient (normSmoothPot K β) (y - t • θ), θ⟫_ℝ
  have hz0 : z 0 = s + ⟪gradient (normSmoothPot K β) y, θ⟫_ℝ := by simp [z]
  have hz_nn_integrand : ∀ w : EuclideanSpace ℝ (Fin d), 0 ≤ s + ⟪a w, θ⟫_ℝ := fun w ↦ by
    have h := inner_le_bodySupport hKc (hKsym _ (ha_spec w).1) θ
    rw [inner_neg_left] at h; linarith
  have hratio : ∀ t : ℝ, 0 ≤ t → Real.exp (-(t * s / β)) * z 0 ≤ z t := fun t ht ↦ by
    have hint_f : ∀ u : EuclideanSpace ℝ (Fin d), Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-bodySupport K v) * (s + ⟪a (u + β • v), θ⟫_ℝ)) := fun u ↦ by
      have hg_int := integrable_exp_neg_smul_max hKc hKint hKsym ha_meas
        (fun w ↦ (ha_spec w).1) β u
      have hint_a : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-bodySupport K v) * ⟪a (u + β • v), θ⟫_ℝ) := by
        simpa [real_inner_comm, real_inner_smul_right, smul_eq_mul] using
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ).integrable_comp hg_int
      simpa only [mul_add] using ((integrable_exp_neg_bodySupport hKc hKint hKsym).mul_const
        s).fun_add hint_a
    have hz_eq : ∀ u : EuclideanSpace ℝ (Fin d),
        normDensityMass K * (s + ⟪gradient (normSmoothPot K β) u, θ⟫_ℝ) =
          ∫ v : EuclideanSpace ℝ (Fin d),
            Real.exp (-bodySupport K v) * (s + ⟪a (u + β • v), θ⟫_ℝ) := fun u ↦ by
        have hg_int := integrable_exp_neg_smul_max hKc hKint hKsym ha_meas
          (fun w ↦ (ha_spec w).1) β u
        have hinn : ⟪gradient (normSmoothPot K β) u, θ⟫_ℝ = (normDensityMass K)⁻¹ *
            ∫ v : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K v) * ⟪a (u + β • v), θ⟫_ℝ := by
          rw [gradient_normSmoothPot_eq hKc hKint hKsym ha_meas ha_spec hβ u, real_inner_smul_left]
          congr 1; simpa [real_inner_comm, real_inner_smul_right, smul_eq_mul] using
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ).integral_comp_comm
              hg_int).symm
        have hint_a : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            Real.exp (-bodySupport K v) * ⟪a (u + β • v), θ⟫_ℝ) := by
          simpa [real_inner_comm, real_inner_smul_right, smul_eq_mul] using
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) θ).integrable_comp hg_int
        have hint_s : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            Real.exp (-bodySupport K v) * s) :=
          (integrable_exp_neg_bodySupport hKc hKint hKsym).mul_const s
        rw [hinn, mul_add, mul_inv_cancel_left₀ hM.ne', normDensityMass_apply,
          ← integral_mul_const, ← integral_add hint_s hint_a]
        exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
    have hvec : ∀ v : EuclideanSpace ℝ (Fin d), y - t • θ + β • (v + (t / β) • θ) = y + β • v :=
      fun v ↦ by rw [smul_add, smul_smul, mul_div_cancel₀ _ hβ.ne']; abel
    have hshift : ∫ v : EuclideanSpace ℝ (Fin d),
        Real.exp (-bodySupport K v) * (s + ⟪a (y - t • θ + β • v), θ⟫_ℝ) =
        ∫ v : EuclideanSpace ℝ (Fin d),
          Real.exp (-bodySupport K (v + (t / β) • θ)) * (s + ⟪a (y + β • v), θ⟫_ℝ) := by
      have hadd := integral_add_right_eq_self (μ := volume)
        (fun v : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-bodySupport K v) * (s + ⟪a (y - t • θ + β • v), θ⟫_ℝ)) ((t / β) • θ)
      exact hadd.symm.trans (integral_congr_ae (Eventually.of_forall fun v ↦ by
        dsimp only; rw [hvec v]))
    have hpt : ∀ v : EuclideanSpace ℝ (Fin d),
        Real.exp (-(t * s / β)) * (Real.exp (-bodySupport K v) * (s + ⟪a (y + β • v), θ⟫_ℝ)) ≤
          Real.exp (-bodySupport K (v + (t / β) • θ)) * (s + ⟪a (y + β • v), θ⟫_ℝ) := fun v ↦ by
      have htri : bodySupport K (v + (t / β) • θ) ≤ bodySupport K v + t * s / β := by
        calc bodySupport K (v + (t / β) • θ)
            ≤ bodySupport K v + bodySupport K ((t / β) • θ) := bodySupport_add_le hKc hKne _ _
          _ = bodySupport K v + t * s / β := by
              rw [bodySupport_smul_nonneg hKc hKne (div_nonneg ht hβ.le)]; ring
      have hexp : Real.exp (-(t * s / β)) * Real.exp (-bodySupport K v) ≤
          Real.exp (-bodySupport K (v + (t / β) • θ)) := by
        rw [← Real.exp_add, Real.exp_le_exp]; linarith
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hexp (hz_nn_integrand (y + β • v))
    have hint_t : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-bodySupport K (v + (t / β) • θ)) * (s + ⟪a (y + β • v), θ⟫_ℝ)) := by
      have htr := (measurePreserving_add_right volume ((t / β) • θ)).integrable_comp_emb
        (measurableEmbedding_addRight _) |>.mpr (hint_f (y - t • θ))
      exact htr.congr (Eventually.of_forall fun v ↦ by dsimp [Function.comp_def]; rw [hvec v])
    have hmono := integral_mono ((hint_f y).const_mul _) hint_t hpt
    rw [integral_const_mul, ← hshift, ← hz_eq (y - t • θ), ← hz_eq y, ← hz0] at hmono
    exact le_of_mul_le_mul_left (hmono.trans_eq' (by ring)) hM
  let φ : ℝ → ℝ := fun t ↦ normSmoothPot K β (y - t • θ)
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    have hcv := convexOn_normSmoothPot hKc hKint hKsym β
    refine ⟨convex_univ, fun t₁ _ t₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
    have hlin : y - (a₁ * t₁ + a₂ * t₂) • θ = a₁ • (y - t₁ • θ) + a₂ • (y - t₂ • θ) := calc
      y - (a₁ * t₁ + a₂ * t₂) • θ = (a₁ + a₂) • y - (a₁ * t₁ + a₂ * t₂) • θ := by
        rw [hab, one_smul]
      _ = a₁ • (y - t₁ • θ) + a₂ • (y - t₂ • θ) := by module
    simpa [φ, hlin, smul_eq_mul] using
      hcv.2 (Set.mem_univ (y - t₁ • θ)) (Set.mem_univ (y - t₂ • θ)) ha₁ ha₂ hab
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-⟪gradient (normSmoothPot K β) (y - t • θ), θ⟫_ℝ) t :=
    fun t ↦ by
      have hd := (differentiable_normSmoothPot hKc hKint hKsym hβ (y - t • θ)).hasGradientAt
      have hpath : HasDerivAt (fun r : ℝ ↦ y - r • θ) (-θ) t := by
        simpa using ((hasDerivAt_id t).smul_const θ).const_sub y
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm,
        inner_neg_left] using hd.hasFDerivAt.comp_hasDerivAt t hpath
  have hφ'_mono : Monotone fun t : ℝ ↦ -⟪gradient (normSmoothPot K β) (y - t • θ), θ⟫_ℝ := by
    have hm := hφ_conv.monotoneOn_deriv fun t _ ↦ (hφ_deriv t).differentiableAt
    intro t₁ t₂ ht; simpa [(hφ_deriv t₁).deriv, (hφ_deriv t₂).deriv] using
      hm (Set.mem_univ t₁) (Set.mem_univ t₂) ht
  have hφ'_int : IntervalIntegrable
      (fun t : ℝ ↦ -⟪gradient (normSmoothPot K β) (y - t • θ), θ⟫_ℝ) volume 0 1 :=
    hφ'_mono.intervalIntegrable
  have hftc : φ 1 - φ 0 =
      ∫ t in (0 : ℝ)..1, (-⟪gradient (normSmoothPot K β) (y - t • θ), θ⟫_ℝ) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t) hφ'_int).symm
  have hbreg_eq : bregmanDiv (normSmoothPot K β) (y - θ) y =
      ∫ t in (0 : ℝ)..1, (z 0 - z t) := by
    have hdiff_eq : (fun t : ℝ ↦ z 0 - z t) =
        fun t ↦ ⟪gradient (normSmoothPot K β) y, θ⟫_ℝ +
          (-⟪gradient (normSmoothPot K β) (y - t • θ), θ⟫_ℝ) := by
      ext t; simp [z]; ring
    rw [bregmanDiv_apply, show (y - θ) - y = -θ by abel, inner_neg_right, sub_neg_eq_add,
      show normSmoothPot K β (y - θ) - normSmoothPot K β y = φ 1 - φ 0 by simp [φ], hftc,
      hdiff_eq, intervalIntegral.integral_add intervalIntegrable_const hφ'_int,
      intervalIntegral.integral_const, sub_zero, one_smul]
    ring
  have hz0_nn : 0 ≤ z 0 := by
    simpa [z, s, bodyShiftedLoss_apply] using bodyShiftedLoss_nonneg hKc hKsym
      (gradient_normSmoothPot_mem hKconv hKc hKint hKsym hβ y) θ
  have hz_int : IntervalIntegrable (fun t : ℝ ↦ z 0 - z t) volume 0 1 := by
    rw [show (fun t : ℝ ↦ z 0 - z t) = fun t ↦ ⟪gradient (normSmoothPot K β) y, θ⟫_ℝ +
        (-⟪gradient (normSmoothPot K β) (y - t • θ), θ⟫_ℝ) from funext fun t ↦ by simp [z]; ring]
    exact intervalIntegrable_const.add hφ'_int
  have hmono_int := intervalIntegral.integral_mono_on zero_le_one hz_int
    ((by fun_prop : Continuous fun t : ℝ ↦ (z 0 * (s / β)) * t).intervalIntegrable 0 1)
    fun t ht ↦ by
      have hexp_le : 1 - Real.exp (-(t * s / β)) ≤ t * s / β := by
        linarith [Real.add_one_le_exp (-(t * s / β))]
      calc z 0 - z t ≤ z 0 - Real.exp (-(t * s / β)) * z 0 := sub_le_sub_left (hratio t ht.1) _
        _ = z 0 * (1 - Real.exp (-(t * s / β))) := by ring
        _ ≤ z 0 * (t * s / β) := mul_le_mul_of_nonneg_left hexp_le hz0_nn
        _ = (z 0 * (s / β)) * t := by ring
  rw [hbreg_eq]; refine hmono_int.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_id,
    show z 0 = bodyShiftedLoss K (gradient (normSmoothPot K β) y) θ by
      simp [z, s, bodyShiftedLoss_apply]]
  norm_num; ring

/-- Lemma `lem:norm-perturbation-regulariser`: for a centered symmetric compact convex body `K`
with `0 ∈ interior K`, `F = normSmoothReg K` is a bounded regulariser with cap `d`, `(β F)^* = Φ_β`,
`h_K(y) - β d ≤ Φ_β(y) ≤ h_K(y)`, `Φ_β ≥ 0 = Φ_β(0)`, `∇Φ_β(y) = E[a(y + β Z)] ∈ K` for any
measurable support maximizer `a`, and `D_{Φ_β}(y - θ, y) ≤ (h_K(θ) / (2β)) * ℓ_K^+(∇Φ_β(y), θ)`. -/
theorem norm_perturbation_regulariser {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKconv : Convex ℝ K) (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K) :
    IsBoundedRegulariser K (d : ℝ) (normSmoothReg K) ∧
      (∀ β : ℝ, 0 < β → ∀ y : EuclideanSpace ℝ (Fin d),
        potential (normSmoothReg K) β y = normSmoothPot K β y ∧
        bodySupport K y - β * (d : ℝ) ≤ normSmoothPot K β y ∧
        normSmoothPot K β y ≤ bodySupport K y ∧ 0 ≤ normSmoothPot K β y ∧
        normSmoothPot K β 0 = 0 ∧ gradient (normSmoothPot K β) y ∈ K) ∧
      (∀ (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Measurable a → (∀ w, a w ∈ K ∧ ⟪a w, w⟫_ℝ = bodySupport K w) →
        ∀ (β : ℝ), 0 < β → ∀ y : EuclideanSpace ℝ (Fin d),
          HasGradientAt (normSmoothPot K β) ((normDensityMass K)⁻¹ •
            ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-bodySupport K z) • a (y + β • z)) y) ∧
      (∀ (β : ℝ), 0 < β → ∀ y θ : EuclideanSpace ℝ (Fin d),
        bregmanDiv (normSmoothPot K β) (y - θ) y ≤
          (bodySupport K θ / (2 * β)) *
            bodyShiftedLoss K (gradient (normSmoothPot K β) y) θ) :=
  ⟨isBoundedRegulariser_normSmoothReg hKconv hKc hKint hKsym,
    fun _ hβ y ↦ ⟨potential_normSmoothReg_apply hKc hKint hKsym hβ y,
      bodySupport_sub_le_normSmoothPot hKc hKint hKsym _ y,
      normSmoothPot_le_bodySupport hKc hKint hKsym hβ.le y,
      normSmoothPot_nonneg hKc hKint hKsym hβ.le y,
      normSmoothPot_zero hKc hKint hKsym hβ.le,
      gradient_normSmoothPot_mem hKconv hKc hKint hKsym hβ y⟩,
    fun _ ha_meas ha_spec _ hβ y ↦
      normSmoothPot_hasGradientAt hKc hKint hKsym ha_meas ha_spec hβ y,
    fun _ hβ y θ ↦ bregmanDiv_normSmoothPot_le hKconv hKc hKint hKsym hβ y θ⟩

end NormPerturbationRegulariser

/-! ### 5. Regret from Norm Perturbations (`prop:general-prior`) -/

section GeneralPrior

/-- Fixed-budget epoch base learner playing `∇Φ_{√(B / d)}(Y_{t-1})` on the epoch's negative
cumulative loss. -/
def generalPriorEpochLearner {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (B : ℝ) (s₀ : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  gradient (normSmoothPot K (Real.sqrt (B / d))) (-∑ r ∈ Finset.Ico s₀ t, θ r)

/-- Pointwise unfolding of `generalPriorEpochLearner`. -/
theorem generalPriorEpochLearner_apply {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (B : ℝ)
    (s₀ : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    generalPriorEpochLearner K B s₀ θ t =
      gradient (normSmoothPot K (Real.sqrt (B / d))) (-∑ r ∈ Finset.Ico s₀ t, θ r) := by rfl

private lemma sum_Ico_sub_succ_general (f : ℕ → ℝ) {s₀ e : ℕ} (hse : s₀ ≤ e) :
    ∑ t ∈ Finset.Ico s₀ e, (f t - f (t + 1)) = f s₀ - f e := by
  induction e, hse using Nat.le_induction with
  | base => simp | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

/-- Per-epoch regret bound for `generalPriorEpochLearner`: for `1 ≤ d` and `d ≤ B`, any prefix
`[s₀, e)` with shifted loss at most `B + 2` has comparator regret at most `(5 / 2) * √(d * B)`.
-/
theorem generalPriorEpoch_prefix_regret_le {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKconv : Convex ℝ K) (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {B : ℝ} (hB : (d : ℝ) ≤ B) {s₀ e : ℕ} (hse : s₀ ≤ e)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t ∈ Finset.Ico s₀ e, bodySupport K (θ t) ≤ 1)
    (h_sl : ∑ t ∈ Finset.Ico s₀ e,
      bodyShiftedLoss K (generalPriorEpochLearner K B s₀ θ t) (θ t) ≤ B + 2)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    ∑ t ∈ Finset.Ico s₀ e, ⟪generalPriorEpochLearner K B s₀ θ t - u, θ t⟫_ℝ ≤
      (5 / 2 : ℝ) * Real.sqrt ((d : ℝ) * B) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB_pos : 0 < B := lt_of_lt_of_le hd_pos hB
  let η : ℝ := Real.sqrt (B / d)
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hB_pos hd_pos)
  let Y : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ -∑ r ∈ Finset.Ico s₀ t, θ r
  have hY_s0 : Y s₀ = 0 := by simp [Y]
  have hY_succ : ∀ t, s₀ ≤ t → Y (t + 1) = Y t - θ t := fun t ht ↦ by
    simp only [Y, Finset.sum_Ico_succ_top ht, neg_add, sub_eq_add_neg]
  have hsum_act : (∑ t ∈ Finset.Ico s₀ e, ⟪generalPriorEpochLearner K B s₀ θ t, θ t⟫_ℝ) ≤
      ∑ t ∈ Finset.Ico s₀ e, (normSmoothPot K η (Y t) - normSmoothPot K η (Y (t + 1)) +
        (1 / (2 * η)) * bodyShiftedLoss K (generalPriorEpochLearner K B s₀ θ t) (θ t)) :=
    Finset.sum_le_sum fun t ht ↦ by
      have hb := bregmanDiv_normSmoothPot_le hKconv hKc hKint hKsym hη (Y t) (θ t)
      have hact_eq : gradient (normSmoothPot K η) (Y t) = generalPriorEpochLearner K B s₀ θ t :=
        rfl
      have hmem : generalPriorEpochLearner K B s₀ θ t ∈ K :=
        hact_eq ▸ gradient_normSmoothPot_mem hKconv hKc hKint hKsym hη (Y t)
      rw [bregmanDiv_apply, hact_eq, ← hY_succ t (Finset.mem_Ico.mp ht).1,
        show Y (t + 1) - Y t = -θ t by rw [hY_succ t (Finset.mem_Ico.mp ht).1]; abel,
        inner_neg_right, sub_neg_eq_add] at hb
      have hmul := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hθ t ht) (by positivity : 0 ≤ 2 * η))
        (bodyShiftedLoss_nonneg hKc hKsym hmem (θ t))
      linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Ico_sub_succ_general (fun t ↦ normSmoothPot K η (Y t)) hse, hY_s0,
    normSmoothPot_zero hKc hKint hKsym hη.le, zero_sub] at hsum_act
  have hu_bound : ∑ t ∈ Finset.Ico s₀ e, ⟪-u, θ t⟫_ℝ ≤
      normSmoothPot K η (Y e) + η * (d : ℝ) := by
    have hsum_eq : ∑ t ∈ Finset.Ico s₀ e, ⟪-u, θ t⟫_ℝ = ⟪u, Y e⟫_ℝ := by
      simp only [inner_neg_left, Finset.sum_neg_distrib, Y, inner_neg_right, inner_sum]
    have hcs : ⟪u, Y e⟫_ℝ ≤ bodySupport K (Y e) := inner_le_bodySupport hKc hu (Y e)
    linarith [bodySupport_sub_le_normSmoothPot hKc hKint hKsym η (Y e)]
  have hsub : ∑ t ∈ Finset.Ico s₀ e, ⟪generalPriorEpochLearner K B s₀ θ t - u, θ t⟫_ℝ =
      (∑ t ∈ Finset.Ico s₀ e, ⟪generalPriorEpochLearner K B s₀ θ t, θ t⟫_ℝ) +
        ∑ t ∈ Finset.Ico s₀ e, ⟪-u, θ t⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [sub_eq_add_neg, inner_add_left]
  have hmul_sl := mul_le_mul_of_nonneg_left h_sl (by positivity : 0 ≤ 1 / (2 * η))
  have hterm1 : (1 / (2 * η)) * (B + 2) ≤ (3 / 2 : ℝ) * Real.sqrt ((d : ℝ) * B) := by
    refine (mul_le_mul_of_nonneg_left (by linarith : B + 2 ≤ 3 * B) (by positivity)).trans_eq ?_
    have hsq : B = η ^ 2 * (d : ℝ) := by
      dsimp [η]; rw [Real.sq_sqrt (div_nonneg hB_pos.le hd_pos.le)]
      exact (div_mul_cancel₀ B hd_pos.ne').symm
    have hrt : Real.sqrt ((d : ℝ) * B) = η * (d : ℝ) := by
      rw [hsq, show (d : ℝ) * (η ^ 2 * (d : ℝ)) = (η * (d : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hrt, hsq]; field_simp [hη.ne']
  have hterm2 : η * (d : ℝ) = Real.sqrt ((d : ℝ) * B) := calc
    η * (d : ℝ) = Real.sqrt (B / d) * Real.sqrt ((d : ℝ) ^ 2) := by
        rw [Real.sqrt_sq hd_pos.le]
    _ = Real.sqrt ((B / d) * (d : ℝ) ^ 2) :=
        (Real.sqrt_mul (div_nonneg hB_pos.le hd_pos.le) _).symm
    _ = Real.sqrt ((d : ℝ) * B) := by congr 1; field_simp [hd_pos.ne']
  linarith

/-- Anytime deterministic norm-perturbation learner obtained by restarting
`generalPriorEpochLearner` via shifted-loss doubling with `b = d`. -/
def generalPriorBodyAction {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  doublingAction (bodySupport K) d (generalPriorEpochLearner K) θ t

/-- Function-level unfolding of `generalPriorBodyAction`. -/
theorem generalPriorBodyAction_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    generalPriorBodyAction K θ = doublingAction (bodySupport K) d (generalPriorEpochLearner K) θ :=
  by rfl

/-- Pointwise unfolding of `generalPriorBodyAction`. -/
theorem generalPriorBodyAction_apply {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    generalPriorBodyAction K θ t =
      doublingAction (bodySupport K) d (generalPriorEpochLearner K) θ t := by rfl

/-- `generalPriorBodyAction K` is causal and plays inside `K` for any centered symmetric compact
convex body `K` with `0 ∈ interior K` (when `1 ≤ d`). -/
theorem generalPriorBodyAction_causal {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKconv : Convex ℝ K) (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K) :
    IsCausalAction d K (fun t θ ↦ generalPriorBodyAction K θ t) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [isCausalAction_def]; refine ⟨fun t θ ↦ ?_, fun t θ₁ θ₂ hθ ↦ ?_⟩
  · rw [generalPriorBodyAction_apply]
    refine doublingAction_mem (bodySupport K) hd_pos (generalPriorEpochLearner K) θ
      (fun B s₀ r hB _ ↦ ?_) t
    rw [generalPriorEpochLearner_apply]
    exact gradient_normSmoothPot_mem hKconv hKc hKint hKsym
      (Real.sqrt_pos.mpr (div_pos (lt_of_lt_of_le hd_pos hB) hd_pos)) _
  · rw [generalPriorBodyAction_apply, generalPriorBodyAction_apply]
    refine doublingAction_causal (bodySupport K) d (generalPriorEpochLearner K)
      (fun B s₀ r φ₁ φ₂ hφ ↦ ?_) hθ
    simp only [generalPriorEpochLearner_apply]
    congr 2; exact Finset.sum_congr rfl fun s hs ↦ hφ s (Finset.mem_Ico.mp hs).2

/-- Absolute constant in Proposition `prop:general-prior`. -/
def generalPriorConst : ℝ :=
  let C0 : ℝ := 5 / 2
  let C1 : ℝ := Real.sqrt 2 * C0 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  (3 / 2 : ℝ) * C1 ^ 2 + C1

/-- Positivity of `generalPriorConst`. -/
theorem generalPriorConst_pos : 0 < generalPriorConst := by
  have hq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : -(1 / 2 : ℝ) < 0)).trans_eq
      (Real.rpow_zero 2)
  have hC1_pos : 0 < Real.sqrt 2 * (5 / 2 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
    div_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)) (sub_pos.2 hq)
  dsimp [generalPriorConst]; positivity

/-- Explicit regret bound for `generalPriorBodyAction K` on any centered symmetric compact convex
body `K` (`1 ≤ d`). -/
theorem generalPriorBodyAction_regret {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKconv : Convex ℝ K) (hKc : IsCompact K)
    (hKint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hKsym : ∀ x ∈ K, -x ∈ K)
    (T : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t < T, bodySupport K (θ t) ≤ 1) :
    bodyRegret K (generalPriorBodyAction K θ) θ T ≤
      generalPriorConst * ((d : ℝ) + Real.sqrt ((d : ℝ) * bodySlack K θ T)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmem : ∀ B s₀ t, (d : ℝ) ≤ B → s₀ ≤ t → generalPriorEpochLearner K B s₀ θ t ∈ K :=
    fun B s₀ t hB _ ↦ by
      rw [generalPriorEpochLearner_apply]
      exact gradient_normSmoothPot_mem hKconv hKc hKint hKsym
        (Real.sqrt_pos.mpr (div_pos (lt_of_lt_of_le hd_pos hB) hd_pos)) _
  have hpref : ∀ B s₀ e, (d : ℝ) ≤ B → s₀ ≤ e → e ≤ T →
      (∑ t ∈ Finset.Ico s₀ e, bodyShiftedLoss K (generalPriorEpochLearner K B s₀ θ t) (θ t)) ≤
        B + 2 →
      ∀ u ∈ K, (∑ t ∈ Finset.Ico s₀ e, ⟪generalPriorEpochLearner K B s₀ θ t - u, θ t⟫_ℝ) ≤
        (5 / 2 : ℝ) * Real.sqrt ((d : ℝ) * B) := fun B s₀ e hB hse heT hsl u hu ↦
    generalPriorEpoch_prefix_regret_le hd hKconv hKc hKint hKsym hB hse θ
      (fun t ht ↦ hθ t ((Finset.mem_Ico.mp ht).2.trans_le heT)) hsl hu
  obtain ⟨_, _, hreg⟩ := doubling_scheme_regret hKc ⟨0, interior_subset hKint⟩ hKsym
    hd_pos (by norm_num : (0 : ℝ) < 5 / 2) (generalPriorEpochLearner K) θ T hθ hmem hpref
  simpa only [generalPriorBodyAction_def, generalPriorConst] using hreg

/-- Proposition `prop:general-prior`: for any dimension `d ≥ 1` and centered symmetric compact
convex body `K` with `0 ∈ interior K`, there is a deterministic causal learner `x` playing in `K`
satisfying `Reg_T ≤ C * (d + √(d Δ_T))` on every unit-support loss sequence, with an absolute
constant `C`. -/
theorem general_prior_regret :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (K : Set (EuclideanSpace ℝ (Fin d))),
      Convex ℝ K → IsCompact K → (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K →
      (∀ x ∈ K, -x ∈ K) →
      ∃ x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
        IsCausalAction d K x ∧ ∀ T θ, (∀ t < T, bodySupport K (θ t) ≤ 1) →
          bodyRegret K (fun t ↦ x t θ) θ T ≤
            C * ((d : ℝ) + Real.sqrt ((d : ℝ) * bodySlack K θ T)) :=
  ⟨generalPriorConst, generalPriorConst_pos, fun _ hd _ hKconv hKc hKint hKsym ↦
    ⟨fun t θ ↦ generalPriorBodyAction _ θ t,
      generalPriorBodyAction_causal hd hKconv hKc hKint hKsym,
      fun T θ hθ ↦ generalPriorBodyAction_regret hd hKconv hKc hKint hKsym T θ hθ⟩⟩

/-- Specialization of Proposition `prop:general-prior` to unit $\ell_p$ balls `lpBall d p`
(`1 < p`). -/
theorem general_prior_lpBall_regret :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ {p : ℝ}, 1 < p →
      IsCausalAction d (lpBall d p) (fun t θ ↦ generalPriorBodyAction (lpBall d p) θ t) ∧
        ∀ (T : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)), (∀ t < T, supportFun p (θ t) ≤ 1) →
          regret p (generalPriorBodyAction (lpBall d p) θ) θ T ≤
            C * ((d : ℝ) + Real.sqrt ((d : ℝ) * slack p θ T)) := by
  refine ⟨generalPriorConst, generalPriorConst_pos, fun d hd p hp ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hconv := convex_lpBall (d := d) hp.le
  have hcpt := isCompact_lpBall (d := d) hp0
  have hint : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (lpBall d p) := by
    rw [mem_interior_lpBall_iff hp0, primalNorm_zero hp0.ne']; exact zero_lt_one
  have hsym : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ lpBall d p → -x ∈ lpBall d p := fun x hx ↦ by
    rw [mem_lpBall_iff, primalNorm_neg]; exact mem_lpBall_iff.mp hx
  refine ⟨generalPriorBodyAction_causal hd hconv hcpt hint hsym, fun T θ hθ ↦ ?_⟩
  rw [← bodyRegret_lpBall hp, ← bodySlack_lpBall hp]
  exact generalPriorBodyAction_regret hd hconv hcpt hint hsym T θ fun t ht ↦ by
    rw [bodySupport_lpBall hp]; exact hθ t ht

end GeneralPrior

end Papers.arxiv_2610_36097
