module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwan Lee, "Spectral Analysis of
   Heavy-Ball Q-value Iteration", arXiv:2607.22627, https://arxiv.org/abs/2607.22627. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22627.MdpSetup
public import PaperLib.LinearAlgebra.Matrix.JointSpectralConvex
public import PaperLib.LinearAlgebra.Matrix.JointSpectralBlock
import Mathlib.Data.Matrix.Block

/-!
# Standard Q-Value Iteration: Switched Linear System, JSR, and Projected Decomposition

Formalizes Section 4, Appendix A.3, Appendix A.5, and Appendix B.3–B.9 of `arXiv:2607.22627`
for relaxed standard Q-value iteration (`stdQVIUpdate`) on finite discounted MDPs under standard
Lean axioms (`lem:standard-q-error-system` through `lem:projected-ql-weak-bound`,
`lem:standard-constant-projected-block-form`, and `lem:projected-product-norm-bound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2607_22627

open Filter
open scoped BigOperators Matrix NNReal Topology Matrix.Norms.Operator

/-! ### 1. Standard QVI Update and Error Switched Linear System -/
section StandardQVIUpdate
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
/-- Relaxed standard QVI update `Q_{k+1} = (1 - α) Q_k + α F(Q_k)` (`eq:standard-q-update`). -/
def stdQVIUpdate (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α : ℝ)
    (Q : S × A → ℝ) : S × A → ℝ :=
  (1 - α) • Q + α • bellmanOptOp P r γ Q
/-- Definitional unfolding of `stdQVIUpdate`. -/
lemma stdQVIUpdate_def (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α : ℝ) (Q : S × A → ℝ) :
    stdQVIUpdate P r γ α Q = (1 - α) • Q + α • bellmanOptOp P r γ Q := (rfl)
/-- Pointwise evaluation formula for `stdQVIUpdate`. -/
@[simp] lemma stdQVIUpdate_apply (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α : ℝ)
    (Q : S × A → ℝ) (sa : S × A) :
    stdQVIUpdate P r γ α Q sa = (1 - α) * Q sa + α * bellmanOptOp P r γ Q sa := (rfl)

/-- Residual form `stdQVIUpdate P r γ α Q = Q + α • (F(Q) - Q)`. -/
theorem stdQVIUpdate_eq_add_sub (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α : ℝ)
    (Q : S × A → ℝ) : stdQVIUpdate P r γ α Q = Q + α • (bellmanOptOp P r γ Q - Q) := by
  ext sa; simp only [stdQVIUpdate_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- `optQValue` is a fixed point of `stdQVIUpdate`. -/
@[simp] theorem stdQVIUpdate_optQValue (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℝ) :
    stdQVIUpdate P r γ α (optQValue P r hγ₀ hγ₁) = optQValue P r hγ₀ hγ₁ := by
  rw [stdQVIUpdate_eq_add_sub, bellmanOptOp_optQValue, sub_self, smul_zero, add_zero]
end StandardQVIUpdate

section StandardQVISLS
variable {S A : Type*} [Fintype S] [DecidableEq S] [DecidableEq A]
/-- Standard QVI error mode matrix `A_μ^{QVI} = (1 - α) I + α γ P Π^μ`. -/
def stdQVIStep (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) : Matrix (S × A) (S × A) ℝ :=
  (1 - α) • (1 : Matrix (S × A) (S × A) ℝ) +
    (α * γ) • (stateTransitionMat P * policySelectorMat μ)
/-- Definitional unfolding of `stdQVIStep`. -/
lemma stdQVIStep_def (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) :
    stdQVIStep P γ α μ = (1 - α) • (1 : Matrix (S × A) (S × A) ℝ) +
      (α * γ) • (stateTransitionMat P * policySelectorMat μ) := (rfl)
/-- Entry formula for `stdQVIStep`. -/
@[simp] lemma stdQVIStep_apply (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) (sa sa' : S × A) :
    stdQVIStep P γ α μ sa sa' = (if sa = sa' then 1 - α else 0) +
      α * γ * ((P sa.1 sa.2 sa'.1).toReal * (μ sa'.1 sa'.2).toReal) := by
  rw [stdQVIStep_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, stateTransitionMat_mul_policySelectorMat_apply, Matrix.one_apply]
  by_cases h : sa = sa' <;> simp [h, mul_assoc]

/-- Deterministic-policy standard QVI mode `A_π^{QVI}`. -/
def stdQVIDetStep (P : S → A → PMF S) (γ α : ℝ) (π : S → A) : Matrix (S × A) (S × A) ℝ :=
  stdQVIStep P γ α (fun s ↦ PMF.pure (π s))
/-- Definitional unfolding of `stdQVIDetStep`. -/
lemma stdQVIDetStep_def (P : S → A → PMF S) (γ α : ℝ) (π : S → A) :
    stdQVIDetStep P γ α π = stdQVIStep P γ α (fun s ↦ PMF.pure (π s)) := (rfl)
/-- Matrix formula for `stdQVIDetStep` in terms of `detPolicySelectorMat`. -/
theorem stdQVIDetStep_eq (P : S → A → PMF S) (γ α : ℝ) (π : S → A) :
    stdQVIDetStep P γ α π = (1 - α) • (1 : Matrix (S × A) (S × A) ℝ) +
      (α * γ) • (stateTransitionMat P * detPolicySelectorMat π) := by
  rw [stdQVIDetStep_def, stdQVIStep_def, detPolicySelectorMat_def]
/-- Entry formula for `stdQVIDetStep`. -/
@[simp] lemma stdQVIDetStep_apply (P : S → A → PMF S) (γ α : ℝ) (π : S → A) (sa sa' : S × A) :
    stdQVIDetStep P γ α π sa sa' = (if sa = sa' then 1 - α else 0) +
      α * γ * (if sa'.2 = π sa'.1 then (P sa.1 sa.2 sa'.1).toReal else 0) := by
  rw [stdQVIDetStep_def, stdQVIStep_apply, PMF.pure_apply]
  by_cases ha : sa'.2 = π sa'.1 <;> simp [ha]

/-- Deterministic standard QVI switching family `𝒜^{QVI} = {A_π^{QVI} : π ∈ Θ}`. -/
def stdQVIFamily (P : S → A → PMF S) (γ α : ℝ) : Set (Matrix (S × A) (S × A) ℝ) :=
  Set.range (stdQVIDetStep P γ α)
/-- Definitional unfolding of `stdQVIFamily`. -/
lemma stdQVIFamily_def (P : S → A → PMF S) (γ α : ℝ) :
    stdQVIFamily P γ α = Set.range (stdQVIDetStep P γ α) := (rfl)
/-- Membership characterization for `stdQVIFamily`. -/
@[simp] lemma mem_stdQVIFamily_iff (P : S → A → PMF S) (γ α : ℝ)
    (M : Matrix (S × A) (S × A) ℝ) :
    M ∈ stdQVIFamily P γ α ↔ ∃ π : S → A, stdQVIDetStep P γ α π = M := Iff.rfl
/-- `stdQVIFamily` is finite when `S` and `A` are finite. -/
theorem stdQVIFamily_finite [Finite A] (P : S → A → PMF S) (γ α : ℝ) :
    (stdQVIFamily P γ α).Finite := Set.finite_range _
/-- `stdQVIFamily` is bounded in operator norm. -/
theorem isBounded_stdQVIFamily [Fintype A] (P : S → A → PMF S) (γ α : ℝ) :
    Bornology.IsBounded (stdQVIFamily P γ α) := (stdQVIFamily_finite P γ α).isBounded
/-- `stdQVIFamily` is compact. -/
theorem isCompact_stdQVIFamily [Finite A] (P : S → A → PMF S) (γ α : ℝ) :
    IsCompact (stdQVIFamily P γ α) := (stdQVIFamily_finite P γ α).isCompact
/-- `stdQVIFamily` is nonempty when `A` is nonempty. -/
theorem stdQVIFamily_nonempty [Nonempty A] (P : S → A → PMF S) (γ α : ℝ) :
    (stdQVIFamily P γ α).Nonempty := ⟨stdQVIDetStep P γ α (fun _ ↦ Classical.arbitrary A), _, rfl⟩

/-- Every stochastic standard QVI mode lies in the convex hull of deterministic modes. -/
theorem stdQVIStep_mem_convexHull [Finite A] (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) :
    stdQVIStep P γ α μ ∈ convexHull ℝ (stdQVIFamily P γ α) := by
  let L : Matrix (S × A) (S × A) ℝ →ᵃ[ℝ] Matrix (S × A) (S × A) ℝ :=
    { toFun := fun M ↦ (1 - α) • (1 : Matrix (S × A) (S × A) ℝ) + (α * γ) • M
      linear := (α * γ) • LinearMap.id
      map_vadd' := fun M v ↦ by simp [vadd_eq_add, smul_add]; abel }
  exact convexHull_min
    (by rintro _ ⟨π, rfl⟩; exact subset_convexHull ℝ _ ⟨π, stdQVIDetStep_eq P γ α π⟩)
    ((convex_convexHull ℝ (stdQVIFamily P γ α)).affine_preimage L)
    (stateTransitionMat_mul_policySelectorMat_mem_convexHull P μ)

/-- Exact SLS error representation for standard QVI (`lem:standard-q-error-system`). -/
theorem stdQVI_error_eq [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℝ) (Q : S × A → ℝ) :
    let Qstar := optQValue P r hγ₀ hγ₁
    let μ := bellmanDiffSelector Q Qstar
    stdQVIUpdate P r γ α Q - Qstar = stdQVIStep P γ α μ *ᵥ (Q - Qstar) := by
  intro Qstar μ
  rw [stdQVIUpdate_def, stdQVIStep_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, ← smul_smul,
    ← bellmanOptOp_sub_bellmanOptOp_optQValue P r hγ₀ hγ₁ Q, bellmanOptOp_optQValue]
  ext sa; simp; ring
/-- Trajectory backward-product error representation for standard QVI iterates. -/
theorem stdQVI_error_trajectory_eq [Fintype A] [Nonempty A] (P : S → A → PMF S)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α : ℝ)
    {Q : ℕ → S × A → ℝ} (hQ : ∀ k, Q (k + 1) = stdQVIUpdate P r γ α (Q k)) (k : ℕ) :
    let Qstar := optQValue P r hγ₀ hγ₁
    let Aseq := fun t ↦ stdQVIStep P γ α (bellmanDiffSelector (Q t) Qstar)
    Q k - Qstar = PaperLib.Matrix.backwardProd Aseq k 0 *ᵥ (Q 0 - Qstar) :=
  PaperLib.Matrix.eq_backwardProd_mulVec_of_succ (t₀ := 0)
    (x := fun t ↦ Q t - optQValue P r hγ₀ hγ₁)
    (fun t _ ↦ by rw [hQ t]; exact stdQVI_error_eq P r hγ₀ hγ₁ α (Q t)) (Nat.zero_le k)

end StandardQVISLS

/-! ### 2. Nonnegativity, Common Eigenvector, JSR, and Convergence -/
section StandardQVIJSR
section Props
variable {S A : Type*} [Fintype S] [DecidableEq S] [DecidableEq A]
/-- Every entry of `stdQVIStep P γ α μ` is nonnegative when `0 ≤ α ≤ 1` and `0 ≤ γ`. -/
theorem stdQVIStep_nonneg (P : S → A → PMF S) {γ α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (μ : S → PMF A) (sa sa' : S × A) : 0 ≤ stdQVIStep P γ α μ sa sa' := by
  rw [stdQVIStep_apply]
  exact add_nonneg (by split_ifs <;> [exact sub_nonneg.mpr hα₁; exact le_rfl])
    (mul_nonneg (mul_nonneg hα₀ hγ₀) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
/-- Every entry of `stdQVIDetStep P γ α π` is nonnegative when `0 ≤ α ≤ 1` and `0 ≤ γ`. -/
theorem stdQVIDetStep_nonneg (P : S → A → PMF S) {γ α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (π : S → A) (sa sa' : S × A) : 0 ≤ stdQVIDetStep P γ α π sa sa' :=
  stdQVIStep_nonneg P hα₀ hα₁ hγ₀ (fun s ↦ PMF.pure (π s)) sa sa'
/-- `onesVec (S × A)` is a common eigenvector of `stdQVIStep P γ α μ` (`1 - α * (1 - γ)`). -/
theorem stdQVIStep_mulVec_ones [Fintype A] (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) :
    stdQVIStep P γ α μ *ᵥ onesVec (S × A) = (1 - α * (1 - γ)) • onesVec (S × A) := by
  rw [stdQVIStep_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, onesVec_eq_one,
    Matrix.one_mulVec, stateTransitionMat_mul_policySelectorMat_mulVec_one, ← add_smul]
  congr 1; ring
/-- Constant-`1` form of `stdQVIStep_mulVec_ones`. -/
theorem stdQVIStep_mulVec_const_one [Fintype A] (P : S → A → PMF S) (γ α : ℝ)
    (μ : S → PMF A) : stdQVIStep P γ α μ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 - α * (1 - γ) := by
  rw [← onesVec_def, stdQVIStep_mulVec_ones]; ext sa; simp
/-- `onesVec (S × A)` is a common eigenvector of `stdQVIDetStep P γ α π`. -/
theorem stdQVIDetStep_mulVec_ones [Fintype A] (P : S → A → PMF S) (γ α : ℝ) (π : S → A) :
    stdQVIDetStep P γ α π *ᵥ onesVec (S × A) = (1 - α * (1 - γ)) • onesVec (S × A) :=
  stdQVIStep_mulVec_ones P γ α (fun s ↦ PMF.pure (π s))
end Props

/-- Common-eigenvector scalar recursion (`lem:standard-qvi-common-eigenvector`). -/
theorem stdQVI_common_eigenvector_recursion {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (α : ℝ) {Q : S × A → ℝ} {a : ℝ} (ha : Q - optQValue P r hγ₀ hγ₁ = a • onesVec (S × A)) :
    stdQVIUpdate P r γ α Q - optQValue P r hγ₀ hγ₁ =
      ((1 - α * (1 - γ)) * a) • onesVec (S × A) := by
  classical
  rw [stdQVI_error_eq P r hγ₀ hγ₁ α Q, ha, Matrix.mulVec_smul, stdQVIStep_mulVec_ones,
    smul_smul, mul_comm]

private lemma linfty_opNorm_eq_of_nonneg_mulVec_ones {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) (hM : ∀ i j, 0 ≤ M i j)
    (hrow : M *ᵥ onesVec ι = c • onesVec ι) : ‖M‖ = c := by
  rw [Matrix.linfty_opNorm_def]
  let cNN : ℝ≥0 := ⟨c, hc⟩
  have hrow_sum : ∀ i : ι, (∑ j : ι, ‖M i j‖₊ : ℝ≥0) = cNN := fun i ↦ NNReal.coe_injective <| by
    rw [NNReal.coe_sum, Finset.sum_congr rfl fun j _ ↦ by
      rw [coe_nnNorm, Real.norm_of_nonneg (hM i j)]]
    change ∑ j : ι, M i j = c
    simpa [Matrix.mulVec, dotProduct, onesVec_apply] using congrFun hrow i
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact congrArg ((↑) : ℝ≥0 → ℝ) <| le_antisymm (Finset.sup_le fun i _ ↦ (hrow_sum i).le)
    ((hrow_sum i₀).symm.trans_le (Finset.le_sup (f := fun i : ι ↦ ∑ j : ι, ‖M i j‖₊)
      (Finset.mem_univ i₀)))

/-- Exact `L^∞` operator norm of `stdQVIStep P γ α μ` for `0 ≤ α ≤ 1`, `0 ≤ γ`. -/
theorem stdQVIStep_norm {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) {γ α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (μ : S → PMF A) :
    ‖stdQVIStep P γ α μ‖ = 1 - α * (1 - γ) :=
  linfty_opNorm_eq_of_nonneg_mulVec_ones (by nlinarith) (stdQVIStep_nonneg P hα₀ hα₁ hγ₀ μ)
    (stdQVIStep_mulVec_ones P γ α μ)

private lemma list_prod_nonneg_mulVec_ones {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} :
    ∀ {k : ℕ} {f : Fin k → Matrix ι ι ℝ},
      (∀ r i j, 0 ≤ f r i j) → (∀ r, f r *ᵥ onesVec ι = c • onesVec ι) →
      (∀ i j, 0 ≤ (List.ofFn f).prod i j) ∧ (List.ofFn f).prod *ᵥ onesVec ι = c ^ k • onesVec ι
  | 0, _, _, _ => ⟨fun i j ↦ by by_cases h : i = j <;> simp [h],
      by simp [onesVec_eq_one, Matrix.one_mulVec]⟩
  | k + 1, f, hnn, hrow => by
    obtain ⟨ih_nn, ih_row⟩ := list_prod_nonneg_mulVec_ones (f := fun r : Fin k ↦ f r.succ)
      (fun r ↦ hnn r.succ) (fun r ↦ hrow r.succ)
    rw [List.ofFn_succ, List.prod_cons]
    refine ⟨fun i j ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn 0 i m) (ih_nn m j), ?_⟩
    rw [← Matrix.mulVec_mulVec, ih_row, Matrix.mulVec_smul, hrow 0, smul_smul, pow_succ]

/-- Exact joint spectral radius of the standard QVI switching family (`prop:standard_q_jsr`):
`jointSpectralRadius (stdQVIFamily P γ α) = 1 - α * (1 - γ)`. -/
theorem jointSpectralRadius_stdQVIFamily {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) {γ α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Matrix.jointSpectralRadius (stdQVIFamily P γ α) = 1 - α * (1 - γ) := by
  let c : ℝ := 1 - α * (1 - γ)
  have hc : 0 ≤ c := by dsimp [c]; have : 0 < 1 - γ := sub_pos.mpr hγ₁; nlinarith
  have hsup : ∀ k : ℕ, Matrix.jointProductOpNormSup (stdQVIFamily P γ α) k = c ^ k := fun k ↦ by
    have hnorm : ∀ (f : Fin k → Matrix (S × A) (S × A) ℝ),
        (∀ r, f r ∈ stdQVIFamily P γ α) → ‖(List.ofFn f).prod‖ = c ^ k := fun f hf ↦ by
      choose π hπ using fun r ↦ hf r
      obtain ⟨hnn, hrow⟩ := list_prod_nonneg_mulVec_ones (f := f)
        (fun r i j ↦ hπ r ▸ stdQVIDetStep_nonneg P hα₀.le hα₁ hγ₀ (π r) i j)
        (fun r ↦ hπ r ▸ stdQVIDetStep_mulVec_ones P γ α (π r))
      exact linfty_opNorm_eq_of_nonneg_mulVec_ones (pow_nonneg hc k) hnn hrow
    have hset : {x : ℝ | Nonempty (S × A) ∧ (stdQVIFamily P γ α).Nonempty ∧
        Bornology.IsBounded (stdQVIFamily P γ α) ∧ ∃ f : Fin k → Matrix (S × A) (S × A) ℝ,
          (∀ r, f r ∈ stdQVIFamily P γ α) ∧ x = ‖(List.ofFn f).prod‖} = {c ^ k} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, (inferInstance : Nonempty (S × A)),
        stdQVIFamily_nonempty P γ α, isBounded_stdQVIFamily P γ α, true_and]
      refine ⟨fun ⟨f, hf, hx⟩ ↦ hx.trans (hnorm f hf), fun hx ↦
        ⟨_, fun _ ↦ ⟨fun _ ↦ Classical.arbitrary A, rfl⟩,
          hx.trans (hnorm _ fun _ ↦ ⟨_, rfl⟩).symm⟩⟩
    rw [Matrix.jointProductOpNormSup_def, hset, csSup_singleton]
  refine tendsto_nhds_unique (Matrix.tendsto_jointSpectralRadius_opNorm (stdQVIFamily P γ α))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [hsup k, ← Real.rpow_natCast, ← Real.rpow_mul hc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]

/-- Exact joint spectral radius of the convex hull `co(𝒜^{QVI})` (`prop:standard_q_jsr`). -/
theorem jointSpectralRadius_convexHull_stdQVIFamily {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] (P : S → A → PMF S)
    {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Matrix.jointSpectralRadius (convexHull ℝ (stdQVIFamily P γ α)) = 1 - α * (1 - γ) := by
  rw [Matrix.jointSpectralRadius_convexHull, jointSpectralRadius_stdQVIFamily P hα₀ hα₁ hγ₀ hγ₁]
/-- Standard QVI JSR is `< 1` for `0 < α ≤ 1` and `0 ≤ γ < 1` (`ass:qvi-alpha-stability`). -/
theorem stdQVI_jsr_lt_one {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) {γ α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Matrix.jointSpectralRadius (stdQVIFamily P γ α) < 1 := by
  rw [jointSpectralRadius_stdQVIFamily P hα₀ hα₁ hγ₀ hγ₁]; nlinarith
/-- Relaxed standard QVI iterates converge to `optQValue` for `0 < α ≤ 1`, `0 ≤ γ < 1`. -/
theorem stdQVI_tendsto_optQValue {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : ℕ → S × A → ℝ}
    (hQ : ∀ k, Q (k + 1) = stdQVIUpdate P r γ α (Q k)) :
    Tendsto Q atTop (𝓝 (optQValue P r hγ₀ hγ₁)) := by
  classical
  let Qstar := optQValue P r hγ₀ hγ₁
  let Aseq : ℕ → Matrix (S × A) (S × A) ℝ :=
    fun t ↦ stdQVIStep P γ α (bellmanDiffSelector (Q t) Qstar)
  have hlim : Tendsto (fun t ↦ PaperLib.Matrix.backwardProd Aseq t 0) atTop (𝓝 0) :=
    Matrix.tendsto_backwardProd_zero_of_mem_convexHull (isBounded_stdQVIFamily P γ α)
      (stdQVI_jsr_lt_one P hα₀ hα₁ hγ₀ hγ₁) (fun t ↦ stdQVIStep_mem_convexHull P γ α _)
  have hdiff : Tendsto (fun k ↦ Q k - Qstar) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ Matrix.linfty_opNorm_mulVec _ _)
      (by simpa using hlim.norm.mul_const ‖Q 0 - Qstar‖)).congr
      fun k ↦ (stdQVI_error_trajectory_eq P r hγ₀ hγ₁ α hQ k).symm
  simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := Qstar))

end StandardQVIJSR

/-! ### 3. Orthogonal Projection and Projected Standard QVI Error System -/

section ProjectedStandardQVI

/-- Orthogonal projection `Π_⊥ = I - n⁻¹ 1 1ᵀ` onto `span{1}ᗮ` (`eq:orthogonal-projection`). -/
def orthoProj (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.vecMulVec (onesVec ι) (onesVec ι)
/-- Definitional unfolding of `orthoProj`. -/
lemma orthoProj_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    orthoProj ι = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.vecMulVec (onesVec ι) (onesVec ι) := (rfl)
/-- Entry formula for `orthoProj`. -/
@[simp] lemma orthoProj_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (i j : ι) :
    orthoProj ι i j = if i = j then 1 - (Fintype.card ι : ℝ)⁻¹ else -(Fintype.card ι : ℝ)⁻¹ := by
  rw [orthoProj_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.vecMulVec_apply, onesVec_apply, onesVec_apply, mul_one, mul_one]
  by_cases h : i = j <;> simp [h, sub_eq_add_neg]
/-- `orthoProj ι` is symmetric. -/
theorem orthoProj_transpose (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (orthoProj ι)ᵀ = orthoProj ι := by ext i j; simp [eq_comm]
/-- `orthoProj ι *ᵥ onesVec ι = 0` when `ι` is nonempty. -/
theorem orthoProj_mulVec_ones (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    orthoProj ι *ᵥ onesVec ι = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, orthoProj_apply, onesVec_apply, mul_one, Pi.zero_apply]
  have hsum : ∀ j : ι, (if i = j then (1 : ℝ) - (Fintype.card ι : ℝ)⁻¹
      else -(Fintype.card ι : ℝ)⁻¹) = (if i = j then 1 else 0) + -(Fintype.card ι : ℝ)⁻¹ :=
    fun j ↦ by split_ifs <;> ring
  simp [hsum, Finset.sum_add_distrib, Nat.cast_ne_zero.mpr Fintype.card_pos.ne']

/-- Unit common eigenvector `q = (√|ι|)⁻¹ • 1`. -/
def unitOnesVec (ι : Type*) [Fintype ι] : ι → ℝ := (Real.sqrt (Fintype.card ι))⁻¹ • onesVec ι
/-- Definitional unfolding of `unitOnesVec`. -/
lemma unitOnesVec_def (ι : Type*) [Fintype ι] :
    unitOnesVec ι = (Real.sqrt (Fintype.card ι))⁻¹ • onesVec ι := (rfl)
/-- Pointwise evaluation formula for `unitOnesVec`. -/
@[simp] lemma unitOnesVec_apply (ι : Type*) [Fintype ι] (i : ι) :
    unitOnesVec ι i = (Real.sqrt (Fintype.card ι))⁻¹ := by simp [unitOnesVec_def]

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Projected standard QVI matrix `Ā_μ^{QVI} = Uᵀ A_μ^{QVI} U` (`eq:projected-ql-family`). -/
def projStdQVIStep (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) :
    Matrix (Fin (Fintype.card (S × A) - 1)) (Fin (Fintype.card (S × A) - 1)) ℝ :=
  Uᵀ * stdQVIStep P γ α μ * U
/-- Definitional unfolding of `projStdQVIStep`. -/
lemma projStdQVIStep_def (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) :
    projStdQVIStep U P γ α μ = Uᵀ * stdQVIStep P γ α μ * U := (rfl)

/-- Deterministic projected standard QVI matrix `Ā_π^{QVI} = Uᵀ A_π^{QVI} U`. -/
def projStdQVIDetStep (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) (π : S → A) :
    Matrix (Fin (Fintype.card (S × A) - 1)) (Fin (Fintype.card (S × A) - 1)) ℝ :=
  projStdQVIStep U P γ α (fun s ↦ PMF.pure (π s))
/-- Definitional unfolding of `projStdQVIDetStep`. -/
lemma projStdQVIDetStep_def (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) (π : S → A) :
    projStdQVIDetStep U P γ α π = projStdQVIStep U P γ α (fun s ↦ PMF.pure (π s)) := (rfl)
/-- Matrix form `projStdQVIDetStep U P γ α π = Uᵀ * stdQVIDetStep P γ α π * U`. -/
theorem projStdQVIDetStep_eq (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) (π : S → A) :
    projStdQVIDetStep U P γ α π = Uᵀ * stdQVIDetStep P γ α π * U := (rfl)

/-- Projected deterministic standard QVI family `Ā^{QVI}` (`eq:projected-ql-family`). -/
def projStdQVIFamily (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) :
    Set (Matrix (Fin (Fintype.card (S × A) - 1)) (Fin (Fintype.card (S × A) - 1)) ℝ) :=
  Set.range (fun π : S → A ↦ projStdQVIStep U P γ α (fun s ↦ PMF.pure (π s)))
/-- Definitional unfolding of `projStdQVIFamily`. -/
lemma projStdQVIFamily_def (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) :
    projStdQVIFamily U P γ α =
      Set.range (fun π : S → A ↦ projStdQVIStep U P γ α (fun s ↦ PMF.pure (π s))) := (rfl)
/-- Membership characterization for `projStdQVIFamily`. -/
@[simp] lemma mem_projStdQVIFamily_iff (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ)
    (M : Matrix (Fin (Fintype.card (S × A) - 1)) (Fin (Fintype.card (S × A) - 1)) ℝ) :
    M ∈ projStdQVIFamily U P γ α ↔ ∃ π : S → A, projStdQVIDetStep U P γ α π = M := Iff.rfl
/-- `projStdQVIFamily` is finite. -/
theorem projStdQVIFamily_finite (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) : (projStdQVIFamily U P γ α).Finite := Set.finite_range _
/-- `projStdQVIFamily` is bounded. -/
theorem isBounded_projStdQVIFamily (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) : Bornology.IsBounded (projStdQVIFamily U P γ α) :=
  (projStdQVIFamily_finite U P γ α).isBounded
/-- `projStdQVIFamily` is compact. -/
theorem isCompact_projStdQVIFamily (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) : IsCompact (projStdQVIFamily U P γ α) :=
  (projStdQVIFamily_finite U P γ α).isCompact
/-- `projStdQVIFamily` is nonempty when `A` is nonempty. -/
theorem projStdQVIFamily_nonempty [Nonempty A]
    (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ) (P : S → A → PMF S) (γ α : ℝ) :
    (projStdQVIFamily U P γ α).Nonempty :=
  ⟨projStdQVIDetStep U P γ α (fun _ ↦ Classical.arbitrary A), _, rfl⟩

/-- Every stochastic projected mode lies in the convex hull of `projStdQVIFamily`. -/
theorem projStdQVIStep_mem_convexHull (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) :
    projStdQVIStep U P γ α μ ∈ convexHull ℝ (projStdQVIFamily U P γ α) := by
  let L : Matrix (S × A) (S × A) ℝ →ₗ[ℝ]
      Matrix (Fin (Fintype.card (S × A) - 1)) (Fin (Fintype.card (S × A) - 1)) ℝ :=
    { toFun := fun M ↦ Uᵀ * M * U
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  exact convexHull_min (by rintro _ ⟨π, rfl⟩; exact subset_convexHull ℝ _ ⟨π, rfl⟩)
    ((convex_convexHull ℝ (projStdQVIFamily U P γ α)).linear_preimage L)
    (stdQVIStep_mem_convexHull P γ α μ)

private lemma mul_vecMulVec {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
    (v : n → ℝ) (w : k → ℝ) : M * Matrix.vecMulVec v w = Matrix.vecMulVec (M *ᵥ v) w := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

/-- Projection intertwining `Uᵀ * M = (Uᵀ * M * U) * Uᵀ` whenever `M *ᵥ 1 = c • 1`,
`Uᵀ *ᵥ 1 = 0`, and `U * Uᵀ = I - |ι|⁻¹ 1 1ᵀ`. -/
theorem transpose_mul_eq_of_mulVec_ones {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ} (hUt1 : Uᵀ *ᵥ onesVec ι = 0)
    (hUUt : U * Uᵀ = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.vecMulVec (onesVec ι) (onesVec ι))
    {M : Matrix ι ι ℝ} {c : ℝ} (hM : M *ᵥ onesVec ι = c • onesVec ι) :
    Uᵀ * M = (Uᵀ * M * U) * Uᵀ := by
  have hzero : Uᵀ * M * ((1 : Matrix ι ι ℝ) - U * Uᵀ) = 0 := by
    rw [hUUt, sub_sub_cancel, Matrix.mul_smul, Matrix.mul_assoc, mul_vecMulVec, hM,
      mul_vecMulVec, Matrix.mulVec_smul, hUt1]
    ext i j; simp
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero
  simpa only [Matrix.mul_assoc] using hzero

/-- Matrix intertwining `Uᵀ * stdQVIStep P γ α μ = projStdQVIStep U P γ α μ * Uᵀ`. -/
theorem transpose_mul_stdQVIStep_eq {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) :
    Uᵀ * stdQVIStep P γ α μ = projStdQVIStep U P γ α μ * Uᵀ :=
  transpose_mul_eq_of_mulVec_ones hUt1 hUUt (stdQVIStep_mulVec_ones P γ α μ)
/-- Projected standard QVI error recursion (`lem:projected-error-systems`). -/
theorem projStdQVI_error_eq [Nonempty A]
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ} (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (α : ℝ) (Q : S × A → ℝ) :
    let Qstar := optQValue P r hγ₀ hγ₁
    let μ := bellmanDiffSelector Q Qstar
    Uᵀ *ᵥ (stdQVIUpdate P r γ α Q - Qstar) = projStdQVIStep U P γ α μ *ᵥ (Uᵀ *ᵥ (Q - Qstar)) := by
  intro Qstar μ
  rw [stdQVI_error_eq P r hγ₀ hγ₁ α Q, Matrix.mulVec_mulVec,
    transpose_mul_stdQVIStep_eq hUt1 hUUt P γ α μ, ← Matrix.mulVec_mulVec]
/-- Trajectory backward-product error representation for projected standard QVI iterates. -/
theorem projStdQVI_error_trajectory_eq [Nonempty A]
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ} (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (α : ℝ) {Q : ℕ → S × A → ℝ} (hQ : ∀ k, Q (k + 1) = stdQVIUpdate P r γ α (Q k)) (k : ℕ) :
    let Qstar := optQValue P r hγ₀ hγ₁
    let Abar : ℕ → Matrix (Fin (Fintype.card (S × A) - 1))
        (Fin (Fintype.card (S × A) - 1)) ℝ :=
      fun t ↦ projStdQVIStep U P γ α (bellmanDiffSelector (Q t) Qstar)
    Uᵀ *ᵥ (Q k - Qstar) = PaperLib.Matrix.backwardProd Abar k 0 *ᵥ (Uᵀ *ᵥ (Q 0 - Qstar)) :=
  PaperLib.Matrix.eq_backwardProd_mulVec_of_succ (t₀ := 0)
    (x := fun t ↦ Uᵀ *ᵥ (Q t - optQValue P r hγ₀ hγ₁))
    (fun t _ ↦ by rw [hQ t]; exact projStdQVI_error_eq hUt1 hUUt P r hγ₀ hγ₁ α (Q t))
    (Nat.zero_le k)
end ProjectedStandardQVI

/-! ### 4. Orthogonal Basis, Block Form, Norm Bound, and Projected JSR Decomposition -/

section BlockFormAndJSR
/-- Orthogonal basis matrix `S = [q | U]` formed from `q = unitOnesVec ι` and `U`. -/
def basisMatrix {ι : Type*} [Fintype ι] (U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ) :
    Matrix ι (Fin 1 ⊕ Fin (Fintype.card ι - 1)) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun _ ↦ unitOnesVec ι i) (fun k ↦ U i k) j
/-- Definitional unfolding of `basisMatrix`. -/
lemma basisMatrix_def {ι : Type*} [Fintype ι] (U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ) :
    basisMatrix U = Matrix.of fun i j ↦ Sum.elim (fun _ ↦ unitOnesVec ι i) (fun k ↦ U i k) j :=
  (rfl)
/-- Left-block column evaluation of `basisMatrix U`. -/
@[simp] lemma basisMatrix_apply_inl {ι : Type*} [Fintype ι]
    (U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ) (i : ι) (j : Fin 1) :
    basisMatrix U i (Sum.inl j) = (Real.sqrt (Fintype.card ι))⁻¹ := by simp [basisMatrix_def]
/-- Right-block column evaluation of `basisMatrix U`. -/
@[simp] lemma basisMatrix_apply_inr {ι : Type*} [Fintype ι]
    (U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ) (i : ι) (k : Fin (Fintype.card ι - 1)) :
    basisMatrix U i (Sum.inr k) = U i k := (rfl)

private lemma inv_sqrt_mul_inv_sqrt {n : ℕ} : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ :=
  by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- `Sᵀ * S = 1` for `S = basisMatrix U`. -/
theorem basisMatrix_transpose_mul_self {ι : Type*} [Fintype ι] [Nonempty ι]
    {U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ} (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec ι = 0) :
    (basisMatrix U)ᵀ * basisMatrix U = 1 := by
  classical
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hcol : ∀ k, ∑ i : ι, U i k = 0 := fun k ↦ by
    simpa [Matrix.mulVec, dotProduct, onesVec_apply] using congrFun hUt1 k
  ext (a | a) (b | b)
  · rw [Subsingleton.elim a b]; simp [Matrix.mul_apply, inv_sqrt_mul_inv_sqrt, hcard]
  · simp [Matrix.mul_apply, ← Finset.mul_sum, hcol b]
  · simp [Matrix.mul_apply, ← Finset.sum_mul, hcol a]
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUtU a) b

/-- `S * Sᵀ = 1` for `S = basisMatrix U`. -/
theorem basisMatrix_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ}
    (hUUt : U * Uᵀ = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.vecMulVec (onesVec ι) (onesVec ι)) :
    basisMatrix U * (basisMatrix U)ᵀ = 1 := by
  ext i j
  have hij := congrFun (congrFun hUUt i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    onesVec_apply, mul_one, Matrix.mul_apply, Matrix.transpose_apply] at hij
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp [basisMatrix_apply_inl, basisMatrix_apply_inr, inv_sqrt_mul_inv_sqrt, hij]

private lemma sum_mul_swap {ι : Type*} [Fintype ι] (f g : ι → ℝ) (M : Matrix ι ι ℝ) :
    ∑ x : ι, (∑ x₁ : ι, f x₁ * M x₁ x) * g x = ∑ x₁ : ι, f x₁ * ∑ x : ι, M x₁ x * g x := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

/-- Block upper-triangular form of `Sᵀ M S` when `M *ᵥ 1 = c • 1` and `Uᵀ *ᵥ 1 = 0`. -/
theorem conj_basisMatrix_of_mulVec_ones {ι : Type*} [Fintype ι] [Nonempty ι]
    {U : Matrix ι (Fin (Fintype.card ι - 1)) ℝ} (hUt1 : Uᵀ *ᵥ onesVec ι = 0)
    {M : Matrix ι ι ℝ} {c : ℝ} (hM : M *ᵥ onesVec ι = c • onesVec ι) :
    (basisMatrix U)ᵀ * M * basisMatrix U =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ c)
        (Matrix.of fun (_ : Fin 1) j ↦ (unitOnesVec ι ᵥ* (M * U)) j) 0 (Uᵀ * M * U) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hMq : M *ᵥ unitOnesVec ι = c • unitOnesVec ι := by
    rw [unitOnesVec_def, Matrix.mulVec_smul, hM, smul_smul, mul_comm, ← smul_smul]
  have hUq : Uᵀ *ᵥ unitOnesVec ι = 0 := by
    rw [unitOnesVec_def, Matrix.mulVec_smul, hUt1, smul_zero]
  have hvec : ∀ x₁, ∑ x : ι, M x₁ x * (Real.sqrt (Fintype.card ι))⁻¹ =
      (M *ᵥ unitOnesVec ι) x₁ := fun x₁ ↦ by simp [Matrix.mulVec, dotProduct]
  ext (i | i) (j | j)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, basisMatrix_apply_inl,
      Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    rw [sum_mul_swap (fun _ ↦ (Real.sqrt (Fintype.card ι))⁻¹) _ M]
    simp_rw [hvec, hMq, Pi.smul_apply, smul_eq_mul, unitOnesVec_apply, mul_left_comm,
      inv_sqrt_mul_inv_sqrt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_left_comm, mul_inv_cancel₀ hcard, mul_one]
  · simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using
      sum_mul_swap (fun _ ↦ (Real.sqrt (Fintype.card ι))⁻¹) (fun x ↦ U x j) M
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, basisMatrix_apply_inr,
      basisMatrix_apply_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [sum_mul_swap (fun x₁ ↦ U x₁ i) _ M]
    simp_rw [hvec, hMq, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
    simpa [Matrix.mulVec, dotProduct] using congrArg (c * ·) (congrFun hUq i)
  · simp [Matrix.mul_apply]

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

/-- Block triangular form of `Sᵀ A_μ^{QVI} S` (`lem:standard-constant-projected-block-form`). -/
theorem stdQVIStep_block_form {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0) (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A) :
    (basisMatrix U)ᵀ * stdQVIStep P γ α μ * basisMatrix U =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 - α * (1 - γ))
        (Matrix.of fun (_ : Fin 1) j ↦ (unitOnesVec (S × A) ᵥ* (stdQVIStep P γ α μ * U)) j)
        0 (projStdQVIStep U P γ α μ) :=
  conj_basisMatrix_of_mulVec_ones hUt1 (stdQVIStep_mulVec_ones P γ α μ)
/-- Block triangular form of `Sᵀ A_π^{QVI} S` (`lem:standard-constant-projected-block-form`). -/
theorem stdQVIDetStep_block_form {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0) (P : S → A → PMF S) (γ α : ℝ) (π : S → A) :
    (basisMatrix U)ᵀ * stdQVIDetStep P γ α π * basisMatrix U =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 - α * (1 - γ))
        (Matrix.of fun (_ : Fin 1) j ↦ (unitOnesVec (S × A) ᵥ* (stdQVIDetStep P γ α π * U)) j)
        0 (projStdQVIDetStep U P γ α π) :=
  stdQVIStep_block_form hUt1 P γ α (fun s ↦ PMF.pure (π s))
/-- Word-product block triangular form (`lem:standard-constant-projected-block-form`). -/
theorem stdQVIDetStep_prod_block_form
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (γ α : ℝ) (k : ℕ) (πs : Fin k → S → A) :
    let M := (basisMatrix U)ᵀ * (List.ofFn fun r ↦ stdQVIDetStep P γ α (πs r)).prod *
      basisMatrix U
    M = Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 - α * (1 - γ)) ^ k) M.toBlocks₁₂ 0
      (List.ofFn fun r ↦ projStdQVIDetStep U P γ α (πs r)).prod := by
  have hStS := basisMatrix_transpose_mul_self hUtU hUt1
  have hSSt := basisMatrix_mul_transpose hUUt
  have hex : ∀ (m : ℕ) (σ : Fin m → S → A), ∃ E,
      (basisMatrix U)ᵀ * (List.ofFn fun r ↦ stdQVIDetStep P γ α (σ r)).prod * basisMatrix U =
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 - α * (1 - γ)) ^ m) E 0
          (List.ofFn fun r ↦ projStdQVIDetStep U P γ α (σ r)).prod := by
    intro m; induction m with
    | zero =>
      intro σ; refine ⟨0, ?_⟩
      simp only [List.ofFn_zero, List.prod_nil, Matrix.mul_one, hStS, pow_zero]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_iff_true_of_subsingleton]
    | succ m ih =>
      intro σ; obtain ⟨E', hE'⟩ := ih (fun r ↦ σ r.succ)
      set P_std := (List.ofFn fun r : Fin m ↦ stdQVIDetStep P γ α (σ r.succ)).prod
      have hsplit : (basisMatrix U)ᵀ * (stdQVIDetStep P γ α (σ 0) * P_std) * basisMatrix U =
          ((basisMatrix U)ᵀ * stdQVIDetStep P γ α (σ 0) * basisMatrix U) *
            ((basisMatrix U)ᵀ * P_std * basisMatrix U) := by
        simpa only [Matrix.mul_assoc, Matrix.mul_one] using congrArg
          (fun X ↦ (basisMatrix U)ᵀ * stdQVIDetStep P γ α (σ 0) * X * P_std * basisMatrix U)
          hSSt.symm
      rw [List.ofFn_succ, List.prod_cons, hsplit, stdQVIDetStep_block_form hUt1 P γ α (σ 0), hE',
        Matrix.fromBlocks_multiply]
      have h11 : (Matrix.of fun (_ _ : Fin 1) ↦ 1 - α * (1 - γ)) *
          (Matrix.of fun _ _ ↦ (1 - α * (1 - γ)) ^ m) =
          Matrix.of fun _ _ ↦ (1 - α * (1 - γ)) ^ (m + 1) := by
        ext i j; simp [Matrix.mul_apply, pow_succ']
      simp only [h11, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, List.ofFn_succ,
        List.prod_cons]
      exact ⟨_, rfl⟩
  obtain ⟨E, hE⟩ := hex k πs
  intro M; rwa [show M.toBlocks₁₂ = E by dsimp only [M]; rw [hE, Matrix.toBlocks_fromBlocks₁₂]]

/-- Lower-right block Euclidean operator norm bound `l2OpNorm M.toBlocks₂₂ ≤ l2OpNorm M`. -/
theorem l2OpNorm_toBlocks₂₂_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    Matrix.l2OpNorm M.toBlocks₂₂ ≤ Matrix.l2OpNorm M := by
  rw [Matrix.l2OpNorm_def]
  set T₂ := Matrix.toEuclideanRectCLM (𝕜 := ℝ) M.toBlocks₂₂
  refine ContinuousLinearMap.opNorm_le_bound T₂ (Matrix.l2OpNorm_nonneg M) fun y ↦ ?_
  let x : EuclideanSpace ℝ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
  have hx : ‖x‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x]
  have hy_coord : ∀ k : κ, (T₂ y).ofLp k = (M *ᵥ x.ofLp) (Sum.inr k) := fun k ↦ by
    change (M.toBlocks₂₂ *ᵥ y.ofLp) k = (M *ᵥ Sum.elim 0 y.ofLp) (Sum.inr k)
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; rfl
  have hT₂_le : ‖T₂ y‖ ≤ ‖(WithLp.equiv 2 ((ι ⊕ κ) → ℝ)).symm (M *ᵥ x.ofLp)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp_rw [hy_coord]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hT₂_le.trans ((Matrix.l2OpNorm_mulVec_le M x).trans_eq (by rw [hx]))

/-- Conjugated product `L^2` norm equality (`lem:projected-product-norm-bound`). -/
theorem l2OpNorm_conj_stdQVI_prod_eq
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (γ α : ℝ) (k : ℕ) (πs : Fin k → S → A) :
    Matrix.l2OpNorm ((basisMatrix U)ᵀ *
        (List.ofFn fun r ↦ stdQVIDetStep P γ α (πs r)).prod * basisMatrix U) =
      Matrix.l2OpNorm (List.ofFn fun r ↦ stdQVIDetStep P γ α (πs r)).prod :=
  Matrix.l2OpNorm_conj_isometry
    (basisMatrix_transpose_mul_self hUtU hUt1) (basisMatrix_mul_transpose hUUt) _
/-- Projected product `L^2` norm bound via conjugation (`lem:projected-product-norm-bound`). -/
theorem l2OpNorm_projStdQVI_prod_le_conj
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (γ α : ℝ) (k : ℕ) (πs : Fin k → S → A) :
    Matrix.l2OpNorm (List.ofFn fun r ↦ projStdQVIDetStep U P γ α (πs r)).prod ≤
      Matrix.l2OpNorm ((basisMatrix U)ᵀ *
        (List.ofFn fun r ↦ stdQVIDetStep P γ α (πs r)).prod * basisMatrix U) := by
  have h22 := congrArg Matrix.toBlocks₂₂
    (stdQVIDetStep_prod_block_form hUtU hUt1 hUUt P γ α k πs)
  rw [Matrix.toBlocks_fromBlocks₂₂] at h22
  exact (congrArg Matrix.l2OpNorm h22).symm.trans_le (l2OpNorm_toBlocks₂₂_le _)
/-- Projected product `L^2` norm bound (`lem:projected-product-norm-bound`). -/
theorem l2OpNorm_projStdQVI_prod_le
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (γ α : ℝ) (k : ℕ) (πs : Fin k → S → A) :
    Matrix.l2OpNorm (List.ofFn fun r ↦ projStdQVIDetStep U P γ α (πs r)).prod ≤
      Matrix.l2OpNorm (List.ofFn fun r ↦ stdQVIDetStep P γ α (πs r)).prod :=
  (l2OpNorm_projStdQVI_prod_le_conj hUtU hUt1 hUUt P γ α k πs).trans_eq
    (l2OpNorm_conj_stdQVI_prod_eq hUtU hUt1 hUUt P γ α k πs)

private lemma jointSpectralRadius_const_fin_one {c : ℝ} (hc : 0 ≤ c) :
    Matrix.jointSpectralRadius ({Matrix.of fun (_ _ : Fin 1) ↦ c} :
      Set (Matrix (Fin 1) (Fin 1) ℝ)) = c := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  have hpow : ∀ k : ℕ, M ^ k = Matrix.of fun _ _ ↦ c ^ k := fun k ↦ by
    induction k with
    | zero => ext i j; fin_cases i; fin_cases j; simp
    | succ k ih => rw [pow_succ, ih]; ext i j; simp [M, Matrix.mul_apply, pow_succ]
  have hnorm : ∀ k : ℕ, ‖M ^ k‖ = c ^ k := fun k ↦ by
    rw [hpow k, Matrix.linfty_opNorm_def, Finset.univ_unique]
    simp [Real.nnNorm_of_nonneg (pow_nonneg hc k)]
  refine tendsto_nhds_unique (Matrix.tendsto_jointSpectralRadius_opNorm {M})
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Matrix.jointProductOpNormSup_singleton, hnorm k, ← Real.rpow_natCast,
    ← Real.rpow_mul hc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]

/-- Projected JSR decomposition (`lem:qvi-common-eigenvector-projected-jsr-decomposition`). -/
theorem jointSpectralRadius_stdQVIFamily_eq_max
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Matrix.jointSpectralRadius (stdQVIFamily P γ α) =
      max (1 - α * (1 - γ)) (Matrix.jointSpectralRadius (projStdQVIFamily U P γ α)) := by
  let c : ℝ := 1 - α * (1 - γ)
  have hc : 0 ≤ c := by dsimp [c]; have : 0 < 1 - γ := sub_pos.mpr hγ₁; nlinarith
  have hconj := Matrix.jointSpectralRadius_conj_isometry (stdQVIFamily P γ α)
    (basisMatrix_mul_transpose hUUt) (basisMatrix_transpose_mul_self hUtU hUt1)
  let B : (S → A) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ c
  let E : (S → A) → Matrix (Fin 1) (Fin (Fintype.card (S × A) - 1)) ℝ :=
    fun π ↦ Matrix.of fun _ j ↦ (unitOnesVec (S × A) ᵥ* (stdQVIDetStep P γ α π * U)) j
  let D := fun π : S → A ↦ projStdQVIDetStep U P γ α π
  have himg : (fun M ↦ (basisMatrix U)ᵀ * M * basisMatrix U) '' stdQVIFamily P γ α =
      Set.range fun π ↦ Matrix.fromBlocks (B π) (E π) 0 (D π) := by
    ext N
    exact ⟨fun ⟨_, ⟨π, rfl⟩, h⟩ ↦ ⟨π, (stdQVIDetStep_block_form hUt1 P γ α π).symm.trans h⟩,
      fun ⟨π, h⟩ ↦ ⟨_, ⟨π, rfl⟩, (stdQVIDetStep_block_form hUt1 P γ α π).trans h⟩⟩
  rw [← hconj, himg, Matrix.jointSpectralRadius_range_fromBlocks_upper B E D
    (Set.finite_range _).isBounded,
    show Set.range B = {Matrix.of fun (_ _ : Fin 1) ↦ c} from by ext; simp [B],
    show Set.range D = projStdQVIFamily U P γ α from by ext; simp [D],
    jointSpectralRadius_const_fin_one hc]
/-- Weak projected JSR bound `ρ(Ā^{QVI}) ≤ ρ(𝒜^{QVI})` (`lem:projected-ql-weak-bound`). -/
theorem jointSpectralRadius_projStdQVIFamily_le_stdQVIFamily
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Matrix.jointSpectralRadius (projStdQVIFamily U P γ α) ≤
      Matrix.jointSpectralRadius (stdQVIFamily P γ α) := by
  rw [jointSpectralRadius_stdQVIFamily_eq_max hUtU hUt1 hUUt P hα₀ hα₁ hγ₀ hγ₁]
  exact le_max_right _ _
/-- Weak projected JSR bound `ρ(Ā^{QVI}) ≤ 1 - α * (1 - γ)` (`lem:projected-ql-weak-bound`). -/
theorem jointSpectralRadius_projStdQVIFamily_le
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Matrix.jointSpectralRadius (projStdQVIFamily U P γ α) ≤ 1 - α * (1 - γ) :=
  (jointSpectralRadius_projStdQVIFamily_le_stdQVIFamily hUtU hUt1 hUUt P hα₀ hα₁ hγ₀ hγ₁).trans_eq
    (jointSpectralRadius_stdQVIFamily P hα₀ hα₁ hγ₀ hγ₁)
/-- Existence of orthonormal `U` and projected JSR decomposition of `stdQVIFamily`. -/
theorem exists_projStdQVIFamily_jsr_decomposition
    (P : S → A → PMF S) {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ,
      Uᵀ * U = 1 ∧ Uᵀ *ᵥ onesVec (S × A) = 0 ∧ U * Uᵀ = orthoProj (S × A) ∧
      Matrix.jointSpectralRadius (stdQVIFamily P γ α) =
        max (1 - α * (1 - γ)) (Matrix.jointSpectralRadius (projStdQVIFamily U P γ α)) := by
  obtain ⟨U, h1, h2, h3⟩ := exists_orthonormalComplement_ones (ι := S × A)
  exact ⟨U, h1, h2, by rw [orthoProj_def]; exact h3,
    jointSpectralRadius_stdQVIFamily_eq_max h1 h2 h3 P hα₀ hα₁ hγ₀ hγ₁⟩
end BlockFormAndJSR

end Papers.arxiv_2607_22627
