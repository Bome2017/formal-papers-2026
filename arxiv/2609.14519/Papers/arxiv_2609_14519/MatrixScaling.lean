module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Harold Nieuwboer, Akshay
   Ramachandran, Michael Walter, "Robustness of Hidden-Variable Theories and Matrix Scaling",
   arXiv:2609.14519 (v1), https://arxiv.org/abs/2609.14519v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14519.CappedFeasibility
public import TauCeti.Data.Matrix.Scaling.Support
public import Mathlib.Data.EReal.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Matrix Scaling, Minimum-Information Projection, and Unconditional Schrödinger Theory

Formalizes Section 2's matrix scaling and Kullback–Leibler projection theory and Section 1's
unconditional Schrödinger hidden-variable theory of Malavolta, Nieuwboer, Ramachandran, and Walter,
*Robustness of Hidden-Variable Theories and Matrix Scaling* (`arXiv:2609.14519v1`).

## Main declarations

- `Papers.arxiv_2609_14519.expScaling`, `Papers.arxiv_2609_14519.IsDeltaScaling`,
  `Papers.arxiv_2609_14519.IsScalable`, `Papers.arxiv_2609_14519.IsAsymptoticallyScalable`,
  `Papers.arxiv_2609_14519.erealRelEntropy`, `Papers.arxiv_2609_14519.supportTransportPolytope`
- `Papers.arxiv_2609_14519.klProjection`, `Papers.arxiv_2609_14519.tendsto_of_isDeltaScaling`,
  `Papers.arxiv_2609_14519.sinkhornMatIter`, `Papers.arxiv_2609_14519.tendsto_sinkhornMatIter`
- `Papers.arxiv_2609_14519.sinkhornIter`, `Papers.arxiv_2609_14519.schrodingerJoint`,
  `Papers.arxiv_2609_14519.tendsto_sinkhornIter`, `Papers.arxiv_2609_14519.schrodingerTheory`,
  `Papers.arxiv_2609_14519.schrodingerHiddenVariableTheory`,
  `Papers.arxiv_2609_14519.depolarizedState`,
  `Papers.arxiv_2609_14519.tendsto_schrodingerJoint_depolarized`

## Source correspondence

- `draft.tex` (`arXiv:2609.14519v1`):
  - `\label{eq:delta scaling}`: `expScaling`, `IsDeltaScaling`, `IsScalable`,
    `IsAsymptoticallyScalable`, `isScalable_iff`, `erealRelEntropy`, `erealRelEntropy_lt_top_iff`
  - `\label{thm:sinkhorn-limit-as-KL-projection}`: `klProjection`, `isMinOn_klProjection`,
    `eq_klProjection_of_isMinOn_support`, `isMinOn_erealRelEntropy_klProjection`,
    `eq_klProjection_of_isMinOn_erealRelEntropy`, `existsUnique_isMinOn_erealRelEntropy`,
    `tendsto_of_isDeltaScaling`, `sinkhornMatIter`, `isAsymptoticallyScalable_iff`,
    `isAsymptoticallyScalable_iff_erealRelEntropy_lt_top`, `tendsto_sinkhornMatIter`
  - `\label{sec:result st not robust}`, `\label{subsec:intro capped schrodinger robust}`:
    `sinkhornIter`, `schrodingerJoint`, `isAsymptoticallyScalable_absMat`, `tendsto_sinkhornIter`,
    `schrodingerJoint_eq_klProjection`, `schrodingerJoint_eq_of_isDiagonalScaling`,
    `eq_schrodingerJoint_of_mem_cstPolytope`, `schrodingerHiddenVariableTheory`,
    `schrodingerHiddenVariableTheory_jointDist`, `depolarizedState`,
    `tendsto_schrodingerJoint_depolarized`, `schrodingerTheory`, `schrodingerTheory_mul_diagonal`

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2609_14519
open Finset Matrix Filter
open scoped BigOperators Topology ComplexOrder

/-! ### Matrix scaling problem and extended KL divergence -/
section MatrixScalingDefs
variable {N : ℕ}
/-- Exponential row- and column-rescaling $(e^{x_i} Q_{ji} e^{y_j})_{j, i}$ of a matrix $Q$. -/
noncomputable def expScaling (Q : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j i ↦ Real.exp (x i) * Q j i * Real.exp (y j)
@[simp] theorem expScaling_apply (Q : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) (j i : Fin N) :
    expScaling Q x y j i = Real.exp (x i) * Q j i * Real.exp (y j) := by rfl
private lemma expScaling_nonneg {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i, 0 ≤ Q j i)
    (x y : Fin N → ℝ) (j i : Fin N) : 0 ≤ expScaling Q x y j i :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (hQ j i)) (Real.exp_pos _).le
private lemma expScaling_eq_zero_iff (Q : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ)
    (j i : Fin N) : expScaling Q x y j i = 0 ↔ Q j i = 0 := by
  simp [(Real.exp_pos (x i)).ne', (Real.exp_pos (y j)).ne']
private def margErr (r s : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (∑ i : Fin N, |(∑ j : Fin N, P j i) - r i|) + ∑ j : Fin N, |(∑ i : Fin N, P j i) - s j|
private lemma margErr_nonneg (r s : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ margErr r s P :=
  add_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)
private lemma margErr_eq_zero_iff {r s : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℝ} :
    margErr r s P = 0 ↔ P.HasMarginals s r := by
  rw [margErr, add_eq_zero_iff_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)
    (sum_nonneg fun _ _ ↦ abs_nonneg _), sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _,
    sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _, hasMarginals_def, and_comm]
  simp [abs_eq_zero, sub_eq_zero]
/-- A matrix $P$ is a $\delta$-$(r, s)$-scaling of $Q$ if $P_{ji} = e^{x_i} Q_{ji} e^{y_j}$ and
$\|P^\top 1_N - r\|_1 + \|P 1_N - s\|_1 \le \delta$. -/
def IsDeltaScaling (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) (δ : ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) : Prop := (∃ x y : Fin N → ℝ, P = expScaling Q x y) ∧
  (∑ i : Fin N, |(∑ j : Fin N, P j i) - r i|) + (∑ j : Fin N, |(∑ i : Fin N, P j i) - s j|) ≤ δ
theorem isDeltaScaling_def (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) (δ : ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) : IsDeltaScaling Q r s δ P ↔
      (∃ x y : Fin N → ℝ, P = expScaling Q x y) ∧ (∑ i : Fin N, |(∑ j : Fin N, P j i) - r i|) +
        (∑ j : Fin N, |(∑ i : Fin N, P j i) - s j|) ≤ δ := by rfl
private lemma IsDeltaScaling.mono {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ} {δ δ' : ℝ}
    {P : Matrix (Fin N) (Fin N) ℝ} (h : IsDeltaScaling Q r s δ P) (hδ : δ ≤ δ') :
    IsDeltaScaling Q r s δ' P := ⟨h.1, h.2.trans hδ⟩
/-- A matrix $Q$ is scalable to marginals $(r, s)$ if there exists a $0$-$(r, s)$-scaling. -/
def IsScalable (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) : Prop :=
  ∃ P, IsDeltaScaling Q r s 0 P
/-- $Q$ is asymptotically scalable to $(r, s)$ if $\delta$-scalings exist for all $\delta > 0$. -/
def IsAsymptoticallyScalable (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ P, IsDeltaScaling Q r s δ P
/-- Every scalable matrix is asymptotically scalable. -/
theorem IsScalable.isAsymptoticallyScalable {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ} :
    IsScalable Q r s → IsAsymptoticallyScalable Q r s := fun ⟨P, hP⟩ _ hδ ↦ ⟨P, hP.mono hδ.le⟩
/-- $Q \ge 0$ is scalable to $(r, s)$ iff some $P \in \mathcal{T}(r, s)$ has $Q$'s zero pattern. -/
theorem isScalable_iff {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i, 0 ≤ Q j i) {r s : Fin N → ℝ} :
    IsScalable Q r s ↔ ∃ P ∈ transportPolytope r s, ∀ j i : Fin N, P j i = 0 ↔ Q j i = 0 := by
  have h1 : IsScalable Q r s ↔ ∃ (u v : Fin N → ℝ), (∀ j, 0 < u j) ∧ (∀ i, 0 < v i) ∧
      (∀ j, ∑ i, u j * Q j i * v i = s j) ∧ ∀ i, ∑ j, u j * Q j i * v i = r i := by
    refine ⟨fun ⟨_, ⟨x, y, rfl⟩, herr⟩ ↦ ?_, fun ⟨u, v, hu, hv, hs_eq, hr_eq⟩ ↦ ?_⟩
    · obtain ⟨hrow, hcol⟩ := (hasMarginals_def _ _ _).mp
        (margErr_eq_zero_iff.mp (le_antisymm herr (margErr_nonneg r s _)))
      exact ⟨fun j ↦ Real.exp (y j), fun i ↦ Real.exp (x i), fun _ ↦ Real.exp_pos _,
        fun _ ↦ Real.exp_pos _,
        fun j ↦ (sum_congr rfl fun i _ ↦ by simp [expScaling_apply]; ring).trans (hrow j),
        fun i ↦ (sum_congr rfl fun j _ ↦ by simp [expScaling_apply]; ring).trans (hcol i)⟩
    · let x : Fin N → ℝ := fun i ↦ Real.log (v i); let y : Fin N → ℝ := fun j ↦ Real.log (u j)
      refine ⟨expScaling Q x y, ⟨x, y, rfl⟩, le_of_eq (margErr_eq_zero_iff.mpr ?_)⟩
      have he (j i : Fin N) : expScaling Q x y j i = u j * Q j i * v i := by
        simp only [expScaling_apply, x, y, Real.exp_log (hv i), Real.exp_log (hu j)]; ring
      rw [hasMarginals_def]; simp_rw [he]; exact ⟨hs_eq, hr_eq⟩
  rw [h1, exists_sinkhorn_scaling_iff hQ]
  exact ⟨fun ⟨P, hP0, hPQ, hPm⟩ ↦ ⟨P, ⟨hP0, hPm⟩, hPQ⟩,
    fun ⟨P, ⟨hP0, hPm⟩, hPQ⟩ ↦ ⟨P, hP0, hPQ, hPm⟩⟩
/-- Extended Kullback–Leibler divergence $\mathrm{KL}(P \Vert Q) \in \mathbb{R} \cup \{\infty\}$. -/
noncomputable def erealRelEntropy (P Q : Matrix (Fin N) (Fin N) ℝ) : EReal := by
  classical exact if ∃ j i : Fin N, Q j i = 0 ∧ P j i ≠ 0 then ⊤ else (relEntropy P Q : EReal)
/-- `erealRelEntropy P Q < ⊤` holds iff the support of $P$ is contained in that of $Q$. -/
@[simp] theorem erealRelEntropy_lt_top_iff {P Q : Matrix (Fin N) (Fin N) ℝ} :
    erealRelEntropy P Q < ⊤ ↔ ∀ j i : Fin N, Q j i = 0 → P j i = 0 := by
  classical unfold erealRelEntropy; split_ifs with h
  · obtain ⟨j, i, hQ0, hP0⟩ := h; simp only [lt_self_iff_false, false_iff]
    exact fun hall ↦ hP0 (hall j i hQ0)
  · simp only [EReal.coe_lt_top, true_iff]; push Not at h; exact h
private lemma erealRelEntropy_eq_coe {P Q : Matrix (Fin N) (Fin N) ℝ}
    (hsupp : ∀ j i : Fin N, Q j i = 0 → P j i = 0) :
    erealRelEntropy P Q = (relEntropy P Q : EReal) := by
  classical unfold erealRelEntropy; split_ifs with h
  · obtain ⟨j, i, hQ0, hP0⟩ := h; exact absurd (hsupp j i hQ0) hP0
  · rfl
/-- Sub-polytope of `transportPolytope r s` of matrices supported within the support of $Q$. -/
def supportTransportPolytope (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) :
    Set (Matrix (Fin N) (Fin N) ℝ) := {P ∈ transportPolytope r s | ∀ j i, Q j i = 0 → P j i = 0}
@[simp] theorem mem_supportTransportPolytope {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    {P : Matrix (Fin N) (Fin N) ℝ} : P ∈ supportTransportPolytope Q r s ↔
      P ∈ transportPolytope r s ∧ ∀ j i : Fin N, Q j i = 0 → P j i = 0 := by rfl
private lemma isCompact_supportTransportPolytope (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) :
    IsCompact (supportTransportPolytope Q r s) := by
  have hcl : IsClosed {P : Matrix (Fin N) (Fin N) ℝ | ∀ j i : Fin N, Q j i = 0 → P j i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_setOf_nonneg_hasMarginals s r).inter_right hcl
private lemma convex_supportTransportPolytope (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) :
    Convex ℝ (supportTransportPolytope Q r s) :=
  fun _ hP _ hP' _ _ ha hb hab ↦ ⟨convex_setOf_nonneg_hasMarginals s r hP.1 hP'.1 ha hb hab,
    fun j i hQ0 ↦ by simp [hP.2 j i hQ0, hP'.2 j i hQ0]⟩
end MatrixScalingDefs

/-! ### Minimum-information projection and scaling limit uniqueness -/
section KLProjection
private lemma tendsto_inv_add_one : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (nhds (∑ i ∈ s, l i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simpa only [sum_insert ha] using
      (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
variable {N : ℕ}
private lemma relEntropy_smul_eq {M Q : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ j i : Fin N, 0 ≤ M j i)
    {c : ℝ} (hc : 0 < c) : relEntropy (c • M) Q =
      c * relEntropy M Q + c * Real.log c * ∑ j : Fin N, ∑ i : Fin N, M j i := by
  simp only [relEntropy_def, Matrix.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  rcases (hM j i).eq_or_lt with h0 | hpos; · simp [← h0]
  · rw [Real.log_mul hc.ne' hpos.ne']; ring
private lemma eq_zero_of_nonneg_sum_zero {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ j i, 0 ≤ M j i)
    (hsum : ∑ j : Fin N, ∑ i : Fin N, M j i = 0) : M = 0 := by
  ext j i; exact le_antisymm ((single_le_sum (fun i' _ ↦ hM j i') (mem_univ i)).trans
    ((single_le_sum (fun j' _ ↦ sum_nonneg fun i' _ ↦ hM j' i') (mem_univ j)).trans_eq hsum))
    (hM j i)
private lemma strictConvexOn_relEntropy_transportPolytope (Q : Matrix (Fin N) (Fin N) ℝ)
    (r s : Fin N → ℝ) : StrictConvexOn ℝ (transportPolytope r s) (relEntropy · Q) := by
  refine ⟨convex_setOf_nonneg_hasMarginals s r, fun P hP P' hP' hne a b ha hb hab ↦ ?_⟩
  obtain ⟨hP0, hPm⟩ := hP; obtain ⟨hP'0, hP'm⟩ := hP'; let V : ℝ := ∑ i : Fin N, r i
  have hsumP : ∑ j, ∑ i, P j i = V := hPm.sum_sum_eq.trans hPm.sum_eq
  have hsumP' : ∑ j, ∑ i, P' j i = V := hP'm.sum_sum_eq.trans hP'm.sum_eq
  rcases (hsumP ▸ sum_nonneg fun j _ ↦ sum_nonneg fun i _ ↦ hP0 j i : 0 ≤ V).eq_or_lt with hV0 | hVp
  · exact absurd ((eq_zero_of_nonneg_sum_zero hP0 (hsumP.trans hV0.symm)).trans
      (eq_zero_of_nonneg_sum_zero hP'0 (hsumP'.trans hV0.symm)).symm) hne
  · obtain rfl : a = 1 - b := by linarith
    have hVi : 0 < V⁻¹ := inv_pos.mpr hVp
    let P₁ := V⁻¹ • P; let P₂ := V⁻¹ • P'; let Pc := (1 - b) • P + b • P'
    have hstrong := relEntropy_strongConvexOn (P := P₁) (P' := P₂) Q
      (fun j i ↦ mul_nonneg hVi.le (hP0 j i)) (fun j i ↦ mul_nonneg hVi.le (hP'0 j i))
      (by simp [P₁, Matrix.smul_apply, ← mul_sum, hsumP, inv_mul_cancel₀ hVp.ne'])
      (by simp [P₂, Matrix.smul_apply, ← mul_sum, hsumP', inv_mul_cancel₀ hVp.ne']) hb (by linarith)
    obtain ⟨j₀, i₀, hji⟩ : ∃ j i, P j i ≠ P' j i := by
      by_contra h; push Not at h; exact hne (Matrix.ext h)
    have hji' : P₁ j₀ i₀ ≠ P₂ j₀ i₀ := fun h ↦
      hji (mul_left_cancel₀ hVi.ne' (by simpa [P₁, P₂] using h))
    have hl1_pos : 0 < l1Norm (P₁ - P₂) := (abs_pos.mpr (sub_ne_zero.mpr hji')).trans_le
      ((single_le_sum (f := fun i ↦ |(P₁ - P₂) j₀ i|) (fun _ _ ↦ abs_nonneg _)
        (mem_univ i₀)).trans (single_le_sum (f := fun j ↦ ∑ i, |(P₁ - P₂) j i|)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ j₀)))
    have hpos_lhs : 0 < ((1 - b) * b / 2) * l1Norm (P₁ - P₂) ^ 2 := by positivity
    have hPc0 (j i : Fin N) : 0 ≤ Pc j i :=
      add_nonneg (mul_nonneg ha.le (hP0 j i)) (mul_nonneg hb.le (hP'0 j i))
    have hsumPc : ∑ j, ∑ i, Pc j i = V := by
      simp [Pc, sum_add_distrib, ← mul_sum, hsumP, hsumP']; ring
    rw [show (1 - b) • P₁ + b • P₂ = V⁻¹ • Pc by ext j i; simp [P₁, P₂, Pc, smul_eq_mul]; ring,
      relEntropy_smul_eq hP0 hVi, relEntropy_smul_eq hP'0 hVi, relEntropy_smul_eq hPc0 hVi,
      hsumP, hsumP', hsumPc] at hstrong
    have hd := pos_of_mul_pos_right (by linarith :
      0 < V⁻¹ * ((1 - b) * P.relEntropy Q + b * P'.relEntropy Q - Pc.relEntropy Q)) hVi.le
    dsimp [Pc] at hd; simp only [smul_eq_mul]; linarith
private lemma strictConvexOn_relEntropy_supportTransportPolytope (Q : Matrix (Fin N) (Fin N) ℝ)
    (r s : Fin N → ℝ) : StrictConvexOn ℝ (supportTransportPolytope Q r s) (relEntropy · Q) :=
  (strictConvexOn_relEntropy_transportPolytope Q r s).subset (fun _ h ↦ h.1)
    (convex_supportTransportPolytope Q r s)
/-- Unique minimizer $P_\star$ of $\mathrm{KL}(P \Vert Q)$ on `supportTransportPolytope Q r s`. -/
noncomputable def klProjection (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Classical.epsilon fun P ↦ P ∈ supportTransportPolytope Q r s ∧
  IsMinOn (relEntropy · Q) (supportTransportPolytope Q r s) P
private lemma exists_klProjection {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    (hfeas : (supportTransportPolytope Q r s).Nonempty) : ∃ P, P ∈ supportTransportPolytope Q r s ∧
      IsMinOn (relEntropy · Q) (supportTransportPolytope Q r s) P :=
  (isCompact_supportTransportPolytope Q r s).exists_isMinOn hfeas
    (continuous_relEntropy Q).continuousOn
/-- When feasible, `klProjection Q r s` belongs to `supportTransportPolytope Q r s`. -/
theorem klProjection_mem_supportTransportPolytope {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    (hfeas : (supportTransportPolytope Q r s).Nonempty) :
    klProjection Q r s ∈ supportTransportPolytope Q r s :=
  (Classical.epsilon_spec (exists_klProjection hfeas)).1
/-- When feasible, `klProjection Q r s` minimizes `Matrix.relEntropy · Q` on support polytope. -/
theorem isMinOn_klProjection {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    (hfeas : (supportTransportPolytope Q r s).Nonempty) :
    IsMinOn (relEntropy · Q) (supportTransportPolytope Q r s) (klProjection Q r s) :=
  (Classical.epsilon_spec (exists_klProjection hfeas)).2
/-- Uniqueness of `klProjection Q r s` on `supportTransportPolytope Q r s`. -/
theorem eq_klProjection_of_isMinOn_support {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ supportTransportPolytope Q r s)
    (hmin : IsMinOn (relEntropy · Q) (supportTransportPolytope Q r s) P) :
    P = klProjection Q r s := by
  have hfeas : (supportTransportPolytope Q r s).Nonempty := ⟨P, hP⟩
  by_contra hne; have hPs := klProjection_mem_supportTransportPolytope hfeas
  have hstrict := (strictConvexOn_relEntropy_supportTransportPolytope Q r s).2 hP hPs hne
    (half_pos zero_lt_one) (half_pos zero_lt_one) (add_halves 1)
  have hle1 := isMinOn_iff.mp hmin _
    (convex_supportTransportPolytope Q r s hP hPs (by positivity) (by positivity) (add_halves 1))
  simp only [smul_eq_mul] at hstrict; linarith [isMinOn_iff.mp (isMinOn_klProjection hfeas) P hP]
/-- When feasible, `klProjection Q r s` minimizes `erealRelEntropy · Q` on `transportPolytope`. -/
theorem isMinOn_erealRelEntropy_klProjection {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    (hfeas : (supportTransportPolytope Q r s).Nonempty) :
    IsMinOn (erealRelEntropy · Q) (transportPolytope r s) (klProjection Q r s) := by
  rw [isMinOn_iff]; intro P hP; have hPs := klProjection_mem_supportTransportPolytope hfeas
  rw [erealRelEntropy_eq_coe hPs.2]; by_cases hsupp : ∀ j i : Fin N, Q j i = 0 → P j i = 0
  · rw [erealRelEntropy_eq_coe hsupp, EReal.coe_le_coe_iff]
    exact isMinOn_iff.mp (isMinOn_klProjection hfeas) P ⟨hP, hsupp⟩
  · rw [not_lt_top_iff.mp (mt erealRelEntropy_lt_top_iff.mp hsupp)]; exact le_top
/-- Uniqueness of `klProjection Q r s` for `erealRelEntropy · Q` on `transportPolytope r s`. -/
theorem eq_klProjection_of_isMinOn_erealRelEntropy {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    (hfeas : (supportTransportPolytope Q r s).Nonempty) {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ transportPolytope r s)
    (hmin : IsMinOn (erealRelEntropy · Q) (transportPolytope r s) P) : P = klProjection Q r s := by
  have hPs := klProjection_mem_supportTransportPolytope hfeas
  have hsupp := erealRelEntropy_lt_top_iff.mp
    ((isMinOn_iff.mp hmin _ hPs.1).trans_lt (erealRelEntropy_lt_top_iff.mpr hPs.2))
  refine eq_klProjection_of_isMinOn_support ⟨hP, hsupp⟩ (isMinOn_iff.mpr fun R hR ↦ ?_)
  have hle_R := isMinOn_iff.mp hmin R hR.1
  rwa [erealRelEntropy_eq_coe hsupp, erealRelEntropy_eq_coe hR.2, EReal.coe_le_coe_iff] at hle_R
/-- `klProjection Q r s` is the unique minimizer of `erealRelEntropy · Q` on `transportPolytope`. -/
theorem existsUnique_isMinOn_erealRelEntropy {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    (hfeas : (supportTransportPolytope Q r s).Nonempty) :
    ∃! P, P ∈ transportPolytope r s ∧ IsMinOn (erealRelEntropy · Q) (transportPolytope r s) P :=
  ⟨klProjection Q r s, ⟨(klProjection_mem_supportTransportPolytope hfeas).1,
    isMinOn_erealRelEntropy_klProjection hfeas⟩,
    fun _ hP ↦ eq_klProjection_of_isMinOn_erealRelEntropy hfeas hP.1 hP.2⟩
private lemma exists_matrix_subseq {P : ℕ → Matrix (Fin N) (Fin N) ℝ} {B : ℝ}
    (hnn : ∀ k j i, 0 ≤ P k j i) (hle : ∀ k j i, P k j i ≤ B) :
    ∃ (L : Matrix (Fin N) (Fin N) ℝ) (ψ : ℕ → ℕ),
      (∀ j i, 0 ≤ L j i) ∧ StrictMono ψ ∧ Tendsto (fun m ↦ P (ψ m)) atTop (nhds L) := by
  obtain ⟨L_fn, -, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin N × Fin N ↦ isCompact_Icc (a := (0 : ℝ)) (b := B)).tendsto_subseq
      fun k e _ ↦ ⟨hnn k e.1 e.2, hle k e.1 e.2⟩
  have hentry (j i : Fin N) : Tendsto (fun m ↦ P (ψ m) j i) atTop (nhds (L_fn (j, i))) :=
    (continuous_apply (j, i)).continuousAt.tendsto.comp hψ_lim
  exact ⟨Matrix.of fun j i ↦ L_fn (j, i), ψ,
    fun j i ↦ ge_of_tendsto' (hentry j i) fun m ↦ hnn (ψ m) j i, hψ_mono,
    tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr (hentry j)⟩
private lemma tendsto_of_subseq_eq {P : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {P_star : Matrix (Fin N) (Fin N) ℝ} {B : ℝ} (hnn : ∀ k j i, 0 ≤ P k j i)
    (hle : ∀ k j i, P k j i ≤ B)
    (huniq : ∀ (L : Matrix (Fin N) (Fin N) ℝ) (φ : ℕ → ℕ), (∀ j i, 0 ≤ L j i) →
      Tendsto φ atTop atTop → Tendsto (fun m ↦ P (φ m)) atTop (nhds L) → L = P_star) :
    Tendsto P atTop (nhds P_star) := by
  rw [tendsto_atTop_nhds]; intro U_open hPU hopen; by_contra hnot; push Not at hnot
  choose ψ hψ_ge hψ_not using hnot; obtain ⟨L, τ, hL_nn, hτ_mono, hL_lim⟩ :=
    exists_matrix_subseq (fun k ↦ hnn (ψ k)) (fun k ↦ hle (ψ k))
  have hL_eq := huniq L (fun m ↦ ψ (τ m)) hL_nn
    ((tendsto_atTop_mono hψ_ge tendsto_id).comp hτ_mono.tendsto_atTop) hL_lim
  obtain ⟨m₀, hm₀⟩ := tendsto_atTop_nhds.mp (hL_eq ▸ hL_lim) U_open hPU hopen
  exact hψ_not (τ m₀) (hm₀ m₀ le_rfl)
private lemma deltaScaling_mem_of_tendsto {Q : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    {δ : ℕ → ℝ} {P : ℕ → Matrix (Fin N) (Fin N) ℝ} (hδ : Tendsto δ atTop (nhds 0))
    (hscale : ∀ k : ℕ, IsDeltaScaling Q r s (δ k) (P k)) {L : Matrix (Fin N) (Fin N) ℝ}
    (hL_nn : ∀ j i, 0 ≤ L j i) (hL_lim : Tendsto P atTop (nhds L)) :
    L ∈ supportTransportPolytope Q r s := by
  have hmarg_cont : Continuous (margErr r s) := by unfold margErr; fun_prop
  have hm0 : margErr r s L = 0 := le_antisymm
    (le_of_tendsto_of_tendsto (hmarg_cont.continuousAt.tendsto.comp hL_lim) hδ
      (Eventually.of_forall fun k ↦ (hscale k).2)) (margErr_nonneg r s L)
  refine ⟨⟨hL_nn, margErr_eq_zero_iff.mp hm0⟩, fun j i hQ0 ↦ ?_⟩
  have hzero (k : ℕ) : P k j i = 0 := by
    obtain ⟨x, y, hxy⟩ := (hscale k).1; exact hxy ▸ (expScaling_eq_zero_iff Q x y j i).mpr hQ0
  exact tendsto_nhds_unique ((funext hzero : (fun k ↦ P k j i) = fun _ ↦ 0) ▸
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL_lim j) i)) tendsto_const_nhds
private lemma deltaScaling_entry_le {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i, 0 ≤ Q j i)
    {r s : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℝ} (hscale : IsDeltaScaling Q r s 1 P)
    (j i : Fin N) : P j i ≤ (∑ i' : Fin N, |r i'|) + 1 := by
  obtain ⟨x, y, hxy⟩ := hscale.1
  have hP_nn (j' i' : Fin N) : 0 ≤ P j' i' := hxy ▸ expScaling_nonneg hQ x y j' i'
  have htri : ∑ i', ∑ j', P j' i' ≤ (∑ i', |r i'|) + ∑ i', |(∑ j', P j' i') - r i'| := by
    rw [← sum_add_distrib]; exact sum_le_sum fun i' _ ↦ by
      linarith [le_abs_self (r i'), le_abs_self ((∑ j' : Fin N, P j' i') - r i')]
  exact ((single_le_sum (fun j' _ ↦ hP_nn j' i) (mem_univ j)).trans
    (single_le_sum (fun i' _ ↦ sum_nonneg fun j' _ ↦ hP_nn j' i') (mem_univ i))).trans
    (by linarith [hscale.2,
      sum_nonneg fun j' (_ : j' ∈ univ) ↦ abs_nonneg ((∑ i', P j' i') - s j')])
private lemma nonempty_supportTransportPolytope_of_isAsymptoticallyScalable
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i : Fin N, 0 ≤ Q j i) {r s : Fin N → ℝ}
    (hasymp : IsAsymptoticallyScalable Q r s) : (supportTransportPolytope Q r s).Nonempty := by
  choose P hP using fun k : ℕ ↦ hasymp ((k + 1 : ℝ)⁻¹) (by positivity)
  obtain ⟨L, ψ, hL_nn, hψ_mono, hψ_lim⟩ := exists_matrix_subseq
    (fun k j i ↦ by obtain ⟨x, y, hxy⟩ := (hP k).1; exact hxy ▸ expScaling_nonneg hQ x y j i)
    fun k ↦ deltaScaling_entry_le hQ
      ((hP k).mono (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  exact ⟨L, deltaScaling_mem_of_tendsto (tendsto_inv_add_one.comp hψ_mono.tendsto_atTop)
    (fun m ↦ hP (ψ m)) hL_nn hψ_lim⟩
private noncomputable def bregmanKL (A B : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ j : Fin N, ∑ i : Fin N, (A j i * Real.log (A j i) - A j i * Real.log (B j i) - A j i + B j i)
private lemma bregmanKL_nonneg {A B : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ j i : Fin N, 0 ≤ A j i)
    (hB : ∀ j i : Fin N, 0 ≤ B j i) (hsupp : ∀ j i : Fin N, B j i = 0 → A j i = 0) :
    0 ≤ bregmanKL A B := by
  refine sum_nonneg fun j _ ↦ sum_nonneg fun i _ ↦ ?_
  rcases (hB j i).eq_or_lt with hB0 | hBpos; · simp [← hB0, hsupp j i hB0.symm]
  · linarith [TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hBpos (hA j i),
      sq_nonneg (Real.sqrt (A j i) - Real.sqrt (B j i))]
private lemma bregmanKL_expScaling_sub {Q L M : Matrix (Fin N) (Fin N) ℝ} {r s : Fin N → ℝ}
    (hL : L ∈ supportTransportPolytope Q r s) (hM : M ∈ supportTransportPolytope Q r s)
    (x y : Fin N → ℝ) : bregmanKL L (expScaling Q x y) - bregmanKL M (expScaling Q x y) =
      relEntropy L Q - relEntropy M Q := by
  have hexpand {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ supportTransportPolytope Q r s) :
      bregmanKL A (expScaling Q x y) = relEntropy A Q - (∑ j, s j * y j + ∑ i, r i * x i) -
        ∑ j, s j + ∑ j, ∑ i, expScaling Q x y j i := by
    obtain ⟨⟨_, hAm⟩, hAs⟩ := hA
    have hlog (j i : Fin N) : A j i * Real.log (expScaling Q x y j i) =
        A j i * Real.log (Q j i) + A j i * (y j + x i) := by
      by_cases hQ0 : Q j i = 0; · simp [hAs j i hQ0]
      · simp only [expScaling_apply]
        rw [Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' hQ0) (Real.exp_pos _).ne',
          Real.log_mul (Real.exp_pos _).ne' hQ0, Real.log_exp, Real.log_exp]; ring
    simp only [bregmanKL, relEntropy_def, hlog]
    simp_rw [show ∀ j i, A j i * Real.log (A j i) - (A j i * Real.log (Q j i) +
        A j i * (y j + x i)) - A j i + expScaling Q x y j i =
        (A j i * Real.log (A j i) - A j i * Real.log (Q j i)) - A j i * (y j + x i) -
        A j i + expScaling Q x y j i by intros; ring,
      sum_add_distrib, sum_sub_distrib, hAm.sum_sum_mul_add y x, hAm.sum_sum_eq]
  rw [hexpand hL, hexpand hM]; ring
private lemma tendsto_bregmanKL_self {L : Matrix (Fin N) (Fin N) ℝ} (hL : ∀ j i : Fin N, 0 ≤ L j i)
    {B : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hlim : ∀ j i : Fin N, Tendsto (fun m ↦ B m j i) atTop (nhds (L j i))) :
    Tendsto (fun m ↦ bregmanKL L (B m)) atTop (nhds 0) := by
  rw [show (0 : ℝ) = ∑ _ : Fin N, ∑ _ : Fin N, (0 : ℝ) by simp]
  refine tendsto_sum_finset univ fun j _ ↦ tendsto_sum_finset univ fun i _ ↦ ?_
  rcases (hL j i).eq_or_lt with hL0 | hLpos; · simpa [← hL0] using hlim j i
  · have hlog := (Real.continuousAt_log hLpos.ne').tendsto.comp (hlim j i)
    simpa [sub_self] using (((tendsto_const_nhds (x := L j i * Real.log (L j i))).sub
      ((tendsto_const_nhds (x := L j i)).mul hlog)).sub
      (tendsto_const_nhds (x := L j i))).add (hlim j i)
/-- Any $\delta_k$-scalings of $Q \ge 0$ with $\delta_k \to 0$ converge to `klProjection Q r s`. -/
theorem tendsto_of_isDeltaScaling {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i : Fin N, 0 ≤ Q j i)
    {r s : Fin N → ℝ} {δ : ℕ → ℝ} {P : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hδ : Tendsto δ atTop (nhds 0)) (hscale : ∀ k : ℕ, IsDeltaScaling Q r s (δ k) (P k)) :
    Tendsto P atTop (nhds (klProjection Q r s)) := by
  have hasymp : IsAsymptoticallyScalable Q r s := fun ε hε ↦ by
    obtain ⟨k, hk⟩ := (hδ.eventually (gt_mem_nhds hε)).exists; exact ⟨P k, (hscale k).mono hk.le⟩
  have hfeas := nonempty_supportTransportPolytope_of_isAsymptoticallyScalable hQ hasymp
  let P_star := klProjection Q r s; have hPs := klProjection_mem_supportTransportPolytope hfeas
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds zero_lt_one))
  refine (tendsto_add_atTop_iff_nat K₀).mp (tendsto_of_subseq_eq (fun k j i ↦ by
      obtain ⟨x, y, hxy⟩ := (hscale (k + K₀)).1; exact hxy ▸ expScaling_nonneg hQ x y j i)
    (fun k ↦ deltaScaling_entry_le hQ ((hscale (k + K₀)).mono (hK₀ (k + K₀) (by omega)).le))
    fun L φ hL_nn hφ_top hL_lim ↦ ?_)
  have hL_mem := deltaScaling_mem_of_tendsto (((tendsto_add_atTop_iff_nat K₀).mpr hδ).comp hφ_top)
    (fun m ↦ hscale (φ m + K₀)) hL_nn hL_lim
  have hle_breg (m : ℕ) : relEntropy L Q - relEntropy P_star Q ≤ bregmanKL L (P (φ m + K₀)) := by
    obtain ⟨x, y, hxy⟩ := (hscale (φ m + K₀)).1
    rw [hxy, ← bregmanKL_expScaling_sub hL_mem hPs x y]
    linarith [bregmanKL_nonneg hPs.1.1 (expScaling_nonneg hQ x y) fun j i h0 ↦
      hPs.2 j i ((expScaling_eq_zero_iff Q x y j i).mp h0)]
  have hle_zero := ge_of_tendsto' (tendsto_bregmanKL_self hL_nn fun j i ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL_lim j) i) hle_breg
  exact eq_klProjection_of_isMinOn_support hL_mem (isMinOn_iff.mpr fun R hR ↦ by
    dsimp [P_star] at hle_zero; linarith [isMinOn_iff.mp (isMinOn_klProjection hfeas) R hR])
end KLProjection

/-! ### Sinkhorn iteration and asymptotic scalability characterization -/
section SinkhornAlgorithm
/-- One Sinkhorn column-normalization step scaling columns to `r` (with `x / 0 = 0`). -/
noncomputable def sinkhornColStep {m n : Type*} [Fintype m] (r : n → ℝ) (X : Matrix m n ℝ) :
    Matrix m n ℝ := Matrix.of fun j i ↦ X j i * (r i / ∑ k : m, X k i)
@[simp] theorem sinkhornColStep_apply {m n : Type*} [Fintype m]
    (r : n → ℝ) (X : Matrix m n ℝ) (j : m) (i : n) :
    sinkhornColStep r X j i = X j i * (r i / ∑ k : m, X k i) := by rfl
/-- One Sinkhorn row-normalization step scaling rows to `s` (with `x / 0 = 0`). -/
noncomputable def sinkhornRowStep {m n : Type*} [Fintype n] (s : m → ℝ) (X : Matrix m n ℝ) :
    Matrix m n ℝ := Matrix.of fun j i ↦ X j i * (s j / ∑ k : n, X j k)
@[simp] theorem sinkhornRowStep_apply {m n : Type*} [Fintype n]
    (s : m → ℝ) (X : Matrix m n ℝ) (j : m) (i : n) :
    sinkhornRowStep s X j i = X j i * (s j / ∑ k : n, X j k) := by rfl
/-- Alternating Sinkhorn iterates from $Q$, normalizing columns at odd and rows at even steps. -/
noncomputable def sinkhornMatIter {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => Q
  | t + 1 => if Even t then sinkhornColStep r (sinkhornMatIter Q r s t)
    else sinkhornRowStep s (sinkhornMatIter Q r s t)
@[simp] theorem sinkhornMatIter_zero {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) :
    sinkhornMatIter Q r s 0 = Q := by rfl
@[simp] theorem sinkhornMatIter_two_mul_add_one {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (r s : Fin N → ℝ) (t : ℕ) : sinkhornMatIter Q r s (2 * t + 1) =
      sinkhornColStep r (sinkhornMatIter Q r s (2 * t)) := by simp [sinkhornMatIter]
@[simp] theorem sinkhornMatIter_two_mul_add_two {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (r s : Fin N → ℝ) (t : ℕ) : sinkhornMatIter Q r s (2 * t + 2) =
      sinkhornRowStep s (sinkhornMatIter Q r s (2 * t + 1)) := by
  simp [sinkhornMatIter, Nat.not_even_two_mul_add_one t]
private lemma exists_pos_of_sum_pos {n : ℕ} {f : Fin n → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hs : 0 < ∑ k, f k) : ∃ k, 0 < f k := by
  by_contra h; push Not at h; linarith [sum_eq_zero (s := univ) fun k _ ↦ le_antisymm (h k) (hf k)]
private lemma tendsto_of_sq_sub_tendsto_zero {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun k ↦ (f k - l) ^ 2) atTop (nhds 0)) : Tendsto f atTop (nhds l) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa [Real.sqrt_sq_eq_abs] using (squeeze_zero (fun _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) h).sqrt
private lemma sum_abs_sub_sq_le_four_mul_kl {n : ℕ} {a b : Fin n → ℝ} {V : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, b i = 0 → a i = 0)
    (hsa : ∑ i, a i = V) (hsb : ∑ i, b i = V) :
    (∑ i, |a i - b i|) ^ 2 ≤ 4 * V * ∑ i, (a i * Real.log (a i) - a i * Real.log (b i)) := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ
    (fun i ↦ |Real.sqrt (a i) - Real.sqrt (b i)|) (fun i ↦ Real.sqrt (a i) + Real.sqrt (b i))
  have hprod : ∑ i, |Real.sqrt (a i) - Real.sqrt (b i)| * (Real.sqrt (a i) + Real.sqrt (b i)) =
      ∑ i, |a i - b i| := sum_congr rfl fun i _ ↦ by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
    congr 1; nlinarith [Real.sq_sqrt (ha i), Real.sq_sqrt (hb i)]
  have hsq1 : ∑ i, |Real.sqrt (a i) - Real.sqrt (b i)| ^ 2 ≤
      ∑ i, (a i * Real.log (a i) - a i * Real.log (b i)) := by
    rw [← show ∑ i, (a i * Real.log (a i) - a i * Real.log (b i) - (a i - b i)) =
        ∑ i, (a i * Real.log (a i) - a i * Real.log (b i)) by simp [sum_sub_distrib, hsa, hsb]]
    refine sum_le_sum fun i _ ↦ ?_; rw [sq_abs]
    rcases (hb i).eq_or_lt with hbi0 | hbip; · simp [← hbi0, hab i hbi0.symm]
    · linarith [TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hbip (ha i)]
  have hsq2 : ∑ i, (Real.sqrt (a i) + Real.sqrt (b i)) ^ 2 ≤ 4 * V :=
    (sum_le_sum fun i _ ↦ by
      nlinarith [sq_nonneg (Real.sqrt (a i) - Real.sqrt (b i)), Real.sq_sqrt (ha i),
        Real.sq_sqrt (hb i)] : ∑ i, _ ≤ ∑ i, (2 * a i + 2 * b i)).trans_eq
      (by simp [sum_add_distrib, ← mul_sum, hsa, hsb]; ring)
  rw [hprod] at hcs
  nlinarith [sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg |Real.sqrt (a i) - Real.sqrt (b i)|,
    (hsa ▸ sum_nonneg fun i _ ↦ ha i : 0 ≤ V)]
variable {N : ℕ}
private lemma colStep_lyapunov_bound_general {P₀ X : Matrix (Fin N) (Fin N) ℝ} {r : Fin N → ℝ}
    {V : ℝ} (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = V) (hP₀_nn : ∀ j i, 0 ≤ P₀ j i)
    (hP₀_col : ∀ i, ∑ j, P₀ j i = r i) (hX_nn : ∀ j i, 0 ≤ X j i)
    (hX_pos : ∀ j i, 0 < P₀ j i → 0 < X j i) (hX_mass : ∑ j, ∑ i, X j i = V) :
    (∑ i, |r i - ∑ k, X k i|) ^ 2 ≤
      4 * V * (P₀.relEntropy X - P₀.relEntropy (sinkhornColStep r X)) := by
  have hdrop : P₀.relEntropy X - P₀.relEntropy (sinkhornColStep r X) =
      ∑ i, (r i * Real.log (r i) - r i * Real.log (∑ k, X k i)) := by
    simp only [Matrix.relEntropy_def, ← sum_sub_distrib]; rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases (hr_nn i).eq_or_lt with hri0 | hripos
    · have hP0 (j : Fin N) : P₀ j i = 0 := le_antisymm
        (by linarith [hP₀_col i, single_le_sum (fun j' _ ↦ hP₀_nn j' i) (mem_univ j)]) (hP₀_nn j i)
      simp [hP0, ← hri0]
    · rw [sum_congr rfl fun j _ ↦ show (P₀ j i * Real.log (P₀ j i) - P₀ j i * Real.log (X j i)) -
          (P₀ j i * Real.log (P₀ j i) - P₀ j i * Real.log (sinkhornColStep r X j i)) =
          P₀ j i * (Real.log (r i) - Real.log (∑ k, X k i)) by
        rcases (hP₀_nn j i).eq_or_lt with hPj0 | hPjpos; · simp [← hPj0]
        · have hXpos := hX_pos j i hPjpos
          have hcpos := lt_of_lt_of_le hXpos (single_le_sum (fun k _ ↦ hX_nn k i) (mem_univ j))
          simp only [sinkhornColStep_apply]
          rw [Real.log_mul hXpos.ne' (div_ne_zero hripos.ne' hcpos.ne'),
            Real.log_div hripos.ne' hcpos.ne']; ring, ← sum_mul, hP₀_col i]; ring
  rw [hdrop]; exact sum_abs_sub_sq_le_four_mul_kl hr_nn (fun i ↦ sum_nonneg fun k _ ↦ hX_nn k i)
    (fun i hc0 ↦ le_antisymm (not_lt.mp fun hri ↦ by
      obtain ⟨j₀, hj₀⟩ := exists_pos_of_sum_pos (fun j' ↦ hP₀_nn j' i) (hP₀_col i ▸ hri)
      linarith [hX_pos j₀ i hj₀, single_le_sum (fun k _ ↦ hX_nn k i) (mem_univ j₀)]) (hr_nn i))
    hr_sum ((sum_comm (s := univ) (t := univ) (f := fun i k ↦ X k i)).trans hX_mass)
private lemma rowStep_lyapunov_bound_general {P₀ X : Matrix (Fin N) (Fin N) ℝ} {s : Fin N → ℝ}
    {V : ℝ} (hs_nn : ∀ j, 0 ≤ s j) (hs_sum : ∑ j, s j = V) (hP₀_nn : ∀ j i, 0 ≤ P₀ j i)
    (hP₀_row : ∀ j, ∑ i, P₀ j i = s j) (hX_nn : ∀ j i, 0 ≤ X j i)
    (hX_pos : ∀ j i, 0 < P₀ j i → 0 < X j i) (hX_mass : ∑ j, ∑ i, X j i = V) :
    (∑ j, |s j - ∑ k, X j k|) ^ 2 ≤
      4 * V * (P₀.relEntropy X - P₀.relEntropy (sinkhornRowStep s X)) := by
  have hrel_t (M : Matrix (Fin N) (Fin N) ℝ) : P₀ᵀ.relEntropy Mᵀ = P₀.relEntropy M := by
    simp only [relEntropy_def, transpose_apply]; exact sum_comm
  rw [← hrel_t X, ← hrel_t (sinkhornRowStep s X),
    show (sinkhornRowStep s X)ᵀ = sinkhornColStep s Xᵀ by ext i j; rfl]
  exact colStep_lyapunov_bound_general hs_nn hs_sum (fun i j ↦ hP₀_nn j i) hP₀_row
    (fun i j ↦ hX_nn j i) (fun i j h ↦ hX_pos j i h)
    ((sum_comm (s := univ) (t := univ) (f := fun i j ↦ X j i)).trans hX_mass)
private lemma sinkhornMatIter_nonneg {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i, 0 ≤ Q j i)
    {r s : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j) :
    ∀ (t : ℕ) (j i : Fin N), 0 ≤ sinkhornMatIter Q r s t j i
  | 0, j, i => hQ j i
  | t + 1, j, i => by
    have hih := sinkhornMatIter_nonneg hQ hr hs t; dsimp [sinkhornMatIter]; split_ifs
    · exact mul_nonneg (hih j i) (div_nonneg (hr i) (sum_nonneg fun k _ ↦ hih k i))
    · exact mul_nonneg (hih j i) (div_nonneg (hs j) (sum_nonneg fun k _ ↦ hih j k))
private lemma sinkhornMatIter_pos_of_support {Q P₀ : Matrix (Fin N) (Fin N) ℝ}
    (hQ : ∀ j i, 0 ≤ Q j i) {r s : Fin N → ℝ} (hP₀ : P₀ ∈ supportTransportPolytope Q r s) :
    ∀ (t : ℕ) {j i : Fin N}, 0 < P₀ j i → 0 < sinkhornMatIter Q r s t j i
  | 0, _, _, hP => (hQ _ _).lt_of_ne' fun h0 ↦ hP.ne' (hP₀.2 _ _ h0)
  | t + 1, j, i, hP => by
    have hP₀' := hP₀; obtain ⟨⟨hP₀_nn, hPm⟩, _⟩ := hP₀'
    obtain ⟨hrow, hcol⟩ := (hasMarginals_def _ _ _).mp hPm
    have hih := sinkhornMatIter_pos_of_support hQ hP₀ t hP
    have hnn := sinkhornMatIter_nonneg hQ (fun i' ↦ hcol i' ▸ sum_nonneg fun j' _ ↦ hP₀_nn j' i')
      (fun j' ↦ hrow j' ▸ sum_nonneg fun i' _ ↦ hP₀_nn j' i') t
    dsimp [sinkhornMatIter]; split_ifs
    · exact mul_pos hih (div_pos (lt_of_lt_of_le hP (hPm.apply_le hP₀_nn j i).2)
        (lt_of_lt_of_le hih (single_le_sum (fun k _ ↦ hnn k i) (mem_univ j))))
    · exact mul_pos hih (div_pos (lt_of_lt_of_le hP (hPm.apply_le hP₀_nn j i).1)
        (lt_of_lt_of_le hih (single_le_sum (fun k _ ↦ hnn j k) (mem_univ i))))
private lemma sinkhornMatIter_factors {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i, 0 ≤ Q j i)
    {r s : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j) :
    ∀ t : ℕ, ∃ u v : Fin N → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ v i) ∧
      ∀ j i : Fin N, sinkhornMatIter Q r s t j i = u j * Q j i * v i
  | 0 => ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ _ ↦ by simp⟩
  | t + 1 => by
    have hnn := sinkhornMatIter_nonneg hQ hr hs t
    obtain ⟨u, v, hu, hv, ih⟩ := sinkhornMatIter_factors hQ hr hs t; dsimp [sinkhornMatIter]
    split_ifs
    · exact ⟨u, fun i ↦ v i * (r i / ∑ k, sinkhornMatIter Q r s t k i), hu,
        fun i ↦ mul_nonneg (hv i) (div_nonneg (hr i) (sum_nonneg fun k _ ↦ hnn k i)),
        fun j i ↦ by simp only [sinkhornColStep_apply, ih j i]; ring⟩
    · exact ⟨fun j ↦ u j * (s j / ∑ k, sinkhornMatIter Q r s t j k), v,
        fun j ↦ mul_nonneg (hu j) (div_nonneg (hs j) (sum_nonneg fun k _ ↦ hnn j k)), hv,
        fun j i ↦ by simp only [sinkhornRowStep_apply, ih j i]; ring⟩
private lemma exists_expScaling_approx {Q M : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i, 0 ≤ Q j i)
    {u v : Fin N → ℝ} (hu : ∀ j, 0 ≤ u j) (hv : ∀ i, 0 ≤ v i)
    (hM : ∀ j i : Fin N, M j i = u j * Q j i * v i) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : Fin N → ℝ, l1Norm (expScaling Q x y - M) ≤ ε := by
  let C : ℝ := 2 + (∑ j : Fin N, u j) + ∑ i : Fin N, v i
  let S : ℝ := 1 + ∑ j : Fin N, ∑ i : Fin N, Q j i
  have hC_pos : 0 < C := by
    dsimp [C]; linarith [sum_nonneg fun j (_ : j ∈ univ) ↦ hu j,
      sum_nonneg fun i (_ : i ∈ univ) ↦ hv i]
  have hS_pos : 0 < S :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hQ _ _)
  let η : ℝ := min 1 (ε / (S * C))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos hS_pos hC_pos))
  refine ⟨fun i ↦ Real.log (v i + η), fun j ↦ Real.log (u j + η), ?_⟩
  have hcell (j i : Fin N) : |(expScaling Q (fun i ↦ Real.log (v i + η))
      (fun j ↦ Real.log (u j + η)) - M) j i| ≤ η * C * Q j i := by
    simp only [Matrix.sub_apply, expScaling_apply, Real.exp_log
      (add_pos_of_nonneg_of_pos (hv i) hη_pos), Real.exp_log
      (add_pos_of_nonneg_of_pos (hu j) hη_pos), hM j i]
    rw [show (v i + η) * Q j i * (u j + η) - u j * Q j i * v i = η * (u j + v i + η) * Q j i by
        ring, abs_of_nonneg (mul_nonneg (mul_nonneg hη_pos.le (by linarith [hu j, hv i])) (hQ j i))]
    have hsum_le : u j + v i + η ≤ C := by
      dsimp [C]; linarith [single_le_sum (fun j' _ ↦ hu j') (mem_univ j),
        single_le_sum (fun i' _ ↦ hv i') (mem_univ i), min_le_left 1 (ε / (S * C))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hη_pos.le) (hQ j i)
  calc l1Norm _ ≤ ∑ j : Fin N, ∑ i : Fin N, η * C * Q j i :=
        sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ hcell j i
    _ = η * C * ∑ j : Fin N, ∑ i : Fin N, Q j i := by simp_rw [← mul_sum]
    _ ≤ (ε / (S * C)) * C * S := mul_le_mul
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le) (by dsimp [S]; linarith)
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hQ _ _) (by positivity)
    _ = ε := by field_simp [hS_pos.ne', hC_pos.ne']
private lemma margErr_le_add_two_l1Norm (P M : Matrix (Fin N) (Fin N) ℝ) (r s : Fin N → ℝ) :
    margErr r s P ≤ margErr r s M + 2 * l1Norm (P - M) := by
  have hrow {A B : Matrix (Fin N) (Fin N) ℝ} (w : Fin N → ℝ) :
      ∑ j, |(∑ i, A j i) - w j| ≤ (∑ j, |(∑ i, B j i) - w j|) + l1Norm (A - B) := by
    rw [l1Norm_def, ← sum_add_distrib]; refine sum_le_sum fun j _ ↦ ?_; simp only [Matrix.sub_apply]
    rw [show (∑ i, A j i) - w j = ((∑ i, B j i) - w j) + ∑ i, (A j i - B j i) by
      rw [sum_sub_distrib]; ring]
    exact (abs_add_le _ _).trans (add_le_add_right (abs_sum_le_sum_abs _ _) _)
  have hcol : ∑ i, |(∑ j, P j i) - r i| ≤ (∑ i, |(∑ j, M j i) - r i|) + l1Norm (P - M) := by
    simpa only [transpose_apply, show l1Norm (Pᵀ - Mᵀ) = l1Norm (P - M) from sum_comm] using
      hrow (A := Pᵀ) (B := Mᵀ) r
  have hrow' := hrow (A := P) (B := M) s; rw [margErr, margErr]; linarith
private lemma sinkhornMatIter_approx_deltaScalings {Q P₀ : Matrix (Fin N) (Fin N) ℝ}
    (hQ : ∀ j i, 0 ≤ Q j i) {r s : Fin N → ℝ} (hP₀ : P₀ ∈ supportTransportPolytope Q r s) :
    ∃ (δ : ℕ → ℝ) (P : ℕ → Matrix (Fin N) (Fin N) ℝ), Tendsto δ atTop (nhds 0) ∧
      (∀ k : ℕ, IsDeltaScaling Q r s (δ k) (P k)) ∧
      (∀ k : ℕ, l1Norm (P k - sinkhornMatIter Q r s (k + 2)) ≤ ((k + 1 : ℝ)⁻¹)) := by
  let X := sinkhornMatIter Q r s; have hP₀' := hP₀; obtain ⟨⟨hP₀_nn, hPm⟩, _⟩ := hP₀'
  obtain ⟨hP₀_row, hP₀_col⟩ := (hasMarginals_def _ _ _).mp hPm
  have hr_nn (i : Fin N) : 0 ≤ r i := hP₀_col i ▸ sum_nonneg fun j _ ↦ hP₀_nn j i
  have hs_nn (j : Fin N) : 0 ≤ s j := hP₀_row j ▸ sum_nonneg fun i _ ↦ hP₀_nn j i
  let V : ℝ := ∑ i : Fin N, r i; have hs_sum : ∑ j : Fin N, s j = V := hPm.sum_eq
  have hX_nn := sinkhornMatIter_nonneg hQ hr_nn hs_nn
  have hX_pos := sinkhornMatIter_pos_of_support hQ hP₀
  have hodd_col (t : ℕ) (i : Fin N) : ∑ j : Fin N, X (2 * t + 1) j i = r i := by
    rcases (hr_nn i).eq_or_lt with hri0 | hripos; · simp [X, ← hri0]
    · obtain ⟨j₀, hj₀⟩ := exists_pos_of_sum_pos (fun j' ↦ hP₀_nn j' i) (hP₀_col i ▸ hripos)
      simp only [X, sinkhornMatIter_two_mul_add_one, sinkhornColStep_apply, ← sum_mul]
      exact mul_div_cancel₀ _ (lt_of_lt_of_le (hX_pos (2 * t) hj₀)
        (single_le_sum (fun k _ ↦ hX_nn (2 * t) k i) (mem_univ j₀))).ne'
  have heven_row (t : ℕ) (j : Fin N) : ∑ i : Fin N, X (2 * t + 2) j i = s j := by
    rcases (hs_nn j).eq_or_lt with hsj0 | hsjpos; · simp [X, ← hsj0]
    · obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_pos (fun i' ↦ hP₀_nn j i') (hP₀_row j ▸ hsjpos)
      simp only [X, sinkhornMatIter_two_mul_add_two, sinkhornRowStep_apply, ← sum_mul]
      exact mul_div_cancel₀ _ (lt_of_lt_of_le (hX_pos (2 * t + 1) hi₀)
        (single_le_sum (fun k _ ↦ hX_nn (2 * t + 1) j k) (mem_univ i₀))).ne'
  have hX_mass {t : ℕ} (ht : 1 ≤ t) : ∑ j : Fin N, ∑ i : Fin N, X t j i = V := by
    rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show k + 1 + (k + 1) = 2 * k + 2 by omega]; simp_rw [heven_row k]; exact hs_sum
    · rw [sum_comm (s := univ) (t := univ) (f := fun j i ↦ X (2 * m + 1) j i)]
      simp_rw [hodd_col m]; rfl
  let Φ : ℕ → ℝ := fun t ↦ relEntropy P₀ (X t)
  have hV_nn : 0 ≤ V := sum_nonneg fun i _ ↦ hr_nn i
  have hΦ_nn {t : ℕ} (ht : 1 ≤ t) : 0 ≤ Φ t := relEntropy_nonneg_of_nonneg hP₀_nn (hX_nn t)
    (fun j i _ ↦ by by_contra hne; linarith [hX_pos t ((hP₀_nn j i).lt_of_ne' hne)])
    (by rw [hPm.sum_sum_eq.trans hs_sum, hX_mass ht])
  have hdrop {t : ℕ} (ht : 1 ≤ t) : Φ (t + 1) ≤ Φ t := by
    rcases hV_nn.eq_or_lt with hV0 | _
    · simp [Φ, eq_zero_of_nonneg_sum_zero hP₀_nn (hPm.sum_sum_eq.trans (hs_sum.trans hV0.symm)),
        relEntropy_def]
    · dsimp [Φ, X, sinkhornMatIter]; split_ifs
      · nlinarith [colStep_lyapunov_bound_general hr_nn rfl hP₀_nn hP₀_col (hX_nn t)
          (fun _ _ h ↦ hX_pos t h) (hX_mass ht), sq_nonneg (∑ i, |r i - ∑ k, X t k i|)]
      · nlinarith [rowStep_lyapunov_bound_general hs_nn hs_sum hP₀_nn hP₀_row (hX_nn t)
          (fun _ _ h ↦ hX_pos t h) (hX_mass ht), sq_nonneg (∑ j, |s j - ∑ k, X t j k|)]
  let Ψ : ℕ → ℝ := fun k ↦ Φ (k + 1)
  have hL_Φ : Tendsto Ψ atTop (nhds (⨅ k, Ψ k)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ hdrop (t := k + 1) (by omega))
      ⟨0, by rintro _ ⟨k, rfl⟩; exact hΦ_nn (t := k + 1) (by omega)⟩
  have hdiff2 : Tendsto (fun k ↦ Φ (k + 1) - Φ (k + 3)) atTop (nhds 0) := by
    have h1 := hL_Φ.sub ((tendsto_add_atTop_iff_nat 1).mpr hL_Φ); simp only [Ψ, sub_self] at h1
    simpa [sub_add_sub_cancel] using h1.add ((tendsto_add_atTop_iff_nat 1).mpr h1)
  have hcol_err_sq (k : ℕ) :
      (∑ i, |(∑ j, X (k + 2) j i) - r i|) ^ 2 ≤ 4 * V * (Φ (k + 1) - Φ (k + 3)) := by
    simp_rw [abs_sub_comm _ (r _)]; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hkl := colStep_lyapunov_bound_general hr_nn rfl hP₀_nn hP₀_col (hX_nn (2 * m + 2))
        (fun _ _ h ↦ hX_pos (2 * m + 2) h) (hX_mass (by omega))
      have hstep : sinkhornColStep r (X (2 * m + 2)) = X (2 * m + 3) :=
        (sinkhornMatIter_two_mul_add_one Q r s (m + 1)).symm
      dsimp [Φ] at hkl hstep ⊢; rw [hstep] at hkl
      nlinarith [hdrop (t := 2 * m + 1) (by omega), hV_nn]
    · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]; simp only [hodd_col (m + 1), sub_self,
        abs_zero, sum_const_zero]
      nlinarith [hdrop (t := 2 * m + 2) (by omega), hdrop (t := 2 * m + 3) (by omega), hV_nn]
  have hrow_err_sq (k : ℕ) :
      (∑ j, |(∑ i, X (k + 2) j i) - s j|) ^ 2 ≤ 4 * V * (Φ (k + 1) - Φ (k + 3)) := by
    simp_rw [abs_sub_comm _ (s _)]; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simp only [heven_row m, sub_self, abs_zero, sum_const_zero]
      nlinarith [hdrop (t := 2 * m + 1) (by omega), hdrop (t := 2 * m + 2) (by omega), hV_nn]
    · have hkl := rowStep_lyapunov_bound_general hs_nn hs_sum hP₀_nn hP₀_row (hX_nn (2 * m + 3))
        (fun _ _ h ↦ hX_pos (2 * m + 3) h) (hX_mass (by omega))
      have hstep : sinkhornRowStep s (X (2 * m + 3)) = X (2 * m + 4) :=
        (sinkhornMatIter_two_mul_add_two Q r s (m + 1)).symm
      dsimp [Φ] at hkl hstep ⊢; rw [hstep] at hkl
      nlinarith [hdrop (t := 2 * m + 2) (by omega), hV_nn]
  have hcol_err_lim := tendsto_of_sq_sub_tendsto_zero (l := 0) (squeeze_zero (fun _ ↦ sq_nonneg _)
    (fun k ↦ by simpa using hcol_err_sq k) (by simpa using hdiff2.const_mul (4 * V)))
  have hrow_err_lim := tendsto_of_sq_sub_tendsto_zero (l := 0) (squeeze_zero (fun _ ↦ sq_nonneg _)
    (fun k ↦ by simpa using hrow_err_sq k) (by simpa using hdiff2.const_mul (4 * V)))
  have hex_approx (k : ℕ) :
      ∃ x y : Fin N → ℝ, l1Norm (expScaling Q x y - X (k + 2)) ≤ ((k + 1 : ℝ)⁻¹) := by
    obtain ⟨u, v, hu, hv, hfac⟩ := sinkhornMatIter_factors hQ hr_nn hs_nn (k + 2)
    exact exists_expScaling_approx hQ hu hv hfac (by positivity)
  choose x y hxy using hex_approx
  let P : ℕ → Matrix (Fin N) (Fin N) ℝ := fun k ↦ expScaling Q (x k) (y k)
  let δ : ℕ → ℝ := fun k ↦ margErr r s (X (k + 2)) + 2 * ((k + 1 : ℝ)⁻¹)
  refine ⟨δ, P, by simpa [δ, margErr] using
    (hcol_err_lim.add hrow_err_lim).add (tendsto_inv_add_one.const_mul 2),
    fun k ↦ ⟨⟨x k, y k, rfl⟩, ?_⟩, hxy⟩
  change margErr r s (P k) ≤ margErr r s (X (k + 2)) + 2 * ((k + 1 : ℝ)⁻¹)
  linarith [margErr_le_add_two_l1Norm (P k) (X (k + 2)) r s, hxy k]
/-- $Q \ge 0$ is asymptotically scalable iff some $P \in \mathcal{T}(r, s)$ has support in $Q$. -/
theorem isAsymptoticallyScalable_iff {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i : Fin N, 0 ≤ Q j i)
    {r s : Fin N → ℝ} : IsAsymptoticallyScalable Q r s ↔
      ∃ P ∈ transportPolytope r s, ∀ j i : Fin N, Q j i = 0 → P j i = 0 := by
  refine ⟨fun hasymp ↦ ?_, fun ⟨P₀, hP₀_mem, hP₀_supp⟩ ε hε ↦ ?_⟩
  · obtain ⟨P, hP, hsupp⟩ := nonempty_supportTransportPolytope_of_isAsymptoticallyScalable hQ hasymp
    exact ⟨P, hP, hsupp⟩
  · obtain ⟨δ, P, hδ, hscale, -⟩ := sinkhornMatIter_approx_deltaScalings hQ ⟨hP₀_mem, hP₀_supp⟩
    obtain ⟨k, hk⟩ := (hδ.eventually (gt_mem_nhds hε)).exists; exact ⟨P k, (hscale k).mono hk.le⟩
/-- $Q \ge 0$ is asymptotically scalable to $(r, s)$ iff some $P \in \mathcal{T}(r, s)$ satisfies
$\mathrm{KL}(P \Vert Q) < \infty$. -/
theorem isAsymptoticallyScalable_iff_erealRelEntropy_lt_top {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : ∀ j i : Fin N, 0 ≤ Q j i) {r s : Fin N → ℝ} :
    IsAsymptoticallyScalable Q r s ↔ ∃ P ∈ transportPolytope r s, erealRelEntropy P Q < ⊤ := by
  simp_rw [erealRelEntropy_lt_top_iff]; exact isAsymptoticallyScalable_iff hQ
private lemma tendsto_of_l1Norm_sub_le_inv {A B : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {L : Matrix (Fin N) (Fin N) ℝ} (hA : Tendsto A atTop (nhds L))
    (hl1 : ∀ k : ℕ, l1Norm (A k - B k) ≤ ((k + 1 : ℝ)⁻¹)) : Tendsto B atTop (nhds L) := by
  refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  have hbound (k : ℕ) : ‖B k j i - A k j i‖ ≤ ((k + 1 : ℝ)⁻¹) := by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact ((single_le_sum (f := fun i' ↦ |(A k - B k) j i'|) (fun _ _ ↦ abs_nonneg _)
        (mem_univ i)).trans (single_le_sum (f := fun j' ↦ ∑ i', |(A k - B k) j' i'|)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ j))).trans (hl1 k)
  simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA j) i).add
    (squeeze_zero_norm' (Eventually.of_forall hbound) tendsto_inv_add_one)
/-- When feasible, `sinkhornMatIter Q r s` converges to `klProjection Q r s`. -/
theorem tendsto_sinkhornMatIter {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ j i : Fin N, 0 ≤ Q j i)
    {r s : Fin N → ℝ} (hfeas : (supportTransportPolytope Q r s).Nonempty) :
    Tendsto (sinkhornMatIter Q r s) atTop (nhds (klProjection Q r s)) := by
  obtain ⟨P₀, hP₀⟩ := hfeas
  obtain ⟨δ, P, hδ, hscale, hl1⟩ := sinkhornMatIter_approx_deltaScalings hQ hP₀
  exact (tendsto_add_atTop_iff_nat 2).mp
    (tendsto_of_l1Norm_sub_le_inv (tendsto_of_isDeltaScaling hQ hδ hscale) hl1)
end SinkhornAlgorithm

/-! ### Unconditional Schrödinger hidden-variable theory and depolarized limit -/
section UnconditionalSchrodinger
/-- Sinkhorn iterate $X^{(t)}$ starting from $X^{(0)}_{ji} = \|U_{ji}\|$ with Born marginals. -/
noncomputable def sinkhornIter (N : ℕ) (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ :=
  sinkhornMatIter (absMat U) (bornMarginal ρ) (bornMarginal (U * ρ * Uᴴ))
@[simp] theorem sinkhornIter_zero (N : ℕ) (ρ U : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    sinkhornIter N ρ U 0 j i = ‖U j i‖ := by rfl
@[simp] theorem sinkhornIter_two_mul_add_one (N : ℕ) (ρ U : Matrix (Fin N) (Fin N) ℂ) (t : ℕ) :
    sinkhornIter N ρ U (2 * t + 1) =
      sinkhornColStep (bornMarginal ρ) (sinkhornIter N ρ U (2 * t)) :=
  sinkhornMatIter_two_mul_add_one _ _ _ t
@[simp] theorem sinkhornIter_two_mul_add_two (N : ℕ) (ρ U : Matrix (Fin N) (Fin N) ℂ) (t : ℕ) :
    sinkhornIter N ρ U (2 * t + 2) =
      sinkhornRowStep (bornMarginal (U * ρ * Uᴴ)) (sinkhornIter N ρ U (2 * t + 1)) :=
  sinkhornMatIter_two_mul_add_two _ _ _ t
/-- Joint distribution $P_{\mathrm{ST}}(\rho, U) = \lim_{t \to \infty} X^{(t)}$. -/
noncomputable def schrodingerJoint (N : ℕ) (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℝ := Filter.limUnder Filter.atTop (sinkhornIter N ρ U)
private lemma absMat_nonneg {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    0 ≤ absMat U j i := norm_nonneg (U j i)
private lemma cstPolytope_subset_supportTransportPolytope {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    cstPolytope ρ U ⊆
      supportTransportPolytope (absMat U) (bornMarginal ρ) (bornMarginal (U * ρ * Uᴴ)) := by
  intro P hP; obtain ⟨hP0, hPm, hPc⟩ := mem_cstPolytope.mp hP
  refine ⟨⟨hP0, hPm⟩, fun j i hU0 ↦ le_antisymm ?_ (hP0 j i)⟩
  have hle := hPc j i; rw [absMat_apply] at hU0; simpa [capacityMatrix_apply, hU0] using hle

section QuantumImplicit
variable {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
private lemma nonempty_supportTransportPolytope_absMat (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    (supportTransportPolytope (absMat U) (bornMarginal ρ) (bornMarginal (U * ρ * Uᴴ))).Nonempty :=
  (nonempty_cstPolytope hρ hU).mono (cstPolytope_subset_supportTransportPolytope ρ U)
/-- `absMat U` is asymptotically scalable to $(\rho_{ii}, (U\rho U^\dagger)_{jj})$. -/
theorem isAsymptoticallyScalable_absMat (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    IsAsymptoticallyScalable (absMat U) (bornMarginal ρ) (bornMarginal (U * ρ * Uᴴ)) :=
  let ⟨P, hP, hsupp⟩ := nonempty_supportTransportPolytope_absMat hρ hU
  (isAsymptoticallyScalable_iff (absMat_nonneg U)).mpr ⟨P, hP, hsupp⟩
/-- `schrodingerJoint N ρ U` equals `klProjection (absMat U) p q`. -/
theorem schrodingerJoint_eq_klProjection (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) : schrodingerJoint N ρ U =
      klProjection (absMat U) (bornMarginal ρ) (bornMarginal (U * ρ * Uᴴ)) :=
  (tendsto_sinkhornMatIter (absMat_nonneg U)
    (nonempty_supportTransportPolytope_absMat hρ hU)).limUnder_eq
/-- `sinkhornIter N ρ U` converges unconditionally to `schrodingerJoint N ρ U`. -/
theorem tendsto_sinkhornIter (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    Tendsto (sinkhornIter N ρ U) atTop (nhds (schrodingerJoint N ρ U)) :=
  schrodingerJoint_eq_klProjection hρ hU ▸
    tendsto_sinkhornMatIter (absMat_nonneg U) (nonempty_supportTransportPolytope_absMat hρ hU)
private lemma schrodingerJoint_mem_supportTransportPolytope (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) : schrodingerJoint N ρ U ∈
      supportTransportPolytope (absMat U) (bornMarginal ρ) (bornMarginal (U * ρ * Uᴴ)) :=
  schrodingerJoint_eq_klProjection hρ hU ▸
    klProjection_mem_supportTransportPolytope (nonempty_supportTransportPolytope_absMat hρ hU)
/-- Every entry of `schrodingerJoint N ρ U` is nonnegative. -/
theorem schrodingerJoint_nonneg (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (j i : Fin N) : 0 ≤ schrodingerJoint N ρ U j i :=
  (schrodingerJoint_mem_supportTransportPolytope hρ hU).1.1 j i
/-- `schrodingerJoint N ρ U` has Born marginals `(bornMarginal (U * ρ * Uᴴ), bornMarginal ρ)`. -/
theorem schrodingerJoint_hasMarginals (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    HasMarginals (schrodingerJoint N ρ U) (bornMarginal (U * ρ * Uᴴ)) (bornMarginal ρ) :=
  (schrodingerJoint_mem_supportTransportPolytope hρ hU).1.2
private lemma schrodingerJoint_eq_zero_of_norm_eq_zero (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {j i : Fin N} (h0 : ‖U j i‖ = 0) :
    schrodingerJoint N ρ U j i = 0 :=
  (schrodingerJoint_mem_supportTransportPolytope hρ hU).2 j i (by simpa using h0)
/-- `schrodingerJoint N ρ U` vanishes wherever `U j i = 0`. -/
theorem schrodingerJoint_eq_zero_of_unitary_eq_zero (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {j i : Fin N} (h0 : U j i = 0) :
    schrodingerJoint N ρ U j i = 0 := schrodingerJoint_eq_zero_of_norm_eq_zero hρ hU (by simp [h0])
/-- `schrodingerJoint N ρ U` minimizes `erealRelEntropy · (absMat U)` on `transportPolytope`. -/
theorem isMinOn_erealRelEntropy_schrodingerJoint (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) : IsMinOn (erealRelEntropy · (absMat U))
      (transportPolytope (bornMarginal ρ) (bornMarginal (U * ρ * Uᴴ))) (schrodingerJoint N ρ U) :=
  schrodingerJoint_eq_klProjection hρ hU ▸
    isMinOn_erealRelEntropy_klProjection (nonempty_supportTransportPolytope_absMat hρ hU)
/-- When `schrodingerJoint N ρ U ∈ cstPolytope ρ U`, `cappedSchrodingerJoint ρ U` agrees with it. -/
theorem eq_schrodingerJoint_of_mem_cstPolytope (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) (hmem : schrodingerJoint N ρ U ∈ cstPolytope ρ U) :
    cappedSchrodingerJoint ρ U = schrodingerJoint N ρ U := by
  symm; refine eq_cappedSchrodingerJoint_of_isMinOn hρ hU hmem (isMinOn_iff.mpr fun Q hQ ↦ ?_)
  rw [schrodingerJoint_eq_klProjection hρ hU]
  exact isMinOn_iff.mp (isMinOn_klProjection (nonempty_supportTransportPolytope_absMat hρ hU))
    Q (cstPolytope_subset_supportTransportPolytope ρ U hQ)
/-- If $P^* \ge 0$ with Born marginals $(q, p)$ scales $\|U_{ji}\|$ by positive $(u_j, v_i)$ on
$\{q_j > 0\} \times \{p_i > 0\}$, then `schrodingerJoint N ρ U = P^*`. -/
theorem schrodingerJoint_eq_of_isDiagonalScaling (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {P_star : Matrix (Fin N) (Fin N) ℝ} {u v : Fin N → ℝ}
    (hu : ∀ j, 0 < u j) (hv : ∀ i, 0 < v i) (hP_nonneg : ∀ j i, 0 ≤ P_star j i)
    (hP_marg : HasMarginals P_star (bornMarginal (U * ρ * Uᴴ)) (bornMarginal ρ))
    (hP_scale : ∀ j i, 0 < bornMarginal (U * ρ * Uᴴ) j → 0 < bornMarginal ρ i →
      P_star j i = u j * ‖U j i‖ * v i) : schrodingerJoint N ρ U = P_star := by
  let p := bornMarginal ρ; let q := bornMarginal (U * ρ * Uᴴ)
  have hP_mem : P_star ∈ supportTransportPolytope (absMat U) p q := ⟨⟨hP_nonneg, hP_marg⟩,
    fun j i hU0 ↦ le_antisymm (not_lt.mp fun hpos ↦ by
      have hm := hP_marg.apply_le hP_nonneg j i
      rw [hP_scale j i (lt_of_lt_of_le hpos hm.1) (lt_of_lt_of_le hpos hm.2)] at hpos
      rw [absMat_apply] at hU0; simp [hU0] at hpos) (hP_nonneg j i)⟩
  have hdiff {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ supportTransportPolytope (absMat U) p q) :
      M.relEntropy (absMat U) - M.relEntropy P_star =
        ∑ j, q j * Real.log (u j) + ∑ i, p i * Real.log (v i) := by
    rw [← hM.1.2.sum_sum_mul_add (fun j ↦ Real.log (u j)) (fun i ↦ Real.log (v i))]
    simp only [relEntropy_def, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    rcases (hM.1.1 j i).eq_or_lt with h0 | hpos; · simp [← h0]
    · have hm := hM.1.2.apply_le hM.1.1 j i
      have hU_ne : ‖U j i‖ ≠ 0 := fun h0 ↦ hpos.ne' (hM.2 j i h0)
      rw [absMat_apply, hP_scale j i (lt_of_lt_of_le hpos hm.1) (lt_of_lt_of_le hpos hm.2),
        Real.log_mul (mul_ne_zero (hu j).ne' hU_ne) (hv i).ne', Real.log_mul (hu j).ne' hU_ne]; ring
  rw [schrodingerJoint_eq_klProjection hρ hU]; symm
  refine eq_klProjection_of_isMinOn_support hP_mem (isMinOn_iff.mpr fun R hR ↦ ?_)
  have h1 := hdiff hR; have h2 := hdiff hP_mem; rw [relEntropy_self, sub_zero] at h2
  have hnn : 0 ≤ R.relEntropy P_star := relEntropy_nonneg_of_nonneg hR.1.1 hP_nonneg
    (fun j i hP0 ↦ le_antisymm (not_lt.mp fun hRpos ↦ by
      have hm := hR.1.2.apply_le hR.1.1 j i
      have hUpos : 0 < ‖U j i‖ := (norm_nonneg _).lt_of_ne' fun h0 ↦ hRpos.ne' (hR.2 j i h0)
      have hPp : 0 < P_star j i := by
        rw [hP_scale j i (lt_of_lt_of_le hRpos hm.1) (lt_of_lt_of_le hRpos hm.2)]
        exact mul_pos (mul_pos (hu j) hUpos) (hv i)
      exact hPp.ne' hP0) (hR.1.1 j i)) (hR.1.2.sum_sum_eq.trans hP_marg.sum_sum_eq.symm)
  linarith
end QuantumImplicit

private lemma sum_norm_sq_unitary_col {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) (i : Fin N) : ∑ j : Fin N, ‖U j i‖ ^ 2 = 1 := by
  have hre := congrArg Complex.re (congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) i) i)
  simp only [Matrix.mul_apply, Matrix.star_apply, one_apply_eq, Complex.re_sum,
    Complex.one_re] at hre
  refine (sum_congr rfl fun j _ ↦ ?_).trans hre
  have hc := congrArg Complex.re (Complex.mul_conj (U j i))
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hc; rw [← hc]; simp [mul_comm]
private lemma sum_norm_sq_unitary_row {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) (j : Fin N) : ∑ i : Fin N, ‖U j i‖ ^ 2 = 1 :=
  (sum_congr rfl fun i _ ↦ by rw [← norm_star (U j i), ← Matrix.star_apply]).trans
    (sum_norm_sq_unitary_col
      (mem_unitaryGroup_iff'.mpr (by rw [star_star]; exact mem_unitaryGroup_iff.mp hU)) j)
private noncomputable def schrodingerTrans (N : ℕ) (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j i ↦
  if 0 < bornMarginal ρ i then schrodingerJoint N ρ U j i / bornMarginal ρ i else ‖U j i‖ ^ 2
private lemma schrodingerTrans_mul_bornMarginal {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ) (j i : Fin N) :
    schrodingerTrans N ρ U j i * bornMarginal ρ i = schrodingerJoint N ρ U j i := by
  simp only [schrodingerTrans, of_apply]; split_ifs with hpi; · exact div_mul_cancel₀ _ hpi.ne'
  · have hpi0 := le_antisymm (not_lt.mp hpi) (bornMarginal_nonneg hρ.posSemidef i)
    rw [hpi0, le_antisymm (((schrodingerJoint_hasMarginals hρ hU).apply_le
      (schrodingerJoint_nonneg hρ hU) j i).2.trans_eq hpi0) (schrodingerJoint_nonneg hρ hU j i),
      mul_zero]
/-- Unconditional Schrödinger hidden-variable theory with joint distribution `schrodingerJoint`. -/
noncomputable def schrodingerHiddenVariableTheory : HiddenVariableTheory where
  trans N _ ρ U := schrodingerTrans N ρ U
  colStochastic N _ {_ _} hρ hU := by
    rw [mem_colStochastic_iff_sum]; refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
    · simp only [schrodingerTrans, of_apply]; split_ifs with hpi
      · exact div_nonneg (schrodingerJoint_nonneg hρ hU j i) hpi.le
      · positivity
    · simp only [schrodingerTrans, of_apply]; split_ifs with hpi
      · rw [← sum_div, ((hasMarginals_def _ _ _).mp (schrodingerJoint_hasMarginals hρ hU)).2,
          div_self hpi.ne']
      · exact sum_norm_sq_unitary_col hU i
  final_marginal N _ {_ _} hρ hU j := by
    simp_rw [schrodingerTrans_mul_bornMarginal hρ hU]
    exact ((hasMarginals_def _ _ _).mp (schrodingerJoint_hasMarginals hρ hU)).1 j
/-- The joint distribution of `schrodingerHiddenVariableTheory` equals `schrodingerJoint N ρ U`. -/
theorem schrodingerHiddenVariableTheory_jointDist (N : ℕ) [NeZero N]
    {ρ U : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    schrodingerHiddenVariableTheory.jointDist N ρ U = schrodingerJoint N ρ U :=
  Matrix.ext fun j i ↦
    (HiddenVariableTheory.jointDist_apply ..).trans (schrodingerTrans_mul_bornMarginal hρ hU j i)
/-- Depolarized state $\rho_\varepsilon = (1 - \varepsilon)\rho + \frac{\varepsilon}{N} I_N$. -/
noncomputable def depolarizedState {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 - ε : ℝ) : ℂ) • ρ + ((ε / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
@[simp] theorem depolarizedState_apply {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ)
    (j i : Fin N) : depolarizedState ρ ε j i = ((1 - ε : ℝ) : ℂ) * ρ j i +
      ((ε / (N : ℝ) : ℝ) : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) j i := by rfl
private lemma bornMarginal_depolarizedState {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ)
    (i : Fin N) :
    bornMarginal (depolarizedState ρ ε) i = (1 - ε) * bornMarginal ρ i + ε / (N : ℝ) := by
  simp [bornMarginal_apply, depolarizedState_apply]
/-- For $0 < \varepsilon \le 1$ and $N \ge 1$, `depolarizedState ρ ε` has positive marginals. -/
theorem bornMarginal_depolarizedState_pos {N : ℕ} [NeZero N] {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin N) :
    0 < bornMarginal (depolarizedState ρ ε) i := by
  rw [bornMarginal_depolarizedState]; have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  linarith [mul_nonneg (sub_nonneg.mpr hε1) (bornMarginal_nonneg hρ.posSemidef i), div_pos hε0 hN]
private lemma conj_depolarizedState_unitary {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    U * depolarizedState ρ ε * Uᴴ = depolarizedState (U * ρ * Uᴴ) ε := by
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  simp [depolarizedState, Matrix.add_mul, Matrix.mul_add, hUU]
/-- For $0 \le \varepsilon \le 1$ and $N \ge 1$, `depolarizedState ρ ε` is a density matrix. -/
theorem isDensityMatrix_depolarizedState {N : ℕ} [NeZero N] {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (depolarizedState ρ ε).IsDensityMatrix := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [isDensityMatrix_iff]; refine ⟨(hρ.posSemidef.smul
    (Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr hε1], by simp⟩)).add
    (PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simp [div_nonneg hε0 hN.le], by simp⟩)), ?_⟩
  simp only [depolarizedState, trace_add, trace_smul, hρ.trace, trace_one, Fintype.card_fin,
    smul_eq_mul, mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, div_mul_cancel₀ _ hN.ne',
    ← Complex.ofReal_add]; norm_num
private lemma tendsto_depolarized_linear {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (nhds 0)) (a b c : ℝ) :
    Tendsto (fun x ↦ (1 - f x) * a + (f x / c) * b) l (nhds a) := by
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hf).mul
    (tendsto_const_nhds (x := a))).add ((hf.div_const c).mul (tendsto_const_nhds (x := b)))
/-- `schrodingerJoint` on `depolarizedState ρ ε` converges to `schrodingerJoint N ρ U`. -/
theorem tendsto_schrodingerJoint_depolarized (N : ℕ) [NeZero N]
    {ρ U : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    Tendsto (fun ε : ℝ ↦ schrodingerJoint N (depolarizedState ρ ε) U)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (schrodingerJoint N ρ U)) := by
  let P_star := schrodingerJoint N ρ U; let p := bornMarginal ρ; let q := bornMarginal (U * ρ * Uᴴ)
  let W : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j i ↦ ‖U j i‖ ^ 2
  let Q_fun : ℝ → Matrix (Fin N) (Fin N) ℝ := fun ε ↦ (1 - ε) • P_star + (ε / (N : ℝ)) • W
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hPs_mem := schrodingerJoint_mem_supportTransportPolytope hρ hU
  obtain ⟨hPs_row, hPs_col⟩ := (hasMarginals_def _ _ _).mp hPs_mem.1.2
  have hrel_le {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
      (schrodingerJoint N (depolarizedState ρ ε) U).relEntropy (absMat U) ≤
        (Q_fun ε).relEntropy (absMat U) := by
    have hρ_ε := isDensityMatrix_depolarizedState hρ hε.1.le hε.2.le
    rw [schrodingerJoint_eq_klProjection hρ_ε hU]
    refine isMinOn_iff.mp (isMinOn_klProjection (nonempty_supportTransportPolytope_absMat hρ_ε hU))
      (Q_fun ε) ⟨⟨fun j i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hε.2.le) (hPs_mem.1.1 j i))
        (mul_nonneg (div_nonneg hε.1.le hN.le) (sq_nonneg _)),
        (hasMarginals_def _ _ _).mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩, fun j i hU0 ↦ ?_⟩
    · rw [conj_depolarizedState_unitary ρ ε hU, bornMarginal_depolarizedState]
      simp [Q_fun, P_star, W, sum_add_distrib, ← mul_sum, hPs_row j, sum_norm_sq_unitary_row hU j]
    · rw [bornMarginal_depolarizedState]
      simp [Q_fun, P_star, W, sum_add_distrib, ← mul_sum, hPs_col i, sum_norm_sq_unitary_col hU i]
    · have hPs0 := hPs_mem.2 j i hU0; rw [absMat_apply] at hU0; simp [Q_fun, P_star, W, hPs0, hU0]
  rw [tendsto_nhds]; intro U_open hopen hPU; by_contra hnot
  choose ε hε_mem hε_lt hP_not using fun k : ℕ ↦ show ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      ε < ((k + 1 : ℝ)⁻¹) ∧ schrodingerJoint N (depolarizedState ρ ε) U ∉ U_open by
    by_contra hk; push Not at hk
    exact hnot (mem_nhdsWithin.mpr ⟨Set.Iio ((k + 1 : ℝ)⁻¹), isOpen_Iio,
      Set.mem_Iio.mpr (by positivity), fun ε ⟨hε_lt, hε_ioo⟩ ↦ hk ε hε_ioo hε_lt⟩)
  have hε_lim := squeeze_zero (fun k ↦ (hε_mem k).1.le) (fun k ↦ (hε_lt k).le) tendsto_inv_add_one
  let P_seq : ℕ → Matrix (Fin N) (Fin N) ℝ :=
    fun k ↦ schrodingerJoint N (depolarizedState ρ (ε k)) U
  have hρ_k (k : ℕ) := isDensityMatrix_depolarizedState hρ (hε_mem k).1.le (hε_mem k).2.le
  have hP_lim : Tendsto P_seq atTop (nhds P_star) := tendsto_of_subseq_eq
    (fun k ↦ schrodingerJoint_nonneg (hρ_k k) hU)
    (fun k j i ↦ ((schrodingerJoint_hasMarginals (hρ_k k) hU).apply_le
      (schrodingerJoint_nonneg (hρ_k k) hU) j i).2.trans
      ((single_le_sum (fun i' _ ↦ bornMarginal_nonneg (hρ_k k).posSemidef i')
        (mem_univ i)).trans_eq (sum_bornMarginal (hρ_k k))))
    fun L φ hL_nn hφ_top hL_lim ↦ by
      have hε_φ : Tendsto (fun m ↦ ε (φ m)) atTop (nhds 0) := hε_lim.comp hφ_top
      have hEnt (j i : Fin N) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL_lim j) i
      have hL_mem : L ∈ supportTransportPolytope (absMat U) p q := by
        refine ⟨⟨hL_nn, (hasMarginals_def _ _ _).mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩, fun j i hU0 ↦ ?_⟩
        · refine tendsto_nhds_unique (tendsto_sum_finset univ fun i _ ↦ hEnt j i) ?_
          convert tendsto_depolarized_linear hε_φ (q j) 1 (N : ℝ) using 1; ext m
          have hm := ((hasMarginals_def _ _ _).mp
            (schrodingerJoint_hasMarginals (hρ_k (φ m)) hU)).1 j
          rw [conj_depolarizedState_unitary ρ _ hU, bornMarginal_depolarizedState] at hm
          simpa [P_seq, q] using hm
        · refine tendsto_nhds_unique (tendsto_sum_finset univ fun j _ ↦ hEnt j i) ?_
          convert tendsto_depolarized_linear hε_φ (p i) 1 (N : ℝ) using 1; ext m
          have hm := ((hasMarginals_def _ _ _).mp
            (schrodingerJoint_hasMarginals (hρ_k (φ m)) hU)).2 i
          rw [bornMarginal_depolarizedState] at hm; simpa [P_seq, p] using hm
        · rw [absMat_apply] at hU0
          exact tendsto_nhds_unique ((funext fun m ↦
            schrodingerJoint_eq_zero_of_norm_eq_zero (hρ_k (φ m)) hU hU0 :
              (fun m ↦ P_seq (φ m) j i) = fun _ ↦ 0) ▸ hEnt j i) tendsto_const_nhds
      have hQ_lim : Tendsto (fun m ↦ Q_fun (ε (φ m))) atTop (nhds P_star) :=
        tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun i ↦
          tendsto_depolarized_linear hε_φ (P_star j i) (W j i) (N : ℝ)
      have hrel_L_le := le_of_tendsto_of_tendsto
        ((continuous_relEntropy (absMat U)).continuousAt.tendsto.comp hL_lim)
        ((continuous_relEntropy (absMat U)).continuousAt.tendsto.comp hQ_lim)
        (Eventually.of_forall fun m ↦ hrel_le (hε_mem (φ m)))
      dsimp [P_star] at hrel_L_le ⊢; rw [schrodingerJoint_eq_klProjection hρ hU] at hrel_L_le ⊢
      refine eq_klProjection_of_isMinOn_support hL_mem (isMinOn_iff.mpr fun R hR ↦ ?_)
      linarith [isMinOn_iff.mp
        (isMinOn_klProjection (nonempty_supportTransportPolytope_absMat hρ hU)) R hR]
  obtain ⟨k₀, hk₀⟩ := tendsto_atTop_nhds.mp hP_lim U_open hPU hopen
  exact hP_not k₀ (hk₀ k₀ le_rfl)
private lemma tendsto_schrodingerJoint_depolarized_Ioi (N : ℕ) [NeZero N]
    {ρ U : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    Tendsto (fun ε : ℝ ↦ schrodingerJoint N (depolarizedState ρ ε) U)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (schrodingerJoint N ρ U)) := by
  rw [← show nhdsWithin (0 : ℝ) (Set.Ioo 0 1) = nhdsWithin 0 (Set.Ioi 0) from by
    rw [show Set.Ioo (0 : ℝ) 1 = Set.Iio 1 ∩ Set.Ioi 0 by ext x; simp [and_comm]]
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
  exact tendsto_schrodingerJoint_depolarized N hρ hU
/-- Transition matrix $S_{\mathrm{ST}}(\rho, U)$ via $P_{\mathrm{ST}}(\rho, U)_{ji}/\rho_{ii}$ or
the right-hand limit on `depolarizedState ρ ε`. -/
noncomputable def schrodingerTheory (N : ℕ) (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℝ :=
  if ∀ i : Fin N, bornMarginal ρ i ≠ 0 then
    Matrix.of fun j i ↦ schrodingerJoint N ρ U j i / bornMarginal ρ i
  else Matrix.of fun j i ↦ Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
    schrodingerJoint N (depolarizedState ρ ε) U j i / bornMarginal (depolarizedState ρ ε) i
private lemma schrodingerTheory_apply_of_pos_bornMarginal (N : ℕ) [NeZero N]
    {ρ U : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (j : Fin N) {i : Fin N} (hpi : 0 < bornMarginal ρ i) :
    schrodingerTheory N ρ U j i = schrodingerJoint N ρ U j i / bornMarginal ρ i := by
  unfold schrodingerTheory; split_ifs; · rfl
  · simp only [Matrix.of_apply]
    have hnum := tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (tendsto_schrodingerJoint_depolarized_Ioi N hρ hU) j) i
    have hden : Tendsto (fun ε : ℝ ↦ bornMarginal (depolarizedState ρ ε) i)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (bornMarginal ρ i)) := by
      simpa [bornMarginal_depolarizedState] using tendsto_depolarized_linear
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (bornMarginal ρ i) 1 (N : ℝ)
    exact (hnum.div hden hpi.ne').limUnder_eq
/-- `schrodingerTheory N ρ U * diagonal (bornMarginal ρ)` equals `schrodingerJoint N ρ U`. -/
theorem schrodingerTheory_mul_diagonal (N : ℕ) [NeZero N]
    {ρ U : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    schrodingerTheory N ρ U * diagonal (bornMarginal ρ) = schrodingerJoint N ρ U := by
  ext j i; rw [mul_diagonal]
  rcases (bornMarginal_nonneg hρ.posSemidef i).eq_or_lt with hpi0 | hpipos
  · rw [← hpi0, le_antisymm (((schrodingerJoint_hasMarginals hρ hU).apply_le
      (schrodingerJoint_nonneg hρ hU) j i).2.trans_eq hpi0.symm)
      (schrodingerJoint_nonneg hρ hU j i), mul_zero]
  · rw [schrodingerTheory_apply_of_pos_bornMarginal N hρ hU j hpipos, div_mul_cancel₀ _ hpipos.ne']
end UnconditionalSchrodinger

end Papers.arxiv_2609_14519
