module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.GraphDistributedFB

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Graph-Dependent Fixed-Point Relocators Without Extra Resolvent Evaluations

Formalization of Corollary `\label{p:graph-FPR-cheap}`, the resolvent-recycling identity
`\eqref{e:recycle}`, and Remark `\label{rema:cheap-Qname}` in Section 5.1
of Atenas, Dao, and Tam (`arXiv:2601.15531v2`, *Variable Stepsize Distributed Forward-Backward
Splitting Methods as Relocated Fixed-Point Iterations*):

1. **Shared affine Lipschitz-excess summability**: `summable_affineRelocatorLip_sub_one`.
2. **Inward star-shaped subgraph (`\label{p:inward-star}`, `\eqref{e:in-star-FPR}`)**:
   `inwardStarDigraph`, `inwardStarEdgeEquiv`, `inwardStarPinv`, `pinv_digraphIncMatrix_inwardStar`,
   `graphFBResolvent_zero_inwardStar`, `inwardStarRelocator`, `inwardStarLipConst`,
   `inwardStarRelocator_norm_sub_le`, `inwardStarRelocator_isFixedPointRelocator`,
   `inwardStarRelocator_recycle`, `inwardStarIter_convergence`, and `inwardStarIter_recycle_step`.
3. **Outward star-shaped subgraph (`\label{p:outward-star}`, `\eqref{e:out-star-FPR}`)**:
   `outwardStarDigraph` (arc set `{(0, j) : 1 ≤ j < n}`), `outwardStarEdgeEquiv`,
   `outwardStarPinv`, `pinv_digraphIncMatrix_outwardStar`, `graphFBResolvent_zero_outwardStar`,
   `outwardStarRelocator`, `outwardStarLipConst`, `outwardStarRelocator_norm_sub_le`,
   `outwardStarRelocator_isFixedPointRelocator`, `outwardStarRelocator_recycle`,
   `outwardStarIter_convergence`, and `outwardStarIter_recycle_step`.

## Source correspondence

- Section 5.1: Corollary `\label{p:graph-FPR-cheap}` items
  `\ref{p:inward-star}` and `\ref{p:outward-star}`, `\eqref{e:recycle}`, and Remark
  `\label{rema:cheap-Qname}` (items (i)–(ii)).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_15531

open MonotoneOperator

section SharedHelpers

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Shared affine Lipschitz-excess summability (Remark `\label{rema:cheap-Qname}`)**: if
`C ≥ 0`, `γ k > 0`, `γ k → γBar > 0`, and `∑ k, max (γ (k + 1) - γ k) 0 < ∞`, then
`∑ k, (max 1 (γ (k + 1) / γ k + |1 - γ (k + 1) / γ k| * C) - 1) < ∞`. -/
theorem summable_affineRelocatorLip_sub_one {C : ℝ} (hC : 0 ≤ C) {γ : ℕ → ℝ} {γBar : ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγBar_pos : 0 < γBar) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hpos : Summable (fun k ↦ max (γ (k + 1) - γ k) 0)) :
    Summable (fun k ↦ max 1 (γ (k + 1) / γ k + |1 - γ (k + 1) / γ k| * C) - 1) := by
  have habs := summable_abs_sub_of_tendsto_of_summable_posPart hγ_lim hpos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hγ_lim).1 (γBar / 2) (half_lt_self hγBar_pos))
  let Kconst : ℝ := (1 + C) / (γBar / 2)
  have hs : Summable (fun k ↦ |γ (k + K₀ + 1) - γ (k + K₀)|) := by
    simpa only [Nat.add_right_comm] using (summable_nat_add_iff K₀).mpr habs
  have htail : Summable (fun k ↦
      max 1 (γ (k + K₀ + 1) / γ (k + K₀) + |1 - γ (k + K₀ + 1) / γ (k + K₀)| * C) - 1) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sub_nonneg.mpr (le_max_left _ _)) (fun k ↦ ?_)
      (hs.mul_left Kconst)
    have hlow : γBar / 2 < γ (k + K₀) := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    have hgk : 0 < γ (k + K₀) := hγ_pos (k + K₀)
    have h1_div : |1 - γ (k + K₀ + 1) / γ (k + K₀)| =
        |γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀) := by
      rw [show (1 : ℝ) - γ (k + K₀ + 1) / γ (k + K₀) =
        -(γ (k + K₀ + 1) - γ (k + K₀)) / γ (k + K₀) by field_simp [hgk.ne']; ring,
        abs_div, abs_neg, abs_of_pos hgk]
    have hdiv_sub : γ (k + K₀ + 1) / γ (k + K₀) - 1 ≤
        |γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀) := by
      rw [show γ (k + K₀ + 1) / γ (k + K₀) - 1 =
        (γ (k + K₀ + 1) - γ (k + K₀)) / γ (k + K₀) by field_simp [hgk.ne']]
      exact div_le_div_of_nonneg_right (le_abs_self _) hgk.le
    have hbd : (1 + C) * (|γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀)) ≤
        Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| := by
      rw [show Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| =
        (1 + C) * (|γ (k + K₀ + 1) - γ (k + K₀)| / (γBar / 2)) by dsimp only [Kconst]; ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hγBar_pos) hlow.le) (by linarith)
    have hK_nn : 0 ≤ Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| :=
      mul_nonneg (div_nonneg (by linarith) (half_pos hγBar_pos).le) (abs_nonneg _)
    refine sub_le_iff_le_add.mpr (max_le (by linarith) ?_)
    rw [h1_div]; nlinarith
  exact (summable_nat_add_iff K₀).mp (by simpa only [Nat.add_right_comm] using htail)

/-- Characterization of the Moore–Penrose pseudoinverse of an `n × (n - 1)` incidence matrix via
left-inverse and centered orthogonal projection identities. -/
theorem pinv_eq_of_mul_eq_one_of_mul_eq_sub_mean
    {M : Matrix (Fin n) (Fin (n - 1)) ℝ} {P : Matrix (Fin (n - 1)) (Fin n) ℝ} (hPM : P * M = 1)
    (hMP : M * P = 1 - ((n : ℝ)⁻¹) • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))) : M.pinv = P := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hPM, Matrix.mul_one]
  · rw [hPM, Matrix.one_mul]
  · rw [hMP, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · rw [hPM]; exact Matrix.isHermitian_one

/-- Entrywise product formula for `P * digraphIncMatrix G' e`. -/
theorem pinv_mul_digraphIncMatrix_apply {G' : Digraph (Fin n)} (hloop : G'.IsLoopless)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2})
    (P : Matrix (Fin (n - 1)) (Fin n) ℝ) (j₁ j₂ : Fin (n - 1)) :
    (P * digraphIncMatrix G' e) j₁ j₂ = P j₁ (e j₂).1.1 - P j₁ (e j₂).1.2 := by
  rw [Matrix.mul_apply, show ∑ i : Fin n, P j₁ i * digraphIncMatrix G' e i j₂ =
      ((digraphIncMatrix G' e)ᵀ *ᵥ P j₁) j₂ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm],
    digraphIncMatrix_transpose_mulVec_apply hloop]

private lemma sum_fin_sub_one_ite (f : Fin (n - 1) → ℝ) (k : ℕ) :
    (∑ j : Fin (n - 1), if (j : ℕ) = k then f j else 0) =
      if hk : k < n - 1 then f ⟨k, hk⟩ else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext h) hj) (fun habs ↦ absurd (Finset.mem_univ _) habs)]; simp
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hk

private lemma sum_fin_sub_one_succ_ite (f : Fin (n - 1) → ℝ) (k : ℕ) :
    (∑ j : Fin (n - 1), if (j : ℕ) + 1 = k then f j else 0) =
      if hk : 0 < k ∧ k < n then f ⟨k - 1, by omega⟩ else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩ (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext (by dsimp; omega)) hj) (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    simp [Nat.sub_add_cancel hk.1]
  · exact Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd ⟨by omega, by have := j.isLt; omega⟩ hk

private lemma simpleGraph_connected_of_reachable_root (hn : 2 ≤ n) {G' : Digraph (Fin n)}
    (r : Fin n) (hr : ∀ v : Fin n, G'.toSimpleGraphInclusive.Reachable r v) :
    G'.toSimpleGraphInclusive.Connected :=
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- Positivity of total degree `digraphDegree G ⟨0, _⟩` when a connected subdigraph `G' ≤ G`
exists. -/
theorem digraphDegree_zero_pos_of_le_connected (hn : 2 ≤ n) {G G' : Digraph (Fin n)}
    (hG'_le : G' ≤ G) (hG'_conn : G'.toSimpleGraphInclusive.Connected) :
    0 < digraphDegree G ⟨0, by omega⟩ :=
  digraphDegree_pos_of_connected hn (hG'_conn.mono
    (fun (u v : Fin n) (huv : G'.toSimpleGraphInclusive.Adj u v) ↦
      ⟨huv.1, huv.2.elim (fun a ↦ .inl (hG'_le a)) (fun a ↦ .inr (hG'_le a))⟩)) ⟨0, by omega⟩

/-- Closed-form first-node resolvent `x_0^γ(z)` when row `0` of `Inc(G')` equals `e₀ᵀ`. -/
theorem graphFBResolvent_zero_of_inc_zero (hn : 2 ≤ n) {G G' : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2})
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (he0 : ∀ j : Fin (n - 1),
      digraphIncMatrix G' e ⟨0, by omega⟩ j = if (j : ℕ) = 0 then 1 else 0)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolvent G G' e h A B γ z ⟨0, by omega⟩ =
      resolvent (A ⟨0, by omega⟩) (γ / digraphDegree G ⟨0, by omega⟩)
        ((digraphDegree G ⟨0, by omega⟩)⁻¹ • z ⟨0, by omega⟩) := by
  classical
  rw [graphFBResolvent_apply G G' hG e hh, graphFBResolventStep_def]; simp only [↓reduceDIte]
  congr 2; rw [kroneckerActLp_apply]; simp_rw [he0]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 1))
    (fun j _ hj ↦ by simp [show (j : ℕ) ≠ 0 from fun h0 ↦ hj (Fin.ext h0)])
    (fun habs ↦ absurd (Finset.mem_univ _) habs)]
  simp

private lemma norm_resolvent_zero_sub_le [CompleteSpace X] {A₀ : X → Set X}
    (hA₀ : IsMaximalMonotone A₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ₀ : 0 < κ₀) (x y : X) :
    ‖resolvent A₀ (γ / κ₀) (κ₀⁻¹ • x) - resolvent A₀ (γ / κ₀) (κ₀⁻¹ • y)‖ ≤ κ₀⁻¹ * ‖x - y‖ := by
  have hlip := (hA₀.isFirmlyNonexpansive_resolvent (div_pos hγ hκ₀)).lipschitzWith_one.dist_le_mul
    (κ₀⁻¹ • x) (κ₀⁻¹ • y)
  rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hκ₀.le)] at hlip

private lemma affineRelocator_norm_sub_le (c : Fin (n - 1) → ℝ)
    (x₀ : ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → X) (D : ℝ) {δ γ : ℝ} (hδ : 0 < δ)
    (hγ : 0 < γ) (hx₀ : ∀ z w, ‖x₀ γ z - x₀ γ w‖ ≤ D * ‖z - w‖)
    (z w : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    ‖(WithLp.toLp 2 fun j : Fin (n - 1) ↦ (δ / γ) • z j + (1 - δ / γ) • (c j • x₀ γ z)) -
        (WithLp.toLp 2 fun j : Fin (n - 1) ↦ (δ / γ) • w j + (1 - δ / γ) • (c j • x₀ γ w))‖ ≤
      max 1 (δ / γ + |1 - δ / γ| * D * Real.sqrt (∑ j : Fin (n - 1), c j ^ 2)) * ‖z - w‖ := by
  let v : PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
    WithLp.toLp 2 fun j : Fin (n - 1) ↦ c j • (x₀ γ z - x₀ γ w)
  have hdiff : (WithLp.toLp 2 fun j : Fin (n - 1) ↦
        (δ / γ) • z j + (1 - δ / γ) • (c j • x₀ γ z)) -
      (WithLp.toLp 2 fun j : Fin (n - 1) ↦
        (δ / γ) • w j + (1 - δ / γ) • (c j • x₀ γ w)) = (δ / γ) • (z - w) + (1 - δ / γ) • v := by
    ext j; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, v]
    rw [smul_sub, smul_sub, smul_sub]; abel
  have hv_sq : ‖v‖ ^ 2 ≤ (Real.sqrt (∑ j : Fin (n - 1), c j ^ 2) * ‖x₀ γ z - x₀ γ w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      simp only [v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; exact le_rfl
  have hv_le : ‖v‖ ≤ Real.sqrt (∑ j : Fin (n - 1), c j ^ 2) * (D * ‖z - w‖) :=
    (le_of_sq_le_sq hv_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hx₀ z w) (Real.sqrt_nonneg _))
  rw [hdiff]
  calc ‖(δ / γ) • (z - w) + (1 - δ / γ) • v‖
      ≤ ‖(δ / γ) • (z - w)‖ + ‖(1 - δ / γ) • v‖ := norm_add_le _ _
    _ = (δ / γ) * ‖z - w‖ + |1 - δ / γ| * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hγ.le), Real.norm_eq_abs]
    _ ≤ (δ / γ) * ‖z - w‖ + |1 - δ / γ| * (Real.sqrt (∑ j : Fin (n - 1), c j ^ 2) *
          (D * ‖z - w‖)) := by gcongr
    _ ≤ max 1 (δ / γ + |1 - δ / γ| * D * Real.sqrt (∑ j : Fin (n - 1), c j ^ 2)) * ‖z - w‖ := by
        nlinarith [le_max_right (1 : ℝ) (δ / γ + |1 - δ / γ| * D *
          Real.sqrt (∑ j : Fin (n - 1), c j ^ 2)), norm_nonneg (z - w)]

/-- Global Lipschitz bound for cheap affine relocators recycling `x₀` when row `0` of
`Inc(G')` equals `e₀ᵀ`. -/
theorem norm_sub_le_of_inc_zero [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    (hA₀ : IsMaximalMonotone (A 0)) (B : Fin (n - 1) → X → X)
    (he0 : ∀ j : Fin (n - 1),
      digraphIncMatrix G' e ⟨0, by omega⟩ j = if (j : ℕ) = 0 then 1 else 0)
    (c : Fin (n - 1) → ℝ) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (z w : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    ‖(WithLp.toLp 2 fun j : Fin (n - 1) ↦ (δ / γ) • z j + (1 - δ / γ) • (c j •
        graphFBResolvent G G' e h A B γ z ⟨0, by omega⟩)) -
      (WithLp.toLp 2 fun j : Fin (n - 1) ↦ (δ / γ) • w j + (1 - δ / γ) • (c j •
        graphFBResolvent G G' e h A B γ w ⟨0, by omega⟩))‖ ≤
      max 1 (δ / γ + |1 - δ / γ| * (digraphDegree G 0)⁻¹ *
        Real.sqrt (∑ i : Fin (n - 1), c i ^ 2)) * ‖z - w‖ := by
  have hκ₀ : 0 < digraphDegree G 0 := digraphDegree_zero_pos_of_le_connected hn hG'_le hG'_conn
  refine affineRelocator_norm_sub_le c (fun γ' u ↦ graphFBResolvent G G' e h A B γ' u 0)
    (digraphDegree G 0)⁻¹ hδ hγ (fun u v ↦ ?_) z w
  have h0_eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
  rw [← h0_eq, graphFBResolvent_zero_of_inc_zero hn hG e hh he0,
    graphFBResolvent_zero_of_inc_zero hn hG e hh he0, h0_eq]
  exact (norm_resolvent_zero_sub_le hA₀ hγ hκ₀ _ _).trans (mul_le_mul_of_nonneg_left
    (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) ⟨0, by omega⟩)
    (inv_nonneg.mpr hκ₀.le))

/-- Sufficient fixed-point relocator verification criterion for cheap graph relocators derived
from explicit pseudoinverse formulas. -/
theorem isFixedPointRelocator_of_pinv (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) {P : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hP : (digraphIncMatrix G' e).pinv = P) {c : Fin (n - 1) → ℝ} (hc : ∀ j : Fin (n - 1),
      ∑ i : Fin n, P j i * (digraphDegree G i - 2 * (G.inDegree i : ℝ)) = c j)
    {Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X)}
    {L : ℝ → ℝ → ℝ} (hQ_eq : ∀ δ γ z (j : Fin (n - 1)), Q δ γ z j = (δ / γ) • z j +
      (1 - δ / γ) • (c j • graphFBResolvent G G' e h A B γ z ⟨0, by omega⟩))
    (hL_one : ∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ)
    (hL_lip : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ z w, ‖Q δ γ z - Q δ γ w‖ ≤ L δ γ * ‖z - w‖) :
    IsFixedPointRelocator Γ (fun γ ↦ graphFBOp G G' e h A B θ γ) Q L := by
  have : NeZero n := ⟨by omega⟩
  refine (graphRelocator_isFixedPointRelocator hn hG hG'_le hG'_conn e hh hA hβ hB hθ hΓ).of_eqOn
    (fun γ hγ δ hδ z hz ↦ ?_) (fun γ hγ δ hδ ↦ ⟨hL_one γ hγ δ hδ, hL_lip γ hγ δ hδ⟩)
  obtain ⟨xBar, hx, he⟩ := graphEMapTilde_eq_of_mem_fixedPoints hG hG'_le hG'_conn e hh A B hθ hz
  ext j
  rw [hQ_eq, graphRelocator_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    kroneckerActLp_apply, hP]
  congr 2
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [he i, smul_smul], ← Finset.sum_smul, hc j,
    hx ⟨0, by omega⟩]

/-- Resolvent relocation calculation for the first vertex `A₀` at degree `κ₀`. -/
theorem resolvent_recycle_aux [CompleteSpace X] {A₀ : X → Set X}
    (hA₀ : IsMaximalMonotone A₀) {δ γ κ₀ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hκ₀ : 0 < κ₀)
    (u : X) :
    resolvent A₀ (δ / κ₀)
        (κ₀⁻¹ • ((δ / γ) • u + (1 - δ / γ) • (κ₀ • resolvent A₀ (γ / κ₀) (κ₀⁻¹ • u)))) =
      resolvent A₀ (γ / κ₀) (κ₀⁻¹ • u) := by
  have hrel := hA₀.resolvent_relocate (div_pos hδ hκ₀) (div_pos hγ hκ₀) (κ₀⁻¹ • u)
  rw [show (δ / κ₀) / (γ / κ₀) = δ / γ by field_simp [hκ₀.ne']] at hrel
  rwa [show κ₀⁻¹ • ((δ / γ) • u + (1 - δ / γ) • (κ₀ • resolvent A₀ (γ / κ₀) (κ₀⁻¹ • u))) =
      (δ / γ) • (κ₀⁻¹ • u) + (1 - δ / γ) • resolvent A₀ (γ / κ₀) (κ₀⁻¹ • u) by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm κ₀⁻¹ (δ / γ),
      show κ₀⁻¹ * (1 - δ / γ) * κ₀ = 1 - δ / γ by field_simp [hκ₀.ne']]]

private lemma sum_tail_digraphDegree_sub_two_inDegree (hn : 2 ≤ n) {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) :
    ∑ j : Fin (n - 1), (digraphDegree G ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ -
      2 * (G.inDegree ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ)) =
      -digraphDegree G ⟨0, by omega⟩ := by
  revert G hG; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); intro G hG
  have hsum := sum_digraphDegree_sub_two_inDegree G
  rw [Fin.sum_univ_succ] at hsum
  have hin : G.inDegree (0 : Fin (m + 1)) = 0 := hG.inDegree_zero
  simp only [hin, Nat.cast_zero, mul_zero, sub_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- One-step first-coordinate resolvent recycling step for `graphIterX`
(Remark `\label{rema:cheap-Qname}`). -/
theorem graphIterX_succ_zero_of_recycle (hn : 2 ≤ n) {G G' : Digraph (Fin n)}
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ)
    (hrec : ∀ z, graphFBResolvent G G' e h A B (γ (k + 1)) (Q (γ (k + 1)) (γ k) z) ⟨0, by omega⟩ =
      graphFBResolvent G G' e h A B (γ k) z ⟨0, by omega⟩) :
    graphIterX G G' e h A B Q θ γ lam z₀ (k + 1) ⟨0, by omega⟩ =
      graphFBResolvent G G' e h A B (γ k)
        (graphIterW G G' e h A B Q θ γ lam z₀ k) ⟨0, by omega⟩ := by
  rw [graphIterX_def, graphIterZ_succ, ← graphIterW_def]; exact hrec _

end SharedHelpers

/-! ### Inward Star-Shaped Subgraph -/

section InwardStar

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Inward star-shaped spanning tree $\widecheck{G}$ with arcs $\{(i, n-1) : i < n - 1\}$. -/
@[expose] def inwardStarDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := (i : ℕ) + 1 < n ∧ (j : ℕ) + 1 = n

/-- Definitional unfolding of `inwardStarDigraph`. -/
theorem inwardStarDigraph_def (n : ℕ) :
    inwardStarDigraph n = ⟨fun i j : Fin n ↦ (i : ℕ) + 1 < n ∧ (j : ℕ) + 1 = n⟩ := rfl

/-- Adjacency characterization for `inwardStarDigraph`. -/
@[simp, grind =] theorem inwardStarDigraph_adj (n : ℕ) (i j : Fin n) :
    (inwardStarDigraph n).Adj i j ↔ (i : ℕ) + 1 < n ∧ (j : ℕ) + 1 = n := Iff.rfl

/-- `inwardStarDigraph n` satisfies the topological ordering `\eqref{e:diG-a1}`. -/
theorem inwardStarDigraph_isOrderedDigraph (n : ℕ) : IsOrderedDigraph (inwardStarDigraph n) :=
  fun _ _ hij ↦ Fin.lt_def.mpr (by have := (inwardStarDigraph_adj n _ _).mp hij; omega)

/-- For `n ≥ 2`, `inwardStarDigraph n` is connected. -/
theorem inwardStarDigraph_connected (hn : 2 ≤ n) :
    (inwardStarDigraph n).toSimpleGraphInclusive.Connected := by
  refine simpleGraph_connected_of_reachable_root hn ⟨n - 1, by omega⟩ fun v ↦ ?_
  by_cases hv : (v : ℕ) + 1 = n
  · have hv' : v = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hv']
  · have hadj : (inwardStarDigraph n).toSimpleGraphInclusive.Adj v ⟨n - 1, by omega⟩ :=
      ⟨Fin.ne_of_val_ne (by dsimp; omega),
        .inl ((inwardStarDigraph_adj n v ⟨n - 1, by omega⟩).mpr ⟨by omega, by dsimp; omega⟩)⟩
    exact hadj.reachable.symm

/-- Arc enumeration of `inwardStarDigraph n`. -/
@[expose] def inwardStarEdgeEquiv (n : ℕ) :
    Fin (n - 1) ≃ {p : Fin n × Fin n // (inwardStarDigraph n).Adj p.1 p.2} where
  toFun j := ⟨(Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n 1)),
    ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)) zero_lt_one⟩),
    (inwardStarDigraph_adj n _ _).mpr ⟨Nat.add_lt_of_lt_sub j.isLt,
      Nat.sub_add_cancel (Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt))⟩⟩
  invFun p := ⟨p.1.1.1, Nat.lt_sub_of_add_lt ((inwardStarDigraph_adj n _ _).mp p.2).1⟩
  left_inv _ := Fin.ext rfl
  right_inv p := by
    have hp := (inwardStarDigraph_adj n _ _).mp p.2
    exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))

/-- Endpoint projection of `inwardStarEdgeEquiv`. -/
@[simp, grind =] theorem inwardStarEdgeEquiv_apply (n : ℕ) (j : Fin (n - 1)) :
    (inwardStarEdgeEquiv n j).1 = (Fin.castLE (Nat.sub_le n 1) j,
      ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)) zero_lt_one⟩) := rfl

/-- Explicit Moore–Penrose pseudoinverse of `digraphIncMatrix (inwardStarDigraph n)`. -/
@[expose] noncomputable def inwardStarPinv (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) then 1 - (n : ℝ)⁻¹ else -(n : ℝ)⁻¹

/-- Definitional unfolding of `inwardStarPinv`. -/
theorem inwardStarPinv_def (n : ℕ) : inwardStarPinv n = Matrix.of (fun (i : Fin (n - 1))
    (j : Fin n) ↦ if (j : ℕ) = (i : ℕ) then 1 - (n : ℝ)⁻¹ else -(n : ℝ)⁻¹) := rfl

/-- Entrywise evaluation of `inwardStarPinv`. -/
@[simp, grind =] theorem inwardStarPinv_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    inwardStarPinv n i j = if (j : ℕ) = (i : ℕ) then 1 - (n : ℝ)⁻¹ else -(n : ℝ)⁻¹ := rfl

/-- Exact Moore–Penrose pseudoinverse identity for the inward star incidence matrix. -/
theorem pinv_digraphIncMatrix_inwardStar (hn : 2 ≤ n) :
    (digraphIncMatrix (inwardStarDigraph n) (inwardStarEdgeEquiv n)).pinv = inwardStarPinv n := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine pinv_eq_of_mul_eq_one_of_mul_eq_sub_mean ?_ ?_
  · ext j₁ j₂
    rw [Matrix.one_apply, pinv_mul_digraphIncMatrix_apply
      (inwardStarDigraph_isOrderedDigraph n).isLoopless]
    simp only [inwardStarEdgeEquiv_apply, inwardStarPinv_apply, Fin.val_castLE,
      show n - 1 ≠ (j₁ : ℕ) by omega, ↓reduceIte]
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, show (j₂ : ℕ) ≠ (j₁ : ℕ) from fun heq ↦ h (Fin.ext heq.symm)]
  · ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one]
    by_cases hi₁ : (i₁ : ℕ) + 1 < n
    · rw [Finset.sum_eq_single ⟨(i₁ : ℕ), by omega⟩]
      · simp only [digraphIncMatrix_apply, inwardStarEdgeEquiv_apply, inwardStarPinv_apply,
          Fin.ext_iff, Fin.val_castLE, ↓reduceIte, one_mul]
        by_cases h12 : i₁ = i₂
        · subst h12; simp
        · have hne : (i₁ : ℕ) ≠ (i₂ : ℕ) := Fin.val_ne_of_ne h12; simp [hne, hne.symm]
      · intro j _ hj
        simp only [digraphIncMatrix_apply, inwardStarEdgeEquiv_apply, Fin.ext_iff, Fin.val_castLE]
        simp [show (j : ℕ) ≠ (i₁ : ℕ) from fun h ↦ hj (Fin.ext h),
          show n - 1 ≠ (i₁ : ℕ) by omega]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · have hrow : ∀ j : Fin (n - 1),
          digraphIncMatrix (inwardStarDigraph n) (inwardStarEdgeEquiv n) i₁ j = -1 := fun j ↦ by
        simp only [digraphIncMatrix_apply, inwardStarEdgeEquiv_apply, Fin.ext_iff, Fin.val_castLE]
        simp [show (j : ℕ) ≠ (i₁ : ℕ) by have := j.isLt; omega, show n - 1 = (i₁ : ℕ) by omega]
      have hsum_eq : ∑ j : Fin (n - 1), inwardStarPinv n j i₂ =
          ∑ j : Fin (n - 1), ((if (j : ℕ) = (i₂ : ℕ) then (1 : ℝ) else 0) - (n : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [inwardStarPinv_apply]
          by_cases hji : (j : ℕ) = (i₂ : ℕ)
          · simp [hji]
          · simp [hji, Ne.symm hji]
      simp_rw [hrow, neg_one_mul, Finset.sum_neg_distrib]
      rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        sum_fin_sub_one_ite, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      by_cases hi₂ : (i₂ : ℕ) < n - 1
      · simp [hi₂, Fin.ne_of_val_ne (by omega : (i₁ : ℕ) ≠ (i₂ : ℕ))]; field_simp [hn0]; ring
      · have := i₂.isLt; simp [hi₂, Fin.ext (by omega : (i₁ : ℕ) = (i₂ : ℕ))]
        field_simp [hn0]

private lemma inc_zero_inwardStar (hn : 2 ≤ n) (j : Fin (n - 1)) :
    digraphIncMatrix (inwardStarDigraph n) (inwardStarEdgeEquiv n) ⟨0, by omega⟩ j =
      if (j : ℕ) = 0 then 1 else 0 := by
  simp only [digraphIncMatrix_apply, inwardStarEdgeEquiv_apply, Fin.ext_iff, Fin.val_castLE]
  by_cases hj : (j : ℕ) = 0 <;> simp [hj, show n - 1 ≠ 0 by omega]

/-- Closed-form first-node resolvent $\mathbf{x}_0^\gamma(\mathbf{z})$ for `inwardStarDigraph`. -/
theorem graphFBResolvent_zero_inwardStar (hn : 2 ≤ n) {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (γ : ℝ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolvent G (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B γ z ⟨0, by omega⟩ =
      resolvent (A ⟨0, by omega⟩) (γ / digraphDegree G ⟨0, by omega⟩)
        ((digraphDegree G ⟨0, by omega⟩)⁻¹ • z ⟨0, by omega⟩) :=
  graphFBResolvent_zero_of_inc_zero hn hG _ hh (inc_zero_inwardStar hn) A B γ z

/-- Cheap inward-star fixed-point relocator `\eqref{e:in-star-FPR}` recycling $\mathbf{x}_0$. -/
@[expose] noncomputable def inwardStarRelocator (G : Digraph (Fin n)) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) : PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
  WithLp.toLp 2 fun j : Fin (n - 1) ↦ (δ / γ) • z j + (1 - δ / γ) •
    ((digraphDegree G (Fin.castLE (Nat.sub_le n 1) j) -
      2 * (G.inDegree (Fin.castLE (Nat.sub_le n 1) j) : ℝ)) • graphFBResolvent G
      (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B γ z
      ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩)

/-- Definitional unfolding of `inwardStarRelocator`. -/
theorem inwardStarRelocator_def (G : Digraph (Fin n)) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (δ γ : ℝ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    inwardStarRelocator G h A B δ γ z = WithLp.toLp 2 fun j : Fin (n - 1) ↦
      (δ / γ) • z j + (1 - δ / γ) • ((digraphDegree G (Fin.castLE (Nat.sub_le n 1) j) -
        2 * (G.inDegree (Fin.castLE (Nat.sub_le n 1) j) : ℝ)) • graphFBResolvent G
        (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B γ z
        ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩) := rfl

/-- Coordinatewise evaluation of `inwardStarRelocator`. -/
@[simp, grind =] theorem inwardStarRelocator_apply (G : Digraph (Fin n)) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (j : Fin (n - 1)) :
    inwardStarRelocator G h A B δ γ z j = (δ / γ) • z j + (1 - δ / γ) •
      ((digraphDegree G (Fin.castLE (Nat.sub_le n 1) j) -
        2 * (G.inDegree (Fin.castLE (Nat.sub_le n 1) j) : ℝ)) • graphFBResolvent G
        (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B γ z
        ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩) := rfl

/-- Lipschitz constant for `inwardStarRelocator` (Corollary `\label{p:graph-FPR-cheap}` item
`\ref{p:inward-star}`). -/
@[expose]
noncomputable def inwardStarLipConst {n : ℕ} [NeZero n] (G : Digraph (Fin n)) (δ γ : ℝ) : ℝ :=
  max 1 (δ / γ + |1 - δ / γ| * (digraphDegree G 0)⁻¹ * Real.sqrt (∑ i : Fin (n - 1),
    (digraphDegree G (Fin.castLE (Nat.sub_le n 1) i) -
      2 * (G.inDegree (Fin.castLE (Nat.sub_le n 1) i) : ℝ)) ^ 2))

/-- Definitional unfolding of `inwardStarLipConst`. -/
theorem inwardStarLipConst_def {n : ℕ} [NeZero n] (G : Digraph (Fin n)) (δ γ : ℝ) :
    inwardStarLipConst G δ γ = max 1 (δ / γ + |1 - δ / γ| * (digraphDegree G 0)⁻¹ *
      Real.sqrt (∑ i : Fin (n - 1), (digraphDegree G (Fin.castLE (Nat.sub_le n 1) i) -
        2 * (G.inDegree (Fin.castLE (Nat.sub_le n 1) i) : ℝ)) ^ 2)) := rfl

/-- Global Lipschitz bound for `inwardStarRelocator`. -/
theorem inwardStarRelocator_norm_sub_le [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : inwardStarDigraph n ≤ G)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} (hA₀ : IsMaximalMonotone (A 0)) (B : Fin (n - 1) → X → X)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (z w : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    ‖inwardStarRelocator G h A B δ γ z - inwardStarRelocator G h A B δ γ w‖ ≤
      inwardStarLipConst G δ γ * ‖z - w‖ := by
  rw [inwardStarRelocator_def, inwardStarLipConst_def]
  exact norm_sub_le_of_inc_zero hn hG hG'_le (inwardStarDigraph_connected hn) _ hh hA₀ B
    (inc_zero_inwardStar hn) _ hδ hγ z w

/-- **Corollary `\label{p:graph-FPR-cheap}` item `\ref{p:inward-star}`**: `inwardStarRelocator`
defines fixed-point relocators for `graphFBOp` on `inwardStarDigraph n`. -/
theorem inwardStarRelocator_isFixedPointRelocator [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : inwardStarDigraph n ≤ G)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ
      (fun γ ↦ graphFBOp G (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B θ γ)
      (inwardStarRelocator G h A B) (inwardStarLipConst G) := by
  refine isFixedPointRelocator_of_pinv hn hG hG'_le (inwardStarDigraph_connected hn) _ hh hA hβ hB
    hθ hΓ (pinv_digraphIncMatrix_inwardStar hn) (fun j ↦ ?_)
    (fun δ γ z j ↦ inwardStarRelocator_apply G h A B δ γ z j)
    (fun _ _ _ _ ↦ by rw [inwardStarLipConst_def]; exact le_max_left _ _)
    (fun γ hγ δ hδ z w ↦ inwardStarRelocator_norm_sub_le hn hG hG'_le hh (hA 0) B (hΓ hδ) (hΓ hγ)
      z w)
  let c : Fin n → ℝ := fun i ↦ digraphDegree G i - 2 * (G.inDegree i : ℝ)
  have hr : ∑ i : Fin n, inwardStarPinv n j i * c i =
      (∑ i : Fin n, if (i : ℕ) = (j : ℕ) then c i else 0) - (n : ℝ)⁻¹ * ∑ i : Fin n, c i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inwardStarPinv_apply]; split_ifs <;> ring
  rw [hr, sum_digraphDegree_sub_two_inDegree G, mul_zero, sub_zero,
    Finset.sum_eq_single (Fin.castLE (Nat.sub_le n 1) j)
      (fun i _ hi ↦ ite_eq_right_iff.mpr fun hv ↦
        absurd (Fin.ext (hv.trans (Fin.val_castLE _ _).symm)) hi)
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]
  simp [c]

/-- **Resolvent recycling identity `\eqref{e:recycle}`** for `inwardStarRelocator`. -/
theorem inwardStarRelocator_recycle (hn : 2 ≤ n) [CompleteSpace X] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : inwardStarDigraph n ≤ G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    (hA₀ : IsMaximalMonotone (A ⟨0, by omega⟩)) (B : Fin (n - 1) → X → X)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolvent G (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B δ
        (inwardStarRelocator G h A B δ γ z) ⟨0, by omega⟩ =
      graphFBResolvent G (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B γ z ⟨0, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  have hκ₀ := digraphDegree_zero_pos_of_le_connected hn hG'_le (inwardStarDigraph_connected hn)
  rw [graphFBResolvent_zero_inwardStar hn hG hh, inwardStarRelocator_apply,
    show (⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub (Fin.isLt (⟨0, by omega⟩ : Fin (n - 1))))⟩ :
      Fin n) = ⟨0, by omega⟩ from rfl, graphFBResolvent_zero_inwardStar hn hG hh]
  have hdeg0 : digraphDegree G (Fin.castLE (Nat.sub_le n 1) ⟨0, by omega⟩) -
      2 * (G.inDegree (Fin.castLE (Nat.sub_le n 1) ⟨0, by omega⟩) : ℝ) =
      digraphDegree G ⟨0, by omega⟩ := by
    have hin : G.inDegree (0 : Fin n) = 0 := hG.inDegree_zero
    simp [show Fin.castLE (Nat.sub_le n 1) ⟨0, by omega⟩ = (0 : Fin n) from rfl, hin]
  rw [hdeg0]; exact resolvent_recycle_aux hA₀ hδ hγ hκ₀ (z ⟨0, by omega⟩)

/-- **Weak convergence (Remark `\label{rema:cheap-Qname}`)** for relocated graph-based
forward-backward iterations using `inwardStarRelocator`. -/
theorem inwardStarIter_convergence (hn : 2 ≤ n) [CompleteSpace X] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : inwardStarDigraph n ≤ G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    {B : Fin (n - 1) → X → X} {β : ℝ} (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β)
    (hB : ∀ j, IsCocoercive β⁻¹ (B j)) (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty) {Γ : Set ℝ}
    (hΓ_pos : ∀ γ ∈ Γ, 0 < γ) (hΓ_upper : ∀ γ ∈ Γ,
      γ * graphCocoConstant (inwardStarDigraph n) (inwardStarEdgeEquiv n) h β < 4)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k) (hγ_mem : ∀ k, γ k ∈ Γ)
    (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf (fun k ↦ ((4 - γ k * graphCocoConstant
      (inwardStarDigraph n) (inwardStarEdgeEquiv n) h β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X), (∀ θBar > 0, zBar ∈ Function.fixedPoints
        (graphFBOp G (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (graphIterZ G
        (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B (inwardStarRelocator G h A B)
        θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (graphIterW G
        (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B (inwardStarRelocator G h A B)
        θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ • kroneckerActLp
            (digraphIncMatrix (inwardStarDigraph n) (inwardStarEdgeEquiv n)) zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X)) (graphIterX G
          (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B (inwardStarRelocator G h A B)
          θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
          (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have : NeZero n := ⟨by omega⟩
  let C : ℝ := (digraphDegree G 0)⁻¹ * Real.sqrt (∑ i : Fin (n - 1), (digraphDegree G
    (Fin.castLE (Nat.sub_le n 1) i) - 2 * (G.inDegree (Fin.castLE (Nat.sub_le n 1) i) : ℝ)) ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; rw [digraphDegree_def]; positivity
  have hL_eq : (fun δ γ' ↦ max 1 (δ / γ' + |1 - δ / γ'| * C)) = inwardStarLipConst G := by
    ext δ γ'; rw [inwardStarLipConst_def, mul_assoc]
  have hL_sum : Summable (fun k ↦ inwardStarLipConst G (γ (k + 1)) (γ k) - 1) := by
    rw [← hL_eq]
    exact summable_affineRelocatorLip_sub_one hC (fun k ↦ hΓ_pos (γ k) (hγ_mem k))
      (hΓ_pos γBar hγBar_mem) hγ_lim hγ_posPart
  exact graphIter_convergence_of_relocator hn hG hG'_le (inwardStarDigraph_connected hn)
    (inwardStarEdgeEquiv n) hh hA hβ hB hzer hΓ_pos hΓ_upper z₀ hθMin hθ_bounds hlamMin
    hlam_ge hγ_mem hγBar_mem hγ_lim (inwardStarRelocator_isFixedPointRelocator hn hG hG'_le hh hA
      hβ hB hθMin hΓ_pos) hL_sum hliminf

/-- **Inward-star resolvent recycling step (Remark `\label{rema:cheap-Qname}` item (i))**: the next
iteration's first resolvent equals `resolvent (A 0) (γ k / κ₀) (κ₀⁻¹ • w_k 0)`, and `z_{k+1}`
updates directly from `w_k` and `x_{k+1, 0}`. -/
theorem inwardStarIter_recycle_step (hn : 2 ≤ n) [CompleteSpace X] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : inwardStarDigraph n ≤ G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    (hA₀ : IsMaximalMonotone (A ⟨0, by omega⟩)) (B : Fin (n - 1) → X → X) {θ γ lam : ℕ → ℝ}
    (hγ : ∀ k, 0 < γ k) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ) :
    let w := graphIterW G (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B
      (inwardStarRelocator G h A B) θ γ lam z₀ k
    let xNext0 := graphIterX G (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B
      (inwardStarRelocator G h A B) θ γ lam z₀ (k + 1) ⟨0, by omega⟩
    xNext0 = resolvent (A ⟨0, by omega⟩) (γ k / digraphDegree G ⟨0, by omega⟩)
        ((digraphDegree G ⟨0, by omega⟩)⁻¹ • w ⟨0, by omega⟩) ∧
      ∀ j : Fin (n - 1), graphIterZ G (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B
          (inwardStarRelocator G h A B) θ γ lam z₀ (k + 1) j =
        (γ (k + 1) / γ k) • w j + (1 - γ (k + 1) / γ k) • ((digraphDegree G
          (Fin.castLE (Nat.sub_le n 1) j) - 2 * (G.inDegree
          (Fin.castLE (Nat.sub_le n 1) j) : ℝ)) • xNext0) := by
  intro w xNext0
  have hx : xNext0 = graphFBResolvent G (inwardStarDigraph n) (inwardStarEdgeEquiv n) h A B
      (γ k) w ⟨0, by omega⟩ := graphIterX_succ_zero_of_recycle hn _ h A B _ θ γ lam z₀ k
    (fun z ↦ inwardStarRelocator_recycle hn hG hG'_le hh hA₀ B (hγ (k + 1)) (hγ k) z)
  refine ⟨by rw [hx, graphFBResolvent_zero_inwardStar hn hG hh], fun j ↦ ?_⟩
  rw [graphIterZ_succ, ← graphIterW_def, inwardStarRelocator_apply,
    show (⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩ : Fin n) = ⟨0, by omega⟩ from rfl]
  change _ = (γ (k + 1) / γ k) • w j + _; rw [hx]

end InwardStar

/-! ### Outward Star-Shaped Subgraph -/

section OutwardStar

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Outward star-shaped spanning tree $\widehat{G}$ with arc set `{(0, j) : 1 ≤ j < n}`
(0-indexed; `{(1, i) : 2 ≤ i ≤ n}` in Corollary `\label{p:graph-FPR-cheap}` item
`\ref{p:outward-star}`). -/
@[expose] def outwardStarDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := (i : ℕ) = 0 ∧ 0 < (j : ℕ)

/-- Definitional unfolding of `outwardStarDigraph`. -/
theorem outwardStarDigraph_def (n : ℕ) :
    outwardStarDigraph n = ⟨fun i j : Fin n ↦ (i : ℕ) = 0 ∧ 0 < (j : ℕ)⟩ := rfl

/-- Adjacency characterization for `outwardStarDigraph`. -/
@[simp, grind =] theorem outwardStarDigraph_adj (n : ℕ) (i j : Fin n) :
    (outwardStarDigraph n).Adj i j ↔ (i : ℕ) = 0 ∧ 0 < (j : ℕ) := Iff.rfl

/-- `outwardStarDigraph n` satisfies the topological ordering `\eqref{e:diG-a1}`. -/
theorem outwardStarDigraph_isOrderedDigraph (n : ℕ) : IsOrderedDigraph (outwardStarDigraph n) :=
  fun _ _ hij ↦ Fin.lt_def.mpr (by have := (outwardStarDigraph_adj n _ _).mp hij; omega)

/-- For `n ≥ 2`, `outwardStarDigraph n` is connected. -/
theorem outwardStarDigraph_connected (hn : 2 ≤ n) :
    (outwardStarDigraph n).toSimpleGraphInclusive.Connected := by
  refine simpleGraph_connected_of_reachable_root hn ⟨0, by omega⟩ fun v ↦ ?_
  by_cases hv : (v : ℕ) = 0
  · have hv' : v = ⟨0, by omega⟩ := Fin.ext hv; rw [hv']
  · exact SimpleGraph.Adj.reachable ⟨Fin.ne_of_val_ne (by dsimp; omega),
      .inl ((outwardStarDigraph_adj n ⟨0, by omega⟩ v).mpr ⟨rfl, Nat.pos_of_ne_zero hv⟩)⟩

/-- Arc enumeration of `outwardStarDigraph n`. -/
@[expose] def outwardStarEdgeEquiv (n : ℕ) :
    Fin (n - 1) ≃ {p : Fin n × Fin n // (outwardStarDigraph n).Adj p.1 p.2} where
  toFun j := ⟨(⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩,
    ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩),
    (outwardStarDigraph_adj n _ _).mpr ⟨rfl, Nat.zero_lt_succ _⟩⟩
  invFun p := ⟨p.1.2.1 - 1,
    Nat.sub_lt_sub_right ((outwardStarDigraph_adj n _ _).mp p.2).2 p.1.2.isLt⟩
  left_inv _ := Fin.ext (by simp)
  right_inv p := by
    have hp := (outwardStarDigraph_adj n _ _).mp p.2
    exact Subtype.ext (Prod.ext (Fin.ext hp.1.symm) (Fin.ext (by dsimp; omega)))

/-- Endpoint projection of `outwardStarEdgeEquiv`. -/
@[simp, grind =] theorem outwardStarEdgeEquiv_apply (n : ℕ) (j : Fin (n - 1)) :
    (outwardStarEdgeEquiv n j).1 =
      (⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩,
       ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩) := rfl

/-- Explicit Moore–Penrose pseudoinverse of `digraphIncMatrix (outwardStarDigraph n)`. -/
@[expose] noncomputable def outwardStarPinv (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) + 1 then (n : ℝ)⁻¹ - 1 else (n : ℝ)⁻¹

/-- Definitional unfolding of `outwardStarPinv`. -/
theorem outwardStarPinv_def (n : ℕ) : outwardStarPinv n = Matrix.of (fun (i : Fin (n - 1))
    (j : Fin n) ↦ if (j : ℕ) = (i : ℕ) + 1 then (n : ℝ)⁻¹ - 1 else (n : ℝ)⁻¹) := rfl

/-- Entrywise evaluation of `outwardStarPinv`. -/
@[simp, grind =] theorem outwardStarPinv_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    outwardStarPinv n i j = if (j : ℕ) = (i : ℕ) + 1 then (n : ℝ)⁻¹ - 1 else (n : ℝ)⁻¹ := rfl

/-- Exact Moore–Penrose pseudoinverse identity for the outward star incidence matrix. -/
theorem pinv_digraphIncMatrix_outwardStar (hn : 2 ≤ n) :
    (digraphIncMatrix (outwardStarDigraph n) (outwardStarEdgeEquiv n)).pinv =
      outwardStarPinv n := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine pinv_eq_of_mul_eq_one_of_mul_eq_sub_mean ?_ ?_
  · ext j₁ j₂
    rw [Matrix.one_apply, pinv_mul_digraphIncMatrix_apply
      (outwardStarDigraph_isOrderedDigraph n).isLoopless]
    simp only [outwardStarEdgeEquiv_apply, outwardStarPinv_apply,
      show (0 : ℕ) ≠ (j₁ : ℕ) + 1 by omega, ↓reduceIte]
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, show (j₂ : ℕ) ≠ (j₁ : ℕ) from fun heq ↦ h (Fin.ext heq.symm)]
  · ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one]
    by_cases hi₁ : (i₁ : ℕ) = 0
    · have hrow : ∀ j : Fin (n - 1),
          digraphIncMatrix (outwardStarDigraph n) (outwardStarEdgeEquiv n) i₁ j = 1 := fun j ↦ by
        simp [digraphIncMatrix_apply, Fin.ext_iff, hi₁]
      have hsum_eq : ∑ j : Fin (n - 1), outwardStarPinv n j i₂ =
          ∑ j : Fin (n - 1), ((n : ℝ)⁻¹ - if (j : ℕ) + 1 = (i₂ : ℕ) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [outwardStarPinv_apply]
          by_cases hji : (i₂ : ℕ) = (j : ℕ) + 1
          · simp [hji]
          · simp [hji, Ne.symm hji]
      simp_rw [hrow, one_mul]
      rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        sum_fin_sub_one_succ_ite, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      by_cases hi₂0 : (i₂ : ℕ) = 0
      · have hi₁z : i₁ = 0 := Fin.ext hi₁
        have hi₂z : i₂ = 0 := Fin.ext hi₂0
        subst hi₁z; subst hi₂z
        simp; field_simp [hn0]
      · have hpos : 0 < (i₂ : ℕ) ∧ (i₂ : ℕ) < n := ⟨by omega, i₂.isLt⟩
        simp [hpos, Fin.ne_of_val_ne (by omega : (i₁ : ℕ) ≠ (i₂ : ℕ))]; field_simp [hn0]; ring
    · rw [Finset.sum_eq_single ⟨(i₁ : ℕ) - 1, by omega⟩]
      · simp only [digraphIncMatrix_apply, outwardStarEdgeEquiv_apply, outwardStarPinv_apply,
          Fin.ext_iff, show (0 : ℕ) ≠ (i₁ : ℕ) by omega, ↓reduceIte,
          Nat.sub_add_cancel (by omega : 1 ≤ (i₁ : ℕ)), neg_one_mul]
        by_cases h12 : i₁ = i₂
        · subst h12; simp
        · have hne : (i₁ : ℕ) ≠ (i₂ : ℕ) := Fin.val_ne_of_ne h12; simp [hne, hne.symm]
      · intro j _ hj
        simp only [digraphIncMatrix_apply, outwardStarEdgeEquiv_apply, Fin.ext_iff]
        simp [show (0 : ℕ) ≠ (i₁ : ℕ) by omega,
          show (j : ℕ) + 1 ≠ (i₁ : ℕ) from fun heq ↦ hj (Fin.ext (by dsimp; omega))]
      · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Closed-form first-node resolvent $\mathbf{x}_0^\gamma(\mathbf{z})$ for `outwardStarDigraph`.
-/
theorem graphFBResolvent_zero_outwardStar (hn : 2 ≤ n) {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (γ : ℝ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolvent G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B γ z ⟨0, by omega⟩ =
      resolvent (A ⟨0, by omega⟩) (γ / digraphDegree G ⟨0, by omega⟩)
        ((digraphDegree G ⟨0, by omega⟩)⁻¹ • ∑ j : Fin (n - 1), z j) := by
  classical
  rw [graphFBResolvent_apply G (outwardStarDigraph n) hG (outwardStarEdgeEquiv n) hh,
    graphFBResolventStep_def]; simp only [↓reduceDIte]
  congr 2; rw [kroneckerActLp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [digraphIncMatrix_apply]

/-- Cheap outward-star fixed-point relocator `\eqref{e:out-star-FPR}` recycling $\mathbf{x}_0$. -/
@[expose] noncomputable def outwardStarRelocator (G : Digraph (Fin n)) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) : PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
  WithLp.toLp 2 fun j : Fin (n - 1) ↦ (δ / γ) • z j - (1 - δ / γ) •
    ((digraphDegree G ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ -
      2 * (G.inDegree ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ)) • graphFBResolvent G
      (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B γ z
      ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩)

/-- Definitional unfolding of `outwardStarRelocator`. -/
theorem outwardStarRelocator_def (G : Digraph (Fin n)) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (δ γ : ℝ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    outwardStarRelocator G h A B δ γ z = WithLp.toLp 2 fun j : Fin (n - 1) ↦
      (δ / γ) • z j - (1 - δ / γ) • ((digraphDegree G ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ -
        2 * (G.inDegree ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ)) • graphFBResolvent G
        (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B γ z
        ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩) := rfl

/-- Coordinatewise evaluation of `outwardStarRelocator`. -/
@[simp, grind =] theorem outwardStarRelocator_apply (G : Digraph (Fin n)) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (j : Fin (n - 1)) :
    outwardStarRelocator G h A B δ γ z j = (δ / γ) • z j - (1 - δ / γ) •
      ((digraphDegree G ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ -
        2 * (G.inDegree ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ)) • graphFBResolvent G
        (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B γ z
        ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩) := rfl

/-- Lipschitz constant for `outwardStarRelocator`. -/
@[expose]
noncomputable def outwardStarLipConst {n : ℕ} [NeZero n] (G : Digraph (Fin n)) (δ γ : ℝ) : ℝ :=
  max 1 (δ / γ + |1 - δ / γ| * (Real.sqrt ((n - 1 : ℕ) : ℝ) / digraphDegree G 0) *
    Real.sqrt (∑ i : Fin (n - 1), (digraphDegree G ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
      2 * (G.inDegree ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ)) ^ 2))

/-- Definitional unfolding of `outwardStarLipConst`. -/
theorem outwardStarLipConst_def {n : ℕ} [NeZero n] (G : Digraph (Fin n)) (δ γ : ℝ) :
    outwardStarLipConst G δ γ = max 1 (δ / γ + |1 - δ / γ| *
      (Real.sqrt ((n - 1 : ℕ) : ℝ) / digraphDegree G 0) * Real.sqrt (∑ i : Fin (n - 1),
        (digraphDegree G ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
          2 * (G.inDegree ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ)) ^ 2)) := rfl

/-- Global Lipschitz bound for `outwardStarRelocator`. -/
theorem outwardStarRelocator_norm_sub_le [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : outwardStarDigraph n ≤ G)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} (hA₀ : IsMaximalMonotone (A 0)) (B : Fin (n - 1) → X → X)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (z w : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    ‖outwardStarRelocator G h A B δ γ z - outwardStarRelocator G h A B δ γ w‖ ≤
      outwardStarLipConst G δ γ * ‖z - w‖ := by
  have hκ₀ : 0 < digraphDegree G 0 :=
    digraphDegree_zero_pos_of_le_connected hn hG'_le (outwardStarDigraph_connected hn)
  have hrew : ∀ u : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      outwardStarRelocator G h A B δ γ u = WithLp.toLp 2 fun j : Fin (n - 1) ↦
        (δ / γ) • u j + (1 - δ / γ) • ((-(digraphDegree G ⟨(j : ℕ) + 1,
            Nat.add_lt_of_lt_sub j.isLt⟩ - 2 * (G.inDegree ⟨(j : ℕ) + 1,
            Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ))) •
          graphFBResolvent G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B γ u 0) :=
    fun u ↦ by
      ext j; rw [outwardStarRelocator_apply, sub_eq_add_neg, ← smul_neg, ← neg_smul]; rfl
  rw [hrew z, hrew w, outwardStarLipConst_def]
  let c : Fin (n - 1) → ℝ := fun i ↦ -(digraphDegree G ⟨(i : ℕ) + 1,
    Nat.add_lt_of_lt_sub i.isLt⟩ - 2 * (G.inDegree ⟨(i : ℕ) + 1,
    Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ))
  have hsq : ∑ i : Fin (n - 1), c i ^ 2 = ∑ i : Fin (n - 1),
      (digraphDegree G ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        2 * (G.inDegree ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ neg_sq _
  rw [← hsq]
  refine affineRelocator_norm_sub_le c
    (fun γ' u ↦ graphFBResolvent G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B γ' u 0)
    (Real.sqrt ((n - 1 : ℕ) : ℝ) / digraphDegree G 0) hδ hγ (fun u v ↦ ?_) z w
  have h0_eq : (⟨0, by omega⟩ : Fin n) = 0 := rfl
  rw [← h0_eq, graphFBResolvent_zero_outwardStar hn hG hh,
    graphFBResolvent_zero_outwardStar hn hG hh, h0_eq]
  have hlip := norm_resolvent_zero_sub_le hA₀ hγ hκ₀ (∑ j : Fin (n - 1), u j)
    (∑ j : Fin (n - 1), v j)
  rw [← Finset.sum_sub_distrib] at hlip
  have hcs : (∑ j : Fin (n - 1), ‖u j - v j‖) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * ‖u - v‖ ^ 2 := by
    simpa [PiLp.norm_sq_eq_of_L2] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin (n - 1))) (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖u j - v j‖)
  have hsum_le : ∑ j : Fin (n - 1), ‖u j - v j‖ ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) * ‖u - v‖ :=
    le_of_sq_le_sq (hcs.trans_eq (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  calc ‖resolvent (A 0) (γ / digraphDegree G 0) ((digraphDegree G 0)⁻¹ • ∑ j, u j) -
          resolvent (A 0) (γ / digraphDegree G 0) ((digraphDegree G 0)⁻¹ • ∑ j, v j)‖
      ≤ (digraphDegree G 0)⁻¹ * ‖∑ j : Fin (n - 1), (u j - v j)‖ := hlip
    _ ≤ (digraphDegree G 0)⁻¹ * ∑ j : Fin (n - 1), ‖u j - v j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hκ₀.le)
    _ ≤ (digraphDegree G 0)⁻¹ * (Real.sqrt ((n - 1 : ℕ) : ℝ) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hκ₀.le)
    _ = (Real.sqrt ((n - 1 : ℕ) : ℝ) / digraphDegree G 0) * ‖u - v‖ := by ring

/-- **Corollary `\label{p:graph-FPR-cheap}` item `\ref{p:outward-star}`**: `outwardStarRelocator`
defines fixed-point relocators for `graphFBOp` on `outwardStarDigraph n`. -/
theorem outwardStarRelocator_isFixedPointRelocator [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : outwardStarDigraph n ≤ G)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ
      (fun γ ↦ graphFBOp G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B θ γ)
      (outwardStarRelocator G h A B) (outwardStarLipConst G) := by
  refine isFixedPointRelocator_of_pinv hn hG hG'_le (outwardStarDigraph_connected hn) _ hh hA hβ hB
    hθ hΓ (pinv_digraphIncMatrix_outwardStar hn) (fun j ↦ ?_)
    (fun δ γ z j ↦ by rw [outwardStarRelocator_apply, sub_eq_add_neg, ← smul_neg, ← neg_smul])
    (fun _ _ _ _ ↦ by rw [outwardStarLipConst_def]; exact le_max_left _ _)
    (fun γ hγ δ hδ z w ↦ outwardStarRelocator_norm_sub_le hn hG hG'_le hh (hA 0) B (hΓ hδ) (hΓ hγ)
      z w)
  let c : Fin n → ℝ := fun i ↦ digraphDegree G i - 2 * (G.inDegree i : ℝ)
  have hr : ∑ i : Fin n, outwardStarPinv n j i * c i =
      (n : ℝ)⁻¹ * (∑ i : Fin n, c i) - ∑ i : Fin n, if (i : ℕ) = (j : ℕ) + 1 then c i else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [outwardStarPinv_apply]; split_ifs <;> ring
  rw [hr, sum_digraphDegree_sub_two_inDegree G, mul_zero, zero_sub,
    Finset.sum_eq_single (⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : Fin n)
      (fun i _ hi ↦ ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext hv) hi)
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]
  simp [c]

/-- **Resolvent recycling identity `\eqref{e:recycle}`** for `outwardStarRelocator`. -/
theorem outwardStarRelocator_recycle (hn : 2 ≤ n) [CompleteSpace X] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : outwardStarDigraph n ≤ G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    (hA₀ : IsMaximalMonotone (A ⟨0, by omega⟩)) (B : Fin (n - 1) → X → X)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolvent G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B δ
        (outwardStarRelocator G h A B δ γ z) ⟨0, by omega⟩ =
      graphFBResolvent G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B γ z
        ⟨0, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  have hκ₀ := digraphDegree_zero_pos_of_le_connected hn hG'_le (outwardStarDigraph_connected hn)
  rw [graphFBResolvent_zero_outwardStar hn hG hh, graphFBResolvent_zero_outwardStar hn hG hh]
  have hsum_term :
      ∑ j : Fin (n - 1), (1 - δ / γ) •
        ((digraphDegree G ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ -
          2 * (G.inDegree ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ)) •
          graphFBResolvent G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B γ z
            ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩) =
      ∑ j : Fin (n - 1), (1 - δ / γ) •
        ((digraphDegree G ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ -
          2 * (G.inDegree ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ)) •
          graphFBResolvent G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B γ z
            ⟨0, by omega⟩) := rfl
  have hsum : ∑ j : Fin (n - 1), outwardStarRelocator G h A B δ γ z j =
      (δ / γ) • ∑ j : Fin (n - 1), z j + (1 - δ / γ) • (digraphDegree G ⟨0, by omega⟩ •
        resolvent (A ⟨0, by omega⟩) (γ / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ • ∑ j : Fin (n - 1), z j)) := by
    simp only [outwardStarRelocator_apply, Finset.sum_sub_distrib]
    rw [hsum_term, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_smul,
      sum_tail_digraphDegree_sub_two_inDegree hn hG, neg_smul, smul_neg, sub_neg_eq_add,
      graphFBResolvent_zero_outwardStar hn hG hh]
  rw [hsum]; exact resolvent_recycle_aux hA₀ hδ hγ hκ₀ (∑ j : Fin (n - 1), z j)

/-- **Weak convergence (Remark `\label{rema:cheap-Qname}`)** for relocated graph-based
forward-backward iterations using `outwardStarRelocator`. -/
theorem outwardStarIter_convergence (hn : 2 ≤ n) [CompleteSpace X] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : outwardStarDigraph n ≤ G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    {B : Fin (n - 1) → X → X} {β : ℝ} (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β)
    (hB : ∀ j, IsCocoercive β⁻¹ (B j)) (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty) {Γ : Set ℝ}
    (hΓ_pos : ∀ γ ∈ Γ, 0 < γ) (hΓ_upper : ∀ γ ∈ Γ,
      γ * graphCocoConstant (outwardStarDigraph n) (outwardStarEdgeEquiv n) h β < 4)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k) (hγ_mem : ∀ k, γ k ∈ Γ)
    (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf (fun k ↦ ((4 - γ k * graphCocoConstant
      (outwardStarDigraph n) (outwardStarEdgeEquiv n) h β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X), (∀ θBar > 0, zBar ∈ Function.fixedPoints
        (graphFBOp G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (graphIterZ G
        (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B (outwardStarRelocator G h A B)
        θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (graphIterW G
        (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B (outwardStarRelocator G h A B)
        θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ • kroneckerActLp
            (digraphIncMatrix (outwardStarDigraph n) (outwardStarEdgeEquiv n)) zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X)) (graphIterX G
          (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B (outwardStarRelocator G h A B)
          θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
          (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have : NeZero n := ⟨by omega⟩
  let C : ℝ := (Real.sqrt ((n - 1 : ℕ) : ℝ) / digraphDegree G 0) * Real.sqrt (∑ i : Fin (n - 1),
    (digraphDegree G ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
      2 * (G.inDegree ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ)) ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; rw [digraphDegree_def]; positivity
  have hL_eq : (fun δ γ' ↦ max 1 (δ / γ' + |1 - δ / γ'| * C)) = outwardStarLipConst G := by
    ext δ γ'; rw [outwardStarLipConst_def, mul_assoc]
  have hL_sum : Summable (fun k ↦ outwardStarLipConst G (γ (k + 1)) (γ k) - 1) := by
    rw [← hL_eq]
    exact summable_affineRelocatorLip_sub_one hC (fun k ↦ hΓ_pos (γ k) (hγ_mem k))
      (hΓ_pos γBar hγBar_mem) hγ_lim hγ_posPart
  exact graphIter_convergence_of_relocator hn hG hG'_le (outwardStarDigraph_connected hn)
    (outwardStarEdgeEquiv n) hh hA hβ hB hzer hΓ_pos hΓ_upper z₀ hθMin hθ_bounds hlamMin
    hlam_ge hγ_mem hγBar_mem hγ_lim (outwardStarRelocator_isFixedPointRelocator hn hG hG'_le hh hA
      hβ hB hθMin hΓ_pos) hL_sum hliminf

/-- **Outward-star resolvent recycling step (Remark `\label{rema:cheap-Qname}` item (ii))**: the
next iteration's first resolvent equals `resolvent (A 0) (γ k / κ₀) (κ₀⁻¹ • ∑ j, w_k j)`, and
`z_{k+1}` updates directly from `w_k` and `x_{k+1, 0}`. -/
theorem outwardStarIter_recycle_step (hn : 2 ≤ n) [CompleteSpace X] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : outwardStarDigraph n ≤ G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    (hA₀ : IsMaximalMonotone (A ⟨0, by omega⟩)) (B : Fin (n - 1) → X → X) {θ γ lam : ℕ → ℝ}
    (hγ : ∀ k, 0 < γ k) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ) :
    let w := graphIterW G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B
      (outwardStarRelocator G h A B) θ γ lam z₀ k
    let xNext0 := graphIterX G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B
      (outwardStarRelocator G h A B) θ γ lam z₀ (k + 1) ⟨0, by omega⟩
    xNext0 = resolvent (A ⟨0, by omega⟩) (γ k / digraphDegree G ⟨0, by omega⟩)
        ((digraphDegree G ⟨0, by omega⟩)⁻¹ • ∑ i : Fin (n - 1), w i) ∧
      ∀ j : Fin (n - 1), graphIterZ G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B
          (outwardStarRelocator G h A B) θ γ lam z₀ (k + 1) j =
        (γ (k + 1) / γ k) • w j - (1 - γ (k + 1) / γ k) • ((digraphDegree G
          ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ - 2 * (G.inDegree
          ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ)) • xNext0) := by
  intro w xNext0
  have hx : xNext0 = graphFBResolvent G (outwardStarDigraph n) (outwardStarEdgeEquiv n) h A B
      (γ k) w ⟨0, by omega⟩ := graphIterX_succ_zero_of_recycle hn _ h A B _ θ γ lam z₀ k
    (fun z ↦ outwardStarRelocator_recycle hn hG hG'_le hh hA₀ B (hγ (k + 1)) (hγ k) z)
  refine ⟨by rw [hx, graphFBResolvent_zero_outwardStar hn hG hh], fun j ↦ ?_⟩
  rw [graphIterZ_succ, ← graphIterW_def, outwardStarRelocator_apply,
    show (⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub j.isLt)⟩ : Fin n) = ⟨0, by omega⟩ from rfl]
  change _ = (γ (k + 1) / γ k) • w j - _; rw [hx]

end OutwardStar

end Papers.arxiv_2601_15531
