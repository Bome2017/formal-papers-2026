module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjiao Zhu, Xianchao Xiu, Yongyang Xiong,
   Wanquan Liu, "An Alternating Minimization Algorithm for Federated Sparse Orthogonal
   Nonnegative Matrix Factorization", arXiv:2610.21455 (v1), https://arxiv.org/abs/2610.21455.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21455.AlgorithmSetup
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Basis Descent and Stationarity Residual Bounds

Formalizes the local basis-update sufficient descent inequalities and the first-order
stationarity residual bound for Algorithm 2 of *An Alternating Minimization Algorithm for
Federated Sparse Orthogonal Nonnegative Matrix Factorization* (`arXiv:2610.21455v1`), proved
under standard Lean axioms:

1. Cross-evaluation difference bounds along Euclidean segments between feasible basis iterates
   (`abs_localLoss_cross_eval_le`, `localLoss_cross_eval_le`), proved via the Mean Value Theorem
   along `[0, 1]` and affine propagation of cross-Lipschitz continuity.
2. Single-step cross-evaluated basis descent (`basis_step_descent`), unweighted round-wise
   global-objective basis descent (`roundwise_U_descent_unweighted`), and `L_{3,p}^2`-weighted
   round-wise global-objective basis descent (`roundwise_U_descent`).
3. Nonnegativity and normal-cone Fermat upper bound on the local basis stationarity residual
   (`localUResidual_nonneg`, `local_U_residual_bound`).

## Main declarations

- `Papers.«arxiv-2610.21455».abs_localLoss_cross_eval_le`,
  `Papers.«arxiv-2610.21455».localLoss_cross_eval_le`.
- `Papers.«arxiv-2610.21455».basis_step_descent`,
  `Papers.«arxiv-2610.21455».roundwise_U_descent_unweighted`,
  `Papers.«arxiv-2610.21455».roundwise_U_descent`.
- `Papers.«arxiv-2610.21455».localUResidual_nonneg`,
  `Papers.«arxiv-2610.21455».local_U_residual_bound`.

## Source correspondence

Read against `JOTA.tex` (`arXiv:2610.21455v1`, Section 3.4 and
Appendices A.3–A.4: `\label{LeA.3}`, `\label{LeA.4}`, `\eqref{U_cross_eval_error}`,
`\eqref{U_single_cross_descent}`, `\eqref{57}`, `\eqref{roundwise_U_descent_extended}`).
See `README.md#formalization-notes` for notes on zero client data matrices (`L_{3,a} > 0` and
`L_{3,i} > 0`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_21455

section BasisDescent

private lemma hasDerivAt_localLoss_segment {d r n : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (U₁ U₂ : Matrix (Fin d) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ localLoss X (U₁ + s • (U₂ - U₁)) V)
      ⟪gradULocalLoss X (U₁ + t • (U₂ - U₁)) V, U₂ - U₁⟫_ℝ t := by
  let γ : ℝ → Matrix (Fin d) (Fin r) ℝ := fun s ↦ U₁ + s • (U₂ - U₁)
  let g : Matrix (Fin d) (Fin r) ℝ := gradULocalLoss X (γ t) V
  have hsub : ∀ s : ℝ, γ s - γ t = (s - t) • (U₂ - U₁) := fun s ↦ by
    simp only [γ, add_sub_add_left_eq_sub, sub_smul]
  have hbig : (fun s : ℝ ↦ γ s - γ t) =O[𝓝 t] (fun s : ℝ ↦ s - t) := by
    refine Asymptotics.IsBigO.of_bound ‖U₂ - U₁‖ (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [hsub s, norm_smul, mul_comm]
  have hcont : Tendsto γ (𝓝 t) (𝓝 (γ t)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    exact hbig.trans_tendsto ((continuous_id.sub continuous_const).tendsto' t 0 (sub_self t))
  have hgrad := hasGradientAt_iff_isLittleO.1 (hasGradientAt_localLoss_U X (γ t) V)
  have ho : (fun s : ℝ ↦ localLoss X (γ s) V - localLoss X (γ t) V - ⟪g, γ s - γ t⟫_ℝ) =o[𝓝 t]
      (fun s : ℝ ↦ s - t) :=
    (hgrad.comp_tendsto hcont).trans_isBigO hbig
  rw [hasDerivAt_iff_isLittleO]
  refine ho.congr_left fun s ↦ ?_
  have hinner : ⟪g, γ s - γ t⟫_ℝ = (s - t) • ⟪g, U₂ - U₁⟫_ℝ := by
    have hsmul : ⟪(s - t) • (U₂ - U₁), g⟫_ℝ = (s - t) * ⟪U₂ - U₁, g⟫_ℝ := by
      simpa only [conj_trivial] using Matrix.frobenius_inner_smul_left (s - t) (U₂ - U₁) g
    rw [hsub s, real_inner_comm, hsmul, real_inner_comm, smul_eq_mul]
  rw [hinner]

/-- Two-sided cross-evaluation difference bound along the Euclidean segment between two feasible
basis matrices: even though the segment `(1 - t) U₁ + t U₂` may leave `orthogonalNonnegSet`,
integrating the partial gradient difference along `t ∈ [0, 1]` bounds the second-order mixed
difference of `localLoss`. -/
theorem abs_localLoss_cross_eval_le {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ} (hL₁ : HasCrossULip seq L₁)
    (p : Fin m) {U₁ U₂ : Matrix (Fin (d p)) (Fin r) ℝ}
    (hU₁ : U₁ ∈ orthogonalNonnegSet (d p) r) (hU₂ : U₂ ∈ orthogonalNonnegSet (d p) r)
    {V₁ V₂ : Matrix (Fin r) (Fin n) ℝ}
    (hV₁ : IsGeneratedV seq V₁) (hV₂ : IsGeneratedV seq V₂) :
    |(localLoss (seq.X p) U₂ V₁ - localLoss (seq.X p) U₂ V₂) -
      (localLoss (seq.X p) U₁ V₁ - localLoss (seq.X p) U₁ V₂)| ≤
        L₁ p * ‖V₁ - V₂‖ * ‖U₂ - U₁‖ := by
  let ψ : ℝ → ℝ := fun t ↦
    localLoss (seq.X p) (U₁ + t • (U₂ - U₁)) V₁ -
      localLoss (seq.X p) (U₁ + t • (U₂ - U₁)) V₂
  let ψ' : ℝ → ℝ := fun t ↦
    ⟪gradULocalLoss (seq.X p) (U₁ + t • (U₂ - U₁)) V₁ -
      gradULocalLoss (seq.X p) (U₁ + t • (U₂ - U₁)) V₂, U₂ - U₁⟫_ℝ
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Set.Icc 0 1) t := by
    intro t _
    have h1 := hasDerivAt_localLoss_segment (seq.X p) U₁ U₂ V₁ t
    have h2 := hasDerivAt_localLoss_segment (seq.X p) U₁ U₂ V₂ t
    have hsub := h1.sub h2
    rw [← inner_sub_left] at hsub
    exact hsub.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ L₁ p * ‖V₁ - V₂‖ * ‖U₂ - U₁‖ := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right
        (norm_gradULocalLoss_diff_le_on_segment hL₁ p hU₁ hU₂ hV₁ hV₂ ht.1 ht.2)
        (norm_nonneg _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc 0 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have hψ0 : ψ 0 = localLoss (seq.X p) U₁ V₁ - localLoss (seq.X p) U₁ V₂ := by
    simp [ψ]
  have hψ1 : ψ 1 = localLoss (seq.X p) U₂ V₁ - localLoss (seq.X p) U₂ V₂ := by
    simp [ψ]
  rw [hψ1, hψ0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact hmvt

/-- One-sided cross-evaluation difference bound for `localLoss` between feasible basis matrices
`U₁, U₂ ∈ orthogonalNonnegSet (d p) r` and generated shared-factor iterates `V₁, V₂`. -/
theorem localLoss_cross_eval_le {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ} (hL₁ : HasCrossULip seq L₁)
    (p : Fin m) {U₁ U₂ : Matrix (Fin (d p)) (Fin r) ℝ}
    (hU₁ : U₁ ∈ orthogonalNonnegSet (d p) r) (hU₂ : U₂ ∈ orthogonalNonnegSet (d p) r)
    {V₁ V₂ : Matrix (Fin r) (Fin n) ℝ}
    (hV₁ : IsGeneratedV seq V₁) (hV₂ : IsGeneratedV seq V₂) :
    (localLoss (seq.X p) U₂ V₁ - localLoss (seq.X p) U₂ V₂) -
      (localLoss (seq.X p) U₁ V₁ - localLoss (seq.X p) U₁ V₂) ≤
        L₁ p * ‖V₁ - V₂‖ * ‖U₂ - U₁‖ :=
  (le_abs_self _).trans (abs_localLoss_cross_eval_le hL₁ p hU₁ hU₂ hV₁ hV₂)

/-- Single-step cross-evaluated descent of `localLoss` across local basis update `k` at fixed
shared iterate `seq.V (s + 1)`, combining global minimality of `seq.U p s (k + 1)` on the
proximal basis subproblem with `localLoss_cross_eval_le` and Young's inequality. -/
theorem basis_step_descent {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ}
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁) (hmin : HasBasisGlobalMin seq)
    (p : Fin m) {s k : ℕ} (hs : 1 ≤ s) (hk : k < seq.τ) :
    localLoss (seq.X p) (seq.U p s (k + 1)) (seq.V (s + 1)) -
      localLoss (seq.X p) (seq.U p s k) (seq.V (s + 1)) ≤
        -(seq.ρ₁ / 4) * ‖seq.ΔU p s k‖ ^ 2 +
          (L₁ p ^ 2 / seq.ρ₁) * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 := by
  have hρ₁ : 0 < seq.ρ₁ := htraj.ρ₁_pos
  have hUk : seq.U p s k ∈ orthogonalNonnegSet (d p) r := htraj.U_mem p s k hs hk.le
  have hUk1 : seq.U p s (k + 1) ∈ orthogonalNonnegSet (d p) r := htraj.U_mem p s (k + 1) hs hk
  have hopt :
      basisSubproblemObj (seq.X p) (seq.Vloc p s k) seq.ρ₁ (seq.U p s k) (seq.U p s (k + 1)) ≤
        basisSubproblemObj (seq.X p) (seq.Vloc p s k) seq.ρ₁ (seq.U p s k) (seq.U p s k) :=
    hmin.isMinOn p hs hk hUk
  rw [basisSubproblemObj_def, basisSubproblemObj_def, ← seq.ΔU_def p s k,
    sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hopt
  have hcross := localLoss_cross_eval_le hL₁ p hUk hUk1
    (htraj.isGeneratedV_V (Nat.le_add_left 1 s))
    (isGeneratedV_Vloc (p := p) hs hk.le)
  rw [← seq.ΔU_def p s k, norm_sub_rev (seq.V (s + 1)) (seq.Vloc p s k)] at hcross
  have hyoung : L₁ p * ‖seq.Vloc p s k - seq.V (s + 1)‖ * ‖seq.ΔU p s k‖ ≤
      (seq.ρ₁ / 4) * ‖seq.ΔU p s k‖ ^ 2 +
        (L₁ p ^ 2 / seq.ρ₁) * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 := by
    have hsq : 0 ≤
        ((seq.ρ₁ / 2) * ‖seq.ΔU p s k‖ - L₁ p * ‖seq.Vloc p s k - seq.V (s + 1)‖) ^ 2 /
          seq.ρ₁ :=
      div_nonneg (sq_nonneg _) hρ₁.le
    have hid :
        ((seq.ρ₁ / 2) * ‖seq.ΔU p s k‖ - L₁ p * ‖seq.Vloc p s k - seq.V (s + 1)‖) ^ 2 /
          seq.ρ₁ =
        (seq.ρ₁ / 4) * ‖seq.ΔU p s k‖ ^ 2 +
          (L₁ p ^ 2 / seq.ρ₁) * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 -
          L₁ p * ‖seq.Vloc p s k - seq.V (s + 1)‖ * ‖seq.ΔU p s k‖ := by
      field_simp [hρ₁.ne']
      ring
    linarith
  linarith

/-- Unweighted round-wise global-objective descent as local basis iterates advance from
`seq.U p s 0` to `seq.U p (s + 1) 0` at fixed shared matrix `seq.V (s + 1)`. -/
theorem roundwise_U_descent_unweighted {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ}
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁) (hmin : HasBasisGlobalMin seq)
    {s : ℕ} (hs : 1 ≤ s) :
    globalObj seq.X seq.μ (fun p ↦ seq.U p (s + 1) 0) (seq.V (s + 1)) -
      globalObj seq.X seq.μ (fun p ↦ seq.U p s 0) (seq.V (s + 1)) ≤
        -(seq.ρ₁ / (4 * (m : ℝ))) * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.ΔU p s k‖ ^ 2 +
        (1 / ((m : ℝ) * seq.ρ₁)) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 := by
  rw [globalObj_def, globalObj_def, add_sub_add_right_eq_sub, avgLocalLoss_def, avgLocalLoss_def,
    ← mul_sub, ← Finset.sum_sub_distrib]
  have hp : ∀ p : Fin m,
      localLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V (s + 1)) -
        localLoss (seq.X p) (seq.U p s 0) (seq.V (s + 1)) ≤
      -(seq.ρ₁ / 4) * ∑ k ∈ Finset.range seq.τ, ‖seq.ΔU p s k‖ ^ 2 +
        seq.ρ₁⁻¹ * ∑ k ∈ Finset.range seq.τ, L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 := by
    intro p
    rw [htraj.U_succ_zero p hs,
      ← Finset.sum_range_sub (fun k ↦ localLoss (seq.X p) (seq.U p s k) (seq.V (s + 1))) seq.τ]
    refine (Finset.sum_le_sum fun k hk ↦
      basis_step_descent htraj hL₁ hmin p hs (Finset.mem_range.1 hk)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [div_eq_mul_inv]
    ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hp p)
    (inv_nonneg.2 (Nat.cast_nonneg m))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Weighted round-wise global-objective descent across local basis updates in communication round
`s`, bounding `F({U_p^{s+1, 0}}, V^{s+1}) - F({U_p^{s, 0}}, V^{s+1})` in terms of the
`localUGradLip (seq.X p) ^ 2`-weighted basis step differences normalized by `seq.L3_max ^ 2` and
the cross-drift error to `seq.V (s + 1)`. -/
theorem roundwise_U_descent {m : ℕ} [NeZero m] {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ}
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁) (hmin : HasBasisGlobalMin seq)
    {s : ℕ} (hs : 1 ≤ s) :
    globalObj seq.X seq.μ (fun p ↦ seq.U p (s + 1) 0) (seq.V (s + 1)) -
      globalObj seq.X seq.μ (fun p ↦ seq.U p s 0) (seq.V (s + 1)) ≤
        -(seq.ρ₁ / (4 * (m : ℝ) * seq.L3_max ^ 2)) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 +
        (1 / ((m : ℝ) * seq.ρ₁)) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V (s + 1)‖ ^ 2 := by
  have hρ₁ : 0 ≤ seq.ρ₁ := htraj.ρ₁_pos.le
  refine (roundwise_U_descent_unweighted htraj hL₁ hmin hs).trans (add_le_add_left ?_ _)
  by_cases hL3 : seq.L3_max = 0
  · rw [hL3]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
      neg_zero, zero_mul]
    have hnn : 0 ≤ (seq.ρ₁ / (4 * (m : ℝ))) *
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.ΔU p s k‖ ^ 2 :=
      mul_nonneg (div_nonneg hρ₁ (mul_nonneg (by norm_num) (Nat.cast_nonneg m)))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  · have hsq_pos : 0 < seq.L3_max ^ 2 := sq_pos_of_ne_zero hL3
    have hterm : ∀ p : Fin m, ∀ k : ℕ,
        localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 ≤
          seq.L3_max ^ 2 * ‖seq.ΔU p s k‖ ^ 2 := fun p k ↦
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (localUGradLip_nonneg (seq.X p)) (seq.le_L3_max p) 2) (sq_nonneg _)
    have hsum_le :
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 ≤
          seq.L3_max ^ 2 * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.ΔU p s k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hterm p k
    have hcoeff_nn : 0 ≤ seq.ρ₁ / (4 * (m : ℝ) * seq.L3_max ^ 2) :=
      div_nonneg hρ₁ (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) hsq_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
    have hid : (seq.ρ₁ / (4 * (m : ℝ) * seq.L3_max ^ 2)) *
        (seq.L3_max ^ 2 * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.ΔU p s k‖ ^ 2) =
        (seq.ρ₁ / (4 * (m : ℝ))) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.ΔU p s k‖ ^ 2 := by
      have hsq_ne : seq.L3_max ^ 2 ≠ 0 := hsq_pos.ne'
      calc (seq.ρ₁ / (4 * (m : ℝ) * seq.L3_max ^ 2)) *
              (seq.L3_max ^ 2 * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.ΔU p s k‖ ^ 2)
          = ((seq.ρ₁ / (4 * (m : ℝ))) * ((seq.L3_max ^ 2)⁻¹ * seq.L3_max ^ 2)) *
              ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.ΔU p s k‖ ^ 2 := by
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
        _ = (seq.ρ₁ / (4 * (m : ℝ))) *
              ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.ΔU p s k‖ ^ 2 := by
            rw [inv_mul_cancel₀ hsq_ne, mul_one]
    linarith

end BasisDescent

section BasisResidual

/-- The local basis stationarity residual `seq.localUResidual p s k` is nonnegative. -/
theorem localUResidual_nonneg {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) (p : Fin m) (s k : ℕ) :
    0 ≤ seq.localUResidual p s k := by
  rw [seq.localUResidual_def]
  exact sq_nonneg _

/-- Upper bound on the local basis stationarity residual `seq.localUResidual p s k` in terms of
the squared local `V`-drift `‖seq.Vloc p s k - seq.V s‖ ^ 2` and squared basis update step
`‖seq.ΔU p s k‖ ^ 2`, obtained from constrained Fermat optimality in the limiting normal cone to
`orthogonalNonnegSet (d p) r`. -/
theorem local_U_residual_bound {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ}
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁) (hmin : HasBasisGlobalMin seq)
    (p : Fin m) {s k : ℕ} (hs : 1 ≤ s) (hk : k < seq.τ) :
    seq.localUResidual p s k ≤
      2 * L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 + 2 * seq.ρ₁ ^ 2 * ‖seq.ΔU p s k‖ ^ 2 := by
  have hρ₁ : 0 ≤ seq.ρ₁ := htraj.ρ₁_pos.le
  have hUk1 : seq.U p s (k + 1) ∈ orthogonalNonnegSet (d p) r := htraj.U_mem p s (k + 1) hs hk
  let Z : Matrix (Fin (d p)) (Fin r) ℝ :=
    -gradBasisSubproblemObj (seq.X p) (seq.Vloc p s k) seq.ρ₁ (seq.U p s k) (seq.U p s (k + 1))
  have hZ : Z ∈ VariationalAnalysis.innerLimitingNormalCone
      (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)) :=
    neg_grad_mem_innerLimitingNormalCone_of_isMinOn hUk1 (hmin.isMinOn p hs hk)
      (hasGradientAt_basisSubproblemObj (seq.X p) (seq.Vloc p s k) seq.ρ₁
        (seq.U p s k) (seq.U p s (k + 1)))
  let M : Matrix (Fin (d p)) (Fin r) ℝ :=
    gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) + Z
  have hM_mem : M ∈ {M' | ∃ Z' ∈ VariationalAnalysis.innerLimitingNormalCone
      (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)),
    M' = gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) + Z'} := ⟨Z, hZ, rfl⟩
  have hdist : Metric.infDist (0 : Matrix (Fin (d p)) (Fin r) ℝ)
      {M' | ∃ Z' ∈ VariationalAnalysis.innerLimitingNormalCone
          (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)),
        M' = gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) + Z'} ≤ ‖M‖ :=
    (Metric.infDist_le_dist_of_mem hM_mem).trans_eq (dist_zero_left M)
  have hres_le : seq.localUResidual p s k ≤ ‖M‖ ^ 2 := by
    rw [seq.localUResidual_def]
    exact pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
  let A : Matrix (Fin (d p)) (Fin r) ℝ :=
    gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) -
      gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k)
  let B : Matrix (Fin (d p)) (Fin r) ℝ := seq.ρ₁ • seq.ΔU p s k
  have hM_eq : M = A - B := by
    simp only [M, Z, A, B, gradBasisSubproblemObj_def, ← seq.ΔU_def p s k]
    abel
  have hAB : ‖M‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
    rw [hM_eq]
    have htri : ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
    have hsq1 : ‖A - B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
  have hA_norm : ‖A‖ ≤ L₁ p * ‖seq.Vloc p s k - seq.V s‖ := by
    have hseg := norm_gradULocalLoss_diff_le_on_segment hL₁ p hUk1 hUk1
      (htraj.isGeneratedV_V hs)
      (isGeneratedV_Vloc (p := p) hs hk.le) le_rfl zero_le_one
    simpa only [zero_smul, add_zero, A, norm_sub_rev (seq.V s) (seq.Vloc p s k)] using hseg
  have hA_sq : ‖A‖ ^ 2 ≤ L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 := by
    calc ‖A‖ ^ 2
        ≤ (L₁ p * ‖seq.Vloc p s k - seq.V s‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg A) hA_norm 2
      _ = L₁ p ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 := mul_pow _ _ 2
  have hB_sq : ‖B‖ ^ 2 = seq.ρ₁ ^ 2 * ‖seq.ΔU p s k‖ ^ 2 := by
    simp only [B, norm_smul, Real.norm_of_nonneg hρ₁, mul_pow]
  linarith

/-- When `X = 0` and `U` has orthonormal columns, `localLoss 0 U V = ‖V‖_F^2` is independent of
`U`. -/
theorem localLoss_zero_of_isOrthonormalCols {d r n : ℕ}
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    localLoss 0 U V = ‖V‖ ^ 2 := by
  have hnorm : ∀ {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ),
      ‖A‖ ^ 2 = ((Aᵀ * A).trace) := by
    intro p q A
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [localLoss_def, zero_sub, norm_neg, hnorm (U * V), hnorm V, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U V, Matrix.isOrthonormalCols_iff.1 hU,
    Matrix.one_mul]

/-- When client `p` has zero data matrix `seq.X p = 0`, every feasible basis iterate
`seq.U p s (k + 1)` is a global minimizer of `U ↦ localLoss 0 U (seq.V s)` on
`orthogonalNonnegSet (d p) r`, so `seq.localUResidual p s k = 0`. -/
theorem localUResidual_eq_zero_of_X_eq_zero {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq)
    (p : Fin m) (hXp : seq.X p = 0) {s k : ℕ} (hs : 1 ≤ s) (hk : k < seq.τ) :
    seq.localUResidual p s k = 0 := by
  have hUk1 : seq.U p s (k + 1) ∈ orthogonalNonnegSet (d p) r := htraj.U_mem p s (k + 1) hs hk
  have hmin0 : IsMinOn (fun U ↦ localLoss (seq.X p) U (seq.V s))
      (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)) := by
    intro U hU
    change localLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) ≤
      localLoss (seq.X p) U (seq.V s)
    rw [hXp, localLoss_zero_of_isOrthonormalCols (mem_orthogonalNonnegSet_iff.1 hUk1).2,
      localLoss_zero_of_isOrthonormalCols (mem_orthogonalNonnegSet_iff.1 hU).2]
  have hZ : -gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) ∈
      VariationalAnalysis.innerLimitingNormalCone
        (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)) :=
    neg_grad_mem_innerLimitingNormalCone_of_isMinOn hUk1 hmin0
      (hasGradientAt_localLoss_U (seq.X p) (seq.U p s (k + 1)) (seq.V s))
  have h0_mem : (0 : Matrix (Fin (d p)) (Fin r) ℝ) ∈
      {M | ∃ Z ∈ VariationalAnalysis.innerLimitingNormalCone
          (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)),
        M = gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) + Z} :=
    ⟨-gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s), hZ, (add_neg_cancel _).symm⟩
  have hdist0 : Metric.infDist (0 : Matrix (Fin (d p)) (Fin r) ℝ)
      {M | ∃ Z ∈ VariationalAnalysis.innerLimitingNormalCone
          (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)),
        M = gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) + Z} = 0 :=
    le_antisymm ((Metric.infDist_le_dist_of_mem h0_mem).trans_eq (dist_self 0))
      Metric.infDist_nonneg
  rw [seq.localUResidual_def, hdist0, zero_pow two_ne_zero]

end BasisResidual

end Papers.arxiv_2610_21455
