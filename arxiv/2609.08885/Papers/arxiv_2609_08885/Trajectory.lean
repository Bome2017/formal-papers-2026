module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08885.Capital
public import Papers.arxiv_2609_08885.LocalEstimate
public import Papers.arxiv_2609_08885.Restrictions

/-!
# Finite Prescribed-Depth Trajectory and the $(\log n)^{1/4}$ Komlós Discrepancy Bound

This module completes the finite-trajectory construction and proves the partial colouring,
arbitrary-start signing completion, and $(\log n)^{1/4}$ Komlós matrix discrepancy bounds for
`arXiv:2609.08885`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08885.commonAnalyticMesh`: uniform positive class-schedule analytic mesh
  $h_{\mathrm{an}}(K, R) = \min_{0 \le k \le K} h_{*,k}(R) > 0$.
* `Papers.arxiv_2609_08885.initState_satisfies_invariant`: initialization of `StateInvariant` at
  $b$ when $0 < \gamma < \min\{1/2, d_b\}$.
* `Papers.arxiv_2609_08885.exists_complete_successor`: complete-event step selection preserving
  `StateInvariant`, $\Psi^+ \le \Psi$, permanent coordinate freezing, and
  $\lVert x^+ \rVert_2^2 = \lVert x \rVert_2^2 + \gamma^2$.
* `Papers.arxiv_2609_08885.exists_finite_trajectory`: finite prescribed-depth trajectory stopping
  within $\lfloor (|J| - \lVert b \rVert_2^2) / \gamma^2 \rfloor$ steps with at most $N_R(|J|)$
  alive coordinates and $\lVert A(x - b) \rVert_\infty \le \frac{7}{2} \sum_{k=0}^K B_k(R) + 2 +
  21 \gamma$.
* `Papers.arxiv_2609_08885.exists_partial_coloring`: prescribed-depth partial colouring bound
  $\lVert A(y - b) \rVert_\infty \le 2395 (1 + R)^{1/4}$ leaving at most $N_R(q)$ fractional
  coordinates.
* `Papers.arxiv_2609_08885.exists_completion_signing`,
  `Papers.arxiv_2609_08885.exists_completion_signing_small`: arbitrary-start signing completion
  bounds $2395 (1 + \log_+(q / 9))^{1/4} + 2\sqrt{2}$ and $\sqrt{q}$ ($q \le 8$).
* `Papers.arxiv_2609_08885.matrixDiscrepancy_le_komlos_quarter`,
  `Papers.arxiv_2609_08885.komlosSeq_hasDiscrepancyAtMost_quarter`: main $(\log n)^{1/4}$ Komlós
  discrepancy bound $\mathrm{disc}(A) \le 2395 (1 + \log_+(n / 9))^{1/4} + 2\sqrt{2}$ and bridge to
  `Discrepancy.IsKomlosSeq` / `Discrepancy.HasDiscrepancyAtMost`.
* `Papers.arxiv_2609_08885.exampleKomlosMatrix`,
  `Papers.arxiv_2609_08885.exampleStartPoint`,
  `Papers.arxiv_2609_08885.exampleKomlos_nonvacuity`: concrete non-Beck–Fiala $10 \times 10$
  Komlós witness with $q = 10 > 8$ fractional coordinates verifying joint hypothesis
  satisfiability.

## Source correspondence

Anchored to `arXiv:2609.08885`:

* `sections/trajectory.tex`: `\label{eq:common-mesh-bound}` (`commonAnalyticMesh`),
  `\label{lem:initialization}` (`initState_satisfies_invariant`),
  `\label{prop:successor}` and `\label{eq:selected-step}` (`exists_complete_successor`),
  `\label{thm:trajectory}` and `\label{eq:raw-endpoint}` (`exists_finite_trajectory`),
  `\label{eq:final-mesh}` (`exists_partial_coloring`).
* `sections/introduction.tex`: `\label{thm:partial}` and `\label{eq:partial}`
  (`exists_partial_coloring`), `\label{cor:completion}` and `\label{eq:completion}`
  (`exists_completion_signing`, `exists_completion_signing_small`),
  `\label{thm:main}` and `\label{eq:main}` (`matrixDiscrepancy_le_komlos_quarter`,
  `komlosSeq_hasDiscrepancyAtMost_quarter`).

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2609_08885

/-! ### Common analytic mesh across classes $0 \le k \le K$ -/

/-- Common positive analytic mesh $h_{\mathrm{an}}(K, R) = \min_{0 \le k \le K} h_{*,k}(R)$ across
classes $0, \dots, K$. -/
noncomputable def commonAnalyticMesh (K : ℕ) (R : ℝ) : ℝ :=
  (Finset.range (K + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
    (classAnalyticMesh R)

lemma commonAnalyticMesh_def (K : ℕ) (R : ℝ) :
    commonAnalyticMesh K R =
      (Finset.range (K + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
        (classAnalyticMesh R) := by rfl

/-- For $0 \le R$, the common analytic mesh $h_{\mathrm{an}}(K, R)$ is strictly positive. -/
theorem commonAnalyticMesh_pos {R : ℝ} (hR : 0 ≤ R) (K : ℕ) :
    0 < commonAnalyticMesh K R := by
  rw [commonAnalyticMesh_def, Finset.lt_inf'_iff]
  intro k _
  exact classAnalyticMesh_pos hR k

/-- Pointwise bound $h_{\mathrm{an}}(K, R) \le h_{*,k}(R)$ for every $k \le K$. -/
theorem commonAnalyticMesh_le {K k : ℕ} (hk : k ≤ K) (R : ℝ) :
    commonAnalyticMesh K R ≤ classAnalyticMesh R k :=
  Finset.inf'_le (classAnalyticMesh R) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Uniform upper bound $h_{\mathrm{an}}(K, R) \le 1 / 2$. -/
theorem commonAnalyticMesh_le_half (K : ℕ) (R : ℝ) :
    commonAnalyticMesh K R ≤ 1 / 2 :=
  (commonAnalyticMesh_le (Nat.zero_le K) R).trans (classAnalyticMesh_le_half R 0)

/-! ### Initialization and complete successor selection -/

/-- **Initialization of the inductive state invariant**: when $0 \le R$ and
$0 < \gamma < \min\{1/2, d_b\}$, normalizing at $b$ produces an initial state satisfying
`StateInvariant` with all coordinates alive and initial potential
$\Psi_0 = |J| \sum_{k=0}^K w_k \le |J|$. -/
theorem initState_satisfies_invariant {M J : Type*} [Fintype M] [Fintype J] [Nonempty J]
    (K : ℕ) {R γ : ℝ} (hR : 0 ≤ R) (A : Matrix M J ℝ) {b : J → ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < min (1 / 2 : ℝ) (minDistToBoundary b)) :
    StateInvariant K R γ A b (initState K R γ A b) ∧
      aliveSet γ (initState K R γ A b).point = Finset.univ ∧
      (initState K R γ A b).potential K R =
        (Fintype.card J : ℝ) * ∑ k ∈ Finset.range (K + 1), classWeight k := by
  have hγ_db : γ < minDistToBoundary b := lt_of_lt_of_le hγ_lt (min_le_right _ _)
  have hb_alive : ∀ j : J, |b j| < 1 - γ := by
    intro j
    have hj := (lt_minDistToBoundary_iff.mp hγ_db) j
    linarith
  have hb : b ∈ Set.Icc (-1 : J → ℝ) 1 := by
    have hlt1 : 1 - γ < (1 : ℝ) := by linarith
    refine Set.mem_Icc.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · exact (abs_lt.mp ((hb_alive j).trans hlt1)).1.le
    · exact (abs_lt.mp ((hb_alive j).trans hlt1)).2.le
  obtain ⟨hrows, hG0⟩ := rowStateInv_initState K hR A hb hb_alive
  have halive : aliveSet γ (initState K R γ A b).point = Finset.univ := by
    rw [initState_point]
    exact Finset.eq_univ_iff_forall.mpr fun j ↦ mem_aliveSet_iff.mpr (hb_alive j)
  have hpot_eq : (initState K R γ A b).potential K R =
      (Fintype.card J : ℝ) * ∑ k ∈ Finset.range (K + 1), classWeight k := by
    rw [CompleteState.potential_def]
    have hinner : ∀ k : ℕ,
        (∑ j : J, classWeight k *
          Real.exp ((initState K R γ A b).centeredExpSum k j / classNormK R k)) =
          (Fintype.card J : ℝ) * classWeight k := fun k ↦ by
      simp only [hG0 k, zero_div, Real.exp_zero, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    simp_rw [hinner]
    rw [← Finset.mul_sum]
  have hpot_le : (initState K R γ A b).potential K R ≤ (Fintype.card J : ℝ) := by
    rw [hpot_eq]
    calc (Fintype.card J : ℝ) * ∑ k ∈ Finset.range (K + 1), classWeight k
        ≤ (Fintype.card J : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (sum_classWeight_le_one K) (Nat.cast_nonneg _)
      _ = (Fintype.card J : ℝ) := mul_one _
  exact ⟨⟨by rw [initState_point]; exact hb, hrows, hpot_le⟩, halive, hpot_eq⟩

private lemma expect_finset_sum_real {J ι : Type*} (L : DirectionLaw J) (s : Finset ι)
    (f : ι → (J → ℝ) → ℝ) :
    L.expect (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, L.expect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DirectionLaw.expect_def]
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [L.expect_add, ih]

private lemma smul_le_smul_diagMat {n : Type*} [DecidableEq n] {M : Matrix n n ℝ} {c α : ℝ}
    (hc : 0 ≤ c) (hM : M ≤ α • diagMat M) :
    c • M ≤ α • diagMat (c • M) := by
  have hdiag : diagMat (c • M) = c • diagMat M := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagMat_apply_of_ne _ hij]
  rw [hdiag, smul_comm α c]
  rw [Matrix.le_iff] at hM ⊢
  simpa only [smul_sub] using hM.smul hc

/-- **Complete successor preserving the inductive state invariant**: if $S$ satisfies
`StateInvariant` with $|\mathrm{aliveSet}(\gamma, x)| > N_R(|J|)$ and
$0 < \gamma \le h_{\mathrm{an}}(K, R)$, there exists a unit step direction $v$ supported on
`aliveSet γ S.point` whose complete successor $S^+ = \mathrm{completeStep}(K, R, \gamma, A, S, v)$
preserves `StateInvariant`, satisfies $\Psi^+ \le \Psi$, freezes coordinates outside
`aliveSet γ S.point` with shrinking alive set, and increments the squared Euclidean norm by
$\gamma^2$. -/
theorem exists_complete_successor {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} (hR : 0 ≤ R)
    (hInv : StateInvariant K R γ A b S)
    (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1)
    (ht : targetAlive R (Fintype.card J) < (aliveSet γ S.point).card)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ commonAnalyticMesh K R) :
    ∃ v : J → ℝ,
      let S' := completeStep K R γ A S v
      StateInvariant K R γ A b S' ∧
      S'.potential K R ≤ S.potential K R ∧
      ∑ j : J, S'.point j ^ 2 = ∑ j : J, S.point j ^ 2 + γ ^ 2 ∧
      ‖(WithLp.toLp 2 S'.point : EuclideanSpace ℝ J)‖ ^ 2 =
        ‖(WithLp.toLp 2 S.point : EuclideanSpace ℝ J)‖ ^ 2 + γ ^ 2 ∧
      aliveSet γ S'.point ⊆ aliveSet γ S.point ∧
      (∀ j ∉ aliveSet γ S.point, S'.point j = S.point j) := by
  classical
  set V := aliveSet γ S.point
  obtain ⟨U, ⟨hU_psd, hU_ne⟩, _, ⟨hU_single, hU_point, hU_large, hU_dang⟩,
    ⟨_, _, hU_coord⟩, _, hU_live_aff⟩ :=
    exists_feasible_state_covariance hR hInv hA ht
  obtain ⟨htr_pos, L, hL, _, _, horth_ker⟩ := exists_directionLaw U hU_psd hU_ne
  set Q : Matrix J J ℝ := (U.trace)⁻¹ • U
  have htr_inv_nonneg : 0 ≤ (U.trace)⁻¹ := inv_nonneg.mpr htr_pos.le
  have hQ_psd : Q.PosSemidef := hU_psd.smul htr_inv_nonneg
  have hQ_coord : Q ≤ coordSI • diagMat Q := smul_le_smul_diagMat htr_inv_nonneg hU_coord
  have hγ_lt_one : γ < 1 := by
    have hhalf := commonAnalyticMesh_le_half K R
    linarith
  have hv_supp : ∀ v ∈ L.atoms, ∀ j ∉ V, v j = 0 := by
    intro v hv j hj
    have h0 := horth_ker v hv (Pi.single j 1) (hU_single j hj)
    simpa only [dotProduct_single_one] using h0
  have hv_geom : ∀ v ∈ L.atoms,
      let S' := completeStep K R γ A S v
      S'.point ∈ Set.Icc (-1 : J → ℝ) 1 ∧
      (∀ i : M, RowStateInv K R γ A b S' i) ∧
      ∑ j : J, S'.point j ^ 2 = ∑ j : J, S.point j ^ 2 + γ ^ 2 ∧
      ‖(WithLp.toLp 2 S'.point : EuclideanSpace ℝ J)‖ ^ 2 =
        ‖(WithLp.toLp 2 S.point : EuclideanSpace ℝ J)‖ ^ 2 + γ ^ 2 ∧
      aliveSet γ S'.point ⊆ V ∧
      (∀ j ∉ V, S'.point j = S.point j) := by
    intro v hv
    have hsupp := hv_supp v hv
    have hnorm := hL.sum_sq_eq_one v hv
    have horth_pt : S.point ⬝ᵥ v = 0 := by
      rw [← dotProduct_restrictVec_of_supp S.point hsupp, dotProduct_comm]
      exact horth_ker v hv _ hU_point
    obtain ⟨hcube', hagree', hsq', hlp', hsub'⟩ :=
      step_mem_cube_and_norm_sq hγ_pos hγ_lt_one hInv.point_mem_cube hsupp hnorm horth_pt
    have hrows' : ∀ i : M, RowStateInv K R γ A b (completeStep K R γ A S v) i := by
      intro i
      refine rowStateInv_completeStep hR hγ_pos hγ_lt_one hInv.point_mem_cube (hInv.row_inv i)
        hsupp hnorm horth_pt (fun hi ↦ ?_) (fun k hk ε hd ↦ ?_)
      · rw [dotProduct_comm]
        exact horth_ker v hv _ (hU_large i hi)
      · rw [dotProduct_comm]
        exact horth_ker v hv _ (hU_dang k hk (i, ε) hd)
    dsimp only
    rw [completeStep_point]
    exact ⟨hcube', hrows', hsq', hlp', hsub', hagree'⟩
  have hpot_term : ∀ k ∈ Finset.range (K + 1), ∀ j : J,
      L.expect (fun v ↦ classWeight k *
          Real.exp ((completeStep K R γ A S v).centeredExpSum k j / classNormK R k)) ≤
        classWeight k * Real.exp (S.centeredExpSum k j / classNormK R k) := by
    intro k hk_mem j
    have hk : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk_mem)
    let A_live := S.liveSlots k
    let c_fn : A_live → J → ℝ := fun a ↦ (S.slots k a.1).coeff
    let u_fn : A_live → J → ℝ := fun a ↦ (S.slots k a.1).birth
    let ε_fn : A_live → Sign := fun a ↦ a.1.2
    let X_fn : A_live → ℝ := fun a ↦ (S.slots k a.1).capVal
    have hc_l2 : ∀ a : A_live, ∑ p : J, c_fn a p ^ 2 ≤ classSize k :=
      fun a ↦ (liveSlots_spec hR hInv.row_inv a.2).2.2.2.1
    have hc_inf : ∀ a : A_live, ∀ p : J, |c_fn a p| ≤ classSize k / classThreshold R k :=
      fun a ↦ (liveSlots_spec hR hInv.row_inv a.2).2.2.2.2.1
    have hX_nonneg : ∀ a : A_live, 0 ≤ X_fn a :=
      fun a ↦ (liveSlots_spec hR hInv.row_inv a.2).2.2.2.2.2.1.le
    have hX_le : ∀ a : A_live, X_fn a ≤ Real.exp (classLogParam k) :=
      fun a ↦ (liveSlots_spec hR hInv.row_inv a.2).2.2.2.2.2.2.le
    have hq_sum : ∑ a : A_live, slotWeight k (c_fn a) j ≤ 2 / classSize k := by
      have hsub_eq : (∑ a : A_live, slotWeight k (c_fn a) j) =
          ∑ a ∈ S.liveSlots k, slotWeight k (S.slots k a).coeff j :=
        Finset.sum_coe_sort (S.liveSlots k) (fun a ↦ slotWeight k (S.slots k a).coeff j)
      rw [hsub_eq]
      exact sum_liveSlots_slotWeight_le hInv.row_inv k (hA j)
    have hE_eq : localRespMatrix R k S.point c_fn ε_fn = liveAffineMatrix R S k := by
      ext a p
      rw [localRespMatrix_apply, liveAffineMatrix_apply]
    have hC_eq : localRespCov R k S.point c_fn ε_fn Q =
        (U.trace)⁻¹ • (liveAffineMatrix R S k * U * (liveAffineMatrix R S k)ᵀ) := by
      rw [localRespCov_def, hE_eq]
      dsimp only [Q]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have hC_aff : localRespCov R k S.point c_fn ε_fn Q ≤
        affineSI k • diagMat (localRespCov R k S.point c_fn ε_fn Q) := by
      rw [hC_eq]
      exact smul_le_smul_diagMat htr_inv_nonneg (hU_live_aff k hk)
    have hγ_k : γ ≤ classAnalyticMesh R k := hγ_le.trans (commonAnalyticMesh_le hk R)
    obtain ⟨hcap_step, hstep_le_one⟩ := one_step_exponential_bound_capped hR j
      hInv.point_mem_cube hc_l2 hc_inf u_fn ε_fn hX_nonneg hX_le hq_sum hL hQ_psd hv_supp
      hQ_coord hC_aff hγ_pos hγ_k
    have hcap_le_one : L.expect (fun v ↦ Real.exp
        ((∑ a : A_live, slotWeight k (c_fn a) j *
          (min (Real.exp (classLogParam k))
            (X_fn a * Real.exp (classLambda R k *
              (regDiscrepancy (classBeta R k) (c_fn a) (u_fn a) (ε_fn a) (S.point + γ • v) -
                regDiscrepancy (classBeta R k) (c_fn a) (u_fn a) (ε_fn a) S.point))) -
            X_fn a)) / classNormK R k)) ≤ 1 := hcap_step.trans hstep_le_one
    set C_pre : ℝ := classWeight k * Real.exp (S.centeredExpSum k j / classNormK R k)
    have hC_pre_nonneg : 0 ≤ C_pre :=
      mul_nonneg (classWeight_pos k).le (Real.exp_pos _).le
    have hrewrite : ∀ v : J → ℝ,
        classWeight k *
          Real.exp ((completeStep K R γ A S v).centeredExpSum k j / classNormK R k) =
        C_pre • Real.exp
          ((∑ a : A_live, slotWeight k (c_fn a) j *
            (min (Real.exp (classLogParam k))
              (X_fn a * Real.exp (classLambda R k *
                (regDiscrepancy (classBeta R k) (c_fn a) (u_fn a) (ε_fn a) (S.point + γ • v) -
                  regDiscrepancy (classBeta R k) (c_fn a) (u_fn a) (ε_fn a) S.point))) -
              X_fn a)) / classNormK R k) := by
      intro v
      have hdiff := centeredExpSum_completeStep_sub (K := K) (R := R) (γ := γ) (A := A)
        hInv.row_inv k j v
      have hsum_coe :
          (∑ a : A_live, slotWeight k (c_fn a) j *
            (min (Real.exp (classLogParam k))
              (X_fn a * Real.exp (classLambda R k *
                (regDiscrepancy (classBeta R k) (c_fn a) (u_fn a) (ε_fn a) (S.point + γ • v) -
                  regDiscrepancy (classBeta R k) (c_fn a) (u_fn a) (ε_fn a) S.point))) -
              X_fn a)) =
          ∑ a ∈ S.liveSlots k, slotWeight k (S.slots k a).coeff j *
            (updatedLiveCapVal R k (S.slots k a) S.point (S.point + γ • v) a.2 -
              (S.slots k a).capVal) := by
        rw [← Finset.sum_coe_sort (S.liveSlots k) (fun a ↦ slotWeight k (S.slots k a).coeff j *
          (updatedLiveCapVal R k (S.slots k a) S.point (S.point + γ • v) a.2 -
            (S.slots k a).capVal))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [updatedLiveCapVal_def]
      have hG_eq : (completeStep K R γ A S v).centeredExpSum k j =
          S.centeredExpSum k j +
            ∑ a ∈ S.liveSlots k, slotWeight k (S.slots k a).coeff j *
              (updatedLiveCapVal R k (S.slots k a) S.point (S.point + γ • v) a.2 -
                (S.slots k a).capVal) := by linarith
      rw [hsum_coe, hG_eq, add_div, Real.exp_add]
      dsimp only [C_pre, smul_eq_mul]
      ring
    simp_rw [hrewrite]
    rw [L.expect_smul, smul_eq_mul]
    calc C_pre * L.expect _ ≤ C_pre * 1 := mul_le_mul_of_nonneg_left hcap_le_one hC_pre_nonneg
      _ = C_pre := mul_one _
  have hexpect_pot :
      L.expect (fun v ↦ (completeStep K R γ A S v).potential K R) ≤ S.potential K R := by
    simp_rw [CompleteState.potential_def]
    rw [expect_finset_sum_real]
    refine Finset.sum_le_sum fun k hk_mem ↦ ?_
    rw [expect_finset_sum_real]
    exact Finset.sum_le_sum fun j _ ↦ hpot_term k hk_mem j
  obtain ⟨v₀, hv₀, hv₀_pot⟩ :=
    hL.exists_mem_atoms_le_expect (fun v ↦ (completeStep K R γ A S v).potential K R)
  obtain ⟨hcube', hrows', hsq', hlp', hsub', hagree'⟩ := hv_geom v₀ hv₀
  have hpot_le' : (completeStep K R γ A S v₀).potential K R ≤ S.potential K R :=
    hv₀_pot.trans hexpect_pot
  exact ⟨v₀, ⟨hcube', hrows', hpot_le'.trans hInv.potential_le⟩,
    hpot_le', hsq', hlp', hsub', hagree'⟩

/-! ### Finite prescribed-depth trajectory -/

/-- **Finite prescribed-depth trajectory**: if $0 \le R$, $s_{K+1} |J| \le 1$,
$0 < \gamma < \min\{1/2, d_b\}$, and $\gamma \le h_{\mathrm{an}}(K, R)$, there exists a finite
trajectory of at most $\lfloor (|J| - \lVert b \rVert_2^2) / \gamma^2 \rfloor$ complete-event steps
from `initState K R γ A b` to an endpoint state with at most $N_R(|J|)$ alive coordinates and
$\lVert A(x - b) \rVert_\infty \le \frac{7}{2} \sum_{k=0}^K B_k(R) + 2 + 21 \gamma$. -/
theorem exists_finite_trajectory {M J : Type*} [Fintype M] [Fintype J] [Nonempty J]
    {K : ℕ} {R γ : ℝ} (hR : 0 ≤ R) (hcutoff : classSize (K + 1) * (Fintype.card J : ℝ) ≤ 1)
    {A : Matrix M J ℝ} (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1) {b : J → ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < min (1 / 2 : ℝ) (minDistToBoundary b))
    (hγ_an : γ ≤ commonAnalyticMesh K R) :
    let maxSteps : ℕ := ⌊((Fintype.card J : ℝ) - ∑ j : J, b j ^ 2) / γ ^ 2⌋₊
    ∃ T ≤ maxSteps, ∃ traj : Fin (T + 1) → CompleteState M J,
      traj 0 = initState K R γ A b ∧
      (∀ t : Fin T, ∃ v : J → ℝ,
        traj t.succ = completeStep K R γ A (traj t.castSucc) v ∧
        (∀ j ∉ aliveSet γ (traj t.castSucc).point,
          (traj t.succ).point j = (traj t.castSucc).point j) ∧
        aliveSet γ (traj t.succ).point ⊆ aliveSet γ (traj t.castSucc).point ∧
        ∑ j : J, (traj t.succ).point j ^ 2 =
          ∑ j : J, (traj t.castSucc).point j ^ 2 + γ ^ 2) ∧
      (∀ s : Fin (T + 1), StateInvariant K R γ A b (traj s)) ∧
      (aliveSet γ (traj (Fin.last T)).point).card ≤ targetAlive R (Fintype.card J) ∧
      ‖A *ᵥ ((traj (Fin.last T)).point - b)‖ ≤
        (7 / 2 : ℝ) * (∑ k ∈ Finset.range (K + 1), classThreshold R k) + 2 + 21 * γ := by
  classical
  intro maxSteps
  obtain ⟨hInit, _, _⟩ := initState_satisfies_invariant K hR A hγ_pos hγ_lt
  let nextState : CompleteState M J → CompleteState M J := fun S ↦
    if hcond : StateInvariant K R γ A b S ∧
        targetAlive R (Fintype.card J) < (aliveSet γ S.point).card then
      completeStep K R γ A S (exists_complete_successor hR hcond.1 hA hcond.2 hγ_pos hγ_an).choose
    else S
  let seq : ℕ → CompleteState M J := fun n ↦ Nat.iterate nextState n (initState K R γ A b)
  have hseq_zero : seq 0 = initState K R γ A b := rfl
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = nextState (seq n) :=
    fun n ↦ Function.iterate_succ_apply' nextState n (initState K R γ A b)
  have hseq_inv : ∀ n : ℕ, StateInvariant K R γ A b (seq n) := by
    intro n
    induction n with
    | zero => exact hInit
    | succ n ih =>
      rw [hseq_succ n]
      dsimp only [nextState]
      split_ifs with hcond
      · exact (exists_complete_successor hR hcond.1 hA hcond.2 hγ_pos hγ_an).choose_spec.1
      · exact ih
  have hex_stop : ∃ n ≤ maxSteps,
      (aliveSet γ (seq n).point).card ≤ targetAlive R (Fintype.card J) := by
    by_contra hnostop
    push Not at hnostop
    have hnorm_grow : ∀ n ≤ maxSteps + 1,
        ∑ j : J, (seq n).point j ^ 2 = ∑ j : J, b j ^ 2 + (n : ℝ) * γ ^ 2 := by
      intro n hn
      induction n with
      | zero => simp [hseq_zero]
      | succ m ih =>
        have hm_le : m ≤ maxSteps := by omega
        have hgt : targetAlive R (Fintype.card J) < (aliveSet γ (seq m).point).card :=
          hnostop m hm_le
        have hcond : StateInvariant K R γ A b (seq m) ∧
            targetAlive R (Fintype.card J) < (aliveSet γ (seq m).point).card :=
          ⟨hseq_inv m, hgt⟩
        have hstep_eq : seq (m + 1) =
            completeStep K R γ A (seq m)
              (exists_complete_successor hR hcond.1 hA hcond.2 hγ_pos hγ_an).choose := by
          rw [hseq_succ m]
          exact dite_eq_left_of_eq_true (eq_true hcond)
        have hsq :=
          (exists_complete_successor hR hcond.1 hA hcond.2 hγ_pos hγ_an).choose_spec.2.2.1
        rw [hstep_eq, hsq, ih (by omega)]
        push_cast
        ring
    have hcube_top := (hseq_inv (maxSteps + 1)).point_mem_cube
    have hsq_le_card : ∑ j : J, (seq (maxSteps + 1)).point j ^ 2 ≤ (Fintype.card J : ℝ) := by
      calc ∑ j : J, (seq (maxSteps + 1)).point j ^ 2
          ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have hlo : -1 ≤ (seq (maxSteps + 1)).point j := (Set.mem_Icc.mp hcube_top).1 j
            have hhi : (seq (maxSteps + 1)).point j ≤ 1 := (Set.mem_Icc.mp hcube_top).2 j
            nlinarith
        _ = (Fintype.card J : ℝ) := by simp
    have hlt_floor : ((Fintype.card J : ℝ) - ∑ j : J, b j ^ 2) / γ ^ 2 < (maxSteps : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ_pos
    have hgt_card : (Fintype.card J : ℝ) <
        ∑ j : J, b j ^ 2 + ((maxSteps + 1 : ℕ) : ℝ) * γ ^ 2 := by
      have hmul := (div_lt_iff₀ hγ2_pos).mp hlt_floor
      push_cast
      linarith
    have heq_top := hnorm_grow (maxSteps + 1) le_rfl
    linarith
  let P : ℕ → Prop := fun n ↦ (aliveSet γ (seq n).point).card ≤ targetAlive R (Fintype.card J)
  have hexP : ∃ n, P n := ⟨hex_stop.choose, hex_stop.choose_spec.2⟩
  let T : ℕ := Nat.find hexP
  have hT_le : T ≤ maxSteps :=
    (Nat.find_min' hexP hex_stop.choose_spec.2).trans hex_stop.choose_spec.1
  have hT_stop : (aliveSet γ (seq T).point).card ≤ targetAlive R (Fintype.card J) :=
    Nat.find_spec hexP
  let traj : Fin (T + 1) → CompleteState M J := fun s ↦ seq s.1
  refine ⟨T, hT_le, traj, rfl, ?_, fun s ↦ hseq_inv s.1, hT_stop, ?_⟩
  · intro t
    have ht_lt : t.1 < T := t.2
    have hnotP : ¬ P t.1 := Nat.find_min hexP ht_lt
    have hgt : targetAlive R (Fintype.card J) < (aliveSet γ (seq t.1).point).card :=
      not_le.mp hnotP
    have hcond : StateInvariant K R γ A b (seq t.1) ∧
        targetAlive R (Fintype.card J) < (aliveSet γ (seq t.1).point).card :=
      ⟨hseq_inv t.1, hgt⟩
    let v := (exists_complete_successor hR hcond.1 hA hcond.2 hγ_pos hγ_an).choose
    have hspec := (exists_complete_successor hR hcond.1 hA hcond.2 hγ_pos hγ_an).choose_spec
    have hsucc_eq : traj t.succ = completeStep K R γ A (traj t.castSucc) v := by
      change seq (t.1 + 1) = completeStep K R γ A (seq t.1) v
      rw [hseq_succ t.1]
      exact dite_eq_left_of_eq_true (eq_true hcond)
    refine ⟨v, hsucc_eq, ?_, ?_, ?_⟩
    · rw [hsucc_eq]; exact hspec.2.2.2.2.2
    · rw [hsucc_eq]; exact hspec.2.2.2.2.1
    · rw [hsucc_eq]; exact hspec.2.2.1
  · exact (row_bound_from_history hR hγ_pos.le (hseq_inv T).point_mem_cube
      (hseq_inv T).row_inv hcutoff).2

/-! ### Prescribed-depth partial colouring, completion, and the $(\log n)^{1/4}$ Komlós bound -/

/-- **Prescribed-depth partial colouring**: for any real matrix $A \in \mathbb{R}^{M \times N}$ with
column Euclidean norms at most $1$, any $b \in [-1, 1]^N$ with $q$ fractional coordinates, and any
depth $R \ge 0$, there exists $y \in [-1, 1]^N$ agreeing with $b$ wherever $|b_j| = 1$, having at
most $N_R(q)$ fractional coordinates, and satisfying
$\lVert A(y - b) \rVert_\infty \le 2395 (1 + R)^{1/4}$. -/
theorem exists_partial_coloring {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (hA : ∀ j : N, ∑ i : M, A i j ^ 2 ≤ 1)
    (b : N → ℝ) (hb : b ∈ Set.Icc (-1 : N → ℝ) 1) {R : ℝ} (hR : 0 ≤ R) :
    ∃ y : N → ℝ,
      y ∈ Set.Icc (-1 : N → ℝ) 1 ∧
      (∀ j : N, |b j| = 1 → y j = b j) ∧
      (fractionalCoords y).card ≤ targetAlive R (fractionalCoords b).card ∧
      ‖A *ᵥ (y - b)‖ ≤ 2395 * (1 + R) ^ ((1 : ℝ) / 4) := by
  classical
  set F := fractionalCoords b
  set q := F.card
  have hz_ge_one : 1 ≤ (1 + R) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  by_cases hq : q ≤ 8
  · refine ⟨b, hb, fun _ _ ↦ rfl, hq.trans (eight_le_targetAlive R q), ?_⟩
    simp only [sub_self, Matrix.mulVec_zero, norm_zero]
    positivity
  · have hq8 : 8 < q := not_le.mp hq
    have hq1 : 1 ≤ q := by omega
    have hF_nonempty : F.Nonempty := Finset.card_pos.mp (by omega)
    let _ : Nonempty F := hF_nonempty.to_subtype
    let AF : Matrix M F ℝ := faceMatrix A F
    let bF : F → ℝ := facePoint b F
    have hAF : ∀ j : F, ∑ i : M, AF i j ^ 2 ≤ 1 := faceMatrix_col_sq_le_one A hA F
    have hcardF : Fintype.card F = q := Fintype.card_coe F
    let K : ℕ := q + 3
    have hcutoff : classSize (K + 1) * (Fintype.card F : ℝ) ≤ 1 := by
      rw [hcardF]
      have hle := classSize_cutoff_le_inv hq1
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (le_div_iff₀ hq_pos).mp hle
    let db : ℝ := minDistToBoundary bF
    have hdb_pos : 0 < db := minDistToBoundary_facePoint_pos b
    let han : ℝ := commonAnalyticMesh K R
    have hhan_pos : 0 < han := commonAnalyticMesh_pos hR K
    have hhan_half : han ≤ 1 / 2 := commonAnalyticMesh_le_half K R
    let γ : ℝ := min (db / 2) (min (han / 2) (13 / (50 * ((q : ℝ) + 21))))
    have hq21_pos : (0 : ℝ) < (q : ℝ) + 21 := by positivity
    have hγ_pos : 0 < γ :=
      lt_min (half_pos hdb_pos) (lt_min (half_pos hhan_pos) (by positivity))
    have hγ_le_db : γ ≤ db / 2 := min_le_left _ _
    have hγ_le_han2 : γ ≤ han / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hγ_le_res : γ ≤ 13 / (50 * ((q : ℝ) + 21)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hγ_lt_min : γ < min (1 / 2 : ℝ) db :=
      lt_min (by linarith) (by linarith)
    have hγ_le_han : γ ≤ han := by linarith
    obtain ⟨T, _, traj, _, _, hInv_all, halive_end, hraw_end⟩ :=
      exists_finite_trajectory hR hcutoff hAF (b := bF) hγ_pos hγ_lt_min hγ_le_han
    let S_end := traj (Fin.last T)
    let V_end := aliveSet γ S_end.point
    let yF : F → ℝ := roundOutside V_end S_end.point
    let y : N → ℝ := restorePoint F b yF
    have hx_end_cube : S_end.point ∈ Set.Icc (-1 : F → ℝ) 1 :=
      (hInv_all (Fin.last T)).point_mem_cube
    have hyF_cube : yF ∈ Set.Icc (-1 : F → ℝ) 1 := roundOutside_mem_cube V_end hx_end_cube
    have hy_cube : y ∈ Set.Icc (-1 : N → ℝ) 1 := restorePoint_mem_cube F hb hyF_cube
    have hy_fixed : ∀ j : N, |b j| = 1 → y j = b j :=
      fun j hj ↦ restorePoint_eq_of_abs_eq_one b yF hj
    have hy_frac : (fractionalCoords y).card ≤ targetAlive R q := by
      rw [card_fractionalCoords_restorePoint b yF]
      exact (card_fractionalCoords_roundOutside_le V_end S_end.point).trans
        (hcardF ▸ halive_end)
    have hV_outside : ∀ j ∉ V_end, 1 - γ ≤ |S_end.point j| :=
      fun j hj ↦ not_lt.mp (hj ∘ mem_aliveSet_iff.mpr)
    have hbuf := norm_mulVec_roundOutside_sub_le AF hAF bF S_end.point V_end hγ_pos.le
      hx_end_cube hV_outside
    have hBsum := sum_classThreshold_le hR K
    have hq21_γ : ((q : ℝ) + 21) * γ ≤ 13 / 50 := by
      have hmul := mul_le_mul_of_nonneg_left hγ_le_res hq21_pos.le
      calc ((q : ℝ) + 21) * γ
          ≤ ((q : ℝ) + 21) * (13 / (50 * ((q : ℝ) + 21))) := hmul
        _ = 13 / 50 := by field_simp [hq21_pos.ne']
    have hnorm_yF : ‖AF *ᵥ (yF - bF)‖ ≤ 2395 * (1 + R) ^ ((1 : ℝ) / 4) := by
      rw [hcardF] at hbuf
      set z : ℝ := (1 + R) ^ ((1 : ℝ) / 4)
      have hstep1 : ‖AF *ᵥ (yF - bF)‖ ≤
          (7 / 2 : ℝ) * (∑ k ∈ Finset.range (K + 1), classThreshold R k) + 2 +
            ((q : ℝ) + 21) * γ := by
        change ‖AF *ᵥ (S_end.point - bF)‖ ≤ _ at hraw_end
        linarith [hbuf, hraw_end]
      calc ‖AF *ᵥ (yF - bF)‖
          ≤ (7 / 2 : ℝ) * (∑ k ∈ Finset.range (K + 1), classThreshold R k) + 2 +
              ((q : ℝ) + 21) * γ := hstep1
        _ ≤ ((7 / 2 : ℝ) * (17091 / 25)) * z + 2 + 13 / 50 := by
              have h1 := mul_le_mul_of_nonneg_left hBsum (by norm_num : (0 : ℝ) ≤ 7 / 2)
              linarith [h1, hq21_γ]
        _ = (2395 - 13 / 50) * z + (13 / 50 - 2 * (z - 1)) := by
              linarith [numerical_reserve_eq]
        _ ≤ (2395 - 13 / 50) * z + 13 / 50 * z := by nlinarith [hz_ge_one]
        _ = 2395 * z := by ring
    refine ⟨y, hy_cube, hy_fixed, hy_frac, ?_⟩
    rw [norm_mulVec_restorePoint_sub A F b yF]
    exact hnorm_yF

/-- Direct Euclidean completion for $q \le 8$ fractional coordinates: there exists a signing
$\sigma \in \{-1, 1\}^N$ agreeing with $b$ wherever $|b_j| = 1$ and satisfying
$\lVert A(\sigma - b) \rVert_\infty \le \sqrt{q}$ (with $\sigma = b$ when $q = 0$). -/
theorem exists_completion_signing_small {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (hA : ∀ j : N, ∑ i : M, A i j ^ 2 ≤ 1)
    (b : N → ℝ) (hb : b ∈ Set.Icc (-1 : N → ℝ) 1) :
    ((fractionalCoords b).card = 0 →
      Discrepancy.IsSignVector b ∧ ‖A *ᵥ (b - b)‖ = 0) ∧
    ∃ σ : N → ℝ,
      Discrepancy.IsSignVector σ ∧
      (∀ j : N, |b j| = 1 → σ j = b j) ∧
      ‖A *ᵥ (σ - b)‖ ≤ √((fractionalCoords b).card : ℝ) := by
  refine ⟨fun h0 ↦ ⟨isSignVector_of_fractionalCoords_eq_empty hb (Finset.card_eq_zero.mp h0),
    by simp⟩, ?_⟩
  obtain ⟨σ, hσ, hfix, _, hlinf⟩ := exists_signVector_euclidean_rounding A hA b hb le_rfl
  exact ⟨σ, hσ, hfix, hlinf⟩

/-- **Completion from an arbitrary fractional point**: for any $A \in \mathbb{R}^{M \times N}$ with
column Euclidean norms at most $1$ and any $b \in [-1, 1]^N$ with $q$ fractional coordinates, there
exists a signing $\sigma \in \{-1, 1\}^N$ preserving all fixed signs of $b$ and satisfying
$\lVert A(\sigma - b) \rVert_\infty \le 2395 (1 + \log_+(q / 9))^{1/4} + 2\sqrt{2}$. -/
theorem exists_completion_signing {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (hA : ∀ j : N, ∑ i : M, A i j ^ 2 ≤ 1)
    (b : N → ℝ) (hb : b ∈ Set.Icc (-1 : N → ℝ) 1) :
    ∃ σ : N → ℝ,
      Discrepancy.IsSignVector σ ∧
      (∀ j : N, |b j| = 1 → σ j = b j) ∧
      ‖A *ᵥ (σ - b)‖ ≤
        2395 * (1 + logPlus (((fractionalCoords b).card : ℝ) / 9)) ^ ((1 : ℝ) / 4) + 2 * √2 := by
  set q := (fractionalCoords b).card
  set R := logPlus ((q : ℝ) / 9)
  have hR : 0 ≤ R := logPlus_nonneg _
  by_cases hq8 : q ≤ 8
  · obtain ⟨σ, hσ, hfix, _, hlinf⟩ := exists_signVector_euclidean_rounding_eight A hA b hb hq8
    have hnonneg : 0 ≤ 2395 * (1 + R) ^ ((1 : ℝ) / 4) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
    exact ⟨σ, hσ, hfix, hlinf.trans (by linarith)⟩
  · have hq9 : 9 ≤ q := by omega
    obtain ⟨y, hy_cube, hy_fix, hy_frac, hy_norm⟩ := exists_partial_coloring A hA b hb hR
    rw [targetAlive_logPlus_div_nine hq9] at hy_frac
    obtain ⟨σ, hσ, hσ_fix, _, hσ_norm⟩ :=
      exists_signVector_euclidean_rounding_eight A hA y hy_cube hy_frac
    have hfix_all : ∀ j : N, |b j| = 1 → σ j = b j := by
      intro j hj
      have hyj : y j = b j := hy_fix j hj
      have hy_abs : |y j| = 1 := hyj ▸ hj
      exact (hσ_fix j hy_abs).trans hyj
    have hsplit : σ - b = (y - b) + (σ - y) := by
      ext j; simp [Pi.sub_apply, Pi.add_apply]
    refine ⟨σ, hσ, hfix_all, ?_⟩
    rw [hsplit, Matrix.mulVec_add]
    exact (norm_add_le _ _).trans (add_le_add hy_norm hσ_norm)

/-- **The $(\log n)^{1/4}$ bound for the Komlós problem**: for every real matrix
$A \in \mathbb{R}^{M \times N}$ satisfying $\sum_{i \in M} A_{ij}^2 \le 1$ for all $j \in N$,
$$\mathrm{disc}(A) \le 2395 \left(1 + \log_+ \frac{|N|}{9}\right)^{1/4} + 2\sqrt{2}.$$ -/
theorem matrixDiscrepancy_le_komlos_quarter {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (hA : ∀ j : N, ∑ i : M, A i j ^ 2 ≤ 1) :
    matrixDiscrepancy A ≤
      2395 * (1 + logPlus ((Fintype.card N : ℝ) / 9)) ^ ((1 : ℝ) / 4) + 2 * √2 := by
  have hb0 : (0 : N → ℝ) ∈ Set.Icc (-1 : N → ℝ) 1 :=
    Set.mem_Icc.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  obtain ⟨σ, hσ, _, hnorm⟩ := exists_completion_signing A hA 0 hb0
  rw [sub_zero, card_fractionalCoords_zero] at hnorm
  exact (matrixDiscrepancy_le_of_isSignVector A hσ).trans hnorm

/-- Canonical `Discrepancy.IsKomlosSeq` / `Discrepancy.HasDiscrepancyAtMost` form of the
$(\log n)^{1/4}$ Komlós bound: every Komlós sequence $v : \mathrm{Fin}\,n \to \iota \to \mathbb{R}$
admits signs with discrepancy at most $2395 (1 + \log_+(n / 9))^{1/4} + 2\sqrt{2}$. -/
theorem komlosSeq_hasDiscrepancyAtMost_quarter {n : ℕ} {ι : Type*} [Fintype ι]
    {v : Fin n → ι → ℝ} (hv : Discrepancy.IsKomlosSeq v) :
    Discrepancy.HasDiscrepancyAtMost v
      (2395 * (1 + logPlus ((n : ℝ) / 9)) ^ ((1 : ℝ) / 4) + 2 * √2) := by
  let A : Matrix ι (Fin n) ℝ := fun i j ↦ v j i
  have hA : ∀ j : Fin n, ∑ i : ι, A i j ^ 2 ≤ 1 :=
    fun j ↦ Discrepancy.mem_komlosBall_iff.mp (hv j)
  have hdisc := matrixDiscrepancy_le_komlos_quarter A hA
  rw [Fintype.card_fin] at hdisc
  obtain ⟨σ, hσ, hnorm⟩ := (matrixDiscrepancy_le_iff A _).mp hdisc
  have hC_nonneg : 0 ≤ 2395 * (1 + logPlus ((n : ℝ) / 9)) ^ ((1 : ℝ) / 4) + 2 * √2 := by
    have hlp : 0 ≤ logPlus ((n : ℝ) / 9) := logPlus_nonneg _
    positivity
  rw [Discrepancy.hasDiscrepancyAtMost_iff]
  refine ⟨σ, hσ, fun i ↦ ?_⟩
  have hi := (pi_norm_le_iff_of_nonneg hC_nonneg).mp hnorm i
  rw [Real.norm_eq_abs] at hi
  have heq : (A *ᵥ σ) i = ∑ j : Fin n, σ j * v j i := by
    simp [A, Matrix.mulVec, dotProduct, mul_comm]
  rwa [← heq]

/-! ### Concrete intended-domain non-vacuity witness ($q = 10 > 8$) -/

/-- Explicit $10 \times 10$ cyclic two-band Komlós matrix with entries $3/5$ and $4/5$ in each
column (unit Euclidean column norms $(3/5)^2 + (4/5)^2 = 1$, strictly outside the Beck–Fiala
$\ell_1$ ball since $3/5 + 4/5 = 7/5 > 1$). -/
noncomputable def exampleKomlosMatrix : Matrix (Fin 10) (Fin 10) ℝ :=
  fun i j ↦ if i = j then 3 / 5 else if i.1 = (j.1 + 1) % 10 then 4 / 5 else 0

lemma exampleKomlosMatrix_apply (i j : Fin 10) :
    exampleKomlosMatrix i j =
      if i = j then 3 / 5 else if i.1 = (j.1 + 1) % 10 then 4 / 5 else 0 := by rfl

/-- Nonzero interior starting colouring $b = (1/4, \dots, 1/4) \in (-1, 1)^{10}$ with all
$q = 10 > 8$ coordinates fractional (exercising the non-degenerate multi-class SDP trajectory
regime $q > 8$). -/
noncomputable def exampleStartPoint : Fin 10 → ℝ := fun _ ↦ 1 / 4

@[simp]
lemma exampleStartPoint_apply (j : Fin 10) : exampleStartPoint j = 1 / 4 := by rfl

/-- Joint intended-domain non-vacuity theorem: `exampleKomlosMatrix` has unit-norm columns (not in
the $\ell_1$ ball), `exampleStartPoint` has $q = 10 > 8$ fractional coordinates, `initState`
satisfies `StateInvariant`, and `exists_partial_coloring`, `exists_completion_signing`, and
`matrixDiscrepancy_le_komlos_quarter` all instantiate unconditionally. -/
theorem exampleKomlos_nonvacuity :
    (∀ j : Fin 10, ∑ i : Fin 10, exampleKomlosMatrix i j ^ 2 = 1) ∧
    (∑ i : Fin 10, |exampleKomlosMatrix i 0| = 7 / 5) ∧
    (fractionalCoords exampleStartPoint).card = 10 ∧
    StateInvariant 13 1 (1 / 16) exampleKomlosMatrix exampleStartPoint
      (initState 13 1 (1 / 16) exampleKomlosMatrix exampleStartPoint) ∧
    (∃ y : Fin 10 → ℝ,
      y ∈ Set.Icc (-1 : Fin 10 → ℝ) 1 ∧
      (fractionalCoords y).card ≤ targetAlive 1 10 ∧
      ‖exampleKomlosMatrix *ᵥ (y - exampleStartPoint)‖ ≤ 2395 * (2 : ℝ) ^ ((1 : ℝ) / 4)) ∧
    (∃ σ : Fin 10 → ℝ,
      Discrepancy.IsSignVector σ ∧
      ‖exampleKomlosMatrix *ᵥ (σ - exampleStartPoint)‖ ≤
        2395 * (1 + logPlus (10 / 9 : ℝ)) ^ ((1 : ℝ) / 4) + 2 * √2) ∧
    matrixDiscrepancy exampleKomlosMatrix ≤
      2395 * (1 + logPlus (10 / 9 : ℝ)) ^ ((1 : ℝ) / 4) + 2 * √2 := by
  have hcol_eq : ∀ j : Fin 10, ∑ i : Fin 10, exampleKomlosMatrix i j ^ 2 = 1 := by
    intro j
    fin_cases j <;>
      simp only [exampleKomlosMatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num
  have hcol_le : ∀ j : Fin 10, ∑ i : Fin 10, exampleKomlosMatrix i j ^ 2 ≤ 1 :=
    fun j ↦ (hcol_eq j).le
  have hl1 : ∑ i : Fin 10, |exampleKomlosMatrix i 0| = 7 / 5 := by
    simp only [exampleKomlosMatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have hb_cube : exampleStartPoint ∈ Set.Icc (-1 : Fin 10 → ℝ) 1 :=
    Set.mem_Icc.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hfrac_card : (fractionalCoords exampleStartPoint).card = 10 := by
    have huniv : fractionalCoords exampleStartPoint = Finset.univ := by
      ext j; simp; norm_num
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hdb : minDistToBoundary exampleStartPoint = 3 / 4 := by
    apply le_antisymm
    · have h0 := minDistToBoundary_le exampleStartPoint 0
      simp only [exampleStartPoint_apply] at h0
      linarith [show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    · rw [le_minDistToBoundary_iff]
      intro j; simp; norm_num
  have hinit : StateInvariant 13 1 (1 / 16) exampleKomlosMatrix exampleStartPoint
      (initState 13 1 (1 / 16) exampleKomlosMatrix exampleStartPoint) :=
    (initState_satisfies_invariant 13 (by norm_num) exampleKomlosMatrix
      (by norm_num) (by rw [hdb]; norm_num)).1
  obtain ⟨y, hy_cube, _, hy_frac, hy_norm⟩ :=
    exists_partial_coloring exampleKomlosMatrix hcol_le exampleStartPoint hb_cube
      (R := 1) (by norm_num)
  rw [hfrac_card] at hy_frac
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h11] at hy_norm
  obtain ⟨σ, hσ, _, hσ_norm⟩ :=
    exists_completion_signing exampleKomlosMatrix hcol_le exampleStartPoint hb_cube
  rw [hfrac_card] at hσ_norm
  have hdisc := matrixDiscrepancy_le_komlos_quarter exampleKomlosMatrix hcol_le
  rw [Fintype.card_fin] at hdisc
  exact ⟨hcol_eq, hl1, hfrac_card, hinit, ⟨y, hy_cube, hy_frac, hy_norm⟩,
    ⟨σ, hσ, hσ_norm⟩, hdisc⟩

end Papers.arxiv_2609_08885
