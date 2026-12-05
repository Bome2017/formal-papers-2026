module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.GrazingBounds

/-!
# Local Solution Without Strict Complementarity

Formalization of Theorem 3.2 and its reduction to strict
complementarity (`(SCC)`) from Section 3.5 and Appendix B.1 of Gabriel P. Langlois, Akwum
Onwunta, and Jérôme Darbon,
*"Continuous-time analysis and algorithms for linear and convex quadratic programs via exactly
solvable differential inclusions"* (`arXiv:2610.30300`).

## Main declarations

- `isClosed_activeRowCone`: closedness of the conical hull `activeRowCone A E`.
- `thm_scc_local` (`\label{thm:scc_local}` parts `(i)`, `(ii)`, `(iii)`).
- `scc_local_reduces_to_scc`: reduction to Theorem 3.1 under
  `SatisfiesSCC`.

## Source correspondence

Read against `sections/3_main-results_I.tex` (lines 286–335) and
`sections/B_appendix_proofs.tex` (lines 7–96, `arXiv:2610.30300`):
- `\label{thm:scc_local}`,
  `\label{eq:scc_discontinuity}`: `thm_scc_local`, `scc_local_reduces_to_scc`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Pointwise
open scoped RealInnerProductSpace Topology

/-! ### Private continuity helper -/

private lemma cont_toLp_fun {α : Type*} : Continuous (fun v : α → ℝ ↦ WithLp.toLp 2 v) := by
  simpa using PiLp.continuous_toLp 2 (fun _ : α ↦ ℝ)

private noncomputable def mulVecMatCLM {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun := fun M ↦ M.toEuclideanLin v
      map_add' := fun M N ↦ by apply WithLp.ofLp_injective 2; simp
      map_smul' := fun r M ↦ by apply WithLp.ofLp_injective 2; simp }
  cont := by
    refine cont_toLp_fun.comp (continuous_pi fun i ↦ ?_)
    change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j : Fin n, M i j * v.ofLp j
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const

/-! ### Closedness of Active Row Cones and Theorem 3.2 -/

section MainTheorems
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : Fin m → ℝ}

/-- Every `activeRowCone A E` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_activeRowCone (A : Matrix (Fin m) (Fin n) ℝ)
    (E : Finset (Fin m)) : IsClosed (activeRowCone A E) := by
  let e : Fin E.card ≃o E := E.orderIsoOfFin rfl
  let gens : Fin E.card → EuclideanSpace ℝ (Fin n) := fun j ↦ rowVec A (e j).1
  have heq : activeRowCone A E = conicHullFin gens := by
    ext v; rw [mem_activeRowCone_iff, mem_conicHullFin_iff]
    refine ⟨fun ⟨μ, hμ0, _, hv⟩ ↦ ⟨fun j ↦ μ (e j).1, fun j ↦ hμ0 _, ?_⟩,
      fun ⟨η, hη0, hv⟩ ↦ ?_⟩
    · rw [hv, ← Finset.sum_coe_sort E fun i ↦ μ i • rowVec A i]
      exact (Equiv.sum_comp e.toEquiv fun x : E ↦ μ x.1 • rowVec A x.1).symm
    · classical
      let μ : Fin m → ℝ := fun i ↦ if hi : i ∈ E then η (e.symm ⟨i, hi⟩) else 0
      refine ⟨μ, fun i ↦ by dsimp [μ]; split_ifs <;> [exact hη0 _; exact le_rfl],
        fun i hi ↦ by simp [μ, hi], ?_⟩
      rw [hv, ← Finset.sum_coe_sort E fun i ↦ μ i • rowVec A i]
      have hsum : ∑ x : E, μ x.1 • rowVec A x.1 = ∑ j : Fin E.card, η j • gens j := by
        rw [← Equiv.sum_comp e.toEquiv fun x : E ↦ μ x.1 • rowVec A x.1]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [μ, gens, (e j).2, e.symm_apply_apply]
      exact hsum.symm
  rw [heq]
  exact (IsPolyhedralCone.isClosed_convex_cone (isPolyhedralCone_iff.mpr ⟨E.card, gens, rfl⟩)).1

/-- Local solution without strict complementarity (`(SCC)`) at `x₀ ∈ C` under `(LI)` (`hp₀`).
For `K = grazingActiveSet`, we have `J ⊆ K ⊆ J ∪ G` and:
- `(i)` `0 < τ^K_*(x₀)`, the slow solution equals `candidateCurve Q A b c x₀ K` on `[0, τ^K_*(x₀))`
  with right derivative `exp(-τ P^⊥_K Q) d(x₀)`, and for all sufficiently small `τ > 0` there
  exists `w > 0` on `K` representing `-∇f(y_K(τ)) - y_K'(τ) = A_Kᵀ w`;
- `(ii)` if `τ^K_*(x₀) < ⊤`, then the right derivative `τ ↦ derivWithin x (Ici τ) τ` jumps
  with `‖d(x(τ_*))‖ < ‖v⁻‖` iff `∃ i ∈ E(x(τ_*)), 0 < [A v⁻]_i`;
- `(iii)` if `HasLinearIndependentRows A (J ∪ G)`, then `J(x(τ)) = K` for small `τ > 0`, and `K`
  is the unique subset between `J` and `J ∪ G` satisfying `(i)`. -/
theorem thm_scc_local (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) :
    let d₀ := slowDirection Q A b c x₀
    let J := activeSet p₀
    let G := grazingSet Q A b c x₀ p₀
    let K := grazingActiveSet Q A d₀ J G
    J ⊆ K ∧ K ⊆ J ∪ G ∧
    (0 < grazingTauStar Q A b c x₀ K ∧
      (∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < grazingTauStar Q A b c x₀ K →
        slowSolution Q A b c x₀ τ = candidateCurve Q A b c x₀ K τ ∧
        HasDerivWithinAt (slowSolution Q A b c x₀)
          ((expNegNullProjQ Q A K τ).toEuclideanLin d₀) (Ici τ) τ) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ, ∃ w : K → ℝ, (∀ j : K, 0 < w j) ∧
        -quadGrad Q c (slowSolution Q A b c x₀ τ) =
          slowDirection Q A b c (slowSolution Q A b c x₀ τ) +
            (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 w)) ∧
    (grazingTauStar Q A b c x₀ K ≠ ⊤ →
      let τStar := (grazingTauStar Q A b c x₀ K).toReal
      let xStar := slowSolution Q A b c x₀ τStar
      let vMinus := (expNegNullProjQ Q A K τStar).toEuclideanLin d₀
      Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) (𝓝[<] τStar) (𝓝 vMinus) ∧
      ((∃ i ∈ equicorrelationSet A b xStar, 0 < (A *ᵥ vMinus.ofLp) i) →
        ¬ ContinuousAt (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) τStar ∧
        ‖slowDirection Q A b c xStar‖ < ‖vMinus‖) ∧
      ((¬ ∃ i ∈ equicorrelationSet A b xStar, 0 < (A *ᵥ vMinus.ofLp) i) →
        slowDirection Q A b c xStar = vMinus ∧
        ContinuousAt (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) τStar)) ∧
    (HasLinearIndependentRows A (J ∪ G) →
      (∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ,
        ∀ q, IsNNLSSolution Q A b c (slowSolution Q A b c x₀ τ) q → activeSet q = K) ∧
      ∀ K' : Finset (Fin m), J ⊆ K' → K' ⊆ J ∪ G →
        (0 < grazingTauStar Q A b c x₀ K' ∧
          (∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < grazingTauStar Q A b c x₀ K' →
            slowSolution Q A b c x₀ τ = candidateCurve Q A b c x₀ K' τ) ∧
          (∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ, ∃ w : K' → ℝ, (∀ j : K', 0 < w j) ∧
            -quadGrad Q c (slowSolution Q A b c x₀ τ) =
              slowDirection Q A b c (slowSolution Q A b c x₀ τ) +
                (submatrixRows A K')ᵀ.toEuclideanLin (WithLp.toLp 2 w))) →
        K' = K) := by
  intro d₀ J G K
  have hJK : J ⊆ K := subset_grazingActiveSet Q A d₀ J G
  have hKJG : K ⊆ J ∪ G := grazingActiveSet_subset Q A d₀ J G
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  have hp₀_feas := (isNNLSSolution_iff.mp hp₀_sol).1
  have hJE : J ⊆ equicorrelationSet A b x₀ := activeSet_subset_equicorrelationSet hp₀_feas
  have hGE : G ⊆ equicorrelationSet A b x₀ := fun i hi ↦ (mem_grazingSet_iff.mp hi).1
  have hKE : K ⊆ equicorrelationSet A b x₀ := hKJG.trans (Finset.union_subset hJE hGE)
  have hdK : ∀ i ∈ K, (A *ᵥ d₀.ofLp) i = 0 := fun i hiK ↦ by
    rcases Finset.mem_union.mp (hKJG hiK) with hiJ | hiG
    · exact nnls_kkt_active_zero hx₀ hp₀_sol hiJ
    · exact (mem_grazingSet_iff.mp hiG).2.2
  have hact := eq_active_piece hx₀ hp₀
  have htau_pos := (grazingTauJ_pos hx₀ hp₀).2
  set y := candidateCurve Q A b c x₀ K
  have hy_mem_nc : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < grazingTauStar Q A b c x₀ K →
      y τ ∈ qpPolyhedron A b ∧
      equicorrelationSet A b (y τ) = K ∪ grazingRidingSet Q A d₀ J G ∧
      grazingNormalPart Q A b c x₀ K τ ∈ Optimization.normalCone (qpPolyhedron A b) (y τ) := by
    intro τ hτ_pos hτ_lt
    rw [grazingTauStar_def, lt_min_iff] at hτ_lt
    obtain ⟨hmem, hE⟩ := hact.2.2.2 τ hτ_pos hτ_lt.1
    refine ⟨hmem, hE, ?_⟩
    by_contra hnot
    have hle : grazingTauJ Q A b c x₀ K ≤ ENNReal.ofReal τ := by
      rw [grazingTauJ_def]
      exact sInf_le ⟨ENNReal.ofReal_pos.mpr hτ_pos, ENNReal.ofReal_ne_top,
        by rwa [ENNReal.toReal_ofReal hτ_pos.le], by rwa [ENNReal.toReal_ofReal hτ_pos.le]⟩
    exact hle.not_gt hτ_lt.2
  have hy_eq_slow : ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < grazingTauStar Q A b c x₀ K →
      y τ = slowSolution Q A b c x₀ τ := fun τ hτ hτ_lt ↦ by
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · simp [y]
    · refine eq_slowSolution_of_Icc_subdiff hQ c hx₀ hτ_pos
        (continuous_candidateCurve Q A b c x₀ K).continuousOn (candidateCurve_zero Q A b c x₀ K)
        (fun s hs ↦ (hy_mem_nc s hs.1
          (((ENNReal.ofReal_le_ofReal_iff hτ).mpr hs.2.le).trans_lt hτ_lt)).1)
        (fun s hs ↦ ?_) τ ⟨hτ, le_rfl⟩
      have hnc := (hy_mem_nc s hs.1
        (((ENNReal.ofReal_le_ofReal_iff hτ).mpr hs.2.le).trans_lt hτ_lt)).2.2
      rw [grazingNormalPart_def] at hnc
      exact ⟨(expNegNullProjQ Q A K s).toEuclideanLin d₀,
        (hasDerivAt_candidateCurve Q A b c x₀ K s).hasDerivWithinAt, hnc⟩
  have hpart1_deriv : ∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < grazingTauStar Q A b c x₀ K →
      slowSolution Q A b c x₀ τ = y τ ∧
      HasDerivWithinAt (slowSolution Q A b c x₀)
        ((expNegNullProjQ Q A K τ).toEuclideanLin d₀) (Ici τ) τ := fun τ hτ hτ_lt ↦ by
    refine ⟨(hy_eq_slow τ hτ hτ_lt).symm, ?_⟩
    have hderiv := (hasDerivAt_candidateCurve Q A b c x₀ K τ).hasDerivWithinAt (s := Ici τ)
    have hdelta : ∃ δ > 0, ENNReal.ofReal (τ + δ) < grazingTauStar Q A b c x₀ K := by
      rcases eq_or_ne (grazingTauStar Q A b c x₀ K) ⊤ with htop | hfin
      · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hreal : τ < (grazingTauStar Q A b c x₀ K).toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal hτ hfin).mp hτ_lt
        refine ⟨((grazingTauStar Q A b c x₀ K).toReal - τ) / 2, half_pos (sub_pos.mpr hreal), ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hfin]; linarith
    obtain ⟨δ, _, hδ_lt⟩ := hdelta
    have hev : slowSolution Q A b c x₀ =ᶠ[𝓝[Ici τ] τ] y := by
      filter_upwards [Ico_mem_nhdsGE (by linarith : τ < τ + δ)] with s hs
      exact (hy_eq_slow s (hτ.trans hs.1)
        (((ENNReal.ofReal_le_ofReal_iff (by linarith)).mpr hs.2.le).trans_lt hδ_lt)).symm
    exact hderiv.congr_of_eventuallyEq hev (hy_eq_slow τ hτ hτ_lt).symm
  have hpart1_mult : ∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ, ∃ w : K → ℝ, (∀ j : K, 0 < w j) ∧
      -quadGrad Q c (slowSolution Q A b c x₀ τ) =
        slowDirection Q A b c (slowSolution Q A b c x₀ τ) +
          (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 w) := by
    obtain ⟨δ₀, hδ₀_pos, hδ₀_w⟩ := grazingMultiplier_pos_small hx₀ hp₀
    let δ : ℝ := if grazingTauStar Q A b c x₀ K = ⊤ then δ₀
      else min δ₀ ((grazingTauStar Q A b c x₀ K).toReal)
    have hδ_pos : 0 < δ := by
      dsimp [δ]; split_ifs with htop
      · exact hδ₀_pos
      · exact lt_min hδ₀_pos (ENNReal.toReal_pos htau_pos.ne' htop)
    refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
    have hτ_star : ENNReal.ofReal τ < grazingTauStar Q A b c x₀ K := by
      dsimp [δ] at hτ; split_ifs at hτ with htop
      · exact htop ▸ ENNReal.ofReal_lt_top
      · rw [ENNReal.ofReal_lt_iff_lt_toReal hτ.1.le htop]; exact hτ.2.trans_le (min_le_right _ _)
    have hτ_δ₀ : τ ∈ Ioo (0 : ℝ) δ₀ := ⟨hτ.1, by
      dsimp [δ] at hτ; split_ifs at hτ with htop
      · exact hτ.2
      · exact hτ.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hx_eq, hx_deriv⟩ := hpart1_deriv τ hτ.1.le hτ_star
    have hdir_eq : slowDirection Q A b c (slowSolution Q A b c x₀ τ) =
        (expNegNullProjQ Q A K τ).toEuclideanLin d₀ := by
      rw [← derivWithin_slowSolution hQ c hx₀ hτ.1.le]
      exact hx_deriv.derivWithin (uniqueDiffWithinAt_Ici τ)
    refine ⟨grazingMultiplier Q A b c x₀ p₀ τ, hδ₀_w τ hτ_δ₀, ?_⟩
    rw [hdir_eq, hx_eq, ← grazingNormalPart_eq_mul_grazingMultiplier hx₀ hp₀ τ,
      grazingNormalPart_def]
    abel
  have hpart2 : ∀ hfin : grazingTauStar Q A b c x₀ K ≠ ⊤,
      let τStar := (grazingTauStar Q A b c x₀ K).toReal
      let xStar := slowSolution Q A b c x₀ τStar
      let vMinus := (expNegNullProjQ Q A K τStar).toEuclideanLin d₀
      Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) (𝓝[<] τStar) (𝓝 vMinus) ∧
      ((∃ i ∈ equicorrelationSet A b xStar, 0 < (A *ᵥ vMinus.ofLp) i) →
        ¬ ContinuousAt (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) τStar ∧
        ‖slowDirection Q A b c xStar‖ < ‖vMinus‖) ∧
      ((¬ ∃ i ∈ equicorrelationSet A b xStar, 0 < (A *ᵥ vMinus.ofLp) i) →
        slowDirection Q A b c xStar = vMinus ∧
        ContinuousAt (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) τStar) := by
    intro hfin τStar xStar vMinus
    have hτStar_pos : 0 < τStar := ENNReal.toReal_pos htau_pos.ne' hfin
    have hxStar_eq : xStar = y τStar := by
      have hlim_x : Tendsto (slowSolution Q A b c x₀) (𝓝[<] τStar) (𝓝 xStar) :=
        (((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn τStar
          hτStar_pos.le).mono_of_mem_nhdsWithin
          (mem_of_superset (nhdsWithin_le_nhds (Ioi_mem_nhds hτStar_pos))
            fun _ hs ↦ (mem_Ioi.mp hs).le)).tendsto
      have hlim_y : Tendsto y (𝓝[<] τStar) (𝓝 (y τStar)) :=
        (continuous_candidateCurve Q A b c x₀ K).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : slowSolution Q A b c x₀ =ᶠ[𝓝[<] τStar] y := by
        filter_upwards [Ico_mem_nhdsLT hτStar_pos] with s hs
        exact (hpart1_deriv s hs.1 ((ENNReal.ofReal_lt_iff_lt_toReal hs.1 hfin).mpr hs.2)).1
      exact tendsto_nhds_unique hlim_x (hlim_y.congr' hev.symm)
    have hxStar_mem : xStar ∈ qpPolyhedron A b :=
      slowSolution_mem_qpPolyhedron hQ c hx₀ hτStar_pos.le
    have hcont_exp : Tendsto (fun τ ↦ (expNegNullProjQ Q A K τ).toEuclideanLin d₀)
        (𝓝[<] τStar) (𝓝 vMinus) :=
      ((mulVecMatCLM d₀).continuous.comp
        (continuous_expNegNullProjQ Q A K)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hleft_lim : Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ)
        (𝓝[<] τStar) (𝓝 vMinus) := by
      have hev : (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) =ᶠ[𝓝[<] τStar]
          fun τ ↦ (expNegNullProjQ Q A K τ).toEuclideanLin d₀ := by
        filter_upwards [Ico_mem_nhdsLT hτStar_pos] with s hs
        exact ((hpart1_deriv s hs.1
          ((ENNReal.ofReal_lt_iff_lt_toReal hs.1 hfin).mpr hs.2)).2).derivWithin
          (uniqueDiffWithinAt_Ici s)
      exact hcont_exp.congr' hev.symm
    set R := grazingRidingSet Q A d₀ J G
    have hKR_E : K ∪ R ⊆ equicorrelationSet A b xStar := fun i hi ↦ by
      rw [mem_equicorrelationSet_iff, hxStar_eq]
      rcases Finset.mem_union.mp hi with hiK | hiR
      · exact mulVec_grazingCand_of_mem hKE hdK τStar i hiK
      · exact hact.1 i hiR τStar
    have hnStar_in : grazingNormalPart Q A b c x₀ K τStar ∈ activeRowCone A (K ∪ R) := by
      have hlim_n : Tendsto (grazingNormalPart Q A b c x₀ K) (𝓝[<] τStar)
          (𝓝 (grazingNormalPart Q A b c x₀ K τStar)) :=
        (continuous_grazingNormalPart Q A b c x₀ K).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hmem_cone : ∀ᶠ s in 𝓝[<] τStar,
          grazingNormalPart Q A b c x₀ K s ∈ activeRowCone A (K ∪ R) := by
        filter_upwards [Ioo_mem_nhdsLT hτStar_pos] with s hs
        have hs_lt := (ENNReal.ofReal_lt_iff_lt_toReal hs.1.le hfin).mpr hs.2
        obtain ⟨hs_mem, hs_E, hs_nc⟩ := hy_mem_nc s hs.1 hs_lt
        obtain ⟨q, hq0, hqsupp, hqeq⟩ := (mem_normalCone_qpPolyhedron_iff hs_mem).mp hs_nc
        rw [mem_activeRowCone_iff]
        refine ⟨q, hq0, fun i hi ↦ hqsupp i (by rwa [hs_E]), ?_⟩
        rw [hqeq, transpose_toEuclideanLin_toLp]
        exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          simp [hqsupp i (by rwa [hs_E])]).symm
      exact (isClosed_activeRowCone A (K ∪ R)).mem_of_tendsto hlim_n hmem_cone
    obtain ⟨pHat, hpHat0, hpHat_suppKR, hpHat_sum⟩ := mem_activeRowCone_iff.mp hnStar_in
    have hpHat_feas : IsNNLSFeasible A b xStar pHat :=
      isNNLSFeasible_iff.mpr ⟨hpHat0, fun i hi ↦ hpHat_suppKR i fun hiKR ↦ hi (hKR_E hiKR)⟩
    have hpHat_eq : Aᵀ.toEuclideanLin (WithLp.toLp 2 pHat) =
        grazingNormalPart Q A b c x₀ K τStar := by
      rw [hpHat_sum, transpose_toEuclideanLin_toLp]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        simp [hpHat_suppKR i hi]).symm
    have hpHat_res : -Aᵀ.toEuclideanLin (WithLp.toLp 2 pHat) - quadGrad Q c xStar = vMinus := by
      rw [hpHat_eq, grazingNormalPart_def,
        show candidateCurve Q A b c x₀ K τStar = y τStar from rfl, ← hxStar_eq]
      abel
    have hK_val : ∀ i ∈ K, (A *ᵥ vMinus.ofLp) i = 0 := fun i hi ↦
      mulVec_expNegNullProjQ_eq_zero Q A K hdK τStar i hi
    have hR_val : ∀ i ∈ R, (A *ᵥ vMinus.ofLp) i = 0 := fun i hiR ↦ by
      have hd_const : HasDerivAt (fun τ ↦ (A *ᵥ (y τ).ofLp) i - b i) 0 τStar := by
        rw [show (fun τ ↦ (A *ᵥ (y τ).ofLp) i - b i) = 0 from
          funext fun τ ↦ sub_eq_zero.mpr (hact.1 i hiR τ)]
        exact hasDerivAt_const τStar 0
      have hd_sub : HasDerivAt (fun τ ↦ (A *ᵥ (y τ).ofLp) i - b i)
          ((A *ᵥ vMinus.ofLp) i) τStar := by
        simpa [inner_rowVec_left, vMinus, y] using
          ((innerSL ℝ (rowVec A i)).hasFDerivAt.comp_hasDerivAt τStar
            (hasDerivAt_candidateCurve Q A b c x₀ K τStar)).sub_const (b i)
      exact hd_sub.unique hd_const
    have hpHat_sol_iff : IsNNLSSolution Q A b c xStar pHat ↔
        ¬ ∃ i ∈ equicorrelationSet A b xStar, 0 < (A *ᵥ vMinus.ofLp) i := by
      rw [isNNLSSolution_iff_kkt hxStar_mem, hpHat_res]
      refine ⟨fun ⟨_, hprimal, _⟩ ⟨i, hiE, hpos_i⟩ ↦ hpos_i.not_ge (hprimal i hiE), fun hno ↦ ?_⟩
      push Not at hno
      refine ⟨hpHat_feas, hno, fun i ↦ ?_⟩
      by_cases hiKR : i ∈ K ∪ R
      · rcases Finset.mem_union.mp hiKR with hiK | hiR <;>
          [rw [hK_val i hiK, mul_zero]; rw [hR_val i hiR, mul_zero]]
      · rw [hpHat_suppKR i hiKR, zero_mul]
    have hright_lim : Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ)
        (𝓝[≥] τStar) (𝓝 (slowDirection Q A b c xStar)) := by
      have hcont := continuousWithinAt_slowDirection_slowSolution hQ c hx₀ hτStar_pos.le
      have hev : (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) =ᶠ[𝓝[≥] τStar]
          fun τ ↦ slowDirection Q A b c (slowSolution Q A b c x₀ τ) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : τStar ≤ s)
        exact derivWithin_slowSolution hQ c hx₀ (hτStar_pos.le.trans hs)
      exact hcont.tendsto.congr' hev.symm
    refine ⟨hleft_lim, fun hcond ↦ ?_, fun hnocond ↦ ?_⟩
    · have hnot_sol : ¬ IsNNLSSolution Q A b c xStar pHat :=
        fun h ↦ absurd hcond (hpHat_sol_iff.mp h)
      have hlt : ‖slowDirection Q A b c xStar‖ < ‖vMinus‖ := by
        have h1 := lt_nnlsObj_of_not_isNNLSSolution hxStar_mem hpHat_feas hnot_sol
        rwa [show Aᵀ.toEuclideanLin (WithLp.toLp 2 pHat) + quadGrad Q c xStar = -vMinus by
          rw [← hpHat_res]; abel, norm_neg] at h1
      refine ⟨fun hcont ↦ ?_, hlt⟩
      have heq : slowDirection Q A b c xStar = vMinus := by
        rw [← derivWithin_slowSolution hQ c hx₀ hτStar_pos.le]
        exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hleft_lim
      exact hlt.ne (congrArg norm heq)
    · have hdir_eq : slowDirection Q A b c xStar = vMinus := by
        rw [slowDirection_eq_of_isNNLSSolution hxStar_mem (hpHat_sol_iff.mpr hnocond), hpHat_res]
      refine ⟨hdir_eq, continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩⟩
      · change Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) (𝓝[<] τStar)
          (𝓝 (derivWithin (slowSolution Q A b c x₀) (Ici τStar) τStar))
        rwa [derivWithin_slowSolution hQ c hx₀ hτStar_pos.le, hdir_eq]
      · exact continuousWithinAt_Ioi_iff_Ici.mpr <| by
          change Tendsto (fun τ ↦ derivWithin (slowSolution Q A b c x₀) (Ici τ) τ) (𝓝[≥] τStar)
            (𝓝 (derivWithin (slowSolution Q A b c x₀) (Ici τStar) τStar))
          rw [derivWithin_slowSolution hQ c hx₀ hτStar_pos.le, hdir_eq]
          exact hdir_eq ▸ hright_lim
  have hpart3 : HasLinearIndependentRows A (J ∪ G) →
      (∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ,
        ∀ q, IsNNLSSolution Q A b c (slowSolution Q A b c x₀ τ) q → activeSet q = K) ∧
      ∀ K' : Finset (Fin m), J ⊆ K' → K' ⊆ J ∪ G →
        (0 < grazingTauStar Q A b c x₀ K' ∧
          (∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < grazingTauStar Q A b c x₀ K' →
            slowSolution Q A b c x₀ τ = candidateCurve Q A b c x₀ K' τ) ∧
          (∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ, ∃ w : K' → ℝ, (∀ j : K', 0 < w j) ∧
            -quadGrad Q c (slowSolution Q A b c x₀ τ) =
              slowDirection Q A b c (slowSolution Q A b c x₀ τ) +
                (submatrixRows A K')ᵀ.toEuclideanLin (WithLp.toLp 2 w))) →
        K' = K := fun hli_JG ↦ by
    have hact_id : ∀ K' : Finset (Fin m), J ⊆ K' → K' ⊆ J ∪ G →
        (0 < grazingTauStar Q A b c x₀ K' ∧
          (∀ τ : ℝ, 0 ≤ τ → ENNReal.ofReal τ < grazingTauStar Q A b c x₀ K' →
            slowSolution Q A b c x₀ τ = candidateCurve Q A b c x₀ K' τ) ∧
          (∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ, ∃ w : K' → ℝ, (∀ j : K', 0 < w j) ∧
            -quadGrad Q c (slowSolution Q A b c x₀ τ) =
              slowDirection Q A b c (slowSolution Q A b c x₀ τ) +
                (submatrixRows A K')ᵀ.toEuclideanLin (WithLp.toLp 2 w))) →
        ∃ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) δ,
          ∀ q, IsNNLSSolution Q A b c (slowSolution Q A b c x₀ τ) q → activeSet q = K' := by
      intro K' _ hK'JG ⟨hτK'_pos, hsolK', δw, hδw_pos, hmultK'⟩
      have hK'E : K' ⊆ equicorrelationSet A b x₀ := hK'JG.trans (Finset.union_subset hJE hGE)
      have hdK' : ∀ i ∈ K', (A *ᵥ d₀.ofLp) i = 0 := fun i hiK' ↦ by
        rcases Finset.mem_union.mp (hK'JG hiK') with hiJ | hiG
        · exact nnls_kkt_active_zero hx₀ hp₀_sol hiJ
        · exact (mem_grazingSet_iff.mp hiG).2.2
      have hchoose : ∀ i : Fin m, ∃ δi : ℝ, 0 < δi ∧
          (i ∉ J ∪ G → ∀ τ ∈ Ioo (0 : ℝ) δi,
            (A *ᵥ (candidateCurve Q A b c x₀ K' τ).ofLp) i < b i) := fun i ↦ by
        by_cases hi : i ∉ J ∪ G
        · obtain ⟨δi, hpos, hlt⟩ := cand_notMem_lt_b Q A b c x₀ K' hx₀ fun hiE ↦
            lt_of_le_of_ne (nnls_kkt_primal hx₀ i hiE) fun h0 ↦
              hi (Finset.mem_union_right _
                (mem_grazingSet_iff.mpr ⟨hiE, fun hJ ↦ hi (Finset.mem_union_left _ hJ), h0⟩))
          exact ⟨δi, hpos, fun _ ↦ hlt⟩
        · exact ⟨1, zero_lt_one, fun hnot ↦ absurd hnot hi⟩
      choose δf hδf_pos hδf_lt using hchoose
      have hAll_out : ∃ δout > 0, ∀ τ ∈ Ioo (0 : ℝ) δout,
          equicorrelationSet A b (candidateCurve Q A b c x₀ K' τ) ⊆ J ∪ G := by
        by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
        · refine ⟨(Finset.univ : Finset (Fin m)).inf' hm δf,
            (Finset.lt_inf'_iff hm).mpr fun i _ ↦ hδf_pos i, fun τ hτ i hiE ↦ ?_⟩
          by_contra hiJG
          exact (hδf_lt i hiJG τ
            ⟨hτ.1, hτ.2.trans_le (Finset.inf'_le δf (Finset.mem_univ i))⟩).ne
            (mem_equicorrelationSet_iff.mp hiE)
        · rw [Finset.not_nonempty_iff_eq_empty] at hm
          exact ⟨1, zero_lt_one, fun _ _ i _ ↦ absurd (Finset.mem_univ i)
            (by rw [hm]; exact Finset.notMem_empty _)⟩
      obtain ⟨δout, hδout_pos, hδout_sub⟩ := hAll_out
      let δ : ℝ := if grazingTauStar Q A b c x₀ K' = ⊤ then min δw δout
        else min (min δw δout) (grazingTauStar Q A b c x₀ K').toReal
      have hδ_pos : 0 < δ := by
        dsimp [δ]; split_ifs with htop
        · exact lt_min hδw_pos hδout_pos
        · exact lt_min (lt_min hδw_pos hδout_pos) (ENNReal.toReal_pos hτK'_pos.ne' htop)
      refine ⟨δ, hδ_pos, fun τ hτ q hq ↦ ?_⟩
      have hτ_star : ENNReal.ofReal τ < grazingTauStar Q A b c x₀ K' := by
        dsimp [δ] at hτ; split_ifs at hτ with htop
        · exact htop ▸ ENNReal.ofReal_lt_top
        · rw [ENNReal.ofReal_lt_iff_lt_toReal hτ.1.le htop]; exact hτ.2.trans_le (min_le_right _ _)
      have hτ_δw : τ ∈ Ioo (0 : ℝ) δw := ⟨hτ.1, by
        dsimp [δ] at hτ; split_ifs at hτ with htop
        · exact hτ.2.trans_le (min_le_left _ _)
        · exact hτ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hτ_δout : τ ∈ Ioo (0 : ℝ) δout := ⟨hτ.1, by
        dsimp [δ] at hτ; split_ifs at hτ with htop
        · exact hτ.2.trans_le (min_le_right _ _)
        · exact hτ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
      have hxτ_eq := hsolK' τ hτ.1.le hτ_star
      have hxτ_mem := slowSolution_mem_qpPolyhedron hQ c hx₀ hτ.1.le
      have hE_sub : equicorrelationSet A b (slowSolution Q A b c x₀ τ) ⊆ J ∪ G := by
        rw [hxτ_eq]; exact hδout_sub τ hτ_δout
      have hK'_sub_E : K' ⊆ equicorrelationSet A b (slowSolution Q A b c x₀ τ) := fun i hi ↦ by
        rw [mem_equicorrelationSet_iff, hxτ_eq]
        exact mulVec_grazingCand_of_mem hK'E hdK' τ i hi
      obtain ⟨w, hw_pos, hw_eq⟩ := hmultK' τ hτ_δw
      let p' : Fin m → ℝ := fun i ↦ if hi : i ∈ K' then w ⟨i, hi⟩ else 0
      have hp'_feas : IsNNLSFeasible A b (slowSolution Q A b c x₀ τ) p' :=
        isNNLSFeasible_iff.mpr ⟨fun i ↦ by
            by_cases hiK' : i ∈ K' <;>
              [simpa [p', hiK'] using (hw_pos ⟨i, hiK'⟩).le; simp [p', hiK']],
          fun i hi ↦ by
            dsimp [p']; split_ifs with h
            · exact absurd (hK'_sub_E h) hi
            · rfl⟩
      have hp'_T : Aᵀ.toEuclideanLin (WithLp.toLp 2 p') =
          (submatrixRows A K')ᵀ.toEuclideanLin (WithLp.toLp 2 w) := by
        rw [transpose_toEuclideanLin_eq_submatrixRows A K' p' fun i hi ↦ by simp [p', hi]]
        congr 2; ext j; simp [p', j.2]
      have hp'_sn : Aᵀ.toEuclideanLin (WithLp.toLp 2 p') =
          slowNormal Q A b c (slowSolution Q A b c x₀ τ) := by
        have hmoreau := (moreau_decomp_qp Q c hxτ_mem).1
        rw [hp'_T]
        calc (submatrixRows A K')ᵀ.toEuclideanLin (WithLp.toLp 2 w)
            = -quadGrad Q c (slowSolution Q A b c x₀ τ) -
                slowDirection Q A b c (slowSolution Q A b c x₀ τ) := by rw [hw_eq]; abel
          _ = slowNormal Q A b c (slowSolution Q A b c x₀ τ) := by rw [hmoreau]; abel
      have hq_sn := ((isNNLSSolution_iff_eq_slowNormal hxτ_mem).mp hq).2
      have hq_supp : ∀ i ∉ J ∪ G, q i = 0 := fun i hi ↦
        (isNNLSFeasible_iff.mp (isNNLSSolution_iff.mp hq).1).2 i fun hiE ↦ hi (hE_sub hiE)
      have hp'_supp : ∀ i ∉ J ∪ G, p' i = 0 := fun i hi ↦
        (isNNLSFeasible_iff.mp hp'_feas).2 i fun hiE ↦ hi (hE_sub hiE)
      have hsub_eq : (submatrixRows A (J ∪ G))ᵀ.mulVec (fun j : ↥(J ∪ G) ↦ q j.1) =
          (submatrixRows A (J ∪ G))ᵀ.mulVec (fun j : ↥(J ∪ G) ↦ p' j.1) := by
        have h3 : (submatrixRows A (J ∪ G))ᵀ.toEuclideanLin (WithLp.toLp 2 fun j ↦ q j.1) =
            (submatrixRows A (J ∪ G))ᵀ.toEuclideanLin (WithLp.toLp 2 fun j ↦ p' j.1) := by
          rw [← transpose_toEuclideanLin_eq_submatrixRows A (J ∪ G) q hq_supp,
            ← transpose_toEuclideanLin_eq_submatrixRows A (J ∪ G) p' hp'_supp, hq_sn, hp'_sn]
        exact congrArg WithLp.ofLp h3
      have hJG_eq := (hasLinearIndependentRows_iff_injective_transpose A (J ∪ G)).mp hli_JG hsub_eq
      have hqp' : q = p' := by
        funext i
        by_cases hi : i ∈ J ∪ G
        · exact congrFun hJG_eq ⟨i, hi⟩
        · rw [hq_supp i hi, hp'_supp i hi]
      rw [hqp']; ext i; rw [mem_activeSet_iff]
      by_cases hiK' : i ∈ K' <;> simp [p', hiK', hw_pos]
    have hK_act := hact_id K hJK hKJG ⟨htau_pos, fun τ hτ hlt ↦ (hpart1_deriv τ hτ hlt).1,
      hpart1_mult⟩
    refine ⟨hK_act, fun K' hJK' hK'JG hcondK' ↦ ?_⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_act⟩ := hK_act
    obtain ⟨δ₂, hδ₂_pos, hδ₂_act⟩ := hact_id K' hJK' hK'JG hcondK'
    let τ : ℝ := min δ₁ δ₂ / 2
    have hτ1 : τ ∈ Ioo (0 : ℝ) δ₁ := ⟨half_pos (lt_min hδ₁_pos hδ₂_pos),
      (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)⟩
    have hτ2 : τ ∈ Ioo (0 : ℝ) δ₂ := ⟨half_pos (lt_min hδ₁_pos hδ₂_pos),
      (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _)⟩
    have hq := (isLINNLSSolution_iff.mp (isLINNLSSolution_nnlsSolLI (Q := Q) (A := A) (b := b)
      (c := c) (slowSolution_mem_qpPolyhedron hQ c hx₀ hτ1.1.le))).1
    exact (hδ₂_act τ hτ2 _ hq).symm.trans (hδ₁_act τ hτ1 _ hq)
  exact ⟨hJK, hKJG, ⟨htau_pos, hpart1_deriv, hpart1_mult⟩, hpart2, hpart3⟩

/-- Reduction to `(SCC)`: when `SatisfiesSCC Q A b c x₀ p₀`, the grazing set is empty,
`grazingStopStage = 0`, `grazingActiveSet = activeSet p₀`, `grazingRidingSet = ∅`,
`grazingTauFeas = tauFeasSCC`, `grazingTauStar = tauStarSCC`, and `grazingTauJ` agrees with
`tauJSCC` whenever either occurs before `tauFeasSCC`. -/
theorem scc_local_reduces_to_scc (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hp₀ : IsLINNLSSolution Q A b c x₀ p₀) (hscc : SatisfiesSCC Q A b c x₀ p₀) :
    let d₀ := slowDirection Q A b c x₀
    let J := activeSet p₀
    let G := grazingSet Q A b c x₀ p₀
    let K := grazingActiveSet Q A d₀ J G
    G = ∅ ∧
    grazingStopStage Q A d₀ J G = 0 ∧
    K = J ∧
    grazingRidingSet Q A d₀ J G = ∅ ∧
    grazingTauFeas Q A b c x₀ K = tauFeasSCC Q A b c x₀ p₀ ∧
    grazingTauStar Q A b c x₀ K = tauStarSCC Q A b c x₀ p₀ ∧
    (grazingTauJ Q A b c x₀ K < tauFeasSCC Q A b c x₀ p₀ ↔
      tauJSCC Q A b c x₀ p₀ < tauFeasSCC Q A b c x₀ p₀) ∧
    (tauJSCC Q A b c x₀ p₀ < tauFeasSCC Q A b c x₀ p₀ →
      grazingTauJ Q A b c x₀ K = tauJSCC Q A b c x₀ p₀) := by
  intro d₀ J G K
  have hG : G = ∅ := (satisfiesSCC_iff_grazingSet_empty hx₀).mp hscc
  obtain ⟨hsBar, hK_eq, hR_eq⟩ := grazingStopStage_empty Q A d₀ J
  have hK : K = J := by dsimp [K]; rw [hG]; exact hK_eq
  have hK_raw : grazingActiveSet Q A (slowDirection Q A b c x₀) (activeSet p₀)
      (grazingSet Q A b c x₀ p₀) = J := hK
  have hR : grazingRidingSet Q A d₀ J G = ∅ := by rw [hG]; exact hR_eq
  have hR_raw : grazingRidingSet Q A (slowDirection Q A b c x₀) (activeSet p₀)
      (grazingSet Q A b c x₀ p₀) = ∅ := hR
  have hsBar' : grazingStopStage Q A d₀ J G = 0 := by rw [hG]; exact hsBar
  have hp₀_sol := (isLINNLSSolution_iff.mp hp₀).1
  have hp₀_li := (isLINNLSSolution_iff.mp hp₀).2
  have hdJ : ∀ i ∈ J, (A *ᵥ d₀.ofLp) i = 0 := fun i hi ↦ nnls_kkt_active_zero hx₀ hp₀_sol hi
  have hact := eq_active_piece hx₀ hp₀
  have htauFeas_eq : grazingTauFeas Q A b c x₀ K = tauFeasSCC Q A b c x₀ p₀ := by
    rw [hK, grazingTauFeas_def, tauFeasSCC_def]
    congr 1; ext τ
    refine ⟨fun ⟨hτ0, hτtop, i, hiJ, _, heq⟩ ↦ ⟨hτ0, hτtop, i, hiJ, heq⟩,
      fun ⟨hτ0, hτtop, i, hiJ, heq⟩ ↦ ⟨hτ0, hτtop, i, hiJ, ?_, heq⟩⟩
    by_contra hident; push Not at hident
    by_cases hiE : i ∈ equicorrelationSet A b x₀
    · have hAd_neg := (satisfiesSCC_iff.mp hscc) i (Finset.mem_sdiff.mpr ⟨hiE, hiJ⟩)
      have hd_i : HasDerivWithinAt (fun s ↦ (A *ᵥ (candidateCurve Q A b c x₀ J s).ofLp) i)
          ((A *ᵥ d₀.ofLp) i) (Ioi 0) 0 := by
        have h1 := ((innerSL ℝ (rowVec A i)).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_candidateCurve Q A b c x₀ J 0)).hasDerivWithinAt (s := Ioi 0)
        have hfn : (innerSL ℝ (rowVec A i) ∘ candidateCurve Q A b c x₀ J) =
            fun s ↦ (A *ᵥ (candidateCurve Q A b c x₀ J s).ofLp) i :=
          funext fun s ↦ by simp [inner_rowVec_left]
        rw [hfn] at h1
        simpa [expNegNullProjQ_zero, innerSL_apply_apply, inner_rowVec_left] using h1
      have hev : (fun s ↦ (A *ᵥ (candidateCurve Q A b c x₀ J s).ofLp) i) =ᶠ[𝓝[>] (0 : ℝ)]
          fun _ ↦ b i := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); exact hident s hs.le
      have hconst : HasDerivWithinAt (fun s ↦ (A *ᵥ (candidateCurve Q A b c x₀ J s).ofLp) i)
          0 (Ioi 0) 0 :=
        (hasDerivWithinAt_const 0 (Ioi 0) (b i)).congr_of_eventuallyEq hev (hident 0 le_rfl)
      have h0 : (A *ᵥ d₀.ofLp) i = 0 :=
        (hd_i.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
          (hconst.derivWithin (uniqueDiffWithinAt_Ioi 0))
      exact hAd_neg.ne h0
    · exact (lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx₀ hiE).ne
        (by simpa using hident 0 le_rfl)
  have hy_normal_eq : ∀ τ : ℝ,
      grazingNormalPart Q A b c x₀ J τ =
        (submatrixRows A J)ᵀ.toEuclideanLin
          (WithLp.toLp 2 (localMultipliers Q A b c x₀ p₀ τ)) := fun τ ↦ by
    have hls := neg_quadGrad_eq_neg_nullProj_add_lsMultiplier hp₀_li Q c
      (candidateCurve Q A b c x₀ J τ)
    have hmul_eq : lsMultiplier Q A c (candidateCurve Q A b c x₀ J τ) J =
        localMultipliers Q A b c x₀ p₀ τ := by
      ext j
      rw [lsMultiplier_def, localMultipliers_def, Pi.neg_apply, candidateCurve_def, quadGrad_add,
        WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]
      have hp0_ls := nnls_explicit_formula hx₀ hp₀ j
      rw [lsMultiplier_def, Pi.neg_apply] at hp0_ls
      dsimp only [d₀]; linarith
    rw [hmul_eq] at hls
    have hvel := expNegNullProjQ_slowDirection_eq_neg_nullProj_quadGrad hx₀ hp₀_sol
      Subset.rfl hdJ τ
    change (expNegNullProjQ Q A J τ).toEuclideanLin d₀ =
      -(nullProj A J).toEuclideanLin (quadGrad Q c (candidateCurve Q A b c x₀ J τ)) at hvel
    rw [grazingNormalPart_def, hvel, hls]; abel
  have hnc_iff : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < tauFeasSCC Q A b c x₀ p₀ →
      (grazingNormalPart Q A b c x₀ J τ ∈
          Optimization.normalCone (qpPolyhedron A b) (candidateCurve Q A b c x₀ J τ) ↔
        ∀ j : J, 0 ≤ localMultipliers Q A b c x₀ p₀ τ j) := fun τ hτ_pos hτ_feas ↦ by
    obtain ⟨hmem, hE⟩ := hact.2.2.2 τ hτ_pos (htauFeas_eq ▸ hτ_feas)
    rw [hK_raw] at hmem hE
    rw [hR_raw, Finset.union_empty] at hE
    rw [hy_normal_eq τ, mem_normalCone_qpPolyhedron_iff hmem]
    refine ⟨fun ⟨p, hp0, hpsupp, hpeq⟩ j ↦ ?_, fun hw_nonneg ↦ ?_⟩
    · rw [transpose_toEuclideanLin_eq_submatrixRows A J p fun i hiJ ↦ hpsupp i (by rwa [hE])]
        at hpeq
      have hweq := (hasLinearIndependentRows_iff_injective_transpose A J).mp hp₀_li
        (by simpa [toEuclideanLin_apply_coord] using congrArg WithLp.ofLp hpeq)
      have hjeq : p j.1 = localMultipliers Q A b c x₀ p₀ τ j := (congrFun hweq j).symm
      exact hjeq ▸ hp0 j.1
    · refine ⟨fun i ↦ if hi : i ∈ J then localMultipliers Q A b c x₀ p₀ τ ⟨i, hi⟩ else 0,
        fun i ↦ by dsimp only; split_ifs with hi <;> [exact hw_nonneg ⟨i, hi⟩; exact le_rfl],
        fun i hi ↦ by rw [hE] at hi; simp [hi], ?_⟩
      rw [transpose_toEuclideanLin_eq_submatrixRows A J _ fun i hi ↦ by simp [hi]]
      congr 2; ext j; simp
  have hlt_iff : grazingTauJ Q A b c x₀ K < tauFeasSCC Q A b c x₀ p₀ ↔
      tauJSCC Q A b c x₀ p₀ < tauFeasSCC Q A b c x₀ p₀ := by
    rw [hK, grazingTauJ_def, tauJSCC_def]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · obtain ⟨τ, ⟨hτ_pos, hτ_top, _, hnot⟩, hτ_lt⟩ := sInf_lt_iff.mp hlt
      have hτ_feas : ENNReal.ofReal τ.toReal < tauFeasSCC Q A b c x₀ p₀ := by
        rwa [ENNReal.ofReal_toReal hτ_top]
      have hnot_all : ¬ ∀ j : J, 0 ≤ localMultipliers Q A b c x₀ p₀ τ.toReal j := fun hall ↦
        hnot ((hnc_iff τ.toReal (ENNReal.toReal_pos hτ_pos.ne' hτ_top) hτ_feas).mpr hall)
      push Not at hnot_all
      obtain ⟨j, hj⟩ := hnot_all
      exact lt_of_le_of_lt (sInf_le ⟨hτ_pos, hτ_top, j, hj⟩) hτ_lt
    · obtain ⟨τ, ⟨hτ_pos, hτ_top, j, hj⟩, hτ_lt⟩ := sInf_lt_iff.mp hlt
      have hτ_feas : ENNReal.ofReal τ.toReal < tauFeasSCC Q A b c x₀ p₀ := by
        rwa [ENNReal.ofReal_toReal hτ_top]
      have hmem := (hact.2.2.2 τ.toReal (ENNReal.toReal_pos hτ_pos.ne' hτ_top)
        (htauFeas_eq ▸ hτ_feas)).1
      rw [hK_raw] at hmem
      have hnot : grazingNormalPart Q A b c x₀ J τ.toReal ∉
          Optimization.normalCone (qpPolyhedron A b) (candidateCurve Q A b c x₀ J τ.toReal) := by
        rw [hnc_iff τ.toReal (ENNReal.toReal_pos hτ_pos.ne' hτ_top) hτ_feas]
        exact fun hall ↦ hj.not_ge (hall j)
      exact lt_of_le_of_lt (sInf_le ⟨hτ_pos, hτ_top, hmem, hnot⟩) hτ_lt
  have hstar_eq : grazingTauStar Q A b c x₀ K = tauStarSCC Q A b c x₀ p₀ := by
    rw [grazingTauStar_def, tauStarSCC_def, htauFeas_eq]
    by_cases hlt : tauJSCC Q A b c x₀ p₀ < tauFeasSCC Q A b c x₀ p₀
    · have hlt' := hlt_iff.mpr hlt
      rw [min_eq_right hlt'.le, min_eq_right hlt.le, hK, grazingTauJ_def, tauJSCC_def]
      refine le_antisymm (le_sInf fun τ ⟨hτ_pos, hτ_top, j, hj⟩ ↦ ?_)
        (le_sInf fun τ ⟨hτ_pos, hτ_top, _, hnot⟩ ↦ ?_)
      · by_cases hτ_ge : tauFeasSCC Q A b c x₀ p₀ ≤ τ
        · rw [grazingTauJ_def, hK] at hlt'; exact hlt'.le.trans hτ_ge
        · push Not at hτ_ge
          have hτ_feas : ENNReal.ofReal τ.toReal < tauFeasSCC Q A b c x₀ p₀ := by
            rwa [ENNReal.ofReal_toReal hτ_top]
          have hmem := (hact.2.2.2 τ.toReal (ENNReal.toReal_pos hτ_pos.ne' hτ_top)
            (htauFeas_eq ▸ hτ_feas)).1
          rw [hK_raw] at hmem
          have hnot : grazingNormalPart Q A b c x₀ J τ.toReal ∉
              Optimization.normalCone (qpPolyhedron A b)
                (candidateCurve Q A b c x₀ J τ.toReal) := by
            rw [hnc_iff τ.toReal (ENNReal.toReal_pos hτ_pos.ne' hτ_top) hτ_feas]
            exact fun hall ↦ hj.not_ge (hall j)
          exact sInf_le ⟨hτ_pos, hτ_top, hmem, hnot⟩
      · by_cases hτ_ge : tauFeasSCC Q A b c x₀ p₀ ≤ τ
        · rw [tauJSCC_def] at hlt; exact hlt.le.trans hτ_ge
        · push Not at hτ_ge
          have hτ_feas : ENNReal.ofReal τ.toReal < tauFeasSCC Q A b c x₀ p₀ := by
            rwa [ENNReal.ofReal_toReal hτ_top]
          have hnot' : ¬ ∀ j : J, 0 ≤ localMultipliers Q A b c x₀ p₀ τ.toReal j := by
            rwa [← hnc_iff τ.toReal (ENNReal.toReal_pos hτ_pos.ne' hτ_top) hτ_feas]
          push Not at hnot'
          obtain ⟨j, hj⟩ := hnot'
          exact sInf_le ⟨hτ_pos, hτ_top, j, hj⟩
    · rw [min_eq_left (le_of_not_gt fun h ↦ hlt (hlt_iff.mp h)), min_eq_left (le_of_not_gt hlt)]
  refine ⟨hG, hsBar', hK, hR, htauFeas_eq, hstar_eq, hlt_iff, fun hlt ↦ ?_⟩
  have hlt' := hlt_iff.mpr hlt
  have hm := hstar_eq
  rw [grazingTauStar_def, tauStarSCC_def, htauFeas_eq,
    min_eq_right hlt'.le, min_eq_right hlt.le] at hm
  exact hm

end MainTheorems

end Papers.arxiv_2610_30300
