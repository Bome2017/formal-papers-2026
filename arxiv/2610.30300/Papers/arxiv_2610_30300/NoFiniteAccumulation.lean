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

public import Papers.arxiv_2610_30300.GlobalEvents
public import Papers.arxiv_2610_30300.SharedTail

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exclusion of Finite-Time Breakpoint Accumulation

Formalization of Appendix B.2.4 of Gabriel P. Langlois,
Akwum Onwunta, and Jérôme Darbon, *"Continuous-time analysis and algorithms for linear and convex
quadratic programs via exactly solvable differential inclusions"* (`arXiv:2610.30300`):
limit velocity along finite-accumulation pieces, trajectory deviation, and ruling out finite
accumulation.

## Main declarations

- `lem_limit_velocity_flow`.
- `flowZeta`, `flowZeta_eq_neg_integral`,
  `norm_flowZeta_le_of_forall_le`, `tendsto_norm_flowZeta_div_atLT`.
- `lem_deviation_flow`.
- `prop_no_finite_accum`.

## Source correspondence

Read against `sections/B_appendix_proofs.tex`
(lines 360–430, `arXiv:2610.30300`):
- `\label{lem:limit_velocity_flow}`, `\label{eq:pin_flow}`: `lem_limit_velocity_flow`.
- `\label{eq:zeta_flow}`, `\label{eq:zeta_small_flow}`: `flowZeta`, `flowZeta_def`,
  `flowZeta_eq_neg_integral`, `norm_flowZeta_le_of_forall_le`, `tendsto_norm_flowZeta_div_atLT`.
- `\label{lem:deviation_flow}`: `lem_deviation_flow`.
- `\label{prop:no_finite_accum}`: `prop_no_finite_accum`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ENNReal Interval Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Private Helpers -/

private lemma exists_tail_recurring_J {m : ℕ} (JSeq : ℕ → Finset (Fin m)) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∃ᶠ j in atTop, JSeq j = JSeq k := by
  classical
  let nonRec : Set (Finset (Fin m)) := {J | ¬ ∃ᶠ k in atTop, JSeq k = J}
  have hfin : nonRec.Finite := Set.toFinite nonRec
  have hbd : ∀ J ∈ nonRec, ∃ N : ℕ, ∀ k ≥ N, JSeq k ≠ J := fun J hJ ↦ by
    simpa [nonRec, Filter.not_frequently, eventually_atTop] using hJ
  choose N hN using fun J : nonRec ↦ hbd J.1 J.2
  let K₀ : ℕ := hfin.toFinset.sup fun J ↦ if hJ : J ∈ nonRec then N ⟨J, hJ⟩ else 0
  refine ⟨K₀, fun k hk ↦ ?_⟩
  by_contra hnot
  have hmem : JSeq k ∈ nonRec := hnot
  have hk_ge : N ⟨JSeq k, hmem⟩ ≤ k := by
    have hle := Finset.le_sup (f := fun J ↦ if hJ : J ∈ nonRec then N ⟨J, hJ⟩ else 0)
      (hfin.mem_toFinset.mpr hmem)
    have heq : (if hJ : JSeq k ∈ nonRec then N ⟨JSeq k, hJ⟩ else 0) = N ⟨JSeq k, hmem⟩ := by
      simp [hmem]
    rw [heq] at hle
    exact hle.trans hk
  exact hN ⟨JSeq k, hmem⟩ k hk_ge rfl

private lemma strictMono_lt_tendsto {τSeq : ℕ → ℝ} {tauBar : ℝ} (hmono : StrictMono τSeq)
    (hlim : Tendsto τSeq atTop (𝓝 tauBar)) (k : ℕ) : τSeq k < tauBar := by
  have hle : τSeq (k + 1) ≤ tauBar :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨k + 1, fun j hj ↦ hmono.monotone hj⟩)
  exact (hmono (Nat.lt_succ_self k)).trans_le hle

private lemma exists_piece_of_mem_Ico {τSeq : ℕ → ℝ} {tauBar : ℝ}
    (hlim : Tendsto τSeq atTop (𝓝 tauBar)) {τ : ℝ} (hlo : τSeq 0 ≤ τ) (hhi : τ < tauBar) :
    ∃ k : ℕ, τ ∈ Ico (τSeq k) (τSeq (k + 1)) := by
  classical
  have hex : ∃ k : ℕ, τ < τSeq (k + 1) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).1 τ hhi)
    exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩
  let k := Nat.find hex
  have hk_gt : τ < τSeq (k + 1) := Nat.find_spec hex
  have hk_le : τSeq k ≤ τ := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exact hk0 ▸ hlo
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hm_lt : m < k := by rw [hm]; exact Nat.lt_succ_self m
      rw [hm]
      exact not_lt.mp (Nat.find_min hex hm_lt)
  exact ⟨k, hk_le, hk_gt⟩

private lemma globalDir_eq_slowDirection_slowSolution {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    {k : ℕ} (hk : globalTau Q A b c pSel x₀ k ≠ ⊤) :
    globalDir Q A b c pSel x₀ k =
      slowDirection Q A b c (slowSolution Q A b c x₀ (globalTau Q A b c pSel x₀ k).toReal) := by
  have hτ_lt : ENNReal.ofReal (globalTau Q A b c pSel x₀ k).toReal <
      globalTau Q A b c pSel x₀ (k + 1) := by
    rw [ENNReal.ofReal_toReal hk, globalTau_succ_of_ne_top hk]
    exact ENNReal.lt_add_right hk (eq_global_solution hQ hx₀ hpSel k hk).2.2.1.ne'
  have h := slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel hk le_rfl hτ_lt
  rw [sub_self, expNegNullProjQ_zero] at h
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (globalDir Q A b c pSel x₀ k) =
      globalDir Q A b c pSel x₀ k := by
    apply WithLp.ofLp_injective 2; simp
  rw [h1] at h
  exact h.symm

private lemma globalDir_eq_slowDirection_globalX {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    {k : ℕ} (hk : globalTau Q A b c pSel x₀ k ≠ ⊤) :
    globalDir Q A b c pSel x₀ k = slowDirection Q A b c (globalX Q A b c pSel x₀ k) := by
  rw [(eq_global_solution hQ hx₀ hpSel k hk).2.1]
  exact globalDir_eq_slowDirection_slowSolution hQ hx₀ hpSel hk

private lemma tendsto_slowSolution_nhdsLT {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b) {tauBar : ℝ} (htauBar : 0 < tauBar) :
    Tendsto (slowSolution Q A b c x₀) (𝓝[<] tauBar) (𝓝 (slowSolution Q A b c x₀ tauBar)) := by
  refine (((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn tauBar
    htauBar.le).mono_of_mem_nhdsWithin ?_).tendsto
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htauBar)] with τ hτ
  exact (mem_Ioi.mp hτ).le

private lemma intervalIntegrable_slowDirection {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) {tauBar : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop (𝓝 tauBar))
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hvbar : v ≤ tauBar) :
    IntervalIntegrable (fun ρ ↦ slowDirection Q A b c (slowSolution Q A b c x₀ ρ)) volume u v := by
  let τSeq : ℕ → ℝ := fun k ↦ (globalTau Q A b c pSel x₀ k).toReal
  have hmono : StrictMono τSeq := strictMono_globalTau hQ hx₀ hpSel hinf
  have hτ0 : τSeq 0 = 0 := by simp [τSeq]
  have hU : Ico 0 tauBar = ⋃ k : ℕ, Ico (τSeq k) (τSeq (k + 1)) := by
    ext ρ; simp only [mem_Ico, mem_iUnion]
    refine ⟨fun hρ ↦ ?_, fun ⟨k, hk⟩ ↦
      ⟨(hτ0 ▸ hmono.monotone (Nat.zero_le k)).trans hk.1,
        hk.2.trans (strictMono_lt_tendsto hmono hlim (k + 1))⟩⟩
    exact exists_piece_of_mem_Ico (τSeq := τSeq) hlim (hτ0 ▸ hρ.1) hρ.2
  have hmeas_Ico : AEStronglyMeasurable
      (fun ρ ↦ slowDirection Q A b c (slowSolution Q A b c x₀ ρ))
      (volume.restrict (Ico 0 tauBar)) := by
    rw [hU, aestronglyMeasurable_iUnion_iff]
    intro k
    let vel : ℝ → EuclideanSpace ℝ (Fin n) := fun ρ ↦
      (expNegNullProjQ Q A (globalJ Q A b c pSel x₀ k) (ρ - τSeq k)).toEuclideanLin
        (globalDir Q A b c pSel x₀ k)
    have hvel_cont : Continuous vel := by
      let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toFun := fun M ↦ M.toEuclideanLin (globalDir Q A b c pSel x₀ k)
          map_add' := fun M N ↦ by apply WithLp.ofLp_injective 2; simp
          map_smul' := fun r M ↦ by apply WithLp.ofLp_injective 2; simp }
      exact L.continuous_of_finiteDimensional.comp
        ((continuous_expNegNullProjQ Q A _).comp (continuous_id.sub continuous_const))
    refine (hvel_cont.aestronglyMeasurable (μ := volume.restrict _)).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ico fun ρ hρ ↦ ?_
    have hρ_lt : ENNReal.ofReal ρ < globalTau Q A b c pSel x₀ (k + 1) :=
      (ENNReal.ofReal_lt_iff_lt_toReal
        (ENNReal.toReal_nonneg.trans hρ.1) (hinf (k + 1))).mpr hρ.2
    exact (slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel (hinf k) hρ.1 hρ_lt).symm
  have hIoc_le : volume.restrict (Ioc u v) ≤ volume.restrict (Ico 0 tauBar) := by
    have h1 : (Ioc u v : Set ℝ) =ᵐ[volume] Ioo u v :=
      (Ioo_ae_eq_Ioc (μ := volume) (a := u) (b := v)).symm
    rw [Measure.restrict_congr_set h1]
    exact Measure.restrict_mono (s := Ioo u v) (s' := Ico 0 tauBar)
      (fun ρ h ↦ ⟨hu0.trans h.1.le, h.2.trans_le hvbar⟩) le_rfl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  have hconst : IntegrableOn (fun _ : ℝ ↦ ‖slowDirection Q A b c x₀‖) (Ioc u v) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp intervalIntegrable_const
  refine hconst.mono' (hmeas_Ico.mono_measure hIoc_le) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ ↦ ?_
  simpa [slowSolution_zero] using antitoneOn_norm_slowDirection_slowSolution hQ c hx₀ le_rfl
    (hu0.trans hρ.1.le) (hu0.trans hρ.1.le)

private lemma aestronglyMeasurable_slowDirection {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) {tauBar : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop (𝓝 tauBar)) :
    AEStronglyMeasurable (fun ρ ↦ slowDirection Q A b c (slowSolution Q A b c x₀ ρ))
      (volume.restrict (Ico 0 tauBar)) := by
  let τSeq : ℕ → ℝ := fun k ↦ (globalTau Q A b c pSel x₀ k).toReal
  have hmono : StrictMono τSeq := strictMono_globalTau hQ hx₀ hpSel hinf
  have hτ0 : τSeq 0 = 0 := by simp [τSeq]
  have hU : Ico 0 tauBar = ⋃ k : ℕ, Ico (τSeq k) (τSeq (k + 1)) := by
    ext ρ; simp only [mem_Ico, mem_iUnion]
    refine ⟨fun hρ ↦ ?_, fun ⟨k, hk⟩ ↦
      ⟨(hτ0 ▸ hmono.monotone (Nat.zero_le k)).trans hk.1,
        hk.2.trans (strictMono_lt_tendsto hmono hlim (k + 1))⟩⟩
    exact exists_piece_of_mem_Ico (τSeq := τSeq) hlim (hτ0 ▸ hρ.1) hρ.2
  rw [hU, aestronglyMeasurable_iUnion_iff]
  intro k
  let vel : ℝ → EuclideanSpace ℝ (Fin n) := fun ρ ↦
    (expNegNullProjQ Q A (globalJ Q A b c pSel x₀ k) (ρ - τSeq k)).toEuclideanLin
      (globalDir Q A b c pSel x₀ k)
  have hvel_cont : Continuous vel := by
    let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun M ↦ M.toEuclideanLin (globalDir Q A b c pSel x₀ k)
        map_add' := fun M N ↦ by apply WithLp.ofLp_injective 2; simp
        map_smul' := fun r M ↦ by apply WithLp.ofLp_injective 2; simp }
    exact L.continuous_of_finiteDimensional.comp
      ((continuous_expNegNullProjQ Q A _).comp (continuous_id.sub continuous_const))
  refine (hvel_cont.aestronglyMeasurable (μ := volume.restrict _)).congr ?_
  refine ae_restrict_of_forall_mem measurableSet_Ico fun ρ hρ ↦ ?_
  have hρ_lt : ENNReal.ofReal ρ < globalTau Q A b c pSel x₀ (k + 1) :=
    (ENNReal.ofReal_lt_iff_lt_toReal
      (ENNReal.toReal_nonneg.trans hρ.1) (hinf (k + 1))).mpr hρ.2
  exact (slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel (hinf k) hρ.1 hρ_lt).symm

private lemma integral_slowDirection_eq_sub {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) {tauBar : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop (𝓝 tauBar))
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hvbar : v < tauBar) :
    ∫ ρ in u..v, slowDirection Q A b c (slowSolution Q A b c x₀ ρ) =
      slowSolution Q A b c x₀ v - slowSolution Q A b c x₀ u := by
  let x := slowSolution Q A b c x₀
  let τSeq : ℕ → ℝ := fun k ↦ (globalTau Q A b c pSel x₀ k).toReal
  have hmono : StrictMono τSeq := strictMono_globalTau hQ hx₀ hpSel hinf
  have hτ0 : τSeq 0 = 0 := by simp [τSeq]
  have hpiece_eq : ∀ k : ℕ, ∀ w z : ℝ, τSeq k ≤ w → w ≤ z → z ≤ τSeq (k + 1) →
      ∫ ρ in w..z, slowDirection Q A b c (x ρ) = x z - x w := by
    intro k w z hkw hwz hz1
    let xk := globalX Q A b c pSel x₀ k
    let J := globalJ Q A b c pSel x₀ k
    let dk := globalDir Q A b c pSel x₀ k
    let y : ℝ → EuclideanSpace ℝ (Fin n) := fun ρ ↦ candidateCurve Q A b c xk J (ρ - τSeq k)
    let y' : ℝ → EuclideanSpace ℝ (Fin n) := fun ρ ↦
      (expNegNullProjQ Q A J (ρ - τSeq k)).toEuclideanLin dk
    have hy_deriv : ∀ ρ ∈ uIcc w z, HasDerivAt y (y' ρ) ρ := fun ρ _ ↦ by
      have h1 := hasDerivAt_candidateCurve Q A b c xk J (ρ - τSeq k)
      have hsub : HasDerivAt (fun s : ℝ ↦ s - τSeq k) (1 : ℝ) ρ := by
        simpa using (hasDerivAt_id' ρ).sub_const (τSeq k)
      have hcomp : HasDerivAt y
          ((1 : ℝ) • (expNegNullProjQ Q A J (ρ - τSeq k)).toEuclideanLin
            (slowDirection Q A b c xk)) ρ := h1.scomp ρ hsub
      refine hcomp.congr_deriv ?_
      rw [one_smul, ← globalDir_eq_slowDirection_globalX hQ hx₀ hpSel (hinf k)]
    have hy_int : IntervalIntegrable y' volume w z := by
      let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toFun := fun M ↦ M.toEuclideanLin dk
          map_add' := fun M N ↦ by apply WithLp.ofLp_injective 2; simp
          map_smul' := fun r M ↦ by apply WithLp.ofLp_injective 2; simp }
      have hy'_cont : Continuous y' :=
        L.continuous_of_finiteDimensional.comp
          ((continuous_expNegNullProjQ Q A J).comp (continuous_id.sub continuous_const))
      exact hy'_cont.intervalIntegrable w z
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hy_deriv hy_int
    have hpiece_k := (eq_global_solution hQ hx₀ hpSel k (hinf k)).2.2.2
    have hτ1_pos : 0 < τSeq (k + 1) := hτ0 ▸ hmono (Nat.succ_pos k)
    have hx_eq_y : ∀ ρ : ℝ, τSeq k ≤ ρ → ρ ≤ τSeq (k + 1) → x ρ = y ρ := fun ρ h1 h2 ↦ by
      rcases h2.eq_or_lt with rfl | hlt
      · have hx_lim := tendsto_slowSolution_nhdsLT (c := c) hQ hx₀ hτ1_pos
        have hy_lim : Tendsto y (𝓝[<] τSeq (k + 1)) (𝓝 (y (τSeq (k + 1)))) :=
          ((continuous_candidateCurve Q A b c xk J).comp
            (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : x =ᶠ[𝓝[<] τSeq (k + 1)] y := by
          filter_upwards [Ico_mem_nhdsLT (hmono (Nat.lt_succ_self k))] with s hs
          have hs_lt : ENNReal.ofReal s < globalTau Q A b c pSel x₀ (k + 1) :=
            (ENNReal.ofReal_lt_iff_lt_toReal
              (ENNReal.toReal_nonneg.trans hs.1) (hinf (k + 1))).mpr hs.2
          exact (hpiece_k s hs.1 hs_lt).1
        exact tendsto_nhds_unique hx_lim (hy_lim.congr' hev.symm)
      · have hρ_lt : ENNReal.ofReal ρ < globalTau Q A b c pSel x₀ (k + 1) :=
          (ENNReal.ofReal_lt_iff_lt_toReal
            (ENNReal.toReal_nonneg.trans h1) (hinf (k + 1))).mpr hlt
        exact (hpiece_k ρ h1 hρ_lt).1
    have hint_eq : ∫ ρ in w..z, slowDirection Q A b c (x ρ) = ∫ ρ in w..z, y' ρ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hwz]
      have hsing : volume ({z} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hsing] with ρ hρ hmem
      have hρ_lt_z : ρ < z := lt_of_le_of_ne hmem.2 (Set.mem_compl_singleton_iff.mp hρ)
      have hρ_k : τSeq k ≤ ρ := hkw.trans hmem.1.le
      have hρ_lt : ENNReal.ofReal ρ < globalTau Q A b c pSel x₀ (k + 1) :=
        (ENNReal.ofReal_lt_iff_lt_toReal
          (ENNReal.toReal_nonneg.trans hρ_k) (hinf (k + 1))).mpr (hρ_lt_z.trans_le hz1)
      exact slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel (hinf k) hρ_k hρ_lt
    rw [hint_eq, hftc, hx_eq_y z (hkw.trans hwz) hz1, hx_eq_y w hkw (hwz.trans hz1)]
  have hstitch : ∀ d : ℕ, ∀ w z : ℝ, 0 ≤ w → w ≤ z → z ≤ τSeq (d + 1) →
      ∫ ρ in w..z, slowDirection Q A b c (x ρ) = x z - x w := fun d ↦ by
    induction d with
    | zero => intro w z hw0 hwz hz1; exact hpiece_eq 0 w z (hτ0 ▸ hw0) hwz hz1
    | succ d ih =>
      intro w z hw0 hwz hz1
      rcases le_or_gt z (τSeq (d + 1)) with hz_le | hz_gt
      · exact ih w z hw0 hwz hz_le
      · rcases le_or_gt (τSeq (d + 1)) w with hw_ge | hw_lt
        · exact hpiece_eq (d + 1) w z hw_ge hwz hz1
        · have h1 := ih w (τSeq (d + 1)) hw0 hw_lt.le le_rfl
          have h2 := hpiece_eq (d + 1) (τSeq (d + 1)) z le_rfl hz_gt.le hz1
          have hi1 := intervalIntegrable_slowDirection hQ hx₀ hpSel hinf hlim hw0 hw_lt.le
            (strictMono_lt_tendsto hmono hlim (d + 1)).le
          have hi2 := intervalIntegrable_slowDirection hQ hx₀ hpSel hinf hlim
            (hτ0 ▸ hmono.monotone (Nat.zero_le (d + 1))) hz_gt.le
            (hz1.trans (strictMono_lt_tendsto hmono hlim (d + 2)).le)
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]
          abel
  obtain ⟨kv, hkv⟩ := exists_piece_of_mem_Ico (τSeq := τSeq) hlim (hτ0 ▸ hu0.trans huv) hvbar
  exact hstitch kv u v hu0 huv hkv.2.le

private lemma isSymm_one_sub_nullProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) : ((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).IsSymm :=
  Matrix.isSymm_one.sub (isSymm_nullProj A J)

private lemma one_sub_nullProj_mem_span {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).toEuclideanLin v ∈
      Submodule.span ℝ ((fun r ↦ rowVec A r) '' (J : Set (Fin m))) := by
  have horth : ((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).toEuclideanLin v ∈
      (LinearMap.ker (submatrixRows A J).toEuclideanLin)ᗮ := fun w hw ↦ by
    have hw_ker : ∀ i ∈ J, (A *ᵥ w.ofLp) i = 0 := fun i hi ↦ by
      simpa using congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hw)) ⟨i, hi⟩
    rw [isSymm_toEuclideanLin (isSymm_one_sub_nullProj A J),
      one_sub_nullProj_apply_eq_zero A J hw_ker, inner_zero_left]
  have hrange : (LinearMap.ker (submatrixRows A J).toEuclideanLin)ᗮ =
      LinearMap.range (submatrixRows A J)ᵀ.toEuclideanLin := by
    have hadj : LinearMap.adjoint (submatrixRows A J).toEuclideanLin =
        (submatrixRows A J)ᵀ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← hadj]; exact (submatrixRows A J).toEuclideanLin.orthogonal_ker
  rw [hrange] at horth
  obtain ⟨u, hu⟩ := horth
  rw [← hu, transpose_submatrixRows_toEuclideanLin]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, j.2, rfl⟩)

private lemma eq_transpose_mul_of_mem_span {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B E : Finset (Fin m)} (hB_li : HasLinearIndependentRows A B)
    (hB_span : Submodule.span ℝ ((fun i ↦ rowVec A i) '' (B : Set (Fin m))) =
      Submodule.span ℝ ((fun i ↦ rowVec A i) '' (E : Set (Fin m))))
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Submodule.span ℝ ((fun i ↦ rowVec A i) '' (E : Set (Fin m)))) :
    let q : B → ℝ := ((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ v.ofLp
    v = (submatrixRows A B)ᵀ.toEuclideanLin (WithLp.toLp 2 q) := by
  intro q
  rw [← hB_span, Submodule.mem_span_image_iff_exists_fun] at hv
  obtain ⟨t, htB, c', hc'⟩ := hv
  let u : B → ℝ := fun j ↦ if hj : j.1 ∈ t then c' ⟨j.1, hj⟩ else 0
  have hv_u : v = (submatrixRows A B)ᵀ.toEuclideanLin (WithLp.toLp 2 u) := by
    rw [transpose_submatrixRows_toEuclideanLin, ← hc']
    let f : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      if hi : i ∈ t then c' ⟨i, hi⟩ • rowVec A i else 0
    have hL : ∑ i : t, c' i • rowVec A i.1 = ∑ i ∈ t, f i := by
      rw [← Finset.sum_coe_sort t f]; exact Finset.sum_congr rfl fun i _ ↦ by simp [f]
    have hR : ∑ j : B, u j • rowVec A j.1 = ∑ i ∈ B, f i := by
      rw [← Finset.sum_coe_sort B f]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [u, f]; split_ifs <;> simp
    rw [hL, hR]
    exact Finset.sum_subset htB fun i _ hi ↦ by simp [f, hi]
  have hu_eq : u = q := by
    have hv_coord : v.ofLp = (submatrixRows A B)ᵀ *ᵥ u := by
      simpa [toEuclideanLin_apply_coord] using congrArg WithLp.ofLp hv_u
    have hdet : IsUnit (submatrixRows A B * (submatrixRows A B)ᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram_of_hasLinearIndependentRows hB_li)
    dsimp only [q]
    rw [hv_coord, Matrix.mulVec_mulVec, Matrix.mul_assoc _ (submatrixRows A B),
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rwa [← hu_eq]

private lemma norm_sub_dirMinus_sq_le {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) (k : ℕ) :
    let J := globalJ Q A b c pSel x₀ k
    let xNext := globalX Q A b c pSel x₀ (k + 1)
    let dMinus := -(nullProj A J).toEuclideanLin (quadGrad Q c xNext)
    let dNext := globalDir Q A b c pSel x₀ (k + 1)
    ‖dNext - dMinus‖ ^ 2 ≤ ‖dMinus‖ ^ 2 - ‖dNext‖ ^ 2 := by
  intro J xNext dMinus dNext
  set R := globalR Q A b c pSel x₀ k
  have hpiece_k := (lem_pieces_flow hQ hx₀ hpSel (hinf k)).1.2.2 (hinf (k + 1))
  obtain ⟨hJR_act, _, hker_JR, hn_in⟩ := hpiece_k
  have hn_span : -((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).toEuclideanLin
      (quadGrad Q c xNext) ∈
      Submodule.span ℝ ((fun r ↦ rowVec A r) '' ((J ∪ R : Finset (Fin m)) : Set (Fin m))) := by
    refine Submodule.neg_mem _ ?_
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left))
      (one_sub_nullProj_mem_span A J (quadGrad Q c xNext))
  obtain ⟨B, hB_sub, hB_li, hB_span, hq_nonneg⟩ :=
    (mem_activeRowCone_iff_exists_basis hn_span).mp hn_in
  have hB_span' : Submodule.span ℝ ((fun r ↦ rowVec A r) '' (B : Set (Fin m))) =
      Submodule.span ℝ ((fun r ↦ rowVec A r) '' ((J ∪ R : Finset (Fin m)) : Set (Fin m))) := by
    simpa [Finset.coe_union] using hB_span
  let q : B → ℝ := ((submatrixRows A B * (submatrixRows A B)ᵀ)⁻¹ * submatrixRows A B) *ᵥ
    (-((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).toEuclideanLin (quadGrad Q c xNext)).ofLp
  have hn_eq : -((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).toEuclideanLin
      (quadGrad Q c xNext) = (submatrixRows A B)ᵀ.toEuclideanLin (WithLp.toLp 2 q) :=
    eq_transpose_mul_of_mem_span hB_li hB_span' hn_span
  let K : Set (EuclideanSpace ℝ (Fin n)) := {s | ∀ i ∈ B, (A *ᵥ s.ofLp) i ≤ 0}
  have hK_ne : K.Nonempty := ⟨0, fun _ _ ↦ by simp⟩
  have hK_cl : IsClosed K := by
    have hKeq : K = ⋂ i ∈ B, {s : EuclideanSpace ℝ (Fin n) | ⟪rowVec A i, s⟫_ℝ ≤ 0} := by
      ext s; simp [K, inner_rowVec_left]
    rw [hKeq]
    exact isClosed_biInter fun _ _ ↦ isClosed_le (continuous_const.inner continuous_id)
      continuous_const
  have hK_cv : Convex ℝ K := fun u hu v hv a b ha hb _ i hiB ↦ by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu i hiB))
      (mul_nonpos_of_nonneg_of_nonpos hb (hv i hiB))
  have hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K := fun c hc u hu i hiB ↦ by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc (hu i hiB)
  have hproj_K : Optimization.metricProj K (-quadGrad Q c xNext) = dMinus := by
    symm
    rw [Optimization.eq_metricProj_iff hK_ne hK_cl hK_cv]
    refine ⟨fun i hiB ↦ (hker_JR i (hB_sub hiB)).le, fun s hs ↦ ?_⟩
    have hdiff : -quadGrad Q c xNext - dMinus =
        -((1 : Matrix (Fin n) (Fin n) ℝ) - nullProj A J).toEuclideanLin (quadGrad Q c xNext) := by
      apply WithLp.ofLp_injective 2
      simp only [dMinus, WithLp.ofLp_sub, WithLp.ofLp_neg, toEuclideanLin_apply_coord,
        Matrix.sub_mulVec, Matrix.one_mulVec, ofLp_quadGrad]
      abel
    rw [hdiff, hn_eq, transpose_submatrixRows_toEuclideanLin, sum_inner]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [inner_smul_left, inner_sub_right, inner_rowVec_left, inner_rowVec_left,
      hker_JR j.1 (hB_sub j.2), sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hq_nonneg j) (hs j.1 j.2)
  have hxNext_mem := (eq_global_solution hQ hx₀ hpSel (k + 1) (hinf (k + 1))).1
  have hT_sub : Optimization.bouligandTangentCone (qpPolyhedron A b) xNext ⊆ K :=
    fun _ hs i hiB ↦ by
    refine (mem_bouligandTangentCone_qpPolyhedron_iff hxNext_mem).mp hs i ?_
    rw [mem_equicorrelationSet_iff]
    exact hJR_act i (hB_sub hiB)
  have hds := norm_sub_proj_sq_le_of_subset_cone hK_ne hK_cl hK_cv hK_cone
    ⟨0, Optimization.zero_mem_bouligandTangentCone hxNext_mem⟩
    (Optimization.isClosed_bouligandTangentCone (qpPolyhedron A b) xNext)
    (Optimization.convex_bouligandTangentCone (convex_qpPolyhedron A b) hxNext_mem)
    (fun c hc u hu ↦ Optimization.smul_mem_bouligandTangentCone (convex_qpPolyhedron A b)
      hxNext_mem hc hu)
    hT_sub (-quadGrad Q c xNext)
  rw [hproj_K, ← slowDirection_def, norm_sub_rev] at hds
  dsimp only [dNext]
  rwa [globalDir_eq_slowDirection_globalX hQ hx₀ hpSel (hinf (k + 1))]

private lemma norm_compressedHessian_sub_le {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) (u v : EuclideanSpace ℝ (Fin n)) :
    ‖(compressedHessian Q A J).toEuclideanLin u - (compressedHessian Q A J).toEuclideanLin v‖ ≤
      opNormMat Q * ‖u - v‖ := by
  rw [← map_sub]; exact norm_compressedHessian_apply_le Q A J (u - v)

/-! ### Limit Velocity, Deviation `flowZeta`, and Exclusion of Finite Accumulation -/

section NoFiniteAccum
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)}

/-- Limit velocity along finite-accumulation pieces: under finite-time breakpoint accumulation
`τ^{(k)} ↑ tauBar`, `x(τ)`
converges to `x(tauBar)`, every recurring active set satisfies `A_J x(tauBar) = b_J`, the pinned
directions `-P^⊥_J ∇f(x(tauBar))` coincide with a common limit velocity `vBar ∈ ker(A_J)`,
`d(x(τ)) = vBar - S_J(x(τ) - x(tauBar))` on each recurring `J`-piece, and `d(x(τ)) → vBar` as
`τ ↑ tauBar`. -/
theorem lem_limit_velocity_flow (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) {tauBar : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop (𝓝 tauBar)) :
    let x := slowSolution Q A b c x₀
    let xBar := x tauBar
    0 < tauBar ∧
    xBar ∈ qpPolyhedron A b ∧
    Tendsto x (𝓝[<] tauBar) (𝓝 xBar) ∧
    ∃ vBar : EuclideanSpace ℝ (Fin n),
      (∀ J : Finset (Fin m), (∃ᶠ k in atTop, globalJ Q A b c pSel x₀ k = J) →
        (∀ i ∈ J, (A *ᵥ xBar.ofLp) i = b i) ∧
        -(nullProj A J).toEuclideanLin (quadGrad Q c xBar) = vBar ∧
        (∀ i ∈ J, (A *ᵥ vBar.ofLp) i = 0)) ∧
      (∀ k : ℕ, (∃ᶠ j in atTop, globalJ Q A b c pSel x₀ j = globalJ Q A b c pSel x₀ k) →
        ∀ τ : ℝ, (globalTau Q A b c pSel x₀ k).toReal ≤ τ →
          ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) →
          slowDirection Q A b c (x τ) =
            vBar - (compressedHessian Q A (globalJ Q A b c pSel x₀ k)).toEuclideanLin
              (x τ - xBar)) ∧
      Tendsto (fun τ ↦ slowDirection Q A b c (x τ)) (𝓝[<] tauBar) (𝓝 vBar) := by
  classical
  intro x xBar
  let τSeq : ℕ → ℝ := fun k ↦ (globalTau Q A b c pSel x₀ k).toReal
  let JSeq : ℕ → Finset (Fin m) := fun k ↦ globalJ Q A b c pSel x₀ k
  have hmono : StrictMono τSeq := strictMono_globalTau hQ hx₀ hpSel hinf
  have hτ0 : τSeq 0 = 0 := by simp [τSeq]
  have htauBar_pos : 0 < tauBar := hτ0 ▸ strictMono_lt_tendsto hmono hlim 0
  have hxBar_mem : xBar ∈ qpPolyhedron A b :=
    slowSolution_mem_qpPolyhedron hQ c hx₀ htauBar_pos.le
  have hx_tendsto_lt : Tendsto x (𝓝[<] tauBar) (𝓝 xBar) :=
    tendsto_slowSolution_nhdsLT hQ hx₀ htauBar_pos
  have hx_tendsto_seq : Tendsto (fun k : ℕ ↦ globalX Q A b c pSel x₀ k) atTop (𝓝 xBar) := by
    have heq : (fun k : ℕ ↦ globalX Q A b c pSel x₀ k) = fun k ↦ x (τSeq k) := funext fun k ↦
      (eq_global_solution hQ hx₀ hpSel k (hinf k)).2.1
    rw [heq]
    have hx_cont : ContinuousAt x tauBar :=
      ((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn tauBar htauBar_pos.le).continuousAt
        (mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, htauBar_pos⟩)
    exact hx_cont.tendsto.comp hlim
  have hrec_eq_b : ∀ J : Finset (Fin m), (∃ᶠ k in atTop, JSeq k = J) →
      ∀ i ∈ J, (A *ᵥ xBar.ofLp) i = b i := fun J hJ i hi ↦ by
    have hconst : ∃ᶠ k in atTop, (A *ᵥ (globalX Q A b c pSel x₀ k).ofLp) i = b i :=
      hJ.mono fun k hk ↦ by
        have hτk_lt : ENNReal.ofReal (τSeq k) < globalTau Q A b c pSel x₀ (k + 1) := by
          dsimp only [τSeq]
          rw [ENNReal.ofReal_toReal (hinf k), globalTau_succ_of_ne_top (hinf k)]
          exact ENNReal.lt_add_right (hinf k)
            (eq_global_solution hQ hx₀ hpSel k (hinf k)).2.2.1.ne'
        have hmem := ((lem_pieces_flow hQ hx₀ hpSel (hinf k)).1.1 (τSeq k) le_rfl hτk_lt).1 i
          (by dsimp only [JSeq] at hk; exact hk ▸ hi)
        have hx_eq := (eq_global_solution hQ hx₀ hpSel k (hinf k)).2.1
        rwa [← hx_eq] at hmem
    have hrow_lim : Tendsto (fun k : ℕ ↦ (A *ᵥ (globalX Q A b c pSel x₀ k).ofLp) i)
        atTop (𝓝 ((A *ᵥ xBar.ofLp) i)) := by
      have heq : (fun k ↦ (A *ᵥ (globalX Q A b c pSel x₀ k).ofLp) i) =
          fun k ↦ ⟪rowVec A i, globalX Q A b c pSel x₀ k⟫_ℝ := funext fun k ↦ by simp
      rw [heq, ← inner_rowVec_left]
      exact (innerSL ℝ (rowVec A i)).continuous.tendsto xBar |>.comp hx_tendsto_seq
    exact tendsto_nhds_unique_of_frequently_eq hrow_lim tendsto_const_nhds hconst
  let dBar : Finset (Fin m) → EuclideanSpace ℝ (Fin n) := fun J ↦
    -(nullProj A J).toEuclideanLin (quadGrad Q c xBar)
  have hpin_piece : ∀ k : ℕ, (∀ i ∈ JSeq k, (A *ᵥ xBar.ofLp) i = b i) →
      ∀ τ : ℝ, τSeq k ≤ τ → ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) →
      slowDirection Q A b c (x τ) =
        dBar (JSeq k) - (compressedHessian Q A (JSeq k)).toEuclideanLin (x τ - xBar) := by
    intro k hact_bar τ hτ1 hτ2
    have hpiece := (lem_pieces_flow hQ hx₀ hpSel (hinf k)).1.1 τ hτ1 hτ2
    have hker : ∀ i ∈ JSeq k, (A *ᵥ (x τ - xBar).ofLp) i = 0 := fun i hi ↦ by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hpiece.1 i hi, hact_bar i hi, sub_self]
    rw [hpiece.2.1, compressedHessian_apply_of_mem_ker hker]
    dsimp only [dBar, JSeq, x]
    have hlin : quadGrad Q c (slowSolution Q A b c x₀ τ) =
        quadGrad Q c xBar + Q.toEuclideanLin (slowSolution Q A b c x₀ τ - xBar) := by
      rw [quadGrad_def, quadGrad_def, map_sub]; abel
    rw [hlin, map_add, neg_add, ← sub_eq_add_neg]
  let dNormSq : ℕ → ℝ := fun k ↦ ‖globalDir Q A b c pSel x₀ k‖ ^ 2
  have hdNorm_anti : Antitone dNormSq := antitone_nat_of_succ_le fun k ↦ by
    have hk_eq := globalDir_eq_slowDirection_slowSolution hQ hx₀ hpSel (hinf k)
    have hk1_eq := globalDir_eq_slowDirection_slowSolution hQ hx₀ hpSel (hinf (k + 1))
    have hle := antitoneOn_norm_slowDirection_slowSolution hQ c hx₀
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hmono (Nat.lt_succ_self k)).le
    dsimp only [dNormSq]
    change ‖globalDir Q A b c pSel x₀ (k + 1)‖ ^ 2 ≤ ‖globalDir Q A b c pSel x₀ k‖ ^ 2
    rw [hk_eq, hk1_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hdNorm_bdd : BddBelow (Set.range dNormSq) := ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  have hL := tendsto_atTop_ciInf hdNorm_anti hdNorm_bdd
  have hdiff_lim0 : Tendsto (fun k : ℕ ↦ dNormSq k - dNormSq (k + 1)) atTop (𝓝 0) := by
    have h1 := hL.sub (hL.comp (tendsto_add_atTop_nat 1))
    rwa [sub_self] at h1
  have hdir_diff_lim0 : Tendsto (fun k : ℕ ↦
      ‖globalDir Q A b c pSel x₀ (k + 1) -
        (-(nullProj A (JSeq k)).toEuclideanLin (quadGrad Q c (globalX Q A b c pSel x₀ (k + 1))))‖)
      atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k : ℕ ↦
        ‖globalDir Q A b c pSel x₀ (k + 1) -
          (-(nullProj A (JSeq k)).toEuclideanLin
            (quadGrad Q c (globalX Q A b c pSel x₀ (k + 1))))‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim0
        (fun _ ↦ sq_nonneg _) fun k ↦ ?_
      have hds := norm_sub_dirMinus_sq_le hQ hx₀ hpSel hinf k
      have hminus_le : ‖-(nullProj A (JSeq k)).toEuclideanLin
            (quadGrad Q c (globalX Q A b c pSel x₀ (k + 1)))‖ ≤
          ‖globalDir Q A b c pSel x₀ k‖ := by
        have hlim_piece := (lem_pieces_flow hQ hx₀ hpSel (hinf k)).1.2.2 (hinf (k + 1)) |>.2.1
        have hnorm_lim : Tendsto (fun τ ↦ ‖slowDirection Q A b c (x τ)‖)
            (𝓝[<] τSeq (k + 1))
            (𝓝 ‖-(nullProj A (JSeq k)).toEuclideanLin
              (quadGrad Q c (globalX Q A b c pSel x₀ (k + 1)))‖) :=
          continuous_norm.continuousAt.tendsto.comp hlim_piece
        have hev_le : ∀ᶠ τ in 𝓝[<] τSeq (k + 1),
            ‖slowDirection Q A b c (x τ)‖ ≤ ‖globalDir Q A b c pSel x₀ k‖ := by
          filter_upwards [Ico_mem_nhdsLT (hmono (Nat.lt_succ_self k))] with τ hτ
          have hk_eq := globalDir_eq_slowDirection_slowSolution hQ hx₀ hpSel (hinf k)
          rw [hk_eq]
          exact antitoneOn_norm_slowDirection_slowSolution hQ c hx₀
            ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hτ.1) hτ.1
        exact le_of_tendsto hnorm_lim hev_le
      have hsq_minus : ‖-(nullProj A (JSeq k)).toEuclideanLin
            (quadGrad Q c (globalX Q A b c pSel x₀ (k + 1)))‖ ^ 2 ≤ dNormSq k :=
        pow_le_pow_left₀ (norm_nonneg _) hminus_le 2
      exact hds.trans (by linarith)
    rw [Metric.tendsto_atTop] at hsq_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
  obtain ⟨K₀, hK₀⟩ := exists_tail_recurring_J JSeq
  have hrec_ge : ∀ k ≥ K₀, ∀ i ∈ JSeq k, (A *ᵥ xBar.ofLp) i = b i := fun k hk ↦
    hrec_eq_b (JSeq k) (hK₀ k hk)
  have hdBar_diff_lim0 : Tendsto (fun k : ℕ ↦ ‖dBar (JSeq (k + 1)) - dBar (JSeq k)‖)
      atTop (𝓝 0) := by
    have hbd_lim : Tendsto (fun k : ℕ ↦
        ‖globalDir Q A b c pSel x₀ (k + 1) -
          (-(nullProj A (JSeq k)).toEuclideanLin
            (quadGrad Q c (globalX Q A b c pSel x₀ (k + 1))))‖ +
        2 * opNormMat Q * ‖globalX Q A b c pSel x₀ (k + 1) - xBar‖) atTop (𝓝 0) := by
      have hx_diff0 : Tendsto (fun k : ℕ ↦ ‖globalX Q A b c pSel x₀ (k + 1) - xBar‖)
          atTop (𝓝 0) := by
        simpa [dist_eq_norm] using
          tendsto_iff_dist_tendsto_zero.mp (hx_tendsto_seq.comp (tendsto_add_atTop_nat 1))
      simpa using hdir_diff_lim0.add ((hx_diff0.const_mul (2 * opNormMat Q)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
    have hker_k1 : ∀ i ∈ JSeq (k + 1), (A *ᵥ (globalX Q A b c pSel x₀ (k + 1) - xBar).ofLp) i =
        0 := fun i hi ↦ by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hrec_ge (k + 1) (by omega) i hi]
      have hx1_eq := (eq_global_solution hQ hx₀ hpSel (k + 1) (hinf (k + 1))).2.1
      have hτk1_lt : ENNReal.ofReal (τSeq (k + 1)) < globalTau Q A b c pSel x₀ (k + 1 + 1) := by
        dsimp only [τSeq]
        rw [ENNReal.ofReal_toReal (hinf (k + 1)), globalTau_succ_of_ne_top (hinf (k + 1))]
        exact ENNReal.lt_add_right (hinf (k + 1))
          (eq_global_solution hQ hx₀ hpSel (k + 1) (hinf (k + 1))).2.2.1.ne'
      have hmem := (lem_pieces_flow hQ hx₀ hpSel (hinf (k + 1))).1.1 (τSeq (k + 1)) le_rfl hτk1_lt
      rw [← hx1_eq] at hmem
      rw [hmem.1 i hi, sub_self]
    have hker_k : ∀ i ∈ JSeq k, (A *ᵥ (globalX Q A b c pSel x₀ (k + 1) - xBar).ofLp) i = 0 :=
      fun i hi ↦ by
        rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hrec_ge k hk i hi]
        have hmem := (lem_pieces_flow hQ hx₀ hpSel (hinf k)).1.2.2 (hinf (k + 1)) |>.1
        rw [hmem i (Finset.mem_union_left _ hi), sub_self]
    have hd1 : globalDir Q A b c pSel x₀ (k + 1) = dBar (JSeq (k + 1)) -
        (compressedHessian Q A (JSeq (k + 1))).toEuclideanLin
          (globalX Q A b c pSel x₀ (k + 1) - xBar) := by
      have hx1_eq := (eq_global_solution hQ hx₀ hpSel (k + 1) (hinf (k + 1))).2.1
      rw [globalDir_eq_slowDirection_slowSolution hQ hx₀ hpSel (hinf (k + 1)), hx1_eq]
      exact hpin_piece (k + 1) (hrec_ge (k + 1) (by omega)) (τSeq (k + 1)) le_rfl (by
        dsimp only [τSeq]
        rw [ENNReal.ofReal_toReal (hinf (k + 1)), globalTau_succ_of_ne_top (hinf (k + 1))]
        exact ENNReal.lt_add_right (hinf (k + 1))
          (eq_global_solution hQ hx₀ hpSel (k + 1) (hinf (k + 1))).2.2.1.ne')
    have hd_minus : -(nullProj A (JSeq k)).toEuclideanLin
          (quadGrad Q c (globalX Q A b c pSel x₀ (k + 1))) =
        dBar (JSeq k) - (compressedHessian Q A (JSeq k)).toEuclideanLin
          (globalX Q A b c pSel x₀ (k + 1) - xBar) := by
      rw [compressedHessian_apply_of_mem_ker hker_k]
      dsimp only [dBar]
      have hlin : quadGrad Q c (globalX Q A b c pSel x₀ (k + 1)) =
          quadGrad Q c xBar + Q.toEuclideanLin (globalX Q A b c pSel x₀ (k + 1) - xBar) := by
        rw [quadGrad_def, quadGrad_def, map_sub]; abel
      rw [hlin, map_add, neg_add, ← sub_eq_add_neg]
    have hdiff_id : dBar (JSeq (k + 1)) - dBar (JSeq k) =
        (globalDir Q A b c pSel x₀ (k + 1) - -(nullProj A (JSeq k)).toEuclideanLin
          (quadGrad Q c (globalX Q A b c pSel x₀ (k + 1)))) +
        ((compressedHessian Q A (JSeq (k + 1))).toEuclideanLin
          (globalX Q A b c pSel x₀ (k + 1) - xBar) -
          (compressedHessian Q A (JSeq k)).toEuclideanLin
            (globalX Q A b c pSel x₀ (k + 1) - xBar)) := by
      rw [hd1, hd_minus]; abel
    rw [hdiff_id]
    calc ‖_ + _‖ ≤ ‖globalDir Q A b c pSel x₀ (k + 1) -
          (-(nullProj A (JSeq k)).toEuclideanLin
            (quadGrad Q c (globalX Q A b c pSel x₀ (k + 1))))‖ +
          ‖(compressedHessian Q A (JSeq (k + 1))).toEuclideanLin
            (globalX Q A b c pSel x₀ (k + 1) - xBar) -
            (compressedHessian Q A (JSeq k)).toEuclideanLin
              (globalX Q A b c pSel x₀ (k + 1) - xBar)‖ := norm_add_le _ _
      _ ≤ _ + (‖(compressedHessian Q A (JSeq (k + 1))).toEuclideanLin
            (globalX Q A b c pSel x₀ (k + 1) - xBar)‖ +
          ‖(compressedHessian Q A (JSeq k)).toEuclideanLin
            (globalX Q A b c pSel x₀ (k + 1) - xBar)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ + (opNormMat Q * ‖globalX Q A b c pSel x₀ (k + 1) - xBar‖ +
          opNormMat Q * ‖globalX Q A b c pSel x₀ (k + 1) - xBar‖) := by
          gcongr <;> exact norm_compressedHessian_apply_le _ _ _ _
      _ = _ := by ring
  let diffVals : Finset ℝ :=
    ((Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).image
      fun p ↦ ‖dBar p.1 - dBar p.2‖).filter (0 < ·)
  have hdBar_const : ∃ K₁ ≥ K₀, ∀ k ≥ K₁, dBar (JSeq k) = dBar (JSeq K₁) := by
    by_cases hne : diffVals.Nonempty
    · let δ : ℝ := diffVals.min' hne
      have hδ_pos : 0 < δ := (Finset.mem_filter.mp (Finset.min'_mem diffVals hne)).2
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdBar_diff_lim0 δ hδ_pos
      let K₁ := max K₀ N
      refine ⟨K₁, le_max_left _ _, fun k hk ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        have hstep_eq : dBar (JSeq (K₁ + d + 1)) = dBar (JSeq (K₁ + d)) := by
          by_contra hne_d
          have hmem_d : ‖dBar (JSeq (K₁ + d + 1)) - dBar (JSeq (K₁ + d))‖ ∈ diffVals :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨(JSeq (K₁ + d + 1), JSeq (K₁ + d)), Finset.mem_univ _, rfl⟩,
              norm_pos_iff.mpr (sub_ne_zero.mpr hne_d)⟩
          have hlt := hN (K₁ + d) ((le_max_right K₀ N).trans (Nat.le_add_right _ _))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
          exact (Finset.min'_le diffVals _ hmem_d).not_gt hlt
        rw [hstep_eq]
        exact ih (Nat.le_add_right _ _)
    · refine ⟨K₀, le_rfl, fun k _ ↦ ?_⟩
      by_contra hne_d
      have hmem_d : ‖dBar (JSeq k) - dBar (JSeq K₀)‖ ∈ diffVals :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(JSeq k, JSeq K₀), Finset.mem_univ _, rfl⟩,
          norm_pos_iff.mpr (sub_ne_zero.mpr hne_d)⟩
      exact hne ⟨_, hmem_d⟩
  obtain ⟨K₁, hK₁_ge, hK₁_eq⟩ := hdBar_const
  let vBar : EuclideanSpace ℝ (Fin n) := dBar (JSeq K₁)
  have hvBar_rec : ∀ J : Finset (Fin m), (∃ᶠ k in atTop, JSeq k = J) →
      (∀ i ∈ J, (A *ᵥ xBar.ofLp) i = b i) ∧ dBar J = vBar ∧
      (∀ i ∈ J, (A *ᵥ vBar.ofLp) i = 0) := fun J hJ ↦ by
    obtain ⟨k, hk_eq, hk_ge⟩ := (hJ.and_eventually (Filter.eventually_ge_atTop K₁)).exists
    have hdJ : dBar J = vBar := by rw [← hk_eq]; exact hK₁_eq k hk_ge
    refine ⟨hrec_eq_b J hJ, hdJ, fun i hi ↦ ?_⟩
    rw [← hdJ]; dsimp only [dBar]
    rw [WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply, mulVec_nullProj_apply_of_mem hi, neg_zero]
  have hpin_tail : ∀ k : ℕ, (∃ᶠ j in atTop, JSeq j = JSeq k) →
      ∀ τ : ℝ, τSeq k ≤ τ → ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) →
      slowDirection Q A b c (x τ) =
        vBar - (compressedHessian Q A (JSeq k)).toEuclideanLin (x τ - xBar) := by
    intro k hrec τ hτ1 hτ2
    obtain ⟨hb, hd, _⟩ := hvBar_rec (JSeq k) hrec
    rw [← hd]
    exact hpin_piece k hb τ hτ1 hτ2
  have hlim_vBar : Tendsto (fun τ ↦ slowDirection Q A b c (x τ)) (𝓝[<] tauBar) (𝓝 vBar) := by
    have hnorm0 : Tendsto (fun τ ↦ opNormMat Q * ‖x τ - xBar‖) (𝓝[<] tauBar) (𝓝 0) := by
      have h0 : Tendsto (fun τ ↦ ‖x τ - xBar‖) (𝓝[<] tauBar) (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hx_tendsto_lt
      simpa using h0.const_mul (opNormMat Q)
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm0
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    filter_upwards [Ico_mem_nhdsLT (strictMono_lt_tendsto hmono hlim K₀)] with τ hτ
    obtain ⟨k, hk_Ico⟩ := exists_piece_of_mem_Ico hlim
      ((hmono.monotone (Nat.zero_le K₀)).trans hτ.1) hτ.2
    have hK₀_le_k : K₀ ≤ k := by
      by_contra! hlt
      exact (hk_Ico.2.trans_le (hmono.monotone (Nat.succ_le_of_lt hlt))).not_ge hτ.1
    have hτ_lt : ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) :=
      (ENNReal.ofReal_lt_iff_lt_toReal
        (ENNReal.toReal_nonneg.trans hk_Ico.1) (hinf (k + 1))).mpr hk_Ico.2
    rw [dist_eq_norm, hpin_tail k (hK₀ k hK₀_le_k) τ hk_Ico.1 hτ_lt, sub_sub_cancel_left,
      norm_neg]
    exact norm_compressedHessian_apply_le Q A (JSeq k) (x τ - xBar)
  refine ⟨htauBar_pos, hxBar_mem, hx_tendsto_lt, vBar, hvBar_rec, hpin_tail, hlim_vBar⟩

/-- Deviation `ζ(τ) = x(τ) - x(tauBar) + (tauBar - τ) vBar`. -/
def flowZeta (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (tauBar : ℝ) (vBar : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  slowSolution Q A b c x₀ τ - slowSolution Q A b c x₀ tauBar + (tauBar - τ) • vBar

theorem flowZeta_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x₀ : EuclideanSpace ℝ (Fin n)) (tauBar : ℝ) (vBar : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    flowZeta Q A b c x₀ tauBar vBar τ =
      slowSolution Q A b c x₀ τ - slowSolution Q A b c x₀ tauBar + (tauBar - τ) • vBar := by
  rfl

theorem continuousOn_flowZeta (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (tauBar : ℝ) (vBar : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (flowZeta Q A b c x₀ tauBar vBar) (Ici 0) := by
  have heq : flowZeta Q A b c x₀ tauBar vBar = fun τ ↦
      slowSolution Q A b c x₀ τ - slowSolution Q A b c x₀ tauBar + (tauBar - τ) • vBar :=
    funext (flowZeta_def Q A b c x₀ tauBar vBar)
  rw [heq]
  exact ((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn.sub continuousOn_const).add
    ((continuousOn_const.sub continuousOn_id).smul continuousOn_const)

/-- Integral identity `ζ(τ) = -∫ ρ in τ..tauBar, (d(x(ρ)) - vBar)`. -/
theorem flowZeta_eq_neg_integral (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) {tauBar : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop (𝓝 tauBar))
    (vBar : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτbar : τ < tauBar) :
    flowZeta Q A b c x₀ tauBar vBar τ =
      -∫ ρ in τ..tauBar, (slowDirection Q A b c (slowSolution Q A b c x₀ ρ) - vBar) := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun ρ ↦
    slowDirection Q A b c (slowSolution Q A b c x₀ ρ) - vBar
  have hg_int : IntervalIntegrable g volume τ tauBar :=
    (intervalIntegrable_slowDirection hQ hx₀ hpSel hinf hlim hτ0 hτbar.le le_rfl).sub
      intervalIntegrable_const
  have hprim : ContinuousOn (fun v ↦ -∫ ρ in τ..v, g ρ) (Icc τ tauBar) :=
    (intervalIntegral.continuousOn_primitive_interval' hg_int
      (uIcc_of_le hτbar.le ▸ ⟨le_rfl, hτbar.le⟩)).neg.mono (by rw [uIcc_of_le hτbar.le])
  have hlim_rhs : Tendsto (fun v ↦ -∫ ρ in τ..v, g ρ) (𝓝[<] tauBar)
      (𝓝 (-∫ ρ in τ..tauBar, g ρ)) := by
    refine (hprim.continuousWithinAt ⟨hτbar.le, le_rfl⟩).tendsto.mono_left ?_
    exact nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hτbar) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
  have hlim_lhs : Tendsto (fun v ↦ -∫ ρ in τ..v, g ρ) (𝓝[<] tauBar)
      (𝓝 (flowZeta Q A b c x₀ tauBar vBar τ)) := by
    have hev : (fun v ↦ -∫ ρ in τ..v, g ρ) =ᶠ[𝓝[<] tauBar]
        fun v ↦ slowSolution Q A b c x₀ τ - slowSolution Q A b c x₀ v + (v - τ) • vBar := by
      filter_upwards [Ioo_mem_nhdsLT hτbar] with v hv
      have h1 : IntervalIntegrable (fun ρ ↦ slowDirection Q A b c (slowSolution Q A b c x₀ ρ))
          volume τ v := intervalIntegrable_slowDirection hQ hx₀ hpSel hinf hlim hτ0 hv.1.le
            hv.2.le
      have hsub := intervalIntegral.integral_sub h1
        (intervalIntegrable_const (μ := volume) (c := vBar) (a := τ) (b := v))
      have hint := integral_slowDirection_eq_sub hQ hx₀ hpSel hinf hlim hτ0 hv.1.le hv.2
      change -(∫ ρ in τ..v, (slowDirection Q A b c (slowSolution Q A b c x₀ ρ) - vBar)) = _
      rw [hsub, hint, intervalIntegral.integral_const]
      abel
    have htauBar_pos : 0 < tauBar := hτ0.trans_lt hτbar
    have hlim_x : Tendsto (slowSolution Q A b c x₀) (𝓝[<] tauBar)
        (𝓝 (slowSolution Q A b c x₀ tauBar)) :=
      tendsto_slowSolution_nhdsLT hQ hx₀ htauBar_pos
    have hlim_v : Tendsto (fun v : ℝ ↦ (v - τ) • vBar) (𝓝[<] tauBar)
        (𝓝 ((tauBar - τ) • vBar)) :=
      ((continuous_id.sub continuous_const).smul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim_tot := ((tendsto_const_nhds.sub hlim_x).add hlim_v).congr' hev.symm
    simpa [flowZeta_def] using hlim_tot
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

theorem norm_flowZeta_le_of_forall_le (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) {tauBar : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop (𝓝 tauBar))
    (vBar : EuclideanSpace ℝ (Fin n)) {τ M : ℝ} (hτ0 : 0 ≤ τ) (hτbar : τ < tauBar)
    (hbd : ∀ ρ ∈ Ico τ tauBar, ‖slowDirection Q A b c (slowSolution Q A b c x₀ ρ) - vBar‖ ≤ M) :
    ‖flowZeta Q A b c x₀ tauBar vBar τ‖ ≤ M * (tauBar - τ) := by
  rw [flowZeta_eq_neg_integral hQ hx₀ hpSel hinf hlim vBar hτ0 hτbar, norm_neg]
  have hint : IntervalIntegrable (fun ρ ↦
      slowDirection Q A b c (slowSolution Q A b c x₀ ρ) - vBar) volume τ tauBar :=
    (intervalIntegrable_slowDirection hQ hx₀ hpSel hinf hlim hτ0 hτbar.le le_rfl).sub
      intervalIntegrable_const
  have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hτbar.le
    (f := fun ρ ↦ slowDirection Q A b c (slowSolution Q A b c x₀ ρ) - vBar)
  have hle2 : ∫ ρ in τ..tauBar, ‖slowDirection Q A b c (slowSolution Q A b c x₀ ρ) - vBar‖ ≤
      ∫ _ in τ..tauBar, M := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hτbar.le hint.norm
      intervalIntegrable_const fun ρ hρ ↦ hbd ρ ⟨hρ.1.le, hρ.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
  exact (hle1.trans hle2).trans_eq (mul_comm _ _)

theorem tendsto_norm_flowZeta_div_atLT (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) {tauBar : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop (𝓝 tauBar)) :
    let vBar := (lem_limit_velocity_flow hQ hx₀ hpSel hinf hlim).2.2.2.choose
    Tendsto (fun τ ↦ ‖flowZeta Q A b c x₀ tauBar vBar τ‖ / (tauBar - τ)) (𝓝[<] tauBar) (𝓝 0) := by
  intro vBar
  have hl := lem_limit_velocity_flow hQ hx₀ hpSel hinf hlim
  have htauBar_pos : 0 < tauBar := hl.1
  have hlim_v := hl.2.2.2.choose_spec.2.2
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_v (ε / 2) (half_pos hε)
  refine ⟨min δ tauBar, lt_min hδ_pos htauBar_pos, fun τ hτ_lt hτ_dist ↦ ?_⟩
  have hτ_gt0 : 0 < τ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (mem_Iio.mp hτ_lt)), neg_sub] at hτ_dist
    linarith [min_le_right δ tauBar]
  have hbd : ∀ ρ ∈ Ico τ tauBar,
      ‖slowDirection Q A b c (slowSolution Q A b c x₀ ρ) - vBar‖ ≤ ε / 2 := fun ρ hρ ↦ by
    have hρ_lt : ρ ∈ Iio tauBar := hρ.2
    have hρ_dist : dist ρ tauBar < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2), neg_sub]
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (mem_Iio.mp hτ_lt)), neg_sub] at hτ_dist
      linarith [hρ.1, min_le_left δ tauBar]
    exact (dist_eq_norm (slowDirection Q A b c (slowSolution Q A b c x₀ ρ)) vBar ▸
      hδ_ball hρ_lt hρ_dist).le
  have hnorm := norm_flowZeta_le_of_forall_le hQ hx₀ hpSel hinf hlim vBar hτ_gt0.le
    (mem_Iio.mp hτ_lt) hbd
  have hsub_pos : 0 < tauBar - τ := sub_pos.mpr (mem_Iio.mp hτ_lt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hsub_pos.le)]
  exact ((div_le_iff₀ hsub_pos).mpr hnorm).trans_lt (half_lt_self hε)

/-- Trajectory deviation identities:
`(i)` on any recurring `J`-piece, `A_J ζ = 0` on the closed piece `[τ^{(k)}, τ^{(k+1)}]` and
`ζ'(τ) = (tauBar - τ) S_J vBar - S_J ζ(τ)` on `(τ^{(k)}, τ^{(k+1)})`;
`(ii)` any affine function `φ(z) = c₀ + ⟪a, z - x(tauBar)⟫` vanishing at infinitely many breakpoints
`x^{(k)}` satisfies `c₀ = 0`, `⟪a, vBar⟫ = 0`, and `φ(x(τ)) = ⟪a, ζ(τ)⟫` everywhere. -/
theorem lem_deviation_flow (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) {tauBar : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop (𝓝 tauBar)) :
    let x := slowSolution Q A b c x₀
    let xBar := x tauBar
    let vBar := (lem_limit_velocity_flow hQ hx₀ hpSel hinf hlim).2.2.2.choose
    let ζ := flowZeta Q A b c x₀ tauBar vBar
    (∀ k : ℕ, (∃ᶠ j in atTop, globalJ Q A b c pSel x₀ j = globalJ Q A b c pSel x₀ k) →
      let J := globalJ Q A b c pSel x₀ k
      (∀ τ ∈ Icc (globalTau Q A b c pSel x₀ k).toReal
          (globalTau Q A b c pSel x₀ (k + 1)).toReal,
        ∀ i ∈ J, (A *ᵥ (ζ τ).ofLp) i = 0) ∧
      (∀ τ ∈ Ico (globalTau Q A b c pSel x₀ k).toReal
          (globalTau Q A b c pSel x₀ (k + 1)).toReal,
        slowDirection Q A b c (x τ) - vBar =
          (tauBar - τ) • (compressedHessian Q A J).toEuclideanLin vBar -
            (compressedHessian Q A J).toEuclideanLin (ζ τ)) ∧
      (∀ τ ∈ Ioo (globalTau Q A b c pSel x₀ k).toReal
          (globalTau Q A b c pSel x₀ (k + 1)).toReal,
        HasDerivAt ζ ((tauBar - τ) • (compressedHessian Q A J).toEuclideanLin vBar -
          (compressedHessian Q A J).toEuclideanLin (ζ τ)) τ)) ∧
    (∀ (c₀ : ℝ) (a : EuclideanSpace ℝ (Fin n)),
      (∃ᶠ k in atTop, c₀ + ⟪a, globalX Q A b c pSel x₀ k - xBar⟫_ℝ = 0) →
      c₀ = 0 ∧ ⟪a, vBar⟫_ℝ = 0 ∧
        ∀ τ : ℝ, c₀ + ⟪a, x τ - xBar⟫_ℝ = ⟪a, ζ τ⟫_ℝ) := by
  intro x xBar vBar ζ
  have hl := lem_limit_velocity_flow hQ hx₀ hpSel hinf hlim
  have htauBar_pos : 0 < tauBar := hl.1
  have hvBar_spec := hl.2.2.2.choose_spec
  let τSeq : ℕ → ℝ := fun k ↦ (globalTau Q A b c pSel x₀ k).toReal
  have hmono : StrictMono τSeq := strictMono_globalTau hQ hx₀ hpSel hinf
  refine ⟨fun k hrec ↦ ?_, fun c₀ a hfreq ↦ ?_⟩
  · obtain ⟨hxBar_J, _, hvBar_ker⟩ := hvBar_spec.1 (globalJ Q A b c pSel x₀ k) hrec
    have hker_Icc : ∀ τ ∈ Icc (τSeq k) (τSeq (k + 1)),
        ∀ i ∈ globalJ Q A b c pSel x₀ k, (A *ᵥ (ζ τ).ofLp) i = 0 := fun τ hτ i hi ↦ by
      have hx_eq_b : (A *ᵥ (x τ).ofLp) i = b i := by
        rcases hτ.2.eq_or_lt with rfl | hlt
        · have hxNext_eq := (eq_global_solution hQ hx₀ hpSel (k + 1) (hinf (k + 1))).2.1
          have hmem := (lem_pieces_flow hQ hx₀ hpSel (hinf k)).1.2.2 (hinf (k + 1)) |>.1
          dsimp only [x] at hxNext_eq ⊢
          rw [← hxNext_eq]
          exact hmem i (Finset.mem_union_left _ hi)
        · have hτ_lt : ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) :=
            (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hτ.1)
              (hinf (k + 1))).mpr hlt
          exact ((lem_pieces_flow hQ hx₀ hpSel (hinf k)).1.1 τ hτ.1 hτ_lt).1 i hi
      dsimp only [ζ, flowZeta]
      rw [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_add,
        Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hx_eq_b, hxBar_J i hi, hvBar_ker i hi, sub_self, mul_zero, add_zero]
    have hdiff_Ico : ∀ τ ∈ Ico (τSeq k) (τSeq (k + 1)),
        slowDirection Q A b c (x τ) - vBar =
          (tauBar - τ) • (compressedHessian Q A (globalJ Q A b c pSel x₀ k)).toEuclideanLin vBar -
            (compressedHessian Q A (globalJ Q A b c pSel x₀ k)).toEuclideanLin (ζ τ) :=
      fun τ hτ ↦ by
        have hτ_lt : ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) :=
          (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hτ.1)
            (hinf (k + 1))).mpr hτ.2
        rw [hvBar_spec.2.1 k hrec τ hτ.1 hτ_lt]
        have hsub : x τ - xBar = ζ τ - (tauBar - τ) • vBar := by
          dsimp only [ζ, flowZeta, xBar]; abel
        rw [hsub, map_sub, map_smul]; abel
    have hderiv_Ioo : ∀ τ ∈ Ioo (τSeq k) (τSeq (k + 1)),
        HasDerivAt ζ ((tauBar - τ) •
          (compressedHessian Q A (globalJ Q A b c pSel x₀ k)).toEuclideanLin vBar -
          (compressedHessian Q A (globalJ Q A b c pSel x₀ k)).toEuclideanLin (ζ τ)) τ :=
      fun τ hτ ↦ by
        let xk := globalX Q A b c pSel x₀ k
        let J := globalJ Q A b c pSel x₀ k
        let dk := globalDir Q A b c pSel x₀ k
        let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ candidateCurve Q A b c xk J (s - τSeq k)
        let y' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
          (expNegNullProjQ Q A J (s - τSeq k)).toEuclideanLin dk
        have hy_deriv : HasDerivAt y (y' τ) τ := by
          have h1 := hasDerivAt_candidateCurve Q A b c xk J (τ - τSeq k)
          have hsub : HasDerivAt (fun s : ℝ ↦ s - τSeq k) (1 : ℝ) τ := by
            simpa using (hasDerivAt_id' τ).sub_const (τSeq k)
          have hcomp : HasDerivAt y
              ((1 : ℝ) • (expNegNullProjQ Q A J (τ - τSeq k)).toEuclideanLin
                (slowDirection Q A b c xk)) τ := h1.scomp τ hsub
          refine hcomp.congr_deriv ?_
          rw [one_smul, ← globalDir_eq_slowDirection_globalX hQ hx₀ hpSel (hinf k)]
        have hx_ev : x =ᶠ[𝓝 τ] y := by
          filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
          have hs_lt : ENNReal.ofReal s < globalTau Q A b c pSel x₀ (k + 1) :=
            (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hs.1.le)
              (hinf (k + 1))).mpr hs.2
          exact ((eq_global_solution hQ hx₀ hpSel k (hinf k)).2.2.2 s hs.1.le hs_lt).1
        have hx_deriv : HasDerivAt x (slowDirection Q A b c (x τ)) τ := by
          have hτ_lt : ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) :=
            (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hτ.1.le)
              (hinf (k + 1))).mpr hτ.2
          rw [slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel (hinf k) hτ.1.le hτ_lt]
          exact hy_deriv.congr_of_eventuallyEq hx_ev
        have hlin_deriv : HasDerivAt (fun s : ℝ ↦ (tauBar - s) • vBar) (-vBar) τ := by
          have hsub : HasDerivAt (fun s : ℝ ↦ tauBar - s) (-1 : ℝ) τ := by
            convert (hasDerivAt_const τ tauBar).sub (hasDerivAt_id' τ) using 1
            norm_num
          simpa using hsub.smul_const vBar
        have hζ_deriv := (hx_deriv.sub_const xBar).add hlin_deriv
        rw [← sub_eq_add_neg, hdiff_Ico τ ⟨hτ.1.le, hτ.2⟩] at hζ_deriv
        exact hζ_deriv
    exact ⟨hker_Icc, hdiff_Ico, hderiv_Ioo⟩
  · have hx_tendsto_seq : Tendsto (fun k : ℕ ↦ globalX Q A b c pSel x₀ k) atTop (𝓝 xBar) := by
      have heq : (fun k ↦ globalX Q A b c pSel x₀ k) = fun k ↦ x (τSeq k) := funext fun k ↦
        (eq_global_solution hQ hx₀ hpSel k (hinf k)).2.1
      rw [heq]
      have hx_cont : ContinuousAt x tauBar :=
        ((lipschitzOnWith_slowSolution hQ c hx₀).continuousOn tauBar htauBar_pos.le).continuousAt
          (mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, htauBar_pos⟩)
      exact hx_cont.tendsto.comp hlim
    have hφ_lim : Tendsto (fun k : ℕ ↦ c₀ + ⟪a, globalX Q A b c pSel x₀ k - xBar⟫_ℝ)
        atTop (𝓝 c₀) := by
      have hsub0 : Tendsto (fun k : ℕ ↦ globalX Q A b c pSel x₀ k - xBar) atTop (𝓝 0) := by
        simpa [sub_self] using hx_tendsto_seq.sub_const xBar
      have hinn : Tendsto (fun k : ℕ ↦ ⟪a, globalX Q A b c pSel x₀ k - xBar⟫_ℝ) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ ↦ ⟪a, globalX Q A b c pSel x₀ k - xBar⟫_ℝ)
            atTop (𝓝 ⟪a, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
          ((innerSL ℝ a).continuous.tendsto 0).comp hsub0
        rwa [inner_zero_right] at h0
      simpa using tendsto_const_nhds.add hinn
    have hc₀ : c₀ = 0 := tendsto_nhds_unique_of_frequently_eq hφ_lim tendsto_const_nhds hfreq
    have hdiv_freq : ∃ᶠ k in atTop,
        |⟪a, vBar⟫_ℝ| ≤ ‖a‖ * (‖ζ (τSeq k)‖ / (tauBar - τSeq k)) :=
      hfreq.mono fun k hk ↦ by
        have hσ_pos : 0 < tauBar - τSeq k := sub_pos.mpr (strictMono_lt_tendsto hmono hlim k)
        have hxk_eq := (eq_global_solution hQ hx₀ hpSel k (hinf k)).2.1
        have hx_sub : globalX Q A b c pSel x₀ k - xBar =
            ζ (τSeq k) - (tauBar - τSeq k) • vBar := by
          dsimp only [ζ, flowZeta, xBar, x]
          rw [← hxk_eq]; abel
        rw [hc₀, zero_add, hx_sub, inner_sub_right, inner_smul_right] at hk
        have heq_mul : (tauBar - τSeq k) * ⟪a, vBar⟫_ℝ = ⟪a, ζ (τSeq k)⟫_ℝ := by linarith
        have h1 : (tauBar - τSeq k) * |⟪a, vBar⟫_ℝ| ≤ ‖a‖ * ‖ζ (τSeq k)‖ := by
          rw [← abs_of_pos hσ_pos, ← abs_mul, heq_mul]
          exact abs_real_inner_le_norm _ _
        calc |⟪a, vBar⟫_ℝ| ≤ (‖a‖ * ‖ζ (τSeq k)‖) / (tauBar - τSeq k) :=
              (le_div_iff₀' hσ_pos).mpr h1
          _ = ‖a‖ * (‖ζ (τSeq k)‖ / (tauBar - τSeq k)) := by ring
    have hlim_div := tendsto_norm_flowZeta_div_atLT hQ hx₀ hpSel hinf hlim
    have hlim_seq_div : Tendsto (fun k : ℕ ↦ ‖ζ (τSeq k)‖ / (tauBar - τSeq k)) atTop (𝓝 0) := by
      refine hlim_div.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩)
      exact Eventually.of_forall fun k ↦ strictMono_lt_tendsto hmono hlim k
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ‖a‖ * (‖ζ (τSeq k)‖ / (tauBar - τSeq k)))
        atTop (𝓝 0) := by
      simpa using hlim_seq_div.const_mul ‖a‖
    have hinner_abs0 : |⟪a, vBar⟫_ℝ| ≤ 0 := by
      by_contra! hpos
      have hev_lt := (hlim_rhs.eventually (Iio_mem_nhds hpos))
      obtain ⟨k, hle_k, hlt_k⟩ := (hdiv_freq.and_eventually hev_lt).exists
      exact hlt_k.not_ge hle_k
    have hinner0 : ⟪a, vBar⟫_ℝ = 0 := abs_eq_zero.mp (le_antisymm hinner_abs0 (abs_nonneg _))
    refine ⟨hc₀, hinner0, fun τ ↦ ?_⟩
    have hx_sub : x τ - xBar = ζ τ - (tauBar - τ) • vBar := by
      dsimp only [ζ, flowZeta, xBar]; abel
    rw [hc₀, zero_add, hx_sub, inner_sub_right, inner_smul_right, hinner0, mul_zero, sub_zero]

private lemma finite_accum_contradiction (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) {tauBar : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop (𝓝 tauBar)) :
    False := by
  classical
  obtain ⟨K₀, ev, hev, hrec_ev⟩ := exists_tail_event_selection hQ hx₀ hpSel hinf
  have hl := lem_limit_velocity_flow hQ hx₀ hpSel hinf hlim
  have htauBar_pos : 0 < tauBar := hl.1
  let vBar := hl.2.2.2.choose
  have hvBar_spec := hl.2.2.2.choose_spec
  let x := slowSolution Q A b c x₀
  let xBar := x tauBar
  let ζ := flowZeta Q A b c x₀ tauBar vBar
  let τSeq : ℕ → ℝ := fun k ↦ (globalTau Q A b c pSel x₀ k).toReal
  have hmono : StrictMono τSeq := strictMono_globalTau hQ hx₀ hpSel hinf
  let τTail : ℕ → ℝ := fun l ↦ τSeq (K₀ + l)
  have hmono_tail : StrictMono τTail := strictMono_nat_of_lt_succ fun l ↦ hmono (by omega)
  have hlim_tail : Tendsto τTail atTop (𝓝 tauBar) :=
    hlim.comp ((tendsto_add_atTop_nat K₀).congr fun l ↦ Nat.add_comm l K₀)
  let pieceIdx : ℝ → ℕ := fun ρ ↦
    if h : τTail 0 ≤ ρ ∧ ρ < tauBar then
      Nat.find (show ∃ l : ℕ, ρ < τTail (l + 1) by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim_tail).1 ρ h.2)
        exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩)
    else 0
  have hpieceIdx_eq : ∀ l : ℕ, ∀ ρ ∈ Ico (τTail l) (τTail (l + 1)), pieceIdx ρ = l :=
    fun l ρ hρ ↦ by
      have hlt_bar : ρ < tauBar := hρ.2.trans (strictMono_lt_tendsto hmono_tail hlim_tail (l + 1))
      have hge_0 : τTail 0 ≤ ρ := (hmono_tail.monotone (Nat.zero_le l)).trans hρ.1
      dsimp only [pieceIdx]
      simp only [hge_0, hlt_bar, and_self, ↓reduceDIte]
      refine le_antisymm (Nat.find_min' _ hρ.2) ?_
      by_contra! hlt
      exact (Nat.find_spec (p := fun j ↦ ρ < τTail (j + 1)) _).not_ge
        ((hmono_tail.monotone hlt).trans hρ.1)
  let JFun : ℝ → Finset (Fin m) := fun ρ ↦ globalJ Q A b c pSel x₀ (K₀ + pieceIdx ρ)
  have hJ_piece : ∀ l : ℕ, ∀ ρ ∈ Ico (τTail l) (τTail (l + 1)), JFun ρ = JFun (τTail l) :=
    fun l ρ hρ ↦ by
      dsimp only [JFun]
      rw [hpieceIdx_eq l ρ hρ, hpieceIdx_eq l (τTail l) ⟨le_rfl, hmono_tail (Nat.lt_succ_self l)⟩]
  have hJ_rec : ∀ l₀ : ℕ, ∃ᶠ l in atTop, JFun (τTail l) = JFun (τTail l₀) := fun l₀ ↦ by
    have hrec_l₀ : ∃ᶠ j in atTop, globalJ Q A b c pSel x₀ j = globalJ Q A b c pSel x₀ (K₀ + l₀) :=
      (hrec_ev (K₀ + l₀) (Nat.le_add_right _ _)).mono fun _ hj ↦ hj.1
    rw [Filter.frequently_atTop] at hrec_l₀ ⊢
    intro N
    obtain ⟨j, hj_ge, hj_eq⟩ := hrec_l₀ (K₀ + N)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right K₀ N) hj_ge)
    refine ⟨l, by omega, ?_⟩
    dsimp only [JFun]
    rw [hpieceIdx_eq l (τTail l) ⟨le_rfl, hmono_tail (Nat.lt_succ_self l)⟩,
      hpieceIdx_eq l₀ (τTail l₀) ⟨le_rfl, hmono_tail (Nat.lt_succ_self l₀)⟩]
    exact hj_eq
  have hdev := lem_deviation_flow hQ hx₀ hpSel hinf hlim
  have hJ_rec_full : ∀ τ ∈ Ico (τTail 0) tauBar,
      ∃ᶠ j in atTop, globalJ Q A b c pSel x₀ j = JFun τ := fun τ hτ ↦ by
    obtain ⟨l, hl_Ico⟩ := exists_piece_of_mem_Ico hlim_tail hτ.1 hτ.2
    dsimp only [JFun]
    rw [hpieceIdx_eq l τ hl_Ico]
    exact (hrec_ev (K₀ + l) (Nat.le_add_right _ _)).mono fun _ hj ↦ hj.1
  have hvBar_ker : ∀ τ ∈ Ico (τTail 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ vBar.ofLp) i = 0 :=
    fun τ hτ i hi ↦ (hvBar_spec.1 (JFun τ) (hJ_rec_full τ hτ)).2.2 i hi
  have hζ_bdd : ∃ M : ℝ, ∀ τ ∈ Ico (τTail 0) tauBar, ‖ζ τ‖ ≤ M := by
    have hcont : ContinuousOn (fun τ ↦ ‖ζ τ‖) (Icc (τTail 0) tauBar) :=
      ((continuousOn_flowZeta hQ hx₀ tauBar vBar).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ENNReal.toReal_nonneg))).norm
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
    exact ⟨M, fun τ hτ ↦ hM ⟨τ, ⟨hτ.1, hτ.2.le⟩, rfl⟩⟩
  have hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Ico (τTail 0) tauBar)) := by
    refine ((continuousOn_flowZeta hQ hx₀ tauBar vBar).aestronglyMeasurable (μ := volume)
      measurableSet_Ici).mono_measure ?_
    exact Measure.restrict_mono
      (Ico_subset_Ici_self.trans (Ici_subset_Ici.mpr ENNReal.toReal_nonneg)) le_rfl
  have hζ_ker : ∀ τ ∈ Ico (τTail 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ (ζ τ).ofLp) i = 0 :=
    fun τ hτ i hi ↦ by
      obtain ⟨l, hl_Ico⟩ := exists_piece_of_mem_Ico hlim_tail hτ.1 hτ.2
      have hrec_l : ∃ᶠ j in atTop,
          globalJ Q A b c pSel x₀ j = globalJ Q A b c pSel x₀ (K₀ + l) :=
        (hrec_ev (K₀ + l) (Nat.le_add_right _ _)).mono fun _ hj ↦ hj.1
      have hker := (hdev.1 (K₀ + l) hrec_l).1 τ ⟨hl_Ico.1, hl_Ico.2.le⟩
      dsimp only [JFun] at hi
      rw [hpieceIdx_eq l τ hl_Ico] at hi
      exact hker i hi
  have hζ_eq : ∀ τ ∈ Ico (τTail 0) tauBar,
      ζ τ = -∫ ρ in τ..tauBar,
        (tauBar - ρ) • (nullProj A (JFun ρ)).toEuclideanLin (Q.toEuclideanLin vBar) -
          (compressedHessian Q A (JFun ρ)).toEuclideanLin (ζ ρ) := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := ENNReal.toReal_nonneg.trans hτ.1
    dsimp only [ζ]
    rw [flowZeta_eq_neg_integral hQ hx₀ hpSel hinf hlim vBar hτ0 hτ.2]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hτ.2.le]
    have hsing : volume ({tauBar} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hsing] with ρ hρ_ne hρ_mem
    have hρ_lt : ρ < tauBar := lt_of_le_of_ne hρ_mem.2 (Set.mem_compl_singleton_iff.mp hρ_ne)
    have hρ_Ico : ρ ∈ Ico (τTail 0) tauBar := ⟨hτ.1.trans hρ_mem.1.le, hρ_lt⟩
    obtain ⟨l, hl_Ico⟩ := exists_piece_of_mem_Ico hlim_tail hρ_Ico.1 hρ_Ico.2
    have hrec_l : ∃ᶠ j in atTop,
        globalJ Q A b c pSel x₀ j = globalJ Q A b c pSel x₀ (K₀ + l) :=
      (hrec_ev (K₀ + l) (Nat.le_add_right _ _)).mono fun _ hj ↦ hj.1
    have hdiff := (hdev.1 (K₀ + l) hrec_l).2.1 ρ hl_Ico
    have hJ_eq : JFun ρ = globalJ Q A b c pSel x₀ (K₀ + l) :=
      congrArg (fun idx ↦ globalJ Q A b c pSel x₀ (K₀ + idx)) (hpieceIdx_eq l ρ hl_Ico)
    have hcomp_v : (compressedHessian Q A (JFun ρ)).toEuclideanLin vBar =
        (nullProj A (JFun ρ)).toEuclideanLin (Q.toEuclideanLin vBar) :=
      compressedHessian_apply_of_mem_ker (hvBar_ker ρ hρ_Ico)
    rw [hJ_eq, hdiff, ← hJ_eq, hcomp_v]
  have hsign := fun a ↦ lem_sign_shared hQ hmono_tail hlim_tail hJ_piece hJ_rec hvBar_ker
    hζ_bdd hζ_meas hζ_eq hζ_ker a
  have hU_sub : ∀ k ≥ K₀, ∀ τ : ℝ, τSeq k ≤ τ →
      ENNReal.ofReal τ ≤ globalTau Q A b c pSel x₀ (k + 1) → τ ∈ Ico (τTail 0) tauBar :=
    fun k hk τ hτ1 hτ2 ↦ by
      have hτ_le : τ ≤ τSeq (k + 1) :=
        (ENNReal.ofReal_le_iff_le_toReal (hinf (k + 1))).mp hτ2
      refine ⟨(hmono.monotone hk).trans hτ1, hτ_le.trans_lt (strictMono_lt_tendsto hmono hlim
        (k + 1))⟩
  have hrepr : ∀ k ≥ K₀, ∀ τ ∈ Ico (τTail 0) tauBar,
      eventValue Q A b c (ev k) (x τ) = ⟪eventGrad Q A (ev k), ζ τ⟫_ℝ := fun k hk τ _ ↦ by
    have hfreq_zero : ∃ᶠ j in atTop,
        eventValue Q A b c (ev k) xBar +
          ⟪eventGrad Q A (ev k), globalX Q A b c pSel x₀ j - xBar⟫_ℝ = 0 := by
      have hev_k : ∃ᶠ j in atTop, ev j = ev k := (hrec_ev k hk).mono fun _ hj ↦ hj.2
      rw [Filter.frequently_atTop] at hev_k ⊢
      intro N
      obtain ⟨j, hj_ge, hj_eq⟩ := hev_k N
      refine ⟨j + 1, by omega, ?_⟩
      rw [← eventValue_sub_eq_inner (b := b) (c := c)]
      have hsub : eventValue Q A b c (ev k) xBar +
          (eventValue Q A b c (ev k) (globalX Q A b c pSel x₀ (j + 1)) -
            eventValue Q A b c (ev k) xBar) =
          eventValue Q A b c (ev k) (globalX Q A b c pSel x₀ (j + 1)) := by ring
      rw [hsub, ← hj_eq]
      exact eventValue_eq_zero_of_isPieceEvent (hev j)
    have hdev_ev := (hdev.2 (eventValue Q A b c (ev k) xBar) (eventGrad Q A (ev k)) hfreq_zero)
    have hid := hdev_ev.2.2 τ
    rw [← eventValue_sub_eq_inner] at hid
    linarith
  have hdich : ∀ a : EuclideanSpace ℝ (Fin n), (∃ k ≥ K₀, eventGrad Q A (ev k) = a) →
      ∃ τ_a ∈ Ico (τTail 0) tauBar,
        (∀ τ ∈ Ico (τTail 0) tauBar, τ_a ≤ τ → ⟪a, ζ τ⟫_ℝ = 0) ∨
        (∀ τ ∈ Ico (τTail 0) tauBar, τ_a ≤ τ → ⟪a, ζ τ⟫_ℝ ≠ 0) := fun a _ ↦ by
    obtain ⟨τ_a, hτ_a, halt⟩ := hsign a
    refine ⟨τ_a, hτ_a, ?_⟩
    rcases halt with hz | hnz
    · exact Or.inl fun τ hτ hle ↦ hz τ ⟨hle, hτ.2⟩
    · exact Or.inr fun τ hτ hle ↦ hnz τ ⟨hle, hτ.2⟩
  obtain ⟨τ', hτ'_Ico, hbd_tail⟩ :=
    lem_events_flow hQ hx₀ hpSel hinf hev hU_sub hrepr hdich
  have htauBar_le : tauBar ≤ τ' :=
    le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ hbd_tail k hk⟩)
  exact hτ'_Ico.2.not_ge htauBar_le

/-- Exclusion of finite-time breakpoint accumulation: breakpoints
of the global slow trajectory cannot accumulate at a finite time; if `globalTau ... k ≠ ⊤` for all
`k`, then `(globalTau ... k).toReal → +∞`. -/
theorem prop_no_finite_accum (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ (globalTau Q A b c pSel x₀ k).toReal) atTop atTop := by
  let τSeq : ℕ → ℝ := fun k ↦ (globalTau Q A b c pSel x₀ k).toReal
  have hmono : StrictMono τSeq := strictMono_globalTau hQ hx₀ hpSel hinf
  by_contra hnot
  have hbdd : BddAbove (Set.range τSeq) := by
    by_contra hunbdd
    exact hnot (hmono.monotone.tendsto_atTop_atTop_iff.mpr fun B ↦ by
      by_contra hno
      push Not at hno
      exact hunbdd ⟨B, by rintro _ ⟨k, rfl⟩; exact (hno k).le⟩)
  exact finite_accum_contradiction hQ hx₀ hpSel hinf (tendsto_atTop_ciSup hmono.monotone hbdd)

end NoFiniteAccum

end Papers.arxiv_2610_30300
