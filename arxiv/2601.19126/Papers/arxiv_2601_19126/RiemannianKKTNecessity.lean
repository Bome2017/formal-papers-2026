module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.RiemannianKKT

import Papers.arxiv_2601_19126.UnitaryCayleyCurve
import Papers.arxiv_2601_19126.BoundaryStationarity
import Papers.arxiv_2601_19126.RiemannianKKTSupport
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Riemannian KKT Necessity and Boundary Counterexample (Theorem 3)

Formalization of necessity in Theorem 3 (`\label{thm:manifold-opt-Jmax}`, Section 3.2,
`main.tex:414-430`) of `arXiv:2601.19126v2`:
- `kkt_max_necessary`, `kkt_min_necessary`: local extrema (`0 ≤ lam j`, `s < log N`) satisfy
  `KKTMaxCond` and `KKTMinCond`, with `eta j = 0` on `0 < lam j` and `0 ≤ eta j` on `lam j = 0`,
  together with `st_lambda_zero`, `st_zero_xi`, and `st_cross_zero` at boundary coordinates.
- `thm3_log_card_counterexample`: explicit $N = 2$ global extremizer (both maximizer and
  minimizer) at $s = \log 2$ admitting neither maximization nor minimization Lagrange multipliers,
  witnessing necessity of the constraint-qualification hypothesis $s < \log N$.
- `exists_kktMaxCond_witness`, `exists_kktMinCond_witness`: non-degenerate active-entropy $N = 2$
  witnesses satisfying `KKTMaxCond` / `KKTMinCond` (`0 < s < \log 2`, `0 < \xi`) together with
  local and global optimality over $(\Delta_2 \cap \{\mathbf{H}(\lambda) \ge s\}) \times
  \mathrm{U}(2) \times \mathrm{U}(2)$.
- `exists_kktMaxCond_boundary_witness`, `exists_kktMinCond_boundary_witness`: boundary $N = 2$
  witnesses (`lam = (1, 0)` / `(0, 1)`, `s = 0`, `xi = 0`, strict `0 < eta`) satisfying
  `KKTMaxCond` / `KKTMinCond` and local/global optimality.
- `exists_kkt_max_necessary_witness`, `exists_kkt_min_necessary_witness`: joint-hypothesis
  witnesses for `kkt_max_necessary` and `kkt_min_necessary`.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 3.2 (`main.tex:378-434`), Theorem 3 (`\label{thm:manifold-opt-Jmax}`,
  `\label{eq:ST-U}`–`\label{eq:ST-lambda-min}`, `main.tex:414-430`): `kkt_max_necessary`,
  `kkt_min_necessary`, `thm3_log_card_counterexample`, and non-vacuity witnesses.

## Formalization Notes

Theorem 3 (`main.tex:414-430`) omits the regularity hypothesis $s < \log N$ (at $s = \log N$, the
feasible set $\Delta_N \cap \{\mathbf{H}(\lambda) \ge \log N\}$ reduces to the single uniform
distribution where $\nabla\mathbf{H}$ is colinear with $\mathbf{1}$, so LICQ fails; see
`thm3_log_card_counterexample` and `Papers/arxiv_2601_19126/README.md`).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2601_19126

/-- **Theorem 3 (`\label{thm:manifold-opt-Jmax}`, maximization KKT necessity)**:
for Hermitian observables `K_a, K_b` and `s < Real.log N`, any local maximizer
`(lam, UA, UB)` (`0 ≤ lam j`) of `schmidtEnergyObj K_a K_b` over the feasible domain
`Δ_N ∩ {H(λ) ≥ s} × U(N) × U(N)` satisfies `KKTMaxCond` for some Lagrange multipliers
`(nu, xi, eta)` (with `eta j = 0` on `0 < lam j` and `0 ≤ eta j` on `lam j = 0`). -/
theorem kkt_max_necessary {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    {s : ℝ} (hs_lt : s < Real.log N)
    {lam : Fin N → ℝ} (hlam0 : ∀ j : Fin N, 0 ≤ lam j) (hlam1 : ∑ j : Fin N, lam j = 1)
    (hs_le : s ≤ shannonEntropyVec lam)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    (hmax : ∀ᶠ p : (Fin N → ℝ) × Matrix.unitaryGroup (Fin N) ℂ × Matrix.unitaryGroup (Fin N) ℂ
      in nhds (lam, UA, UB),
      (∀ j : Fin N, 0 ≤ p.1 j) → ∑ j : Fin N, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
      schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) :
    ∃ (nu xi : ℝ) (eta : Fin N → ℝ), KKTMaxCond KA KB s lam UA UB nu xi eta := by
  classical
  have hmax_UA : ∀ᶠ U : Matrix.unitaryGroup (Fin N) ℂ in nhds UA,
      schmidtEnergyObj KA KB lam U.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1 := by
    have hcont : ContinuousAt (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ (lam, U, UB)) UA :=
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
    filter_upwards [hcont.eventually hmax] with U hU; exact hU hlam0 hlam1 hs_le
  have hmax_UB : ∀ᶠ U : Matrix.unitaryGroup (Fin N) ℂ in nhds UB,
      schmidtEnergyObj KA KB lam UA.1 U.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1 := by
    have hcont : ContinuousAt (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ (lam, UA, U)) UB :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
    filter_upwards [hcont.eventually hmax] with U hU; exact hU hlam0 hlam1 hs_le
  have hmax_lam : ∀ᶠ mu : Fin N → ℝ in nhds lam,
      (∀ j : Fin N, 0 ≤ mu j) → ∑ j : Fin N, mu j = 1 → s ≤ shannonEntropyVec mu →
      schmidtEnergyObj KA KB mu UA.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hmax
  have hst_UA := unitary_stationarity_of_local_max hKA hKB lam UA UB hmax_UA
  have hst_UB : riemannianGradUnitary UB.1 (euclidGradUB KA KB lam UA.1 UB.1) = 0 := by
    have hswap_obj : ∀ (mu : Fin N → ℝ) (U1 U2 : Matrix (Fin N) (Fin N) ℂ),
        schmidtEnergyObj KA KB mu U1 U2 = schmidtEnergyObj KB KA mu U2 U1 := fun mu U1 U2 ↦ by
      simp only [schmidtEnergyObj_def]; congr 1
      rw [Matrix.mul_assoc (sqrtDiag mu * rotatedObs U1 KA), Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    refine unitary_stationarity_of_local_max hKB hKA lam UB UA ?_
    filter_upwards [hmax_UB] with U hU
    rwa [← hswap_obj lam UA.1 U.1, ← hswap_obj lam UA.1 UB.1]
  have st_cross := cross_zero_at_boundary_of_local_max hKA hKB hlam0 hlam1 hs_le UA UB hmax
  let I : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ 0 < lam j)
  have hI_ne : I.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ j : Fin N, lam j = 0 := fun j ↦
      le_antisymm (not_lt.mp (by simpa [I] using show j ∉ I by simp [hemp])) (hlam0 j)
    linarith [Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ hall0 j]
  obtain ⟨j₀, hj₀⟩ := hI_ne
  have hj₀_pos : 0 < lam j₀ := (Finset.mem_filter.mp hj₀).2
  rcases lt_or_eq_of_le hs_le with hs_strict | hs_eq
  · set nu : ℝ := euclidGradLambda KA KB lam UA.1 UB.1 j₀
    let eta : Fin N → ℝ := fun k ↦
      if lam k = 0 then nu - (rotatedObs UA.1 KA k k * rotatedObs UB.1 KB k k).re else 0
    refine ⟨nu, 0, eta,
      ⟨hst_UA, hst_UB, fun j hj_pos ↦ ?_,
        fun k hk ↦ by simp only [eta, hk, ↓reduceIte]; ring,
        fun _ _ ↦ rfl, st_cross, hlam0, hlam1, hs_le,
        fun k ↦ by
          by_cases hk : lam k = 0
          · simp only [eta, hk, ↓reduceIte, sub_nonneg]
            exact boundary_diag_le_of_local_max hlam0 hlam1 hs_le UA UB hk hj₀_pos
              (st_cross k hk) hmax_lam
          · simp [eta, hk],
        le_rfl,
        fun k ↦ by by_cases hk : lam k = 0 <;> simp [eta, hk],
        zero_mul _⟩⟩
    let w : Fin N → ℝ := Pi.single j 1 - Pi.single j₀ 1
    have hw_supp : ∀ k : Fin N, lam k = 0 → w k = 0 := fun k hk0 ↦ by
      simp [w, Pi.single_eq_of_ne (show k ≠ j from fun h ↦ by linarith [h ▸ hk0]),
        Pi.single_eq_of_ne (show k ≠ j₀ from fun h ↦ by linarith [h ▸ hk0])]
    have hw1 : ∑ k : Fin N, w k = 0 := by simp [w, Finset.sum_sub_distrib]
    have hent_ev : ∀ᶠ t : ℝ in nhds 0, s ≤ shannonEntropyVec (lam + t • w) := by
      filter_upwards [(hasDerivAt_shannonEntropyVec_support hlam0 hw_supp).continuousAt.tendsto
        |>.eventually (eventually_gt_nhds (by simpa using hs_strict))] with t ht; exact ht.le
    have hlocal_t : ∀ᶠ t : ℝ in nhds 0,
        schmidtEnergyObj KA KB (lam + t • w) UA.1 UB.1 ≤
          schmidtEnergyObj KA KB (lam + (0 : ℝ) • w) UA.1 UB.1 := by
      have hline : ContinuousAt (fun t : ℝ ↦ lam + t • w) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hpull := hline.tendsto.eventually (by simpa using hmax_lam)
      filter_upwards [hpull, eventually_nonneg_line_support hlam0 hw_supp, hent_ev] with t hm hp he
      simpa using hm hp (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hlam1, hw1, mul_zero, add_zero]) he
    have hwg := hasDerivAt_eq_zero_of_isLocalMax
      (hasDerivAt_schmidtEnergyObj_lambda_support KA KB hlam0 UA UB hw_supp) hlocal_t
    simp only [w, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_zero] at hwg
    simp only [eta, hj_pos.ne', ↓reduceIte, sub_zero, zero_mul, add_zero]
    exact hwg
  · rcases lt_or_ge s (Real.log (I.card : ℝ)) with hs_lt_I | hlog_le
    · obtain ⟨nu, xi, hxi0, hst⟩ := kkt_lambda_active_on_support hlam0 hlam1 hs_eq rfl
        (Finset.card_pos.mpr ⟨j₀, hj₀⟩) hs_lt_I UA UB hmax_lam
      by_cases hbd : ∃ k : Fin N, lam k = 0
      · obtain ⟨k, hk⟩ := hbd
        have hsupp : ∀ j : Fin N, j ∉ I → lam j = 0 := fun j hj ↦
          le_antisymm (not_lt.mp (by simpa [I] using hj)) (hlam0 j)
        have hnot_const : ¬ ∀ i ∈ I, lam i = lam j₀ := fun hconst ↦ by
          have hent_eq := shannonEntropyVec_eq_log_card_of_const_on_support
            (Finset.card_pos.mpr ⟨j₀, hj₀⟩) hlam1 hsupp hconst
          linarith
        obtain ⟨i₁, hi₁, hne⟩ : ∃ i₁ ∈ I, lam i₁ ≠ lam j₀ := by
          by_contra hno; push Not at hno; exact hnot_const hno
        have hi₁_pos : 0 < lam i₁ := (Finset.mem_filter.mp hi₁).2
        obtain ⟨a₀, a₁, ha₀_pos, ha₀₁⟩ :
            ∃ a₀ a₁ : Fin N, 0 < lam a₀ ∧ lam a₀ < lam a₁ := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨i₁, j₀, hi₁_pos, hlt⟩
          · exact ⟨j₀, i₁, hj₀_pos, hgt⟩
        have ha₁_pos : 0 < lam a₁ := lt_trans ha₀_pos ha₀₁
        have hstat_diff : euclidGradLambda KA KB lam UA.1 UB.1 a₁ -
            euclidGradLambda KA KB lam UA.1 UB.1 a₀ =
            xi * (Real.log (lam a₁) - Real.log (lam a₀)) := by
          rw [hst a₁ ha₁_pos, hst a₀ ha₀_pos]; ring
        have hxi_eq0 : xi = 0 :=
          boundary_xi_zero_of_local_max hlam0 hlam1 hs_eq UA UB hk ha₀_pos ha₀₁ hxi0 hstat_diff
            (st_cross k hk) hmax_lam
        have hnu_eq : euclidGradLambda KA KB lam UA.1 UB.1 j₀ = nu := by
          simpa [hxi_eq0] using hst j₀ hj₀_pos
        let eta : Fin N → ℝ := fun j ↦
          if lam j = 0 then nu - (rotatedObs UA.1 KA j j * rotatedObs UB.1 KB j j).re else 0
        refine ⟨nu, xi, eta,
          ⟨hst_UA, hst_UB, fun j hj_pos ↦ ?_,
            fun j hj ↦ by simp only [eta, hj, ↓reduceIte]; ring,
            fun _ _ ↦ hxi_eq0, st_cross, hlam0, hlam1, hs_le,
            fun j ↦ by
              by_cases hj : lam j = 0
              · simp only [eta, hj, ↓reduceIte, sub_nonneg, ← hnu_eq]
                exact boundary_diag_le_of_local_max hlam0 hlam1 hs_le UA UB hj hj₀_pos
                  (st_cross j hj) hmax_lam
              · simp [eta, hj],
            hxi0,
            fun j ↦ by by_cases hj : lam j = 0 <;> simp [eta, hj],
            by simp [hxi_eq0]⟩⟩
        simp only [eta, hj_pos.ne', ↓reduceIte]
        exact hst j hj_pos
      · exact ⟨nu, xi, fun _ ↦ 0,
          ⟨hst_UA, hst_UB, hst,
            fun j hj ↦ absurd ⟨j, hj⟩ hbd,
            fun j hj ↦ absurd ⟨j, hj⟩ hbd,
            fun j hj ↦ absurd ⟨j, hj⟩ hbd,
            hlam0, hlam1, hs_le, fun _ ↦ le_rfl, hxi0, fun _ ↦ zero_mul _, by simp [hs_eq]⟩⟩
    · have hsupp : ∀ j : Fin N, j ∉ I → lam j = 0 := fun j hj ↦
        le_antisymm (not_lt.mp (by simpa [I] using hj)) (hlam0 j)
      obtain ⟨hI_unif, hent_eq⟩ := eq_inv_card_of_shannonEntropyVec_ge_log ⟨j₀, hj₀⟩ hlam0 hsupp
        hlam1 (by linarith)
      have hI_lt : I.card < N := by
        rcases lt_or_eq_of_le (show I.card ≤ N by simpa using Finset.card_le_univ I) with hlt | heq
        · exact hlt
        · exfalso; rw [heq] at hent_eq; linarith
      have hmax_lam' : ∀ᶠ mu : Fin N → ℝ in nhds lam,
          (∀ j : Fin N, 0 ≤ mu j) → ∑ j : Fin N, mu j = 1 →
          shannonEntropyVec lam ≤ shannonEntropyVec mu →
          schmidtEnergyObj KA KB mu UA.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1 := by
        filter_upwards [hmax_lam] with mu hmu h0 h1 he; exact hmu h0 h1 (by linarith)
      set nu : ℝ := euclidGradLambda KA KB lam UA.1 UB.1 j₀
      let eta : Fin N → ℝ := fun k ↦
        if lam k = 0 then nu - (rotatedObs UA.1 KA k k * rotatedObs UB.1 KB k k).re else 0
      refine ⟨nu, 0, eta,
        ⟨hst_UA, hst_UB, fun j hj_pos ↦ ?_,
          fun k hk ↦ by simp only [eta, hk, ↓reduceIte]; ring,
          fun _ _ ↦ rfl, st_cross, hlam0, hlam1, hs_le,
          fun k ↦ by
            by_cases hk : lam k = 0
            · simp only [eta, hk, ↓reduceIte, sub_nonneg]
              exact boundary_diag_le_of_local_max hlam0 hlam1 hs_le UA UB hk hj₀_pos
                (st_cross k hk) hmax_lam
            · simp [eta, hk],
          le_rfl,
          fun k ↦ by by_cases hk : lam k = 0 <;> simp [eta, hk],
          zero_mul _⟩⟩
      have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩
      have hge : euclidGradLambda KA KB lam UA.1 UB.1 j = nu := by
        by_cases hjj0 : j = j₀
        · rw [hjj0]
        · exact le_antisymm
            (euclidGradLambda_le_on_uniform_support_of_local_max hlam0 hlam1 UA UB rfl hI_unif
              hI_lt hmax_lam' hjI hj₀ hjj0)
            (euclidGradLambda_le_on_uniform_support_of_local_max hlam0 hlam1 UA UB rfl hI_unif
              hI_lt hmax_lam' hj₀ hjI (Ne.symm hjj0))
      simp only [eta, hj_pos.ne', ↓reduceIte, sub_zero, zero_mul, add_zero]
      exact hge

/-- **Theorem 3 (`\label{thm:manifold-opt-Jmax}`, minimization KKT necessity)**:
for Hermitian observables `K_a, K_b` and `s < Real.log N`, any local minimizer
`(lam, UA, UB)` (`0 ≤ lam j`) of `schmidtEnergyObj K_a K_b` over the feasible domain
`Δ_N ∩ {H(λ) ≥ s} × U(N) × U(N)` satisfies `KKTMinCond` for some Lagrange multipliers
`(nu, xi, eta)` (with `eta j = 0` on `0 < lam j` and `0 ≤ eta j` on `lam j = 0`). -/
theorem kkt_min_necessary {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    {s : ℝ} (hs_lt : s < Real.log N)
    {lam : Fin N → ℝ} (hlam0 : ∀ j : Fin N, 0 ≤ lam j) (hlam1 : ∑ j : Fin N, lam j = 1)
    (hs_le : s ≤ shannonEntropyVec lam)
    (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    (hmin : ∀ᶠ p : (Fin N → ℝ) × Matrix.unitaryGroup (Fin N) ℂ × Matrix.unitaryGroup (Fin N) ℂ
      in nhds (lam, UA, UB),
      (∀ j : Fin N, 0 ≤ p.1 j) → ∑ j : Fin N, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
      schmidtEnergyObj KA KB lam UA.1 UB.1 ≤ schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1) :
    ∃ (nu xi : ℝ) (eta : Fin N → ℝ), KKTMinCond KA KB s lam UA UB nu xi eta := by
  have hneg_obj : ∀ (mu : Fin N → ℝ) (U1 U2 : Matrix (Fin N) (Fin N) ℂ),
      schmidtEnergyObj (-KA) KB mu U1 U2 = -schmidtEnergyObj KA KB mu U1 U2 := fun mu U1 U2 ↦ by
    simp only [schmidtEnergyObj_def, rotatedObs_def, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.trace_neg, Complex.neg_re]
  have hmax : ∀ᶠ p : (Fin N → ℝ) × Matrix.unitaryGroup (Fin N) ℂ × Matrix.unitaryGroup (Fin N) ℂ
      in nhds (lam, UA, UB),
      (∀ j : Fin N, 0 ≤ p.1 j) → ∑ j : Fin N, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
      schmidtEnergyObj (-KA) KB p.1 p.2.1.1 p.2.2.1 ≤
        schmidtEnergyObj (-KA) KB lam UA.1 UB.1 := by
    filter_upwards [hmin] with p hp hp0 hp1 hps
    rw [hneg_obj, hneg_obj, neg_le_neg_iff]; exact hp hp0 hp1 hps
  obtain ⟨nu, xi, eta, hkkt⟩ := kkt_max_necessary hKA.neg hKB hs_lt hlam0 hlam1 hs_le UA UB hmax
  have hrot_neg : rotatedObs UA.1 (-KA) = -rotatedObs UA.1 KA := by
    simp only [rotatedObs_def, Matrix.mul_neg, Matrix.neg_mul]
  have hlin : ∀ (U G : Matrix (Fin N) (Fin N) ℂ),
      riemannianGradUnitary U (-G) = -riemannianGradUnitary U G := fun U G ↦ by
    have hsub : Uᴴ * (-G) - (Uᴴ * (-G))ᴴ = -(Uᴴ * G - (Uᴴ * G)ᴴ) := by
      simp only [Matrix.mul_neg, Matrix.conjTranspose_neg, sub_neg_eq_add, neg_sub]
      exact add_comm _ _
    rw [riemannianGradUnitary_def, skewMatrix_def, hsub, smul_neg, Matrix.mul_neg,
      riemannianGradUnitary_def, skewMatrix_def]
  refine ⟨-nu, xi, eta, ⟨?_, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, hkkt.st_zero_xi,
      fun j hj ↦ ?_, hkkt.pf_nonneg, hkkt.pf_sum, hkkt.pf_entropy,
      hkkt.df_eta, hkkt.df_xi, hkkt.cs_eta, hkkt.cs_xi⟩⟩
  · have h1 := hkkt.st_UA
    rw [show euclidGradUA (-KA) KB lam UA.1 UB.1 = -euclidGradUA KA KB lam UA.1 UB.1 by
      simp only [euclidGradUA_def, Matrix.mul_neg, smul_neg], hlin, neg_eq_zero] at h1
    exact h1
  · have h2 := hkkt.st_UB
    rw [show euclidGradUB (-KA) KB lam UA.1 UB.1 = -euclidGradUB KA KB lam UA.1 UB.1 by
      simp only [euclidGradUB_def, hrot_neg, Matrix.mul_neg, Matrix.neg_mul, smul_neg],
      hlin, neg_eq_zero] at h2
    exact h2
  · have h3 := hkkt.st_lambda j hj
    rw [show euclidGradLambda (-KA) KB lam UA.1 UB.1 j = -euclidGradLambda KA KB lam UA.1 UB.1 j by
      simp [euclidGradLambda_def, hrot_neg]; ring] at h3
    linarith
  · have h4 := hkkt.st_lambda_zero j hj
    rw [hrot_neg, Matrix.neg_apply, neg_mul, Complex.neg_re] at h4
    linarith
  · have h6 := hkkt.st_cross_zero j hj
    rw [hrot_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← neg_add,
      Matrix.neg_apply, Complex.neg_re, neg_eq_zero] at h6
    exact h6

private lemma eq_half_of_shannonEntropyVec_ge_log_two {lam' : Fin 2 → ℝ}
    (h0 : ∀ j : Fin 2, 0 ≤ lam' j) (h1 : ∑ j : Fin 2, lam' j = 1)
    (hent : Real.log 2 ≤ shannonEntropyVec lam') :
    ∀ j : Fin 2, lam' j = 1 / 2 := fun j ↦ by
  simpa using (eq_inv_card_of_shannonEntropyVec_ge_log (I := Finset.univ)
    ⟨0, Finset.mem_univ 0⟩ h0 (fun k hk ↦ absurd (Finset.mem_univ k) hk) h1
    (by simpa using hent)).1 j (Finset.mem_univ j)

private lemma schmidtEnergyObj_diag10_one_uniform {lam' : Fin 2 → ℝ}
    (hunif : ∀ j : Fin 2, lam' j = 1 / 2) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ) :
    schmidtEnergyObj (Matrix.diagonal ![1, 0]) 1 lam' UA'.1 UB'.1 = 1 / 2 := by
  have hsqrt : sqrtDiag lam' = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sqrtDiag_def, hunif]
  have hrotB : rotatedObs UB'.1 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simp only [rotatedObs_def, Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UB'.2
  have htrA : Matrix.trace (rotatedObs UA'.1 (Matrix.diagonal ![(1 : ℂ), 0])) = 1 := by
    have hu : UA'.1ᴴ * UA'.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UA'.2
    calc Matrix.trace (UA'.1 * Matrix.diagonal ![(1 : ℂ), 0] * UA'.1ᴴ)
        = Matrix.trace (UA'.1ᴴ * (UA'.1 * Matrix.diagonal ![(1 : ℂ), 0])) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (Matrix.diagonal ![(1 : ℂ), 0]) := by
            rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
      _ = 1 := by simp [Fin.sum_univ_two]
  rw [schmidtEnergyObj_def, hsqrt, hrotB]
  have hmat : (((Real.sqrt (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      rotatedObs UA'.1 (Matrix.diagonal ![(1 : ℂ), 0]) *
      (((Real.sqrt (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * 1 =
      ((1 / 2 : ℝ) : ℂ) • rotatedObs UA'.1 (Matrix.diagonal ![(1 : ℂ), 0]) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    congr 1; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hmat, Matrix.trace_smul, htrA, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- Counterexample showing that Riemannian KKT necessity fails at the boundary `s = Real.log 2`
without the strict inequality hypothesis `s < Real.log N`: for `K_A = diag(1, 0)` and `K_B = I`,
the uniform distribution `lam = (1/2, 1/2)` with `U_A = U_B = I` is both a global maximizer and a
global minimizer over `Δ_2 ∩ {H(λ) ≥ log 2}`, yet admits neither maximization (`KKTMaxCond`) nor
minimization (`KKTMinCond`) Lagrange multipliers `(ν, ξ, η)`. -/
theorem thm3_log_card_counterexample :
    let KA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let KB : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ j : Fin 2, 0 ≤ lam j) ∧ ∑ j : Fin 2, lam j = 1 ∧
    Real.log 2 ≤ shannonEntropyVec lam ∧
    (∀ (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ),
      (∀ j : Fin 2, 0 ≤ lam' j) → ∑ j : Fin 2, lam' j = 1 →
      Real.log 2 ≤ shannonEntropyVec lam' →
      schmidtEnergyObj KA KB lam' UA'.1 UB'.1 ≤ schmidtEnergyObj KA KB lam 1 1) ∧
    (∀ (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ),
      (∀ j : Fin 2, 0 ≤ lam' j) → ∑ j : Fin 2, lam' j = 1 →
      Real.log 2 ≤ shannonEntropyVec lam' →
      schmidtEnergyObj KA KB lam 1 1 ≤ schmidtEnergyObj KA KB lam' UA'.1 UB'.1) ∧
    (¬ ∃ (nu xi : ℝ) (eta : Fin 2 → ℝ), KKTMaxCond KA KB (Real.log 2) lam 1 1 nu xi eta) ∧
    (¬ ∃ (nu xi : ℝ) (eta : Fin 2 → ℝ), KKTMinCond KA KB (Real.log 2) lam 1 1 nu xi eta) := by
  dsimp only
  have hnonneg : ∀ j : Fin 2, 0 ≤ (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hsum : ∑ j : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) j = 1 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hunif : ∀ j : Fin 2, (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) j = 1 / 2 := fun j ↦ by
    fin_cases j <;> norm_num
  have hent : Real.log 2 ≤ shannonEntropyVec ![(1 / 2 : ℝ), 1 / 2] := by
    have hu : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) = fun _ : Fin 2 ↦ ((2 : ℕ) : ℝ)⁻¹ := by
      ext j; fin_cases j <;> norm_num
    rw [hu, shannonEntropyVec_uniform (Nat.succ_pos 1)]; norm_num
  have hKA : Matrix.diagonal (fun j : Fin 2 ↦ ((![(1 : ℝ), 0] j) : ℂ)) =
      Matrix.diagonal ![(1 : ℂ), 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hKB : Matrix.diagonal (fun j : Fin 2 ↦ ((![(1 : ℝ), 1] j) : ℂ)) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hgrad0 :
      euclidGradLambda (Matrix.diagonal ![(1 : ℂ), 0]) 1 ![(1 / 2 : ℝ), 1 / 2] 1 1 0 = 1 := by
    have h := euclidGradLambda_diagonal_eye ![(1 : ℝ), 0] ![(1 : ℝ), 1]
      ![(1 / 2 : ℝ), 1 / 2] (by norm_num : (0 : ℝ) < (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) 0)
    rw [hKA, hKB] at h; simpa using h
  have hgrad1 :
      euclidGradLambda (Matrix.diagonal ![(1 : ℂ), 0]) 1 ![(1 / 2 : ℝ), 1 / 2] 1 1 1 = 0 := by
    have h := euclidGradLambda_diagonal_eye ![(1 : ℝ), 0] ![(1 : ℝ), 1]
      ![(1 / 2 : ℝ), 1 / 2] (by norm_num : (0 : ℝ) < (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) 1)
    rw [hKA, hKB] at h; simpa using h
  have hval_eq : ∀ (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ),
      (∀ j : Fin 2, 0 ≤ lam' j) → ∑ j : Fin 2, lam' j = 1 → Real.log 2 ≤ shannonEntropyVec lam' →
      schmidtEnergyObj (Matrix.diagonal ![(1 : ℂ), 0]) 1 lam' UA'.1 UB'.1 =
        schmidtEnergyObj (Matrix.diagonal ![(1 : ℂ), 0]) 1 ![(1 / 2 : ℝ), 1 / 2] 1 1 := by
    intro lam' UA' UB' h0' h1' hent'
    have hobj1 := schmidtEnergyObj_diag10_one_uniform hunif 1 1
    simp only [Submonoid.coe_one] at hobj1
    rw [schmidtEnergyObj_diag10_one_uniform
      (eq_half_of_shannonEntropyVec_ge_log_two h0' h1' hent') UA' UB', hobj1]
  have hcs_zero : ∀ eta : Fin 2 → ℝ,
      (∀ j : Fin 2, eta j * (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) j = 0) →
      eta 0 = 0 ∧ eta 1 = 0 := fun eta hcs ↦
    ⟨by have h := hcs 0; simp only [Matrix.cons_val_zero] at h; linarith,
     by have h := hcs 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h; linarith⟩
  refine ⟨hnonneg, hsum, hent,
    fun lam' UA' UB' h0' h1' hent' ↦ (hval_eq lam' UA' UB' h0' h1' hent').le,
    fun lam' UA' UB' h0' h1' hent' ↦ (hval_eq lam' UA' UB' h0' h1' hent').ge, ?_, ?_⟩
  · rintro ⟨nu, xi, eta, hkkt⟩
    obtain ⟨heta0, heta1⟩ := hcs_zero eta hkkt.cs_eta
    have hst0 := hkkt.st_lambda 0 (by norm_num); have hst1 := hkkt.st_lambda 1 (by norm_num)
    simp only [Submonoid.coe_one] at hst0 hst1; rw [hgrad0] at hst0; rw [hgrad1] at hst1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, heta0, heta1, sub_zero] at hst0 hst1
    linarith
  · rintro ⟨nu, xi, eta, hkkt⟩
    obtain ⟨heta0, heta1⟩ := hcs_zero eta hkkt.cs_eta
    have hst0 := hkkt.st_lambda 0 (by norm_num); have hst1 := hkkt.st_lambda 1 (by norm_num)
    simp only [Submonoid.coe_one] at hst0 hst1; rw [hgrad0] at hst0; rw [hgrad1] at hst1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, heta0, heta1, add_zero] at hst0 hst1
    linarith

private lemma shannonEntropyVec_two_thirds_bounds :
    0 < shannonEntropyVec ![(2 / 3 : ℝ), 1 / 3] ∧
      shannonEntropyVec ![(2 / 3 : ℝ), 1 / 3] < Real.log 2 := by
  refine ⟨?_, ?_⟩
  · simp only [shannonEntropyVec_def, Fin.sum_univ_two, Real.negMulLog_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hlog1 : Real.log (2 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hlog2 : Real.log (1 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    nlinarith
  · by_contra hle
    have h0 : ∀ j : Fin 2, 0 ≤ (![(2 / 3 : ℝ), 1 / 3] : Fin 2 → ℝ) j := fun j ↦ by
      fin_cases j <;> norm_num
    have h1 : ∑ j : Fin 2, (![(2 / 3 : ℝ), 1 / 3] : Fin 2 → ℝ) j = 1 := by
      simp [Fin.sum_univ_two]; norm_num
    have heq := eq_half_of_shannonEntropyVec_ge_log_two h0 h1 (not_lt.mp hle) 0
    norm_num at heq

private lemma schmidtEnergyObj_diag21_one_eq {mu : Fin 2 → ℝ}
    (hmu0 : ∀ j : Fin 2, 0 ≤ mu j) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ v : ℝ, 1 ≤ v ∧ v ≤ 2 ∧
      schmidtEnergyObj (Matrix.diagonal ![(2 : ℂ), 1]) 1 mu UA'.1 UB'.1 =
        3 * mu 1 + (mu 0 - mu 1) * v := by
  have hmul (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hrotB : rotatedObs UB'.1 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simp only [rotatedObs_def, Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UB'.2
  have hrow0 : Complex.normSq (UA'.1 0 0) + Complex.normSq (UA'.1 0 1) = 1 := by
    have hu : UA'.1 * UA'.1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UA'.2
    have h00 := congr_arg Complex.re (congr_fun (congr_fun hu 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hmul,
      Matrix.one_apply_eq, Complex.add_re, Complex.ofReal_re, Complex.one_re] at h00
    exact h00
  let v : ℝ := (rotatedObs UA'.1 (Matrix.diagonal ![(2 : ℂ), 1]) 0 0).re
  have hv_eq : v = 2 * Complex.normSq (UA'.1 0 0) + Complex.normSq (UA'.1 0 1) := by
    have h00 : rotatedObs UA'.1 (Matrix.diagonal ![(2 : ℂ), 1]) 0 0 =
        (2 : ℂ) * (UA'.1 0 0 * star (UA'.1 0 0)) + UA'.1 0 1 * star (UA'.1 0 1) := by
      simp only [rotatedObs_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false, mul_zero,
        add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    dsimp only [v]; rw [h00, hmul, hmul]; simp
  have hv1 : 1 ≤ v := by linarith [Complex.normSq_nonneg (UA'.1 0 0)]
  have hv2 : v ≤ 2 := by linarith [Complex.normSq_nonneg (UA'.1 0 1)]
  have htr : Matrix.trace (rotatedObs UA'.1 (Matrix.diagonal ![(2 : ℂ), 1])) = 3 := by
    have hu' : UA'.1ᴴ * UA'.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UA'.2
    calc Matrix.trace (UA'.1 * Matrix.diagonal ![(2 : ℂ), 1] * UA'.1ᴴ)
        = Matrix.trace ((UA'.1 * Matrix.diagonal ![(2 : ℂ), 1]) * UA'.1ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (UA'.1ᴴ * (UA'.1 * Matrix.diagonal ![(2 : ℂ), 1])) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((UA'.1ᴴ * UA'.1) * Matrix.diagonal ![(2 : ℂ), 1]) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Matrix.diagonal ![(2 : ℂ), 1]) := by rw [hu', Matrix.one_mul]
      _ = 3 := by simp [Fin.sum_univ_two]; norm_num
  have hv_other : (rotatedObs UA'.1 (Matrix.diagonal ![(2 : ℂ), 1]) 1 1).re = 3 - v := by
    have htr_re := congr_arg Complex.re htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re] at htr_re
    change v + (rotatedObs UA'.1 (Matrix.diagonal ![(2 : ℂ), 1]) 1 1).re = (3 : ℂ).re at htr_re
    norm_num at htr_re; linarith
  refine ⟨v, hv1, hv2, ?_⟩
  rw [schmidtEnergyObj_def, hrotB, Matrix.mul_one]
  have hterm (j : Fin 2) :
      ((Real.sqrt (mu j) : ℂ) * rotatedObs UA'.1 (Matrix.diagonal ![(2 : ℂ), 1]) j j *
          (Real.sqrt (mu j) : ℂ)).re =
        mu j * (rotatedObs UA'.1 (Matrix.diagonal ![(2 : ℂ), 1]) j j).re := by
    have hsq : (Real.sqrt (mu j) : ℂ) * (Real.sqrt (mu j) : ℂ) = (mu j : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hmu0 j)
    rw [mul_assoc, mul_comm (rotatedObs UA'.1 _ j j), ← mul_assoc, hsq, Complex.re_ofReal_mul]
  simp only [sqrtDiag_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, Complex.add_re]
  rw [hterm 0, hterm 1]
  change mu 0 * v + mu 1 * (rotatedObs UA'.1 (Matrix.diagonal ![(2 : ℂ), 1]) 1 1).re =
    3 * mu 1 + (mu 0 - mu 1) * v
  rw [hv_other]; ring

private lemma diag21_one_unitary_stationarity (lam : Fin 2 → ℝ) :
    (Matrix.diagonal ![(2 : ℂ), 1]).IsHermitian ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ∧
      riemannianGradUnitary (1 : Matrix.unitaryGroup (Fin 2) ℂ).1
        (euclidGradUA (Matrix.diagonal ![(2 : ℂ), 1]) 1 lam 1 1) = 0 ∧
      riemannianGradUnitary (1 : Matrix.unitaryGroup (Fin 2) ℂ).1
        (euclidGradUB (Matrix.diagonal ![(2 : ℂ), 1]) 1 lam 1 1) = 0 := by
  have hKA : (Matrix.diagonal ![(2 : ℂ), 1]).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun j ↦ by fin_cases j <;> simp)
  have hKB : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := Matrix.isHermitian_one
  have hcommA :
      (sqrtDiag lam * rotatedObs (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 * sqrtDiag lam) *
          rotatedObs (1 : Matrix.unitaryGroup (Fin 2) ℂ).1 (Matrix.diagonal ![(2 : ℂ), 1]) =
        rotatedObs (1 : Matrix.unitaryGroup (Fin 2) ℂ).1 (Matrix.diagonal ![(2 : ℂ), 1]) *
          (sqrtDiag lam * rotatedObs (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 * sqrtDiag lam) := by
    simp only [Submonoid.coe_one, rotatedObs_def, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, sqrtDiag_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; ring
  have hcommB :
      (sqrtDiag lam * rotatedObs (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (Matrix.diagonal ![(2 : ℂ), 1]) * sqrtDiag lam) *
          rotatedObs (1 : Matrix.unitaryGroup (Fin 2) ℂ).1 1 =
        rotatedObs (1 : Matrix.unitaryGroup (Fin 2) ℂ).1 1 *
          (sqrtDiag lam * rotatedObs (1 : Matrix (Fin 2) (Fin 2) ℂ)
            (Matrix.diagonal ![(2 : ℂ), 1]) * sqrtDiag lam) := by
    simp [rotatedObs_def]
  exact ⟨hKA, hKB, (riemannianGradUA_eq_zero_iff_comm hKA hKB lam 1 1).mpr hcommA,
    (riemannianGradUB_eq_zero_iff_comm hKA hKB lam 1 1).mpr hcommB⟩

private lemma diag21_one_KA_eq :
    (Matrix.diagonal fun j : Fin 2 ↦ ((![(2 : ℝ), 1] j) : ℂ)) =
      Matrix.diagonal ![(2 : ℂ), 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diag21_one_KB_eq :
    (Matrix.diagonal fun j : Fin 2 ↦ ((![(1 : ℝ), 1] j) : ℂ)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diag21_one_euclidGradLambda {lam : Fin 2 → ℝ} {j : Fin 2} (hj : 0 < lam j) :
    euclidGradLambda (Matrix.diagonal ![(2 : ℂ), 1]) 1 lam 1 1 j = (![2, 1] : Fin 2 → ℝ) j := by
  have hg := euclidGradLambda_diagonal_eye ![2, 1] ![1, 1] lam hj
  rw [diag21_one_KA_eq, diag21_one_KB_eq] at hg
  fin_cases j <;> simpa using hg

private lemma diag21_one_eval_eye {lam : Fin 2 → ℝ} (hlam0 : ∀ j : Fin 2, 0 ≤ lam j) :
    schmidtEnergyObj (Matrix.diagonal ![(2 : ℂ), 1]) 1 lam 1 1 = 2 * lam 0 + lam 1 := by
  have hsch := schmidtEnergyObj_diagonal_eye ![2, 1] ![1, 1] lam hlam0
  rw [diag21_one_KA_eq, diag21_one_KB_eq] at hsch
  simpa [Fin.sum_univ_two] using hsch

private lemma diag21_one_swap_bound {s : ℝ} {lam : Fin 2 → ℝ}
    (hsimp : ∀ mu : Fin 2 → ℝ, (∀ j : Fin 2, 0 ≤ mu j) → ∑ j : Fin 2, mu j = 1 →
      s ≤ shannonEntropyVec mu → 2 * mu 0 + mu 1 ≤ 2 * lam 0 + lam 1)
    {lam' : Fin 2 → ℝ} (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ)
    (h0' : ∀ j : Fin 2, 0 ≤ lam' j) (h1' : ∑ j : Fin 2, lam' j = 1)
    (hent' : s ≤ shannonEntropyVec lam') (hlam0 : ∀ j : Fin 2, 0 ≤ lam j) :
    schmidtEnergyObj (Matrix.diagonal ![(2 : ℂ), 1]) 1 lam' UA'.1 UB'.1 ≤
      schmidtEnergyObj (Matrix.diagonal ![(2 : ℂ), 1]) 1 lam 1 1 := by
  obtain ⟨v, hv1, hv2, hobj⟩ := schmidtEnergyObj_diag21_one_eq h0' UA' UB'
  rw [hobj, diag21_one_eval_eye hlam0]
  rcases le_total (lam' 1) (lam' 0) with hle | hle
  · linarith [hsimp lam' h0' h1' hent',
      show 3 * lam' 1 + (lam' 0 - lam' 1) * v ≤ 2 * lam' 0 + lam' 1 by nlinarith]
  · let lamSwap : Fin 2 → ℝ := ![lam' 1, lam' 0]
    have hs := hsimp lamSwap (fun j ↦ by fin_cases j <;> simp [lamSwap, h0' 0, h0' 1])
      (by simpa [lamSwap, Fin.sum_univ_two, add_comm] using h1')
      (by simpa [lamSwap, shannonEntropyVec_def, Fin.sum_univ_two, add_comm] using hent')
    simp only [lamSwap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs
    linarith [show 3 * lam' 1 + (lam' 0 - lam' 1) * v ≤ 2 * lam' 1 + lam' 0 by nlinarith]

private lemma diag21_one_range_bounds {lam' : Fin 2 → ℝ} (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ)
    (h0' : ∀ j : Fin 2, 0 ≤ lam' j) (h1' : ∑ j : Fin 2, lam' j = 1) :
    1 ≤ schmidtEnergyObj (Matrix.diagonal ![(2 : ℂ), 1]) 1 lam' UA'.1 UB'.1 ∧
      schmidtEnergyObj (Matrix.diagonal ![(2 : ℂ), 1]) 1 lam' UA'.1 UB'.1 ≤ 2 := by
  obtain ⟨v, hv1, hv2, hobj⟩ := schmidtEnergyObj_diag21_one_eq h0' UA' UB'
  rw [hobj]
  simp only [Fin.sum_univ_two] at h1'
  have h00 := h0' 0; have h01 := h0' 1
  exact ⟨by nlinarith, by nlinarith⟩

/-- Non-degenerate active-entropy `N = 2` witness for `KKTMaxCond`: `0 < s < Real.log 2`,
`0 < lam j`, `s = shannonEntropyVec lam`, and `0 < xi`, satisfying both `KKTMaxCond` and
local and global optimality over `(Δ_2 ∩ {H(λ) ≥ s}) × U(2) × U(2)`. -/
theorem exists_kktMaxCond_witness :
    ∃ (KA KB : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) (lam : Fin 2 → ℝ)
      (UA UB : Matrix.unitaryGroup (Fin 2) ℂ) (nu xi : ℝ) (eta : Fin 2 → ℝ),
      KA.IsHermitian ∧ KB.IsHermitian ∧ 0 < s ∧ s < Real.log 2 ∧
      (∀ j : Fin 2, 0 < lam j) ∧ ∑ j : Fin 2, lam j = 1 ∧
      s = shannonEntropyVec lam ∧ 0 < xi ∧
      KKTMaxCond KA KB s lam UA UB nu xi eta ∧
      (∀ (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ),
        (∀ j : Fin 2, 0 ≤ lam' j) → ∑ j : Fin 2, lam' j = 1 → s ≤ shannonEntropyVec lam' →
        schmidtEnergyObj KA KB lam' UA'.1 UB'.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) ∧
      (∀ᶠ p : (Fin 2 → ℝ) × Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
        in nhds (lam, UA, UB),
        (∀ j : Fin 2, 0 ≤ p.1 j) → ∑ j : Fin 2, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
        schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) := by
  let KA := Matrix.diagonal ![(2 : ℂ), 1]; let KB : Matrix (Fin 2) (Fin 2) ℂ := 1
  let lam : Fin 2 → ℝ := ![2 / 3, 1 / 3]; let s : ℝ := shannonEntropyVec lam
  let xi : ℝ := (Real.log 2)⁻¹; let nu : ℝ := 1 - xi * (1 + Real.log (1 / 3))
  have hs_bounds := shannonEntropyVec_two_thirds_bounds
  have hlam_pos : ∀ j : Fin 2, 0 < lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hlam1 : ∑ j : Fin 2, lam j = 1 := by simp [lam, Fin.sum_univ_two]; norm_num
  have hxi_pos : 0 < xi := inv_pos.mpr (Real.log_pos (by norm_num))
  obtain ⟨hKA, hKB, hstA, hstB⟩ := diag21_one_unitary_stationarity lam
  have hstat : ∀ j : Fin 2, (![2, 1] : Fin 2 → ℝ) j =
      nu - (0 : ℝ) + xi * (if 0 < lam j then 1 + Real.log (lam j) else 0) := fun j ↦ by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hdiff : Real.log (2 / 3 : ℝ) - Real.log (1 / 3 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hite : ∀ i : Fin 2, (if 0 < lam i then 1 + Real.log (lam i) else 0) =
        1 + Real.log (lam i) := fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hlam_pos i) h
    rw [hite]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [lam, sub_zero, Matrix.cons_val_zero]; dsimp only [nu, xi]
      rw [show Real.log (2 / 3 : ℝ) = Real.log (1 / 3 : ℝ) + Real.log 2 by linarith [hdiff]]
      field_simp [hlog2_ne]; ring
    · simp only [lam, sub_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [nu, xi]; ring
  have hkkt : KKTMaxCond KA KB s lam 1 1 nu xi (fun _ ↦ 0) :=
    ⟨hstA, hstB, fun j hj ↦ by
      simpa [KA, KB, Submonoid.coe_one, hj] using
        (diag21_one_euclidGradLambda (hlam_pos j)).trans (hstat j),
      fun j hj ↦ absurd hj (hlam_pos j).ne', fun j hj ↦ absurd hj (hlam_pos j).ne',
      fun j hj ↦ absurd hj (hlam_pos j).ne', fun j ↦ (hlam_pos j).le, hlam1, le_rfl,
      fun _ ↦ le_rfl, hxi_pos.le, fun _ ↦ zero_mul _, by simp [s]⟩
  have hglob (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ)
      (h0' : ∀ j : Fin 2, 0 ≤ lam' j) (h1' : ∑ j : Fin 2, lam' j = 1)
      (hent' : s ≤ shannonEntropyVec lam') :=
    diag21_one_swap_bound (fun mu hmu0 hmu1 hmu_ent ↦ by
      simpa [Fin.sum_univ_two] using kkt_simplex_max_sufficient ![2, 1] lam s nu xi (fun _ ↦ 0)
        hstat (fun j hj ↦ absurd hj (hlam_pos j).ne') (fun j ↦ (hlam_pos j).le) hlam1
        (fun _ ↦ le_rfl) hxi_pos.le (fun _ ↦ zero_mul _) (by simp [s]) hmu0 hmu1 hmu_ent)
      UA' UB' h0' h1' hent' (fun j ↦ (hlam_pos j).le)
  exact ⟨KA, KB, s, lam, 1, 1, nu, xi, fun _ ↦ 0, hKA, hKB, hs_bounds.1, hs_bounds.2,
    hlam_pos, hlam1, rfl, hxi_pos, hkkt, by simpa only [Submonoid.coe_one] using hglob,
    Filter.Eventually.of_forall fun p hp0 hp1 hpent ↦ by
      simpa only [Submonoid.coe_one] using hglob p.1 p.2.1 p.2.2 hp0 hp1 hpent⟩

/-- Non-degenerate active-entropy `N = 2` witness for `KKTMinCond`: `0 < s < Real.log 2`,
`0 < lam j`, `s = shannonEntropyVec lam`, and `0 < xi`, satisfying both `KKTMinCond` and
local and global optimality over `(Δ_2 ∩ {H(λ) ≥ s}) × U(2) × U(2)`. -/
theorem exists_kktMinCond_witness :
    ∃ (KA KB : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) (lam : Fin 2 → ℝ)
      (UA UB : Matrix.unitaryGroup (Fin 2) ℂ) (nu xi : ℝ) (eta : Fin 2 → ℝ),
      KA.IsHermitian ∧ KB.IsHermitian ∧ 0 < s ∧ s < Real.log 2 ∧
      (∀ j : Fin 2, 0 < lam j) ∧ ∑ j : Fin 2, lam j = 1 ∧
      s = shannonEntropyVec lam ∧ 0 < xi ∧
      KKTMinCond KA KB s lam UA UB nu xi eta ∧
      (∀ (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ),
        (∀ j : Fin 2, 0 ≤ lam' j) → ∑ j : Fin 2, lam' j = 1 → s ≤ shannonEntropyVec lam' →
        schmidtEnergyObj KA KB lam UA.1 UB.1 ≤ schmidtEnergyObj KA KB lam' UA'.1 UB'.1) ∧
      (∀ᶠ p : (Fin 2 → ℝ) × Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
        in nhds (lam, UA, UB),
        (∀ j : Fin 2, 0 ≤ p.1 j) → ∑ j : Fin 2, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
        schmidtEnergyObj KA KB lam UA.1 UB.1 ≤ schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1) := by
  let KA := Matrix.diagonal ![(2 : ℂ), 1]; let KB : Matrix (Fin 2) (Fin 2) ℂ := 1
  let lam : Fin 2 → ℝ := ![1 / 3, 2 / 3]; let s : ℝ := shannonEntropyVec lam
  let xi : ℝ := (Real.log 2)⁻¹; let nu : ℝ := 1 + xi * (1 + Real.log (2 / 3))
  have hs_swap : s = shannonEntropyVec ![(2 / 3 : ℝ), 1 / 3] := by
    simp only [s, lam, shannonEntropyVec_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hs_bounds : 0 < s ∧ s < Real.log 2 := by
    simpa only [hs_swap] using shannonEntropyVec_two_thirds_bounds
  have hlam_pos : ∀ j : Fin 2, 0 < lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hlam1 : ∑ j : Fin 2, lam j = 1 := by simp [lam, Fin.sum_univ_two]; norm_num
  have hxi_pos : 0 < xi := inv_pos.mpr (Real.log_pos (by norm_num))
  obtain ⟨hKA, hKB, hstA, hstB⟩ := diag21_one_unitary_stationarity lam
  have hstat : ∀ j : Fin 2, (![2, 1] : Fin 2 → ℝ) j =
      nu + (0 : ℝ) - xi * (if 0 < lam j then 1 + Real.log (lam j) else 0) := fun j ↦ by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hdiff : Real.log (2 / 3 : ℝ) - Real.log (1 / 3 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hite : ∀ i : Fin 2, (if 0 < lam i then 1 + Real.log (lam i) else 0) =
        1 + Real.log (lam i) := fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hlam_pos i) h
    rw [hite]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [lam, add_zero, Matrix.cons_val_zero]; dsimp only [nu, xi]
      rw [show Real.log (1 / 3 : ℝ) = Real.log (2 / 3 : ℝ) - Real.log 2 by linarith [hdiff]]
      field_simp [hlog2_ne]; ring
    · simp only [lam, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [nu, xi]; ring
  have hkkt : KKTMinCond KA KB s lam 1 1 nu xi (fun _ ↦ 0) :=
    ⟨hstA, hstB, fun j hj ↦ by
      simpa [KA, KB, Submonoid.coe_one, hj] using
        (diag21_one_euclidGradLambda (hlam_pos j)).trans (hstat j),
      fun j hj ↦ absurd hj (hlam_pos j).ne', fun j hj ↦ absurd hj (hlam_pos j).ne',
      fun j hj ↦ absurd hj (hlam_pos j).ne', fun j ↦ (hlam_pos j).le, hlam1, le_rfl,
      fun _ ↦ le_rfl, hxi_pos.le, fun _ ↦ zero_mul _, by simp [s]⟩
  have hglob (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ)
      (h0' : ∀ j : Fin 2, 0 ≤ lam' j) (h1' : ∑ j : Fin 2, lam' j = 1)
      (hent' : s ≤ shannonEntropyVec lam') :
      schmidtEnergyObj KA KB lam 1 1 ≤ schmidtEnergyObj KA KB lam' UA'.1 UB'.1 := by
    have hsimp : ∀ mu : Fin 2 → ℝ, (∀ j : Fin 2, 0 ≤ mu j) → ∑ j : Fin 2, mu j = 1 →
        s ≤ shannonEntropyVec mu → 2 * lam 0 + lam 1 ≤ 2 * mu 0 + mu 1 := fun mu hm0 hm1 hme ↦ by
      simpa [Fin.sum_univ_two] using kkt_simplex_min_sufficient ![2, 1] lam s nu xi (fun _ ↦ 0)
        hstat (fun j hj ↦ absurd hj (hlam_pos j).ne') (fun j ↦ (hlam_pos j).le) hlam1
        (fun _ ↦ le_rfl) hxi_pos.le (fun _ ↦ zero_mul _) (by simp [s]) hm0 hm1 hme
    obtain ⟨v, hv1, hv2, hobj⟩ := schmidtEnergyObj_diag21_one_eq h0' UA' UB'
    rw [hobj, diag21_one_eval_eye (fun j ↦ (hlam_pos j).le)]
    rcases le_total (lam' 0) (lam' 1) with hle | hle
    · linarith [hsimp lam' h0' h1' hent',
        show 2 * lam' 0 + lam' 1 ≤ 3 * lam' 1 + (lam' 0 - lam' 1) * v by nlinarith]
    · let lamSwap : Fin 2 → ℝ := ![lam' 1, lam' 0]
      have hs := hsimp lamSwap (fun j ↦ by fin_cases j <;> simp [lamSwap, h0' 0, h0' 1])
        (by simpa [lamSwap, Fin.sum_univ_two, add_comm] using h1')
        (by simpa [lamSwap, shannonEntropyVec_def, Fin.sum_univ_two, add_comm] using hent')
      simp only [lamSwap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs
      linarith [show 2 * lam' 1 + lam' 0 ≤ 3 * lam' 1 + (lam' 0 - lam' 1) * v by nlinarith]
  exact ⟨KA, KB, s, lam, 1, 1, nu, xi, fun _ ↦ 0, hKA, hKB, hs_bounds.1, hs_bounds.2,
    hlam_pos, hlam1, rfl, hxi_pos, hkkt, by simpa only [Submonoid.coe_one] using hglob,
    Filter.Eventually.of_forall fun p hp0 hp1 hpent ↦ by
      simpa only [Submonoid.coe_one] using hglob p.1 p.2.1 p.2.2 hp0 hp1 hpent⟩

/-- Non-degenerate boundary `N = 2` witness for `KKTMaxCond`: `KA = diag(2, 1)`, `KB = 1`,
`s = 0`, `lam = (1, 0)`, `UA = UB = 1`, `nu = 2`, `xi = 0`, `eta = (0, 1)`, satisfying
`lam 1 = 0 ∧ 0 < eta 1`, `KKTMaxCond`, and local/global optimality over
`(Δ_2 ∩ {H(λ) ≥ 0}) × U(2) × U(2)`. -/
theorem exists_kktMaxCond_boundary_witness :
    ∃ (KA KB : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) (lam : Fin 2 → ℝ)
      (UA UB : Matrix.unitaryGroup (Fin 2) ℂ) (nu xi : ℝ) (eta : Fin 2 → ℝ),
      KA.IsHermitian ∧ KB.IsHermitian ∧ 0 ≤ s ∧ s < Real.log 2 ∧
      (∀ j : Fin 2, 0 ≤ lam j) ∧ ∑ j : Fin 2, lam j = 1 ∧
      s ≤ shannonEntropyVec lam ∧ lam 1 = 0 ∧ 0 < eta 1 ∧
      KKTMaxCond KA KB s lam UA UB nu xi eta ∧
      (∀ (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ),
        (∀ j : Fin 2, 0 ≤ lam' j) → ∑ j : Fin 2, lam' j = 1 → s ≤ shannonEntropyVec lam' →
        schmidtEnergyObj KA KB lam' UA'.1 UB'.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) ∧
      (∀ᶠ p : (Fin 2 → ℝ) × Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
        in nhds (lam, UA, UB),
        (∀ j : Fin 2, 0 ≤ p.1 j) → ∑ j : Fin 2, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
        schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) := by
  let KA := Matrix.diagonal ![(2 : ℂ), 1]; let KB : Matrix (Fin 2) (Fin 2) ℂ := 1
  let lam : Fin 2 → ℝ := ![1, 0]; let eta : Fin 2 → ℝ := ![0, 1]
  have hlam0 : ∀ j : Fin 2, 0 ≤ lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hlam1 : ∑ j : Fin 2, lam j = 1 := by simp [lam, Fin.sum_univ_two]
  have hent : 0 ≤ shannonEntropyVec lam := by simp [lam, shannonEntropyVec_def, Fin.sum_univ_two]
  obtain ⟨hKA, hKB, hstA, hstB⟩ := diag21_one_unitary_stationarity lam
  have hkkt : KKTMaxCond KA KB 0 lam 1 1 2 0 eta := by
    refine ⟨hstA, hstB, fun j hj ↦ ?_, fun j hj ↦ ?_, fun _ _ ↦ rfl, fun j hj ↦ ?_,
      hlam0, hlam1, hent, fun j ↦ by fin_cases j <;> norm_num [eta], le_rfl,
      fun j ↦ by fin_cases j <;> simp [lam, eta], zero_mul _⟩
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [KA, KB, Submonoid.coe_one]
        rw [diag21_one_euclidGradLambda (by simp [lam])]
        simp [lam, eta, Matrix.cons_val_zero]
      · simp [lam] at hj
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simp [lam] at hj
      · simp [KA, KB, eta, rotatedObs_def]; norm_num
    · fin_cases j
      · simp [lam] at hj
      · simp [KA, KB, lam, rotatedObs_def, sqrtDiag_def]
  have hglob (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ)
      (h0' : ∀ j : Fin 2, 0 ≤ lam' j) (h1' : ∑ j : Fin 2, lam' j = 1)
      (_ : 0 ≤ shannonEntropyVec lam') :
      schmidtEnergyObj KA KB lam' UA'.1 UB'.1 ≤ schmidtEnergyObj KA KB lam 1 1 := by
    rw [diag21_one_eval_eye hlam0]
    simpa [lam] using (diag21_one_range_bounds UA' UB' h0' h1').2
  exact ⟨KA, KB, 0, lam, 1, 1, 2, 0, eta, hKA, hKB, le_rfl, Real.log_pos (by norm_num),
    hlam0, hlam1, hent, rfl, zero_lt_one, hkkt, by simpa only [Submonoid.coe_one] using hglob,
    Filter.Eventually.of_forall fun p hp0 hp1 hpent ↦ by
      simpa only [Submonoid.coe_one] using hglob p.1 p.2.1 p.2.2 hp0 hp1 hpent⟩

/-- Non-degenerate boundary `N = 2` witness for `KKTMinCond`: `KA = diag(2, 1)`, `KB = 1`,
`s = 0`, `lam = (0, 1)`, `UA = UB = 1`, `nu = 1`, `xi = 0`, `eta = (1, 0)`, satisfying
`lam 0 = 0 ∧ 0 < eta 0`, `KKTMinCond`, and local/global optimality over
`(Δ_2 ∩ {H(λ) ≥ 0}) × U(2) × U(2)`. -/
theorem exists_kktMinCond_boundary_witness :
    ∃ (KA KB : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) (lam : Fin 2 → ℝ)
      (UA UB : Matrix.unitaryGroup (Fin 2) ℂ) (nu xi : ℝ) (eta : Fin 2 → ℝ),
      KA.IsHermitian ∧ KB.IsHermitian ∧ 0 ≤ s ∧ s < Real.log 2 ∧
      (∀ j : Fin 2, 0 ≤ lam j) ∧ ∑ j : Fin 2, lam j = 1 ∧
      s ≤ shannonEntropyVec lam ∧ lam 0 = 0 ∧ 0 < eta 0 ∧
      KKTMinCond KA KB s lam UA UB nu xi eta ∧
      (∀ (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ),
        (∀ j : Fin 2, 0 ≤ lam' j) → ∑ j : Fin 2, lam' j = 1 → s ≤ shannonEntropyVec lam' →
        schmidtEnergyObj KA KB lam UA.1 UB.1 ≤ schmidtEnergyObj KA KB lam' UA'.1 UB'.1) ∧
      (∀ᶠ p : (Fin 2 → ℝ) × Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
        in nhds (lam, UA, UB),
        (∀ j : Fin 2, 0 ≤ p.1 j) → ∑ j : Fin 2, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
        schmidtEnergyObj KA KB lam UA.1 UB.1 ≤ schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1) := by
  let KA := Matrix.diagonal ![(2 : ℂ), 1]; let KB : Matrix (Fin 2) (Fin 2) ℂ := 1
  let lam : Fin 2 → ℝ := ![0, 1]; let eta : Fin 2 → ℝ := ![1, 0]
  have hlam0 : ∀ j : Fin 2, 0 ≤ lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hlam1 : ∑ j : Fin 2, lam j = 1 := by simp [lam, Fin.sum_univ_two]
  have hent : 0 ≤ shannonEntropyVec lam := by simp [lam, shannonEntropyVec_def, Fin.sum_univ_two]
  obtain ⟨hKA, hKB, hstA, hstB⟩ := diag21_one_unitary_stationarity lam
  have hkkt : KKTMinCond KA KB 0 lam 1 1 1 0 eta := by
    refine ⟨hstA, hstB, fun j hj ↦ ?_, fun j hj ↦ ?_, fun _ _ ↦ rfl, fun j hj ↦ ?_,
      hlam0, hlam1, hent, fun j ↦ by fin_cases j <;> norm_num [eta], le_rfl,
      fun j ↦ by fin_cases j <;> simp [lam, eta], zero_mul _⟩
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simp [lam] at hj
      · simp only [KA, KB, Submonoid.coe_one]
        rw [diag21_one_euclidGradLambda (by simp [lam])]
        simp [lam, eta, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · fin_cases j
      · simp [KA, KB, eta, rotatedObs_def]; norm_num
      · simp [lam] at hj
    · fin_cases j
      · simp [KA, KB, lam, rotatedObs_def, sqrtDiag_def]
      · simp [lam] at hj
  have hglob (lam' : Fin 2 → ℝ) (UA' UB' : Matrix.unitaryGroup (Fin 2) ℂ)
      (h0' : ∀ j : Fin 2, 0 ≤ lam' j) (h1' : ∑ j : Fin 2, lam' j = 1)
      (_ : 0 ≤ shannonEntropyVec lam') :
      schmidtEnergyObj KA KB lam 1 1 ≤ schmidtEnergyObj KA KB lam' UA'.1 UB'.1 := by
    rw [diag21_one_eval_eye hlam0]
    simpa [lam] using (diag21_one_range_bounds UA' UB' h0' h1').1
  exact ⟨KA, KB, 0, lam, 1, 1, 1, 0, eta, hKA, hKB, le_rfl, Real.log_pos (by norm_num),
    hlam0, hlam1, hent, rfl, zero_lt_one, hkkt, by simpa only [Submonoid.coe_one] using hglob,
    Filter.Eventually.of_forall fun p hp0 hp1 hpent ↦ by
      simpa only [Submonoid.coe_one] using hglob p.1 p.2.1 p.2.2 hp0 hp1 hpent⟩

/-- Non-degenerate joint-hypothesis witness for `kkt_max_necessary` on `Fin 2`. -/
theorem exists_kkt_max_necessary_witness :
    ∃ (KA KB : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) (lam : Fin 2 → ℝ)
      (UA UB : Matrix.unitaryGroup (Fin 2) ℂ),
      KA.IsHermitian ∧ KB.IsHermitian ∧ 0 < s ∧ s < Real.log 2 ∧
      (∀ j : Fin 2, 0 < lam j) ∧ ∑ j : Fin 2, lam j = 1 ∧ s ≤ shannonEntropyVec lam ∧
      (∀ᶠ p : (Fin 2 → ℝ) × Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
        in nhds (lam, UA, UB),
        (∀ j : Fin 2, 0 ≤ p.1 j) → ∑ j : Fin 2, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
        schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) ∧
      (∃ (nu xi : ℝ) (eta : Fin 2 → ℝ), KKTMaxCond KA KB s lam UA UB nu xi eta) := by
  obtain ⟨KA, KB, s, lam, UA, UB, _, _, _, hKA, hKB, hs_pos, hs_lt, hlam_pos, hlam1,
    hs_eq, _, _, _, hloc⟩ := exists_kktMaxCond_witness
  exact ⟨KA, KB, s, lam, UA, UB, hKA, hKB, hs_pos, hs_lt, hlam_pos, hlam1, hs_eq.le, hloc,
    kkt_max_necessary hKA hKB hs_lt (fun j ↦ (hlam_pos j).le) hlam1 hs_eq.le UA UB hloc⟩

/-- Non-degenerate joint-hypothesis witness for `kkt_min_necessary` on `Fin 2`. -/
theorem exists_kkt_min_necessary_witness :
    ∃ (KA KB : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) (lam : Fin 2 → ℝ)
      (UA UB : Matrix.unitaryGroup (Fin 2) ℂ),
      KA.IsHermitian ∧ KB.IsHermitian ∧ 0 < s ∧ s < Real.log 2 ∧
      (∀ j : Fin 2, 0 < lam j) ∧ ∑ j : Fin 2, lam j = 1 ∧ s ≤ shannonEntropyVec lam ∧
      (∀ᶠ p : (Fin 2 → ℝ) × Matrix.unitaryGroup (Fin 2) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
        in nhds (lam, UA, UB),
        (∀ j : Fin 2, 0 ≤ p.1 j) → ∑ j : Fin 2, p.1 j = 1 → s ≤ shannonEntropyVec p.1 →
        schmidtEnergyObj KA KB lam UA.1 UB.1 ≤ schmidtEnergyObj KA KB p.1 p.2.1.1 p.2.2.1) ∧
      (∃ (nu xi : ℝ) (eta : Fin 2 → ℝ), KKTMinCond KA KB s lam UA UB nu xi eta) := by
  obtain ⟨KA, KB, s, lam, UA, UB, _, _, _, hKA, hKB, hs_pos, hs_lt, hlam_pos, hlam1,
    hs_eq, _, _, _, hloc⟩ := exists_kktMinCond_witness
  exact ⟨KA, KB, s, lam, UA, UB, hKA, hKB, hs_pos, hs_lt, hlam_pos, hlam1, hs_eq.le, hloc,
    kkt_min_necessary hKA hKB hs_lt (fun j ↦ (hlam_pos j).le) hlam1 hs_eq.le UA UB hloc⟩

end Papers.arxiv_2601_19126
