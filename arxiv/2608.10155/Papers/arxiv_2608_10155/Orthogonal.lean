module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.OrthogonalLower

/-!
# Cost of Adaptation to Orthogonal Predictions (`arXiv:2608.10155`, Section 4 & Appendix D)

This module formalizes the upper and lower minimax testing bounds for adapting to $m$ pairwise
orthogonal black-box predictions in the $d$-dimensional Gaussian sequence model from Section 4,
Section 1.1 (Theorems 3–4), and Appendix D of `arXiv:2608.10155` (re-exporting Lemmas D.1 and D.2
from `OrthogonalLower.lean`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.orthAdaptiveRate`, `orthCriticalSep`, `orthCapCriticalSep`:
  orthogonal adaptive sample-complexity rate $g(\epsilon, r)$ and critical separation curves.
* `Papers.arxiv_2608_10155.orthAdaptiveRate_eq_of_disjoint`: reduction of `orthAdaptiveRate` to
  $\sqrt{m} / \|\theta_*(r)\|_2^2$ on every non-vacuous disjoint instance ($S_\epsilon \cap B_r =
  \emptyset$, $H_1(\epsilon, r) \neq \emptyset$, $2 m \le d$).
* `Papers.arxiv_2608_10155.lemma_upperbound_adaptive_test_orthogonal_predictions`,
  `thm_upperbound_adaptive_test_orthogonal_predictions`: Lemma 3 and Theorem 3.
* `Papers.arxiv_2608_10155.exists_orth_adaptive_lb_disjoint_counterexample`,
  `Papers.arxiv_2608_10155.lemma_lowerbound_adaptive_test_orthogonal_predictions`,
  `Papers.arxiv_2608_10155.thm_lowerbound_adaptive_test_orthogonal_predictions`: disjoint-regime
  counterexample and sharp spherical-cap lower bounds for Lemma 4 and Theorem 4.

## Source correspondence

* `guess.tex` (`arXiv:2608.10155`):
  - `\label{thm:upperbound_adaptive_test_orthogonal_predictions}`,
    `\label{thm:lowerbound_adaptive_test_orthogonal_predictions}`
  - `\label{sec:orthogonal}`,
    `\label{lemma:lowerbound_adaptive_test_orthogonal_predictions}`

## Formalization Notes

In the proof of Lemma 4 (`guess.tex:1140-1143`), taking the contrapositive of Lemma D.2 yields a
disjunction ($n \ge C (\frac{\sqrt{d}}{\epsilon^2} \wedge \frac{\sqrt{m}}{\gamma_*^2}) \lor
S_\epsilon \cap B_r = \emptyset$) rather than a conjunction; when $S_{\tilde{\epsilon}(r_*)} \cap
B_{r_*} = \emptyset$, $\tilde{\epsilon}(r_*) < C \cdot \epsilon_*(r_*)$ is compatible with a valid
powerful test (`exists_orth_adaptive_lb_disjoint_counterexample`). Restricting to the spherical-cap
regime $S_{\tilde{\epsilon}(r_*)} \cap B_{r_*} \neq \emptyset$ restores Lemma 4 and Theorem 4; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Submodule InformationTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Orthogonal Adaptive Sample-Complexity Rate and Critical Separations -/

/-- Full orthogonal-prediction adaptive sample-complexity rate $g(\epsilon, r)$ in
$\mathbb{R}_{\ge 0 \infty}$ from Lemma 3 (`guess.tex:657-662`). On the disjoint branch
$S_\epsilon \cap B_r = \emptyset$ for $2 m \le d$, intersecting with $\sqrt{d} / \epsilon^2$
preserves $\sqrt{m} / \|\theta_*(r)\|_2^2$ on every non-vacuous alternative ($H_1(\epsilon, r) \neq
\emptyset$) while keeping $g(\epsilon, r) < \infty$ when $B_r \subseteq B_\epsilon^\circ$. -/
def orthAdaptiveRate (d : ℕ) {m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin m → ℝ≥0) : ℝ≥0∞ := by
  classical
  exact if 2 * m ≤ d then
    if (sepSphere d ε ∩ predBall θHat r).Nonempty then
      orthAdaptiveCapRate θHat ε r
    else
      (ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (‖closestBallPoint θHat r‖ ^ 2)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))
  else
    ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)

/-- Full orthogonal adaptive critical separation curve
$\epsilon_*(r) = \inf\{\epsilon \ge 0 : C \cdot g(\epsilon, r) \le n\}$ from Lemma 3
(`\label{eq:epsilon_star_orthogonal_predictions}`, `guess.tex:655`). -/
def orthCriticalSep (d n : ℕ) {m : ℕ} (C : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ENNReal.ofReal C * orthAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)}

lemma orthCriticalSep_def (d n : ℕ) {m : ℕ} (C : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) :
    orthCriticalSep d n C θHat r =
      sInf {ε : ℝ | 0 ≤ ε ∧ ENNReal.ofReal C * orthAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)} := by rfl

/-- Spherical-cap orthogonal adaptive critical separation curve
$\epsilon_{\mathrm{cap},*}(r) = \inf\{\epsilon \ge 0 : S_\epsilon \cap B_r \neq \emptyset \text{ and
} C \cdot (\frac{\sqrt{m}}{\gamma_*^2(\epsilon, r)} \wedge \frac{\sqrt{d}}{\epsilon^2}) \le n\}$
from Theorems 3–4 and Lemma 4 (`guess.tex:424,456,678`). -/
def orthCapCriticalSep (d n : ℕ) {m : ℕ} (C : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat r).Nonempty ∧
    ENNReal.ofReal C * orthAdaptiveCapRate θHat ε r ≤ (n : ℝ≥0∞)}

lemma orthCapCriticalSep_def (d n : ℕ) {m : ℕ} (C : ℝ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) :
    orthCapCriticalSep d n C θHat r =
      sInf {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat r).Nonempty ∧
        ENNReal.ofReal C * orthAdaptiveCapRate θHat ε r ≤ (n : ℝ≥0∞)} := by rfl

lemma orthAdaptiveRate_of_two_mul_le_of_nonempty {d m : ℕ} (hdm : 2 * m ≤ d)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (r : Fin m → ℝ≥0)
    (hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    orthAdaptiveRate d θHat ε r = orthAdaptiveCapRate θHat ε r := by
  classical unfold orthAdaptiveRate; simp [hdm, hNe]

lemma orthAdaptiveRate_of_two_mul_le_of_not_nonempty {d m : ℕ} (hdm : 2 * m ≤ d)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (r : Fin m → ℝ≥0)
    (hDisj : ¬ (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    orthAdaptiveRate d θHat ε r =
      (ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (‖closestBallPoint θHat r‖ ^ 2)) ⊓
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) := by
  classical unfold orthAdaptiveRate; simp [hdm, hDisj]

lemma orthAdaptiveRate_of_not_two_mul_le {d m : ℕ} (hdm : ¬ 2 * m ≤ d)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (r : Fin m → ℝ≥0) :
    orthAdaptiveRate d θHat ε r =
      ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2) := by
  classical unfold orthAdaptiveRate; simp [hdm]

lemma orthAdaptiveRate_le_ambient (d : ℕ) {m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (r : Fin m → ℝ≥0) :
    orthAdaptiveRate d θHat ε r ≤
      ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2) := by
  classical unfold orthAdaptiveRate; split_ifs
  · rw [orthAdaptiveCapRate_def]; exact inf_le_right
  · exact inf_le_right
  · exact le_rfl

/-- On every non-vacuous disjoint alternative ($2 m \le d$, $\epsilon \ge 0$,
$H_1(\epsilon, r) \neq \emptyset$, and $S_\epsilon \cap B_r = \emptyset$), `orthAdaptiveRate`
coincides with $\sqrt{m} / \|\theta_*(r)\|_2^2$ (`guess.tex:659`). -/
theorem orthAdaptiveRate_eq_of_disjoint {d m : ℕ} (hdm : 2 * m ≤ d)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε) {r : Fin m → ℝ≥0}
    (hAltNe : (altParamSet θHat ε r).Nonempty)
    (hDisj : ¬ (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    orthAdaptiveRate d θHat ε r =
      ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (‖closestBallPoint θHat r‖ ^ 2) := by
  rw [orthAdaptiveRate_of_two_mul_le_of_not_nonempty hdm θHat ε r hDisj]
  have hClosestGt : ε < ‖closestBallPoint θHat r‖ :=
    (altParamSet_eq_predBall_of_disjoint hAltNe hDisj).2.2.1
  exact inf_eq_left.mpr (ENNReal.div_le_div
    (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ d))))
    (ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith) hClosestGt.le)))

/-! ### 2. Lemma 3 and Theorem 3: Upper Bound for Adaptive Orthogonal Test -/

private lemma ennr_mul_div_le_nat_imp {C A B : ℝ} {n : ℕ}
    (hC : 0 < C) (hA : 0 < A)
    (hle : ENNReal.ofReal C * (ENNReal.ofReal A / ENNReal.ofReal B) ≤ (n : ℝ≥0∞)) :
    0 < B ∧ C * A ≤ (n : ℝ) * B := by
  have hB : 0 < B := by
    by_contra hB0
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hB0),
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr hA).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne'] at hle
    exact ENNReal.natCast_ne_top n (top_unique hle)
  rw [← ENNReal.ofReal_div_of_pos hB, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_natCast n] at hle
  have hMul := mul_le_mul_of_nonneg_right
    ((ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp hle) hB.le
  exact ⟨hB, by rwa [mul_assoc, div_mul_cancel₀ _ hB.ne'] at hMul⟩

private lemma ennr_mul_div_le_nat_of_real {C A B : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hB : 0 < B) (hle : C * A ≤ (n : ℝ) * B) :
    ENNReal.ofReal C * (ENNReal.ofReal A / ENNReal.ofReal B) ≤ (n : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_div_of_pos hB, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_natCast n]
  exact ENNReal.ofReal_le_ofReal (by rw [← mul_div_assoc]; exact (div_le_iff₀ hB).mpr hle)

private lemma adaptiveStdProjTest_pointwise_error_le {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (θ : EuclideanSpace ℝ (Fin d))
    (hDisj :
      (0 < ‖predProj θHat θ‖ ^ 2 ∧
        quadPowerConst (α / 2) β * Real.sqrt (Module.finrank ℝ (predSpan θHat) : ℝ) ≤
          (n : ℝ) * ‖predProj θHat θ‖ ^ 2) ∨
      (0 < ‖predOrthProj θHat θ‖ ^ 2 ∧
        quadPowerConst (α / 2) β * Real.sqrt (Module.finrank ℝ (predSpan θHat)ᗮ : ℝ) ≤
          (n : ℝ) * ‖predOrthProj θHat θ‖ ^ 2)) :
    (gaussianSeqMeasure d n θ).real {x | adaptiveStdProjTest n θHat α x = 0} ≤ β := by
  have hHalf0 : 0 < α / 2 := by linarith
  have hHalf1 : α / 2 < 1 := by linarith
  have hSingle : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      worstCaseTypeIIError (gaussianSeqMeasure d n '' {θ}) ψ =
        (gaussianSeqMeasure d n θ).real {x | ψ x = 0} := fun ψ ↦ by simp [worstCaseTypeIIError_def]
  rw [← hSingle (adaptiveStdProjTest n θHat α), adaptiveStdProjTest_def]
  refine bonferroniTest_worstCaseTypeIIError_le
    (isValidTest_iff.mp (projTest_isValidTest n θHat hHalf0 hHalf1)).1
    (isValidTest_iff.mp (orthProjTest_isValidTest n θHat hHalf0 hHalf1)).1
    hβ.le (by rintro P ⟨z, _, rfl⟩; infer_instance) ?_
  rcases hDisj with ⟨hq, hn⟩ | ⟨hq, hn⟩
  · exact Or.inl (projTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hq
      (fun z hz ↦ by rcases hz with rfl; exact le_rfl) hn)
  · exact Or.inr (orthProjTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hq
      (fun z hz ↦ by rcases hz with rfl; exact le_rfl) hn)

private lemma adaptiveStdProjTest_error_le_of_rate {d m n : ℕ}
    (hd : 0 < d) (hm : 0 < m)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat)
    {α β ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hε : 0 ≤ ε)
    {r : Fin m → ℝ≥0} {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ altParamSet θHat ε r)
    (hRate : ENNReal.ofReal (2 * quadPowerConst (α / 2) β) *
      orthAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)) :
    (gaussianSeqMeasure d n θ).real {x | adaptiveStdProjTest n θHat α x = 0} ≤ β := by
  set K := quadPowerConst (α / 2) β
  have hK_pos : 0 < K := quadPowerConst_pos (by linarith) hβ
  have h2K_pos : 0 < 2 * K := by positivity
  have hRankEq : Module.finrank ℝ (predSpan θHat) = m :=
    finrank_predSpan_eq_of_orthogonal hNz hOrth
  have hAmb : ENNReal.ofReal (2 * K) *
      (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) ≤ (n : ℝ≥0∞) →
      (gaussianSeqMeasure d n θ).real {x | adaptiveStdProjTest n θHat α x = 0} ≤ β := fun hA ↦ by
    obtain ⟨hε2_pos, hIneq⟩ :=
      ennr_mul_div_le_nat_imp h2K_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hA
    have hHalfIneq : K * Real.sqrt (d : ℝ) ≤ (n : ℝ) * (ε ^ 2 / 2) := by linarith
    have hSumSq : ε ^ 2 ≤ ‖predProj θHat θ‖ ^ 2 + ‖predOrthProj θHat θ‖ ^ 2 := by
      rw [← norm_sq_eq_proj_add_orthProj θHat θ]
      exact sq_le_sq' (by linarith [norm_nonneg θ]) (mem_altParamSet_iff.mp hθ).1
    have hSub : ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
        ε ^ 2 / 2 ≤ ‖w‖ ^ 2 →
          0 < ‖w‖ ^ 2 ∧ K * Real.sqrt (Module.finrank ℝ W : ℝ) ≤ (n : ℝ) * ‖w‖ ^ 2 :=
      fun W w hw ↦ by
        have hRk : (Module.finrank ℝ W : ℝ) ≤ d := by
          exact_mod_cast (Submodule.finrank_le W).trans (by rw [finrank_euclideanSpace_fin])
        exact ⟨by linarith, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRk) hK_pos.le).trans
          (hHalfIneq.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n)))⟩
    have hCases : ε ^ 2 / 2 ≤ ‖predProj θHat θ‖ ^ 2 ∨
        ε ^ 2 / 2 ≤ ‖predOrthProj θHat θ‖ ^ 2 := by
      by_contra hNot; push Not at hNot; linarith
    refine adaptiveStdProjTest_pointwise_error_le hα0 hα1 hβ θ ?_
    exact hCases.imp (hSub (predSpan θHat) _) (hSub (predSpan θHat)ᗮ _)
  have hFromProj : ∀ {g : ℝ}, 0 ≤ g → g ≤ ‖predProj θHat θ‖ →
      ENNReal.ofReal (2 * K) *
        ((ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (g ^ 2)) ⊓
          (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2))) ≤ (n : ℝ≥0∞) →
      (gaussianSeqMeasure d n θ).real {x | adaptiveStdProjTest n θHat α x = 0} ≤ β :=
    fun {g} hg0 hgProj hInf ↦ by
      rcases le_total
        (ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (g ^ 2))
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) with hL | hR
      · rw [inf_eq_left.mpr hL] at hInf
        obtain ⟨hg2_pos, hIneq⟩ :=
          ennr_mul_div_le_nat_imp h2K_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)) hInf
        have hSqGe : g ^ 2 ≤ ‖predProj θHat θ‖ ^ 2 := sq_le_sq' (by linarith) hgProj
        refine adaptiveStdProjTest_pointwise_error_le hα0 hα1 hβ θ (Or.inl ⟨by linarith, ?_⟩)
        rw [hRankEq]
        have hKLe : K * Real.sqrt (m : ℝ) ≤ (2 * K) * Real.sqrt (m : ℝ) := by
          nlinarith [Real.sqrt_nonneg (m : ℝ)]
        exact hKLe.trans (hIneq.trans (mul_le_mul_of_nonneg_left hSqGe (Nat.cast_nonneg n)))
      · rw [inf_eq_right.mpr hR] at hInf; exact hAmb hInf
  by_cases hdm : 2 * m ≤ d
  · by_cases hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty
    · rw [orthAdaptiveRate_of_two_mul_le_of_nonempty hdm θHat ε r hNe,
        orthAdaptiveCapRate_def] at hRate
      have hRankLt : Module.finrank ℝ (predSpan θHat) < d := by rw [hRankEq]; omega
      exact hFromProj (by rw [← (lemma_Astar hRankLt hNe).2.2.1]; exact norm_nonneg _)
        (minProjNorm_le_norm_predProj hRankLt hNe hθ) hRate
    · rw [orthAdaptiveRate_of_two_mul_le_of_not_nonempty hdm θHat ε r hNe] at hRate
      have hBallMem : θ ∈ predBall θHat r := (mem_altParamSet_iff.mp hθ).2
      exact hFromProj (norm_nonneg _)
        ((closestBallPoint_variational θHat r ⟨θ, hBallMem⟩).2.2.1 θ hBallMem) hRate
  · rw [orthAdaptiveRate_of_not_two_mul_le hdm θHat ε r] at hRate; exact hAmb hRate

private lemma orthCriticalSep_set_nonempty_and_bddBelow (d : ℕ) {m n : ℕ} (hn : 0 < n)
    {C : ℝ} (hC : 0 < C) (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) :
    {ε : ℝ | 0 ≤ ε ∧ ENNReal.ofReal C * orthAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)}.Nonempty ∧
      BddBelow {ε : ℝ | 0 ≤ ε ∧ ENNReal.ofReal C * orthAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)} := by
  refine ⟨?_, ⟨0, fun _ h ↦ h.1⟩⟩
  set ε : ℝ := Real.sqrt (C * Real.sqrt (d : ℝ) / (n : ℝ)) + 1
  have hε_pos : 0 < ε := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSq : C * Real.sqrt (d : ℝ) / (n : ℝ) ≤ ε ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ C * Real.sqrt (d : ℝ) / (n : ℝ))]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (C * Real.sqrt (d : ℝ) / (n : ℝ))])
      (by dsimp [ε]; linarith)
  have hMul : C * Real.sqrt (d : ℝ) ≤ (n : ℝ) * ε ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hSq hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at h
  exact ⟨ε, hε_pos.le,
    (mul_le_mul_of_nonneg_left (orthAdaptiveRate_le_ambient d θHat ε r) zero_le).trans
      (ennr_mul_div_le_nat_of_real hC.le (sq_pos_of_pos hε_pos) hMul)⟩

private lemma orthCriticalSep_mem_of_sepSphere_nonempty {d m n : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) {C : ℝ} (hC : 0 < C)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)}
    (hNz : IsNonzeroPredictions θHat) (hOrth : AreOrthogonalPredictions θHat)
    (r : Fin m → ℝ≥0)
    (hNe₀ : (sepSphere d (orthCriticalSep d n C θHat r) ∩ predBall θHat r).Nonempty) :
    0 ≤ orthCriticalSep d n C θHat r ∧
      ENNReal.ofReal C * orthAdaptiveRate d θHat (orthCriticalSep d n C θHat r) r ≤ (n : ℝ≥0∞) := by
  set S := {ε : ℝ | 0 ≤ ε ∧ ENNReal.ofReal C * orthAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)}
  obtain ⟨hS_ne, hS_bdd⟩ := orthCriticalSep_set_nonempty_and_bddBelow d hn hC θHat r
  set ε₀ := orthCriticalSep d n C θHat r
  have hε₀_def : ε₀ = sInf S := rfl
  refine ⟨le_csInf hS_ne fun _ h ↦ h.1, ?_⟩
  by_cases hdm : 2 * m ≤ d
  · have hm_lt : m < d := by omega
    rw [orthAdaptiveRate_of_two_mul_le_of_nonempty hdm θHat ε₀ r hNe₀, orthAdaptiveCapRate_def,
      minProjNorm_eq_norm_coordLowerPosVec hNz hOrth hm_lt hNe₀]
    have hClLe : ‖closestBallPoint θHat r‖ ≤ ‖coordLowerPosVec θHat ε₀ r‖ := by
      rw [← minProjNorm_eq_norm_coordLowerPosVec hNz hOrth hm_lt hNe₀, minProjNorm_def]
      obtain ⟨θ₁, hS₁, hB₁⟩ := hNe₀
      refine le_csInf (Set.Nonempty.image _ ⟨θ₁, hS₁, hB₁⟩) ?_
      rintro _ ⟨θ, ⟨_, hB⟩, rfl⟩
      exact (closestBallPoint_variational θHat r ⟨θ₁, hB₁⟩).2.2.1 θ hB
    let g : ℝ → ℝ := fun ε ↦
      min (C * Real.sqrt (d : ℝ) - (n : ℝ) * ε ^ 2)
        (C * Real.sqrt (m : ℝ) - (n : ℝ) * ∑ i : Fin m, coordLowerBoundPos θHat ε r i ^ 2)
    have hg_cont : Continuous g := by
      have hg_eq : g = fun ε ↦
          min (C * Real.sqrt (d : ℝ) - (n : ℝ) * ε ^ 2)
            (C * Real.sqrt (m : ℝ) - (n : ℝ) * ∑ i : Fin m,
              (max 0 ((ε ^ 2 + predNorm θHat i ^ 2 - (r i : ℝ) ^ 2) /
                (2 * predNorm θHat i))) ^ 2) := by
        ext ε; simp [g, coordLowerBoundPos_def, coordLowerBound_def]
      rw [hg_eq]; fun_prop
    have hg_S : ∀ ε ∈ S, g ε ≤ 0 := fun ε hεS ↦ by
      have hε₀_le : ε₀ ≤ ε := by rw [hε₀_def]; exact csInf_le hS_bdd hεS
      have hε₀_nonneg : 0 ≤ ε₀ := le_csInf hS_ne fun _ h ↦ h.1
      have hPosVecMono : ‖coordLowerPosVec θHat ε₀ r‖ ^ 2 ≤
          ∑ i : Fin m, coordLowerBoundPos θHat ε r i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [coordLowerPosVec_apply, Real.norm_eq_abs, sq_abs]
        have hi_pos : 0 < predNorm θHat i := by
          rw [predNorm_apply]; exact norm_pos_iff.mpr (isNonzeroPredictions_iff.mp hNz i)
        have hCoordLe : coordLowerBound θHat ε₀ r i ≤ coordLowerBound θHat ε r i := by
          rw [coordLowerBound_def, coordLowerBound_def]
          exact div_le_div_of_nonneg_right
            (by linarith [sq_le_sq' (by linarith) hε₀_le]) (by positivity)
        have hPosLe : coordLowerBoundPos θHat ε₀ r i ≤ coordLowerBoundPos θHat ε r i := by
          rw [coordLowerBoundPos_def, coordLowerBoundPos_def]; exact max_le_max le_rfl hCoordLe
        have hPos0 : 0 ≤ coordLowerBoundPos θHat ε₀ r i := by
          rw [coordLowerBoundPos_def]; exact le_max_left 0 _
        exact sq_le_sq' (by linarith) hPosLe
      have hRate := hεS.2
      by_cases hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty
      · rw [orthAdaptiveRate_of_two_mul_le_of_nonempty hdm θHat ε r hNe, orthAdaptiveCapRate_def,
          minProjNorm_eq_norm_coordLowerPosVec hNz hOrth hm_lt hNe] at hRate
        rcases le_total
          (ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (‖coordLowerPosVec θHat ε r‖ ^ 2))
          (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) with hL | hR
        · rw [inf_eq_left.mpr hL] at hRate
          obtain ⟨_, hIneq⟩ := ennr_mul_div_le_nat_imp hC
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)) hRate
          have hSumEq : ‖coordLowerPosVec θHat ε r‖ ^ 2 =
              ∑ i : Fin m, coordLowerBoundPos θHat ε r i ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [coordLowerPosVec_apply, Real.norm_eq_abs, sq_abs]
          rw [hSumEq] at hIneq; exact min_le_of_right_le (by linarith)
        · rw [inf_eq_right.mpr hR] at hRate
          obtain ⟨_, hIneq⟩ := ennr_mul_div_le_nat_imp hC
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hRate
          exact min_le_of_left_le (by linarith)
      · rw [orthAdaptiveRate_of_two_mul_le_of_not_nonempty hdm θHat ε r hNe] at hRate
        rcases le_total
          (ENNReal.ofReal (Real.sqrt (m : ℝ)) / ENNReal.ofReal (‖closestBallPoint θHat r‖ ^ 2))
          (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) with hL | hR
        · rw [inf_eq_left.mpr hL] at hRate
          obtain ⟨_, hIneq⟩ := ennr_mul_div_le_nat_imp hC
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)) hRate
          have hClSqLe : ‖closestBallPoint θHat r‖ ^ 2 ≤
              ∑ i : Fin m, coordLowerBoundPos θHat ε r i ^ 2 :=
            (sq_le_sq' (by linarith [norm_nonneg (closestBallPoint θHat r)]) hClLe).trans
              hPosVecMono
          have hMulLe := mul_le_mul_of_nonneg_left hClSqLe (Nat.cast_nonneg n)
          exact min_le_of_right_le (by linarith)
        · rw [inf_eq_right.mpr hR] at hRate
          obtain ⟨_, hIneq⟩ := ennr_mul_div_le_nat_imp hC
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hRate
          exact min_le_of_left_le (by linarith)
    have hg_ε₀ : g ε₀ ≤ 0 := by
      by_contra hPos; push Not at hPos
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hg_cont ε₀ (g ε₀) hPos
      obtain ⟨ε₁, hε₁S, hε₁Lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right ε₀ hδ_pos)
      have hDist : dist ε₁ ε₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [csInf_le hS_bdd hε₁S])]; linarith
      have hNear := hδ ε₁ hDist; rw [Real.dist_eq] at hNear
      linarith [(abs_lt.mp hNear).1, hg_S ε₁ hε₁S]
    have hNormSqEq : ‖coordLowerPosVec θHat ε₀ r‖ ^ 2 =
        ∑ i : Fin m, coordLowerBoundPos θHat ε₀ r i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coordLowerPosVec_apply, Real.norm_eq_abs, sq_abs]
    rcases min_le_iff.mp hg_ε₀ with h1 | h2
    · have hIneq : C * Real.sqrt (d : ℝ) ≤ (n : ℝ) * ε₀ ^ 2 := by linarith
      have hPosLhs : 0 < C * Real.sqrt (d : ℝ) :=
        mul_pos hC (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
      have hε₀_sq_pos : 0 < ε₀ ^ 2 :=
        pos_of_mul_pos_right (lt_of_lt_of_le hPosLhs hIneq) (Nat.cast_nonneg n)
      exact (mul_le_mul_of_nonneg_left inf_le_right zero_le).trans
        (ennr_mul_div_le_nat_of_real hC.le hε₀_sq_pos hIneq)
    · rw [← hNormSqEq] at h2
      have hIneq : C * Real.sqrt (m : ℝ) ≤ (n : ℝ) * ‖coordLowerPosVec θHat ε₀ r‖ ^ 2 := by
        linarith
      have hPosLhs : 0 < C * Real.sqrt (m : ℝ) :=
        mul_pos hC (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
      have hPosSq : 0 < ‖coordLowerPosVec θHat ε₀ r‖ ^ 2 :=
        pos_of_mul_pos_right (lt_of_lt_of_le hPosLhs hIneq) (Nat.cast_nonneg n)
      exact (mul_le_mul_of_nonneg_left inf_le_left zero_le).trans
        (ennr_mul_div_le_nat_of_real hC.le hPosSq hIneq)
  · rw [orthAdaptiveRate_of_not_two_mul_le hdm θHat ε₀ r]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hBound : ∀ ε ∈ S, Real.sqrt (C * Real.sqrt (d : ℝ) / (n : ℝ)) ≤ ε := fun ε hεS ↦ by
      have hRate := hεS.2
      rw [orthAdaptiveRate_of_not_two_mul_le hdm θHat ε r] at hRate
      obtain ⟨_, hIneq⟩ := ennr_mul_div_le_nat_imp hC
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hRate
      exact (Real.sqrt_le_sqrt ((div_le_iff₀ hn_pos).mpr (by linarith))).trans
        (Real.sqrt_sq hεS.1).le
    have hLeε₀ : Real.sqrt (C * Real.sqrt (d : ℝ) / (n : ℝ)) ≤ ε₀ := le_csInf hS_ne hBound
    have hPos : 0 < Real.sqrt (C * Real.sqrt (d : ℝ) / (n : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos (mul_pos hC (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))) hn_pos)
    have hε₀_pos : 0 < ε₀ := lt_of_lt_of_le hPos hLeε₀
    have hSq : C * Real.sqrt (d : ℝ) / (n : ℝ) ≤ ε₀ ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ C * Real.sqrt (d : ℝ) / (n : ℝ))]
      exact sq_le_sq' (by linarith) hLeε₀
    have hIneq : C * Real.sqrt (d : ℝ) ≤ (n : ℝ) * ε₀ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hSq hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at h
    exact ennr_mul_div_le_nat_of_real hC.le (sq_pos_of_pos hε₀_pos) hIneq

private lemma isProb_of_mem_adaptiveAltMeasures {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {εCurve : (Fin m → ℝ≥0) → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : P ∈ adaptiveAltMeasures n θHat εCurve) :
    IsProbabilityMeasure P := by
  rw [adaptiveAltMeasures_def] at hP; rcases hP with ⟨_, _, rfl⟩; infer_instance

private lemma separationCurve_of_powerful {d m n : ℕ} {α β : ℝ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {εCurve : (Fin m → ℝ≥0) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hPow : IsPowerfulTest α β {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εCurve) ψ) :
    IsSeparationCurve n α β θHat εCurve := by
  rw [isPowerfulTest_iff] at hPow; rw [isSeparationCurve_iff, minimaxTestingRisk_def]
  have hBdd : BddBelow (worstCaseTypeIIError (adaptiveAltMeasures n θHat εCurve) ''
      validTests α {nullSeqMeasure d n}) := by
    refine ⟨0, ?_⟩; rintro _ ⟨φ, _, rfl⟩
    by_cases hNe : (adaptiveAltMeasures n θHat εCurve).Nonempty
    · obtain ⟨P, hP⟩ := hNe; rw [worstCaseTypeIIError_def]
      have hBddAbove : BddAbove ((fun Q : Measure (EuclideanSpace ℝ (Fin d)) ↦
          Q.real {x | φ x = 0}) '' adaptiveAltMeasures n θHat εCurve) := by
        refine ⟨1, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩
        have : IsProbabilityMeasure Q := isProb_of_mem_adaptiveAltMeasures hQ
        exact measureReal_le_one
      exact le_trans measureReal_nonneg (le_csSup hBddAbove ⟨P, hP, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hNe, worstCaseTypeIIError_empty]
  exact (csInf_le hBdd ⟨ψ, mem_validTests_iff.mpr hPow.1, rfl⟩).trans hPow.2

/-- **Lemma 3**: for
$\alpha \in (0, 1)$ and $\beta > 0$, there exists $C > 0$ depending only on $\alpha$ and $\beta$
such that for any $d, m, n > 0$ and nonzero pairwise orthogonal predictions $\hat{\theta}$:
1. For any curve $\epsilon : \mathbb{R}_+^m \to \mathbb{R}_{\ge 0}$ satisfying
   $H_1(\epsilon(r), r) = \emptyset \lor C \cdot g(\epsilon(r), r) \le n$ at every $r$, the
   Bonferroni test `adaptiveStdProjTest n θHat α` is valid at level $\alpha$ and powerful at level
   $\beta$ against $\mathcal{P}(\epsilon)$ (hence `IsSeparationCurve n α β θHat ε`).
2. The exact infimum curve $\epsilon_*(r) = \inf\{\epsilon \ge 0 : C \cdot g(\epsilon, r) \le n\}$
   (`orthCriticalSep d n C θHat`) itself satisfies
   `IsPowerfulTest α β {nullSeqMeasure d n} (adaptiveAltMeasures n θHat ε_*)
   (adaptiveStdProjTest n θHat α)` and `IsSeparationCurve n α β θHat ε_*`. -/
theorem lemma_upperbound_adaptive_test_orthogonal_predictions
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < d → 0 < m → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)},
        IsNonzeroPredictions θHat → AreOrthogonalPredictions θHat →
      (∀ (εCurve : (Fin m → ℝ≥0) → ℝ),
        (∀ r : Fin m → ℝ≥0, 0 ≤ εCurve r ∧
          (altParamSet θHat (εCurve r) r = ∅ ∨
            ENNReal.ofReal C * orthAdaptiveRate d θHat (εCurve r) r ≤ (n : ℝ≥0∞))) →
        IsPowerfulTest α β {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εCurve)
          (adaptiveStdProjTest n θHat α) ∧
        IsSeparationCurve n α β θHat εCurve) ∧
      (IsPowerfulTest α β {nullSeqMeasure d n}
          (adaptiveAltMeasures n θHat (orthCriticalSep d n C θHat))
          (adaptiveStdProjTest n θHat α) ∧
        IsSeparationCurve n α β θHat (orthCriticalSep d n C θHat)) := by
  set C : ℝ := 2 * quadPowerConst (α / 2) β
  have hC_pos : 0 < C := mul_pos zero_lt_two (quadPowerConst_pos (by linarith) hβ)
  refine ⟨C, hC_pos, fun {d m n} hd hm hn {θHat} hNz hOrth ↦ ⟨?_, ?_⟩⟩
  · intro εCurve hCurve
    have hPow : IsPowerfulTest α β {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εCurve)
        (adaptiveStdProjTest n θHat α) := by
      rw [isPowerfulTest_iff]
      refine ⟨adaptiveStdProjTest_isValidTest n θHat hα0 hα1, ?_⟩
      by_cases hNe : (adaptiveAltMeasures n θHat εCurve).Nonempty
      · rw [worstCaseTypeIIError_def]
        refine csSup_le (Set.Nonempty.image _ hNe) ?_
        rintro _ ⟨P, hP, rfl⟩
        rw [adaptiveAltMeasures_def] at hP; rcases hP with ⟨θ, hθAdapt, rfl⟩
        obtain ⟨r, hθAlt⟩ := mem_adaptiveParamSet_iff.mp hθAdapt
        obtain ⟨hε_nonneg, hAltOrRate⟩ := hCurve r
        rcases hAltOrRate with hEmpty | hRate
        · rw [hEmpty] at hθAlt; exact absurd hθAlt (Set.notMem_empty θ)
        · exact adaptiveStdProjTest_error_le_of_rate hd hm hNz hOrth hα0 hα1 hβ hε_nonneg
            hθAlt hRate
      · rw [Set.not_nonempty_iff_eq_empty.mp hNe, worstCaseTypeIIError_empty]; exact hβ.le
    exact ⟨hPow, separationCurve_of_powerful hPow⟩
  · have hPow : IsPowerfulTest α β {nullSeqMeasure d n}
        (adaptiveAltMeasures n θHat (orthCriticalSep d n C θHat))
        (adaptiveStdProjTest n θHat α) := by
      rw [isPowerfulTest_iff]
      refine ⟨adaptiveStdProjTest_isValidTest n θHat hα0 hα1, ?_⟩
      by_cases hNe : (adaptiveAltMeasures n θHat (orthCriticalSep d n C θHat)).Nonempty
      · rw [worstCaseTypeIIError_def]
        refine csSup_le (Set.Nonempty.image _ hNe) ?_
        rintro _ ⟨P, hP, rfl⟩
        rw [adaptiveAltMeasures_def] at hP; rcases hP with ⟨θ, hθAdapt, rfl⟩
        obtain ⟨r, hθAlt⟩ := mem_adaptiveParamSet_iff.mp hθAdapt
        obtain ⟨hNormGe, hBall⟩ := mem_altParamSet_iff.mp hθAlt
        rcases lt_or_eq_of_le hNormGe with hLt | hEq
        · obtain ⟨hS_ne, _⟩ := orthCriticalSep_set_nonempty_and_bddBelow d hn hC_pos θHat r
          obtain ⟨ε₁, ⟨hε₁_nonneg, hε₁_rate⟩, hε₁_lt⟩ := exists_lt_of_csInf_lt hS_ne hLt
          exact adaptiveStdProjTest_error_le_of_rate hd hm hNz hOrth hα0 hα1 hβ hε₁_nonneg
            (mem_altParamSet_iff.mpr ⟨hε₁_lt.le, hBall⟩) hε₁_rate
        · have hNe₀ : (sepSphere d (orthCriticalSep d n C θHat r) ∩ predBall θHat r).Nonempty :=
            ⟨θ, mem_sepSphere_iff.mpr hEq.symm, hBall⟩
          obtain ⟨hε₀_nonneg, hε₀_rate⟩ :=
            orthCriticalSep_mem_of_sepSphere_nonempty hd hm hn hC_pos hNz hOrth r hNe₀
          exact adaptiveStdProjTest_error_le_of_rate hd hm hNz hOrth hα0 hα1 hβ hε₀_nonneg
            hθAlt hε₀_rate
      · rw [Set.not_nonempty_iff_eq_empty.mp hNe, worstCaseTypeIIError_empty]; exact hβ.le
    exact ⟨hPow, separationCurve_of_powerful hPow⟩

/-- **Theorem 3**: for
$\alpha \in (0, 1)$ and $\beta > 0$, there exists $C > 0$ depending only on $\alpha$ and $\beta$
such that for $0 < m$, $2 m \le d$, $0 < n$, and nonzero orthogonal predictions $\hat{\theta}$,
any separation curve $\epsilon : \mathbb{R}_+^m \to \mathbb{R}$ that dominates the spherical-cap
critical separation `orthCapCriticalSep d n C θHat r` whenever its defining set is nonempty (and
otherwise dominates `orthCriticalSep d n C θHat r` or has $H_1(\epsilon(r), r) = \emptyset$,
accounting for the omitted $S_\epsilon \cap B_r = \emptyset$ case of `guess.tex:425`) is achieved by
`adaptiveStdProjTest n θHat α`. -/
theorem thm_upperbound_adaptive_test_orthogonal_predictions
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < m → 2 * m ≤ d → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)},
        IsNonzeroPredictions θHat → AreOrthogonalPredictions θHat →
      ∀ (εCurve : (Fin m → ℝ≥0) → ℝ),
        (∀ r : Fin m → ℝ≥0,
          ({ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat r).Nonempty ∧
              ENNReal.ofReal C * orthAdaptiveCapRate θHat ε r ≤ (n : ℝ≥0∞)}.Nonempty ∧
            orthCapCriticalSep d n C θHat r ≤ εCurve r) ∨
          orthCriticalSep d n C θHat r ≤ εCurve r ∨
          altParamSet θHat (εCurve r) r = ∅) →
        IsPowerfulTest α β {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εCurve)
          (adaptiveStdProjTest n θHat α) ∧
        IsSeparationCurve n α β θHat εCurve := by
  obtain ⟨C, hC_pos, hLem⟩ := lemma_upperbound_adaptive_test_orthogonal_predictions hα0 hα1 hβ
  refine ⟨C, hC_pos, fun {d m n} hm hdm hn {θHat} hNz hOrth εCurve hDom ↦ ?_⟩
  have hd : 0 < d := by omega
  have hStar := (hLem hd hm hn hNz hOrth).2.1
  have hSubParam : adaptiveParamSet θHat εCurve ⊆
      adaptiveParamSet θHat (orthCriticalSep d n C θHat) := fun θ hθ ↦ by
    obtain ⟨r, hθr⟩ := mem_adaptiveParamSet_iff.mp hθ
    rcases hDom r with ⟨hCapNe, hCapLe⟩ | hCritLe | hEmpty
    · have hSubSet : {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat r).Nonempty ∧
          ENNReal.ofReal C * orthAdaptiveCapRate θHat ε r ≤ (n : ℝ≥0∞)} ⊆
          {ε : ℝ | 0 ≤ ε ∧ ENNReal.ofReal C * orthAdaptiveRate d θHat ε r ≤ (n : ℝ≥0∞)} := by
        rintro ε ⟨hε0, hSNe, hCapRate⟩
        refine ⟨hε0, ?_⟩
        rwa [orthAdaptiveRate_of_two_mul_le_of_nonempty hdm θHat ε r hSNe]
      obtain ⟨_, hS_bdd⟩ := orthCriticalSep_set_nonempty_and_bddBelow d hn hC_pos θHat r
      have hCritLeCap : orthCriticalSep d n C θHat r ≤ orthCapCriticalSep d n C θHat r :=
        csInf_le_csInf hS_bdd hCapNe hSubSet
      obtain ⟨hNormGe, hBall⟩ := mem_altParamSet_iff.mp hθr
      exact mem_adaptiveParamSet_iff.mpr
        ⟨r, mem_altParamSet_iff.mpr ⟨(hCritLeCap.trans hCapLe).trans hNormGe, hBall⟩⟩
    · obtain ⟨hNormGe, hBall⟩ := mem_altParamSet_iff.mp hθr
      exact mem_adaptiveParamSet_iff.mpr
        ⟨r, mem_altParamSet_iff.mpr ⟨hCritLe.trans hNormGe, hBall⟩⟩
    · rw [hEmpty] at hθr; exact absurd hθr (Set.notMem_empty θ)
  have hSubMeas : adaptiveAltMeasures n θHat εCurve ⊆
      adaptiveAltMeasures n θHat (orthCriticalSep d n C θHat) := by
    rw [adaptiveAltMeasures_def, adaptiveAltMeasures_def]; exact Set.image_mono hSubParam
  rw [isPowerfulTest_iff] at hStar
  have hPow : IsPowerfulTest α β {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εCurve)
      (adaptiveStdProjTest n θHat α) := by
    rw [isPowerfulTest_iff]
    refine ⟨hStar.1, ?_⟩
    by_cases hNe : (adaptiveAltMeasures n θHat εCurve).Nonempty
    · rw [worstCaseTypeIIError_def]
      have hStarErr := hStar.2; rw [worstCaseTypeIIError_def] at hStarErr
      refine csSup_le (Set.Nonempty.image _ hNe) ?_
      rintro _ ⟨P, hP, rfl⟩
      have hBdd : BddAbove ((fun Q : Measure (EuclideanSpace ℝ (Fin d)) ↦
          Q.real {x | adaptiveStdProjTest n θHat α x = 0}) ''
          adaptiveAltMeasures n θHat (orthCriticalSep d n C θHat)) := by
        refine ⟨1, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩
        have : IsProbabilityMeasure Q := isProb_of_mem_adaptiveAltMeasures hQ
        exact measureReal_le_one
      exact (le_csSup hBdd ⟨P, hSubMeas hP, rfl⟩).trans hStarErr
    · rw [Set.not_nonempty_iff_eq_empty.mp hNe, worstCaseTypeIIError_empty]; exact hβ.le
  exact ⟨hPow, separationCurve_of_powerful hPow⟩

/-! ### 3. Disjoint-Regime Counterexample, Sharp Lemma 4, and Theorem 4 -/

/-- **Disjoint-regime counterexample to unrestricted Lemma 4**: for any $\alpha, \beta > 0$ with
$\alpha + \beta < 1$, any ambient dimension $d \ge 2$ (with $m = 1$, so $2 m \le d$), and any
constants $C, C' > 0$, there exist $n > 0$, nonzero orthogonal predictions $\hat{\theta}$, an
invariant separation curve $\tilde{\epsilon}$, and $r_* \in \mathbb{R}_+^1$ with
$S_{\tilde{\epsilon}(r_*)} \cap B_{r_*} = \emptyset$ such that
$\tilde{\epsilon}(r_*) < C \cdot \epsilon_{\mathrm{cap},*}(r_*)$ while `chiSqTest d n α` is valid
and powerful against $\mathcal{P}(\tilde{\epsilon})$ (`IsSeparationCurve n α β θHat εTilde`). -/
theorem exists_orth_adaptive_lb_disjoint_counterexample
    {α β C C' : ℝ} {d : ℕ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hd : 2 ≤ d) (hC : 0 < C) (hC' : 0 < C') :
    ∃ (n : ℕ) (θHat : Fin 1 → EuclideanSpace ℝ (Fin d))
      (εTilde : (Fin 1 → ℝ≥0) → ℝ) (rStar : Fin 1 → ℝ≥0),
      0 < n ∧
      IsNonzeroPredictions θHat ∧
      AreOrthogonalPredictions θHat ∧
      HasSameSeparationForEquivAccuracies θHat εTilde ∧
      ¬ (sepSphere d (εTilde rStar) ∩ predBall θHat rStar).Nonempty ∧
      εTilde rStar < C * orthCapCriticalSep d n C' θHat rStar ∧
      IsPowerfulTest α β {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde)
        (chiSqTest d n α) ∧
      IsSeparationCurve n α β θHat εTilde := by
  have hα1 : α < 1 := by linarith
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ if j = i₀ then (1 : ℝ) else 0
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
    · simp [e₀]
    · intro j _ hj; simp [e₀, hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have he₀_norm : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [he₀_sq, one_pow])
  let θHat : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ (2 : ℝ) • e₀
  have hθHat_norm : ‖θHat 0‖ = 2 := by
    dsimp [θHat]; rw [norm_smul, Real.norm_eq_abs, he₀_norm]; norm_num
  have hNz : IsNonzeroPredictions θHat := isNonzeroPredictions_iff.mpr fun i ↦ by
    fin_cases i; exact norm_ne_zero_iff.mp (by linarith)
  have hOrth : AreOrthogonalPredictions θHat :=
    areOrthogonalPredictions_iff.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  let c₀ : ℝ := min (1 / 2) (C / 2)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc₀_lt_C : c₀ < C := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let εTilde : (Fin 1 → ℝ≥0) → ℝ := fun _ ↦ c₀
  have hSame : HasSameSeparationForEquivAccuracies θHat εTilde :=
    hasSameSeparationForEquivAccuracies_iff.mpr fun _ _ _ h _ _ _ ↦ h
  let rStar : Fin 1 → ℝ≥0 := fun _ ↦ 1
  have hBallNorm : ∀ θ ∈ predBall θHat rStar, 1 ≤ ‖θ‖ := fun θ hθ ↦ by
    have hDist : ‖θ - θHat 0‖ ≤ 1 := by simpa [rStar] using mem_predBall_iff.mp hθ 0
    have hSub : ‖θHat 0‖ - ‖θ‖ ≤ ‖θ - θHat 0‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le (θHat 0) θ
    linarith
  set req : ℝ := max (quadPowerConst α β * Real.sqrt (d : ℝ) / c₀ ^ 2)
    (C' * Real.sqrt (d : ℝ) / 4)
  let n : ℕ := Nat.ceil req + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hReqLe : req ≤ (n : ℝ) := by
    have h1 : req ≤ (Nat.ceil req : ℝ) := Nat.le_ceil req
    push_cast [n]; linarith
  have hDisj : ¬ (sepSphere d (εTilde rStar) ∩ predBall θHat rStar).Nonempty := by
    rintro ⟨θ, hS, hB⟩
    have hEq : ‖θ‖ = c₀ := mem_sepSphere_iff.mp hS
    linarith [hBallNorm θ hB]
  have hTwoMem : (2 : ℝ) ∈ {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat rStar).Nonempty ∧
      ENNReal.ofReal C' * orthAdaptiveCapRate θHat ε rStar ≤ (n : ℝ≥0∞)} := by
    refine ⟨by norm_num, ⟨θHat 0, mem_sepSphere_iff.mpr hθHat_norm,
      mem_predBall_iff.mpr fun i ↦ by fin_cases i; simp [rStar]⟩, ?_⟩
    have hC'Mul : C' * Real.sqrt (d : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ 2 := by
      have h2 : C' * Real.sqrt (d : ℝ) / 4 ≤ (n : ℝ) := (le_max_right _ _).trans hReqLe
      have h3 := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 4)
      rw [div_mul_cancel₀ _ (by norm_num)] at h3
      linarith
    rw [orthAdaptiveCapRate_def]
    exact (mul_le_mul_of_nonneg_left inf_le_right zero_le).trans
      (ennr_mul_div_le_nat_of_real hC'.le (by norm_num) hC'Mul)
  have hOneLeCap : 1 ≤ orthCapCriticalSep d n C' θHat rStar := by
    rw [orthCapCriticalSep_def]
    refine le_csInf ⟨2, hTwoMem⟩ fun ε hε ↦ ?_
    rcases hε.2.1 with ⟨θ, hS, hB⟩
    linarith [mem_sepSphere_iff.mp hS, hBallNorm θ hB]
  have hStrictLt : εTilde rStar < C * orthCapCriticalSep d n C' θHat rStar := by
    have hCMul : C * 1 ≤ C * orthCapCriticalSep d n C' θHat rStar :=
      mul_le_mul_of_nonneg_left hOneLeCap hC.le
    dsimp [εTilde]; linarith
  have hQuadN : quadPowerConst α β * Real.sqrt (d : ℝ) ≤ (n : ℝ) * c₀ ^ 2 := by
    have h1 : quadPowerConst α β * Real.sqrt (d : ℝ) / c₀ ^ 2 ≤ (n : ℝ) :=
      (le_max_left _ _).trans hReqLe
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg c₀)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hc₀_pos).ne'] at h2
  have hPow : IsPowerfulTest α β {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde)
      (chiSqTest d n α) := by
    rw [isPowerfulTest_iff, adaptiveAltMeasures_def]
    refine ⟨chiSqTest_isValidTest d n hα hα1,
      chiSqTest_worstCaseTypeIIError_le hα hα1 hβ hc₀_pos ?_ hQuadN⟩
    intro θ hθ
    obtain ⟨r, hAlt⟩ := mem_adaptiveParamSet_iff.mp hθ
    exact (mem_altParamSet_iff.mp hAlt).1
  exact ⟨n, θHat, εTilde, rStar, hn_pos, hNz, hOrth, hSame, hDisj, hStrictLt, hPow,
    separationCurve_of_powerful hPow⟩

/-- **Lemma 4 (`\label{lemma:lowerbound_adaptive_test_orthogonal_predictions}`, sharp
spherical-cap regime)**: for $\alpha \ge 0$ and $\alpha + \beta < 1$, there exists $C > 0$ depending
only on $\alpha$ and $\beta$ such that for $0 < m$, $2 m \le d$, $0 < n$, nonzero orthogonal
predictions $\hat{\theta}$, any separation curve $\tilde{\epsilon}$ satisfying
`HasSameSeparationForEquivAccuracies`, and any $r_* \in \mathbb{R}_+^m$ in the spherical-cap regime
$S_{\tilde{\epsilon}(r_*)} \cap B_{r_*} \neq \emptyset$ for which either
$\tilde{\epsilon}(r_*) < \epsilon_{\mathrm{cap},*}(r_*)$ (`orthCapCriticalSep d n C θHat r_*`) or
the spherical-cap feasible set is empty ($\inf = +\infty$), the minimax testing risk satisfies
$R_*(\mathcal{P}(\tilde{\epsilon})) > \beta$ (so no valid test can be powerful). -/
theorem lemma_lowerbound_adaptive_test_orthogonal_predictions
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < m → 2 * m ≤ d → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)},
        IsNonzeroPredictions θHat → AreOrthogonalPredictions θHat →
      ∀ {εTilde : (Fin m → ℝ≥0) → ℝ},
        HasSameSeparationForEquivAccuracies θHat εTilde →
      ∀ (rStar : Fin m → ℝ≥0),
        (sepSphere d (εTilde rStar) ∩ predBall θHat rStar).Nonempty →
        (¬ {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat rStar).Nonempty ∧
            ENNReal.ofReal C * orthAdaptiveCapRate θHat ε rStar ≤ (n : ℝ≥0∞)}.Nonempty ∨
          εTilde rStar < orthCapCriticalSep d n C θHat rStar) →
        β < minimaxTestingRisk α {nullSeqMeasure d n} (adaptiveAltMeasures n θHat εTilde) ∧
          ¬ IsSeparationCurve n α β θHat εTilde := by
  obtain ⟨C, hC_pos, hD3⟩ :=
    lemma_point_lb_union_multiple_orthogonal_gaussian_seq_l2_testing hα hαβ
  refine ⟨C, hC_pos, fun {d m n} hm hdm hn {θHat} hNz hOrth {εTilde} hSame rStar hNe hSub ↦ ?_⟩
  have ⟨θ₀, hS₀, _⟩ := hNe
  have hε0 : 0 ≤ εTilde rStar := by rw [← mem_sepSphere_iff.mp hS₀]; exact norm_nonneg θ₀
  have hRateLt : (n : ℝ≥0∞) < ENNReal.ofReal C * orthAdaptiveCapRate θHat (εTilde rStar) rStar := by
    by_contra hGe
    have hLe : ENNReal.ofReal C * orthAdaptiveCapRate θHat (εTilde rStar) rStar ≤ (n : ℝ≥0∞) :=
      not_lt.mp hGe
    have hMem : εTilde rStar ∈ {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat rStar).Nonempty ∧
        ENNReal.ofReal C * orthAdaptiveCapRate θHat ε rStar ≤ (n : ℝ≥0∞)} := ⟨hε0, hNe, hLe⟩
    rcases hSub with hEmpty | hLt
    · exact hEmpty ⟨εTilde rStar, hMem⟩
    · have hCapLe : orthCapCriticalSep d n C θHat rStar ≤ εTilde rStar :=
        csInf_le ⟨0, fun _ h ↦ h.1⟩ hMem
      linarith
  have hRiskGt := hD3 hm hdm hn hNz hOrth hSame rStar hNe hRateLt
  exact ⟨hRiskGt, fun hSep ↦ not_le_of_gt hRiskGt (isSeparationCurve_iff.mp hSep)⟩

/-- **Theorem 4**: for
$\alpha \ge 0$ and $\alpha + \beta < 1$, there exists $C > 0$ depending only on $\alpha$ and
$\beta$ such that for $0 < m$, $2 m \le d$, $0 < n$, nonzero orthogonal predictions $\hat{\theta}$,
and any separation curve $\tilde{\epsilon}$ satisfying `HasSameSeparationForEquivAccuracies` and
`IsSeparationCurve n α β θHat εTilde`, every accuracy vector $r \in \mathbb{R}_+^m$ in the
spherical-cap regime $S_{\tilde{\epsilon}(r)} \cap B_r \neq \emptyset$ has a nonempty spherical-cap
rate set and satisfies `orthCapCriticalSep d n C θHat r ≤ εTilde r`. -/
theorem thm_lowerbound_adaptive_test_orthogonal_predictions
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d m n : ℕ}, 0 < m → 2 * m ≤ d → 0 < n →
      ∀ {θHat : Fin m → EuclideanSpace ℝ (Fin d)},
        IsNonzeroPredictions θHat → AreOrthogonalPredictions θHat →
      ∀ {εTilde : (Fin m → ℝ≥0) → ℝ},
        HasSameSeparationForEquivAccuracies θHat εTilde →
        IsSeparationCurve n α β θHat εTilde →
      ∀ (r : Fin m → ℝ≥0),
        (sepSphere d (εTilde r) ∩ predBall θHat r).Nonempty →
        {ε : ℝ | 0 ≤ ε ∧ (sepSphere d ε ∩ predBall θHat r).Nonempty ∧
            ENNReal.ofReal C * orthAdaptiveCapRate θHat ε r ≤ (n : ℝ≥0∞)}.Nonempty ∧
          orthCapCriticalSep d n C θHat r ≤ εTilde r := by
  obtain ⟨C, hC_pos, hLem⟩ := lemma_lowerbound_adaptive_test_orthogonal_predictions hα hαβ
  refine ⟨C, hC_pos, fun {d m n} hm hdm hn {θHat} hNz hOrth {εTilde} hSame hSep r hNe ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · by_contra hNotNe
    exact (hLem hm hdm hn hNz hOrth hSame r hNe (Or.inl hNotNe)).2 hSep
  · by_contra hNotLe
    exact (hLem hm hdm hn hNz hOrth hSame r hNe (Or.inr (not_le.mp hNotLe))).2 hSep

end Papers.arxiv_2608_10155
