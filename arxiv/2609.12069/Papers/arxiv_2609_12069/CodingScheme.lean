module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fay, Oron Sabag, "Feedback Capacity
   of Stationary Gaussian Channels: An Optimal Schalkwijk-Kailath Scheme", arXiv:2609.12069
   (v1), https://arxiv.org/abs/2609.12069. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2609_12069.MessageEmbedding
public import Papers.arxiv_2609_12069.RefinementChannel

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Capacity-Achieving Schalkwijk–Kailath Coding Scheme (Algorithm 1 & Proposition 1)

Formalizes Section III-A (Algorithm 1, and Proposition 1) of *Feedback Capacity of Stationary
Gaussian Channels: An Optimal
Schalkwijk–Kailath Scheme* (David Fay and Oron Sabag, `arXiv:2609.12069v1`) under standard Lean
axioms:

1. **Algorithm 1 blind decoder and closed-loop channel process (Section III-A)**:
   - Blind output-driven decoder state and statistic recursion `skAlgorithm1DecoderState`,
     nearest-neighbor PAM decoder `skAlgorithm1Decode`, and closed-loop channel output process
     `skClosedLoopOutputs`.
2. **Capacity achievability, doubly-exponential error decay, and power bound (Proposition 1)**:
   - Theorem `exists_doubly_exponential_sk_scheme` establishes that for every target rate
     $R < C_{\mathrm{FB}}(P)$ (in nats, matching `capacityObj`, and equivalent to base-2 rates under
     $\log 2$ scaling), Algorithm 1 achieves rate $\ge R$ for all $n \ge d + 1$, exhibits
     doubly-exponential maximal error probability decay $P_{e,\max}^{(n)} \le a \exp(-b \, 2^{c n})$
     for all sufficiently large $n$, satisfies total transmission energy $\le (n - d) P + K$ over
     the $n - d$ refinement steps plus $d$ embedding steps, and under finite zero-padding satisfies
     average power $\le P$ while maintaining rate $\ge R$.

## Main declarations

- `Papers.arxiv_2609_12069.skAlgorithm1DecoderState`,
  `Papers.arxiv_2609_12069.skAlgorithm1Decode`,
  `Papers.arxiv_2609_12069.skClosedLoopOutputs`.
- `Papers.arxiv_2609_12069.exists_doubly_exponential_sk_scheme`.

## Source correspondence

- Section III-A Algorithm 1: `skAlgorithm1DecoderState`,
  `skAlgorithm1Decode`, `skClosedLoopOutputs`.
- Section III-A Proposition 1 & Section IV-C (`\label{sec:proof_prop}`,
  `\eqref{eq:coordinate_mean_variance}`–`\eqref{eq:normalized_distance}`):
  `exists_doubly_exponential_sk_scheme`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder Matrix.Norms.Frobenius NNReal ENNReal

namespace Papers.arxiv_2609_12069

/-! ### Section 1: Algorithm 1 blind decoder and closed-loop outputs -/

section Algorithm1Defs

variable {d r : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
  (Kp KY : Matrix (Fin d) (Fin 1) ℝ)

/-- Blind decoder state and statistic recursion driven solely by received channel outputs
`y : ℕ → ℝ`: returns `(shathat_t, w_{max(t-d, 0)})` at time `t`. -/
noncomputable def skAlgorithm1DecoderState (W : Matrix (Fin d) (Fin r) ℝ)
    (J : Matrix (Fin r) (Fin r) ℝ) (y : ℕ → ℝ) : ℕ → (Fin d → ℝ) × (Fin r → ℝ)
  | 0 => (0, 0)
  | t + 1 => let prev := skAlgorithm1DecoderState W J y t
    if t < d then (embeddingDecoderStep F H Kp prev.1 (y t), 0) else
      let innov := y t - (H *ᵥ prev.1) 0; let w_next := prev.2 -
        ((J⁻¹ ^ (t - d + 1) * modalLeftPseudoInverse W * (Kp - KY)) *ᵥ fun _ ↦ innov)
      (decoderEstimateStep F H KY prev.1 (y t), w_next)

/-- Initial state of `skAlgorithm1DecoderState`. -/
@[simp, grind =]
theorem skAlgorithm1DecoderState_zero (W : Matrix (Fin d) (Fin r) ℝ)
    (J : Matrix (Fin r) (Fin r) ℝ) (y : ℕ → ℝ) :
    skAlgorithm1DecoderState F H Kp KY W J y 0 = (0, 0) := rfl

/-- One-step recursion of `skAlgorithm1DecoderState`. -/
@[simp, grind =]
theorem skAlgorithm1DecoderState_succ (W : Matrix (Fin d) (Fin r) ℝ)
    (J : Matrix (Fin r) (Fin r) ℝ) (y : ℕ → ℝ) (t : ℕ) :
    skAlgorithm1DecoderState F H Kp KY W J y (t + 1) =
      let prev := skAlgorithm1DecoderState F H Kp KY W J y t
      if t < d then (embeddingDecoderStep F H Kp prev.1 (y t), 0) else
        let innov := y t - (H *ᵥ prev.1) 0; let w_next := prev.2 -
          ((J⁻¹ ^ (t - d + 1) * modalLeftPseudoInverse W * (Kp - KY)) *ᵥ fun _ ↦ innov)
        (decoderEstimateStep F H KY prev.1 (y t), w_next) := rfl

/-- Blind nearest-neighbor PAM decoder mapping blocklength `n` and received channel outputs
`y : ℕ → ℝ` to the decoded message tuple without access to transmitted symbols or noise. -/
noncomputable def skAlgorithm1Decode (W : Matrix (Fin d) (Fin r) ℝ) (J : Matrix (Fin r) (Fin r) ℝ)
    (R_vec : Fin r → ℝ) (n : ℕ) (y : ℕ → ℝ) : ∀ j : Fin r, Fin (pamCard (R_vec j) n) :=
  fun j ↦ nearestNeighborDecode (R_vec j) n ((skAlgorithm1DecoderState F H Kp KY W J y n).2 j)

/-- Definitional formula for `skAlgorithm1Decode`. -/
theorem skAlgorithm1Decode_def (W : Matrix (Fin d) (Fin r) ℝ) (J : Matrix (Fin r) (Fin r) ℝ)
    (R_vec : Fin r → ℝ) (n : ℕ) (y : ℕ → ℝ) (j : Fin r) :
    skAlgorithm1Decode F H Kp KY W J R_vec n y j =
      nearestNeighborDecode (R_vec j) n ((skAlgorithm1DecoderState F H Kp KY W J y n).2 j) := rfl

/-- Closed-loop channel-output process `y_t = x_t + z_t` driven by message vector
`a_msg : Fin r → ℝ` and innovation sequence `e : ℕ → ℝ`. -/
noncomputable def skClosedLoopOutputs (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin r) ℝ) (a_msg : Fin r → ℝ)
    (e : ℕ → ℝ) : ℕ → ℝ
  | t =>
    let x_t := if ht : t < d then embeddingInput F H Kp W a_msg ⟨t, ht⟩
      else stationaryInputLaw Γ Sigmahat (observerState F Kp 0 e t) (observerState F Kp 0 e t -
          skRefinementMismatch F H Kp KY Γ Sigmahat W a_msg (fun s ↦ e (d + s)) (t - d)) 0
    channelOutput x_t (observerOutput F H Kp 0 e t)

/-- Definitional formula for `skClosedLoopOutputs`. -/
theorem skClosedLoopOutputs_def (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (W : Matrix (Fin d) (Fin r) ℝ) (a_msg : Fin r → ℝ)
    (e : ℕ → ℝ) (t : ℕ) :
    skClosedLoopOutputs F H Kp KY Γ Sigmahat W a_msg e t =
      channelOutput
        (if ht : t < d then embeddingInput F H Kp W a_msg ⟨t, ht⟩
         else stationaryInputLaw Γ Sigmahat (observerState F Kp 0 e t)
           (observerState F Kp 0 e t -
             skRefinementMismatch F H Kp KY Γ Sigmahat W a_msg (fun s ↦ e (d + s)) (t - d)) 0)
        (observerOutput F H Kp 0 e t) := rfl

end Algorithm1Defs

/-! ### Section 2: Coupling, Gaussian tail, power, and doubly-exponential error bounds -/

section CodingHelpers

variable {d r : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ}
  {Kp : Matrix (Fin d) (Fin 1) ℝ} {Ψ P : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ}
  {Sigmahat : Matrix (Fin d) (Fin d) ℝ} {U_eig : Matrix (Fin d) (Fin r) ℝ}
  {Lambda T J : Matrix (Fin r) (Fin r) ℝ}

private lemma skAlgorithm1_closed_loop_coupling {KY : Matrix (Fin d) (Fin 1) ℝ}
    {W : Matrix (Fin d) (Fin r) ℝ} {a_msg : Fin r → ℝ}
    (hemb_d : embeddingMismatchSeq F H Kp (embeddingInput F H Kp W a_msg) d = W *ᵥ a_msg)
    (e : ℕ → ℝ) :
    let y := skClosedLoopOutputs F H Kp KY Γ Sigmahat W a_msg e
    (∀ t ≤ d, observerState F Kp 0 e t - (skAlgorithm1DecoderState F H Kp KY W J y t).1 =
        embeddingMismatchSeq F H Kp (embeddingInput F H Kp W a_msg) t) ∧ (∀ m : ℕ,
      observerState F Kp 0 e (d + m) - (skAlgorithm1DecoderState F H Kp KY W J y (d + m)).1 =
        skRefinementMismatch F H Kp KY Γ Sigmahat W a_msg (fun s ↦ e (d + s)) m ∧
      (skAlgorithm1DecoderState F H Kp KY W J y (d + m)).2 =
        skDecoderStat F H Kp KY Γ Sigmahat W J a_msg (fun s ↦ e (d + s)) m) := by
  intro y
  have hemb : ∀ t ≤ d, observerState F Kp 0 e t - (skAlgorithm1DecoderState F H Kp KY W J y t).1 =
        embeddingMismatchSeq F H Kp (embeddingInput F H Kp W a_msg) t := by
    intro t ht; induction t with | zero => simp [skAlgorithm1DecoderState] | succ t ih =>
      have htd : t < d := ht; rw [skAlgorithm1DecoderState]; simp only [htd, ↓reduceIte]
      rw [show y t = channelOutput (embeddingInput F H Kp W a_msg ⟨t, htd⟩)
            (observerOutput F H Kp 0 e t) by
          dsimp only [y]; rw [skClosedLoopOutputs]; simp only [htd, ↓reduceDIte],
        observerState_sub_embeddingDecoderStep, ih htd.le, embeddingMismatchSeq_succ]
      simp only [htd, ↓reduceDIte]
  refine ⟨hemb, fun m ↦ ?_⟩; induction m with
  | zero => rw [Nat.add_zero]; refine ⟨by rw [hemb d le_rfl, skRefinementMismatch_zero, hemb_d], ?_⟩
            cases d with | zero => rfl | succ _ => simp [skAlgorithm1DecoderState]
  | succ m ih =>
    rcases ih with ⟨ih_Δ, ih_w⟩; have hnot : ¬ (d + m < d) := by omega
    have hy_dm : y (d + m) = channelOutput (stationaryInputLaw Γ Sigmahat
        (observerState F Kp 0 e (d + m)) (skAlgorithm1DecoderState F H Kp KY W J y (d + m)).1 0)
        (observerOutput F H Kp 0 e (d + m)) := by
      dsimp only [y]; rw [skClosedLoopOutputs]
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]; congr 1; rw [← ih_Δ, sub_sub_cancel]
    rw [show d + (m + 1) = (d + m) + 1 by omega, skAlgorithm1DecoderState]
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    exact ⟨by rw [hy_dm, skRefinementMismatchStep_eq_observerState_sub_decoderEstimateStep, ih_Δ,
      skRefinementMismatch_succ], by
      rw [ih_w, skDecoderStat_succ, skDecoderStatStep_def]; congr 1; ext _
      simp only [hy_dm, channelOutput_def, stationaryInputLaw_def, observerOutput_def,
        activeFeedbackH_def, add_mulVec, Pi.add_apply, ← ih_Δ, mulVec_sub, Pi.sub_apply]; abel⟩

private lemma schurStable_geometric_norm_bound {JY : Matrix (Fin r) (Fin r) ℝ}
    (hJY : JY.IsSchurStable) :
    ∃ (C_JY q_JY : ℝ), 0 < C_JY ∧ 0 ≤ q_JY ∧ q_JY < 1 ∧ ∀ m : ℕ, ‖JY ^ m‖ ≤ C_JY * q_JY ^ m := by
  by_cases hr : r = 0
  · subst hr; exact ⟨1, 0, zero_lt_one, le_rfl, zero_lt_one, fun m ↦ by
      rw [show JY ^ m = 0 by ext i; exact i.elim0, norm_zero]; positivity⟩
  · have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
    have hrad := Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hJY
    set ρ_JY := (spectralRadius ℂ (JY.map Complex.ofRealHom)).toReal
    have hρ_lt1 : ρ_JY < 1 := (ENNReal.toReal_lt_toReal hrad.ne_top ENNReal.one_ne_top).mpr hrad
    set q := (ρ_JY + 1) / 2; set q2 := (q + 1) / 2
    have hρ_nn : 0 ≤ ρ_JY := ENNReal.toReal_nonneg
    have hq_pos : 0 < q := by dsimp only [q]; linarith
    have hq_lt_q2 : q < q2 := by dsimp only [q2, q]; linarith
    have hspec_le : spectralRadius ℂ (JY.map Complex.ofRealHom) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_toReal hrad.ne_top]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [q]; linarith)
    obtain ⟨C_JY, hC1, hbound⟩ := frobenius_norm_pow_le_of_smul_schurStable (hq_pos.trans hq_lt_q2)
      (spectralRadius_smul_lt_one_of_le hq_pos hspec_le hq_lt_q2)
    exact ⟨C_JY, q2, zero_lt_one.trans_le hC1, (hq_pos.trans hq_lt_q2).le,
      by dsimp only [q2, q]; linarith, hbound⟩

private lemma gaussianReal_zero_one_measureReal_Ici_le {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Set.Ici t) ≤ (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (((by fun_prop : Continuous fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-s ^ 2 / 2)).tendsto t).comp
      (by simpa only [sub_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))).const_mul t))
    (Eventually.of_forall fun m ↦ ?_)
  set s := t * (1 - 1 / ((m : ℝ) + 2)); have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hs_lt : s < t := by dsimp only [s]; nlinarith [show 0 < 1 / ((m : ℝ) + 2) by positivity]
  exact (measureReal_mono (Set.Ici_subset_Ioi.mpr hs_lt)).trans
    ((gaussianQ_eq_measureReal_Ioi s).symm.trans_le (gaussianQ_le_half_mul_exp_neg_sq_div_two
      (mul_nonneg ht.le (sub_nonneg.mpr ((div_le_one hm_pos).mpr (by linarith))))))

private lemma gaussianReal_abs_ge_le {μ : ℝ} {v : ℝ≥0} {d_half : ℝ}
    (hμ_lt : |μ| < d_half) {B : ℝ} (hB_pos : 0 < B) (hv_le : (v : ℝ) ≤ B ^ 2) :
    (gaussianReal μ v).real {x : ℝ | d_half ≤ |x|} ≤
      2 * Real.exp (-((d_half - |μ|) / B) ^ 2 / 2) := by
  by_cases hv0 : v = 0
  · subst hv0; rw [gaussianReal_zero_var, Measure.dirac_real_apply,
      Set.indicator_of_notMem (a := μ) (s := {x : ℝ | d_half ≤ |x|})
        (Set.notMem_ofPred_iff.mpr (not_le.mpr hμ_lt))]
    positivity
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
    set σ := Real.sqrt (v : ℝ); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have hσ_le : σ ≤ B := by rw [← Real.sqrt_sq hB_pos.le]; exact Real.sqrt_le_sqrt hv_le
    set t := (d_half - |μ|) / σ
    have ht_ge : (d_half - |μ|) / B ≤ t := div_le_div_of_nonneg_left (by linarith) hσ_pos hσ_le
    have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by linarith) hB_pos) ht_ge
    let Z : ℝ → ℝ := fun x ↦ (x - μ) / σ
    have hZ_law : HasLaw Z (gaussianReal 0 1) (gaussianReal μ v) := by
      have hdiv := gaussianReal_div_const
        (gaussianReal_sub_const (HasLaw.id (μ := gaussianReal μ v)) μ) σ
      have hv_denom : NNReal.mk (σ ^ 2) (sq_nonneg σ) = v := Subtype.ext (Real.sq_sqrt hv_pos.le)
      have hv_eq : v / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 := by rw [hv_denom]; exact div_self hv0
      simpa only [id_eq, sub_self, zero_div, hv_eq] using hdiv
    have hsub : {x : ℝ | d_half ≤ |x|} ⊆ {x : ℝ | t ≤ Z x} ∪ {x : ℝ | t ≤ (-Z) x} := by
      intro x hx; simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hx ⊢
      have habs : d_half - |μ| ≤ |x - μ| := by
        linarith [show |x| ≤ |x - μ| + |μ| by simpa [sub_add_cancel] using abs_add_le (x - μ) μ]
      have hZ_abs : t ≤ |Z x| := by
        dsimp only [t, Z]; rw [abs_div, abs_of_pos hσ_pos]
        exact div_le_div_of_nonneg_right habs hσ_pos.le
      rcases le_total 0 (Z x) with hp | hn
      · left; rwa [abs_of_nonneg hp] at hZ_abs
      · right; rwa [abs_of_nonpos hn] at hZ_abs
    have h1 := (hZ_law.measureReal_eq (p := fun y ↦ t ≤ y) measurableSet_Ici).trans_le
      (gaussianReal_zero_one_measureReal_Ici_le ht_pos)
    have h2 := ((by simpa using gaussianReal_neg hZ_law : HasLaw (-Z) _ _).measureReal_eq
      (p := fun y ↦ t ≤ y) measurableSet_Ici).trans_le
      (gaussianReal_zero_one_measureReal_Ici_le ht_pos)
    have hexp_mono : Real.exp (-t ^ 2 / 2) ≤ Real.exp (-((d_half - |μ|) / B) ^ 2 / 2) := by
      rw [Real.exp_le_exp]; have : 0 ≤ (d_half - |μ|) / B := div_nonneg (by linarith) hB_pos.le
      nlinarith
    have := measureReal_mono hsub (μ := gaussianReal μ v)
    have := measureReal_union_le (μ := gaussianReal μ v) {x : ℝ | t ≤ Z x} {x : ℝ | t ≤ (-Z) x}
    linarith [Real.exp_nonneg (-t ^ 2 / 2)]

private lemma pamVector_euclidean_norm_le (R_vec : Fin r → ℝ) (n : ℕ)
    (θ : ∀ j : Fin r, Fin (pamCard (R_vec j) n)) :
    ‖WithLp.toLp 2 (pamVector R_vec n θ)‖ ≤ Real.sqrt (r : ℝ) / 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  refine (Finset.sum_le_card_nsmul _ _ ((1 / 2 : ℝ) ^ 2) fun j _ ↦ ?_).trans
    (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact le_of_eq (by ring))
  rw [Real.norm_eq_abs, sq_abs]
  exact sq_le_sq.mpr (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (abs_pamPoint_le_half (R_vec j) n (θ j)))

private lemma sk_rate_and_padding_bounds {R_vec : Fin r → ℝ} {R R_target K : ℝ}
    (hR_lt : R < R_target) (hR_sum : ∑ j : Fin r, R_vec j = R_target) :
    (∀ n : ℕ, d + 1 ≤ n → R ≤ (1 / (n : ℝ)) *
        Real.log (Fintype.card (∀ j : Fin r, Fin (pamCard (R_vec j) n)) : ℝ)) ∧
    ∃ N_rate : ℕ, ∀ n : ℕ, N_rate ≤ n → R ≤ (1 / ((n + ⌈K / P⌉₊ : ℕ) : ℝ)) *
        Real.log (Fintype.card (∀ j : Fin r, Fin (pamCard (R_vec j) n)) : ℝ) := by
  have hlog_ge : ∀ n : ℕ, (n : ℝ) * R_target ≤
      Real.log (Fintype.card (∀ j : Fin r, Fin (pamCard (R_vec j) n)) : ℝ) := fun n ↦ by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    rw [Real.log_prod (fun j _ ↦ Nat.cast_ne_zero.mpr (pamCard_pos _ _).ne'), ← hR_sum,
      Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ log_pamCard_ge (R_vec j) n
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hn_pos]
    exact (mul_le_mul_of_nonneg_right hR_lt.le hn_pos.le).trans (by rw [mul_comm]; exact hlog_ge n)
  · set N_pad := ⌈K / P⌉₊
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + N_pad : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (N_pad : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop (N_pad : ℝ) tendsto_natCast_atTop_atTop))
      rw [sub_zero] at h2; refine h2.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hden : (n : ℝ) + (N_pad : ℝ) ≠ 0 := by positivity
      push_cast; rw [sub_eq_iff_eq_add, ← add_div, eq_comm, div_eq_one_iff_eq hden]
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + N_pad : ℕ) : ℝ)) * R_target) atTop
        (𝓝 R_target) := by simpa only [one_mul] using hdiv.mul_const R_target
    obtain ⟨N_rate, hN_rate⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hR_lt))
    refine ⟨max N_rate (d + 1), fun n hn ↦ ?_⟩
    have hntot_pos : (0 : ℝ) < ((n + N_pad : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hntot_pos]
    exact ((mul_le_mul_of_nonneg_right (hN_rate n ((le_max_left _ _).trans hn)).le
      hntot_pos.le).trans_eq (by field_simp [hntot_pos.ne'])).trans (hlog_ge n)

private structure SKContractionBound (F : Matrix (Fin d) (Fin d) ℝ) (H : Matrix (Fin 1) (Fin d) ℝ)
    (Kp : Matrix (Fin d) (Fin 1) ℝ) (Ψ P : ℝ) (Γ : Matrix (Fin 1) (Fin d) ℝ)
    (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (U_eig : Matrix (Fin d) (Fin r) ℝ)
    (T J : Matrix (Fin r) (Fin r) ℝ) : Type where
  hschurLMI : schurLMI F H Kp Ψ P Γ Sigmahat = 0
  hJ_unit : IsUnit J
  C_JY : ℝ
  q_JY : ℝ
  hC_JY_pos : 0 < C_JY
  hq_JY_nn : 0 ≤ q_JY
  hq_JY_lt1 : q_JY < 1
  hJY_pow_norm : ∀ m : ℕ, ‖(modalLeftPseudoInverse (U_eig * T) *
    (F - gainY F H Kp Ψ P Γ Sigmahat * activeFeedbackH H Γ Sigmahat) * (U_eig * T)) ^ m‖ ≤
    C_JY * q_JY ^ m

private lemma sk_total_energy_bound
    (hQ : (decisionMatrix P Γ Sigmahat).PosSemidef) (hΨ : 0 < Ψ)
    (hM0 : feedbackIndepVar P Γ Sigmahat = 0) (hUtU : U_eigᵀ * U_eig = 1)
    (hLambda_pos : Lambda.PosDef) (hSigma_fac : Sigmahat = U_eig * Lambda * U_eigᵀ)
    (hSigma_range : U_eig * U_eigᵀ = Sigmahat.hermitianRangeProj)
    (hSigma_pinv : Sigmahat.hermitianPseudoInverse = U_eig * Lambda⁻¹ * U_eigᵀ)
    (hT_unit : IsUnit T)
    (hFpW : activeClosedLoopFp F H Kp Γ Sigmahat * (U_eig * T) = (U_eig * T) * J)
    (hb : SKContractionBound F H Kp Ψ P Γ Sigmahat U_eig T J) (R_vec : Fin r → ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {Prob : Measure Ω} {e : ℕ → Ω → ℝ} (he_indep : iIndepFun e Prob)
    (he_law : ∀ m : ℕ, HasLaw (e m) (gaussianReal 0 ⟨Ψ, hΨ.le⟩) Prob)
    (n : ℕ) (θ : ∀ j : Fin r, Fin (pamCard (R_vec j) n)) :
    let W := U_eig * T; let KY := gainY F H Kp Ψ P Γ Sigmahat; let a_msg := pamVector R_vec n θ
    let K := (‖(embeddingControlMatrix F H Kp).pinv * W‖ * (Real.sqrt (r : ℝ) / 2)) ^ 2 +
      (‖Γ * Sigmahat.hermitianPseudoInverse * W‖ * hb.C_JY * (Real.sqrt (r : ℝ) / 2)) ^ 2 *
        (1 - hb.q_JY ^ 2)⁻¹
    (∑ t : Fin d, (embeddingInput F H Kp W a_msg t) ^ 2) + (∑ m ∈ Finset.range (n - d),
        ∫ ω, (((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ
          skRefinementMismatch F H Kp KY Γ Sigmahat W a_msg (fun s ↦ e (d + s) ω) m) 0) ^ 2
          ∂Prob) ≤ ((n - d : ℕ) : ℝ) * P + K := by
  intro W KY a_msg K; have : IsProbabilityMeasure Prob := he_indep.isProbabilityMeasure
  set W_pinv := modalLeftPseudoInverse W; set Htilde := activeFeedbackH H Γ Sigmahat
  set JY := W_pinv * (F - KY * Htilde) * W; set BY := W_pinv * (Kp - KY)
  set g_row := Γ * Sigmahat.hermitianPseudoInverse * W
  set C_μ := ‖g_row‖ * hb.C_JY * (Real.sqrt (r : ℝ) / 2)
  have hemb_energy : (∑ t : Fin d, (embeddingInput F H Kp W a_msg t) ^ 2) ≤
      (‖(embeddingControlMatrix F H Kp).pinv * W‖ * (Real.sqrt (r : ℝ) / 2)) ^ 2 := by
    rw [show (∑ t : Fin d, (embeddingInput F H Kp W a_msg t) ^ 2) =
        ‖WithLp.toLp 2 (((embeddingControlMatrix F H Kp).pinv * W) *ᵥ a_msg)‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs, embeddingInput_def, mulVec_mulVec]]; gcongr
    exact (frobenius_mulVec_le _ a_msg).trans
      (mul_le_mul_of_nonneg_left (pamVector_euclidean_norm_le R_vec n θ) (norm_nonneg _))
  have href_step : ∀ m : ℕ, ∫ ω, (((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ
        skRefinementMismatch F H Kp KY Γ Sigmahat W a_msg (fun s ↦ e (d + s) ω) m) 0) ^ 2
        ∂Prob ≤ P + C_μ ^ 2 * (hb.q_JY ^ 2) ^ m := by
    intro m; let X_m : Ω → ℝ := fun ω ↦ ((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ
      skRefinementMismatch F H Kp KY Γ Sigmahat W a_msg (fun s ↦ e (d + s) ω) m) 0
    let μ_X := ((g_row * JY ^ m) *ᵥ a_msg) 0
    have hsandwich := refinementCovSeq_loewner_sandwich hQ hΨ hM0 hUtU hLambda_pos hSigma_fac
      hSigma_range hSigma_pinv hT_unit hFpW hb.hschurLMI m
    let v_X : ℝ≥0 := ⟨(g_row * refinementCovSeq JY BY Ψ m * g_rowᵀ) 0 0,
      psd_quad_mul_transpose_diag_nonneg hsandwich.1 g_row 0⟩
    have hX_law : HasLaw X_m (gaussianReal μ_X v_X) Prob :=
      (effective_channel_proj_hasLaw hQ hΨ hM0 hUtU hLambda_pos hSigma_fac hSigma_range
        hSigma_pinv hT_unit hFpW hb.hschurLMI hb.hJ_unit (he_indep.precomp (add_right_injective d))
        (fun s ↦ he_law (d + s)) a_msg m g_row 0).congr (Eventually.of_forall fun ω ↦ by
        have hinv' := congrArg ((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ ·)
          (effective_channel_invariant hQ hΨ hM0 hUtU hLambda_pos hSigma_fac hSigma_range
            hSigma_pinv hT_unit hFpW hb.hJ_unit a_msg (fun s ↦ e (d + s) ω) m).1
        simp only [mulVec_mulVec, ← Matrix.mul_assoc] at hinv'
        rw [Matrix.mul_assoc (Γ * Sigmahat.hermitianPseudoInverse) U_eig T] at hinv'
        dsimp only [X_m, g_row, W, KY]; exact congrFun hinv'.symm 0)
    have hv_le_P : (v_X : ℝ) ≤ P := by
      have hdiff := psd_quad_mul_transpose_diag_nonneg hsandwich.2 g_row 0
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, modal_feedback_cov_identity
        hUtU hLambda_pos hSigma_fac hSigma_pinv hT_unit] at hdiff
      have hM := hM0; rw [feedbackIndepVar_def, schurQ_def, sub_eq_zero] at hM
      change 0 ≤ (Γ * Sigmahat.hermitianPseudoInverse * Γᵀ) 0 0 - (v_X : ℝ) at hdiff; linarith
    have hvsub := variance_eq_sub (hX_law.memLp (memLp_id_gaussianReal 2))
    rw [hX_law.variance_eq, variance_id_gaussianReal, hX_law.integral_eq,
      integral_id_gaussianReal] at hvsub
    change (v_X : ℝ) = (∫ ω, X_m ω ^ 2 ∂Prob) - μ_X ^ 2 at hvsub
    have hμ_sq : μ_X ^ 2 ≤ (C_μ * hb.q_JY ^ m) ^ 2 := by
      have hCμ_nn : 0 ≤ C_μ :=
        mul_nonneg (mul_nonneg (norm_nonneg _) hb.hC_JY_pos.le) (by positivity)
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (mul_nonneg hCμ_nn (pow_nonneg hb.hq_JY_nn m))]
      have hμ_eq : |μ_X| = ‖WithLp.toLp 2 ((g_row * JY ^ m) *ᵥ a_msg)‖ := by
        rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      exact (hμ_eq.trans_le (frobenius_mulVec_le _ _)).trans ((mul_le_mul ((frobenius_norm_mul
        g_row (JY ^ m)).trans (mul_le_mul_of_nonneg_left (hb.hJY_pow_norm m) (norm_nonneg _)))
        (pamVector_euclidean_norm_le R_vec n θ) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
        (mul_nonneg hb.hC_JY_pos.le (pow_nonneg hb.hq_JY_nn m)))).trans_eq
        (by dsimp only [C_μ]; ring))
    rw [show C_μ ^ 2 * (hb.q_JY ^ 2) ^ m = (C_μ * hb.q_JY ^ m) ^ 2 by
      dsimp only [C_μ]; rw [← pow_mul, mul_comm 2 m]; ring]; linarith
  have hq2_lt1 : hb.q_JY ^ 2 < 1 := by have := hb.hq_JY_nn; have := hb.hq_JY_lt1; nlinarith
  have hgeom_sum : ∑ m ∈ Finset.range (n - d), (hb.q_JY ^ 2) ^ m ≤ (1 - hb.q_JY ^ 2)⁻¹ :=
    ((summable_geometric_of_lt_one (sq_nonneg _) hq2_lt1).sum_le_tsum (Finset.range (n - d))
      fun _ _ ↦ by positivity).trans_eq (tsum_geometric_of_lt_one (sq_nonneg _) hq2_lt1)
  calc _ ≤ (‖(embeddingControlMatrix F H Kp).pinv * W‖ * (Real.sqrt (r : ℝ) / 2)) ^ 2 +
          ∑ m ∈ Finset.range (n - d), (P + C_μ ^ 2 * (hb.q_JY ^ 2) ^ m) :=
        add_le_add hemb_energy (Finset.sum_le_sum fun m _ ↦ href_step m)
    _ = ((n - d : ℕ) : ℝ) * P + ((‖(embeddingControlMatrix F H Kp).pinv * W‖ *
          (Real.sqrt (r : ℝ) / 2)) ^ 2 + C_μ ^ 2 * ∑ m ∈ Finset.range (n - d),
          (hb.q_JY ^ 2) ^ m) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]; ring
    _ ≤ ((n - d : ℕ) : ℝ) * P + K := by dsimp only [K, C_μ, g_row]; gcongr

private lemma dotProduct_le_frobenius {m n : ℕ} (u : Fin m → ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : |u ⬝ᵥ (M *ᵥ v)| ≤ ‖WithLp.toLp 2 u‖ * (‖M‖ * ‖WithLp.toLp 2 v‖) := by
  rw [← show inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 (M *ᵥ v)) = u ⬝ᵥ (M *ᵥ v) by
    simp [PiLp.inner_apply, dotProduct, mul_comm]]; exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (frobenius_mulVec_le M v) (norm_nonneg _))

private lemma frobenius_quad_diag_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin m) :
    (A * M * Aᵀ) j j ≤ ‖M‖ * ‖WithLp.toLp 2 (A j)‖ ^ 2 := by
  rw [show (A * M * Aᵀ) j j = (A j) ⬝ᵥ (M *ᵥ (A j)) by
    simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.mul_sum,
      Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]
  exact (le_abs_self _).trans ((dotProduct_le_frobenius _ _ _).trans_eq (by ring))

private lemma exists_doubly_exponential_error_bound
    (hQ : (decisionMatrix P Γ Sigmahat).PosSemidef) (hΨ : 0 < Ψ)
    (hM0 : feedbackIndepVar P Γ Sigmahat = 0) (hUtU : U_eigᵀ * U_eig = 1)
    (hLambda_pos : Lambda.PosDef) (hSigma_fac : Sigmahat = U_eig * Lambda * U_eigᵀ)
    (hSigma_range : U_eig * U_eigᵀ = Sigmahat.hermitianRangeProj)
    (hSigma_pinv : Sigmahat.hermitianPseudoInverse = U_eig * Lambda⁻¹ * U_eigᵀ)
    (hT_unit : IsUnit T)
    (hFpW : activeClosedLoopFp F H Kp Γ Sigmahat * (U_eig * T) = (U_eig * T) * J)
    (hb : SKContractionBound F H Kp Ψ P Γ Sigmahat U_eig T J) {ρ : Fin r → ℝ}
    (hρ_gt : ∀ j : Fin r, 1 < ρ j) {c_J : ℝ} (hc_J_pos : 0 < c_J)
    (hJ_col : ∀ (m : ℕ) (j : Fin r),
      ‖WithLp.toLp 2 ((J⁻¹ ^ m) j)‖ ≤ c_J * ((m + 1 : ℝ) ^ (r - 1)) * (ρ j)⁻¹ ^ m)
    {R_vec : Fin r → ℝ} (hR_lt : ∀ j : Fin r, R_vec j < Real.log (ρ j))
    (hemb_all : ∀ a : Fin r → ℝ,
      embeddingMismatchSeq F H Kp (embeddingInput F H Kp (U_eig * T) a) d = (U_eig * T) *ᵥ a) :
    let W := U_eig * T; let KY := gainY F H Kp Ψ P Γ Sigmahat
    let decode := skAlgorithm1Decode F H Kp KY W J R_vec
    ∃ (a b c : ℝ) (N_err : ℕ), 0 < a ∧ 0 < b ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω} {e : ℕ → Ω → ℝ}, iIndepFun e Prob →
        (∀ m : ℕ, HasLaw (e m) (gaussianReal 0 ⟨Ψ, hΨ.le⟩) Prob) →
        ∀ (n : ℕ), max (d + 1) N_err ≤ n → ∀ (θ : ∀ j : Fin r, Fin (pamCard (R_vec j) n)),
          Prob.real {ω : Ω | decode n (skClosedLoopOutputs F H Kp KY Γ Sigmahat W
            (pamVector R_vec n θ) (fun m ↦ e m ω)) ≠ θ} ≤
            a * Real.exp (-b * (2 : ℝ) ^ (c * (n : ℝ))) := by
  intro W KY decode; by_cases hr : r = 0
  · refine ⟨1, 1, 1, 0, zero_lt_one, zero_lt_one, zero_lt_one, fun _ _ n _ θ ↦ ?_⟩
    have : Subsingleton (∀ j : Fin r, Fin (pamCard (R_vec j) n)) := by subst hr; infer_instance
    rw [show {ω | decode n (skClosedLoopOutputs F H Kp KY Γ Sigmahat W
          (pamVector R_vec n θ) (fun m ↦ _)) ≠ θ} = ∅ by
        ext ω; simp [Subsingleton.elim (decode n _) θ], measureReal_empty]; positivity
  · have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
    set W_pinv := modalLeftPseudoInverse W; set ρ_max := Finset.univ.sup' Finset.univ_nonempty ρ
    set Δ_min := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin r ↦ Real.log (ρ j) - R_vec j)
    have hΔ_pos : 0 < Δ_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_pos.mpr (hR_lt j)
    set δ := Δ_min / (4 * Real.log 2)
    have hδ_pos : 0 < δ := div_pos hΔ_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    set C_err := c_J * (hb.C_JY * (Real.sqrt (r : ℝ) / 2) +
      Real.sqrt ‖W_pinv * Sigmahat * W_pinvᵀ‖ + 1)
    have hC_err_pos : 0 < C_err := mul_pos hc_J_pos (by have := hb.hC_JY_pos; positivity)
    have htend : Tendsto (fun k : ℕ ↦ (8 * C_err * ρ_max ^ d) * (((k + 1 : ℝ) ^ (r - 1)) *
        ((Real.exp (3 * Δ_min / 4))⁻¹) ^ k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_poly_mul_pow_zero (r - 1) (by positivity)
        (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (by linarith)))).const_mul _
    obtain ⟨N_err, hN_err⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
    refine ⟨2 * (r : ℝ), 1 / 2, 2 * δ, N_err, by positivity, by norm_num, by positivity,
      fun {Ω} _ {Prob} {e} he_indep he_law n hn θ ↦ ?_⟩
    have : IsProbabilityMeasure Prob := he_indep.isProbabilityMeasure
    have hsmall := hN_err n ((le_max_right _ _).trans hn)
    calc Prob.real _
        ≤ Prob.real (⋃ j : Fin r, {ω | decode n (skClosedLoopOutputs F H Kp KY Γ Sigmahat W
            (pamVector R_vec n θ) (fun m ↦ e m ω)) j ≠ θ j}) := measureReal_mono fun ω hω ↦ by
          simpa only [Set.mem_ofPred_eq, ne_eq, funext_iff, not_forall, Set.mem_iUnion] using hω
      _ ≤ ∑ j : Fin r, Prob.real {ω | decode n (skClosedLoopOutputs F H Kp KY Γ Sigmahat W
            (pamVector R_vec n θ) (fun m ↦ e m ω)) j ≠ θ j} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin r, 2 * Real.exp (-(1 / 2 : ℝ) * (2 : ℝ) ^ (2 * δ * (n : ℝ))) := ?_
      _ = (2 * (r : ℝ)) * Real.exp (-(1 / 2 : ℝ) * (2 : ℝ) ^ (2 * δ * (n : ℝ))) := by simp; ring
    refine Finset.sum_le_sum fun j _ ↦ ?_; by_cases hRj : R_vec j ≤ 0
    · rw [show {ω : Ω | decode n (skClosedLoopOutputs F H Kp KY Γ Sigmahat W
          (pamVector R_vec n θ) (fun m ↦ e m ω)) j ≠ θ j} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact nearestNeighborDecode_eq_of_lt (R_vec j) n _ (θ j) (Or.inl hRj), measureReal_empty]
      positivity
    · push Not at hRj; set k := n - d; set a_msg := pamVector R_vec n θ
      set d_half := pamSpacing (R_vec j) n / 2; set S_W_norm := ‖W_pinv * Sigmahat * W_pinvᵀ‖
      set B_jn := C_err * ((k + 1 : ℝ) ^ (r - 1)) * (ρ j)⁻¹ ^ k
      have hρj_pos : 0 < ρ j := zero_lt_one.trans (hρ_gt j)
      have hB_pos : 0 < B_jn := by positivity
      let JY := W_pinv * (F - KY * activeFeedbackH H Γ Sigmahat) * W
      obtain ⟨v_jk, hv_eq, hlaw_j⟩ := effective_channel_gaussian_law hQ hΨ hM0 hUtU hLambda_pos
        hSigma_fac hSigma_range hSigma_pinv hT_unit hFpW hb.hschurLMI hb.hJ_unit
        (he_indep.precomp (add_right_injective d)) (fun s ↦ he_law (d + s)) a_msg k j
      have hμ_bound : |-(((J⁻¹ ^ k * JY ^ k) *ᵥ a_msg) j)| ≤ B_jn := by
        rw [abs_neg, ← mulVec_mulVec]
        have h1 := (dotProduct_le_frobenius ((J⁻¹ ^ k) j) (JY ^ k) a_msg).trans (mul_le_mul
          (hJ_col k j) (mul_le_mul ((hb.hJY_pow_norm k).trans (mul_le_of_le_one_right
            hb.hC_JY_pos.le (pow_le_one₀ hb.hq_JY_nn hb.hq_JY_lt1.le)))
            (pamVector_euclidean_norm_le R_vec n θ) (norm_nonneg _) hb.hC_JY_pos.le)
          (by positivity) (by positivity))
        have hfac : 0 ≤ c_J * ((k + 1 : ℝ) ^ (r - 1) * (ρ j)⁻¹ ^ k) :=
          mul_nonneg hc_J_pos.le (by positivity)
        change |(J⁻¹ ^ k) j ⬝ᵥ (JY ^ k *ᵥ a_msg)| ≤
          c_J * (hb.C_JY * (Real.sqrt (r : ℝ) / 2) + Real.sqrt S_W_norm + 1) *
            ((k + 1 : ℝ) ^ (r - 1)) * (ρ j)⁻¹ ^ k; nlinarith [Real.sqrt_nonneg S_W_norm]
      have hv_bound : (v_jk : ℝ) ≤ B_jn ^ 2 := by
        rw [hv_eq]
        have hdiff := psd_quad_mul_transpose_diag_nonneg
          (refinementCovSeq_loewner_sandwich hQ hΨ hM0 hUtU hLambda_pos hSigma_fac hSigma_range
            hSigma_pinv hT_unit hFpW hb.hschurLMI k).2 (J⁻¹ ^ k) j
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply] at hdiff
        have hrow_le : Real.sqrt S_W_norm * ‖WithLp.toLp 2 ((J⁻¹ ^ k) j)‖ ≤ B_jn := by
          dsimp only [B_jn, C_err, S_W_norm]
          have h1 := mul_le_mul_of_nonneg_left (hJ_col k j) (Real.sqrt_nonneg S_W_norm)
          have h2 : 0 ≤ c_J * (hb.C_JY * (Real.sqrt (r : ℝ) / 2)) + c_J := by
            have := hb.hC_JY_pos; positivity
          nlinarith
        have hq := (frobenius_quad_diag_le (J⁻¹ ^ k) (W_pinv * Sigmahat * W_pinvᵀ) j).trans_eq
          (by rw [← Real.sq_sqrt (norm_nonneg _), ← mul_pow])
        nlinarith [pow_le_pow_left₀ (by positivity) hrow_le 2]
      have h2_pow : (2 : ℝ) ^ (δ * (n : ℝ)) = (Real.exp (Δ_min / 4)) ^ n := by
        rw [Real.rpow_def_of_pos two_pos, ← Real.exp_nat_mul]; congr 1
        dsimp only [δ]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      have hB_exp :
          (2 : ℝ) ^ (δ * (n : ℝ)) * B_jn ≤ (1 / 8 : ℝ) * Real.exp (-(n : ℝ) * R_vec j) := by
        have hsmall' : (8 * C_err * ρ_max ^ d) * ((n + 1 : ℝ) ^ (r - 1)) ≤
            (Real.exp (3 * Δ_min / 4)) ^ n := by
          have h := mul_lt_mul_of_pos_right hsmall (pow_pos (Real.exp_pos (3 * Δ_min / 4)) n)
          rw [one_mul, mul_assoc, mul_assoc, mul_assoc ((n + 1 : ℝ) ^ (r - 1)), ← mul_pow,
            inv_mul_cancel₀ (Real.exp_ne_zero _), one_pow, mul_one, ← mul_assoc] at h; exact h.le
        have hexp_gap : (Real.exp (Δ_min / 4)) ^ n * (Real.exp (3 * Δ_min / 4)) ^ n ≤
            (ρ j) ^ n * Real.exp (-(n : ℝ) * R_vec j) := by
          rw [← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.rpow_natCast (ρ j) n,
            Real.rpow_def_of_pos hρj_pos, ← Real.exp_add, Real.exp_le_exp]
          have := Finset.inf'_le (f := fun i : Fin r ↦ Real.log (ρ i) - R_vec i) (Finset.mem_univ j)
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
        have hle1 : (8 * C_err * (ρ j) ^ d) * ((k + 1 : ℝ) ^ (r - 1)) ≤
            (8 * C_err * ρ_max ^ d) * ((n + 1 : ℝ) ^ (r - 1)) := by
          have hρmax_le := Finset.le_sup' ρ (Finset.mem_univ j)
          have hkn : ((k + 1 : ℝ) ^ (r - 1)) ≤ ((n + 1 : ℝ) ^ (r - 1)) := by
            gcongr; exact_mod_cast (show k ≤ n by omega)
          have := hρj_pos.trans_le hρmax_le; gcongr
        have h1 : (8 * C_err * (ρ j) ^ d) * ((k + 1 : ℝ) ^ (r - 1)) * (2 : ℝ) ^ (δ * (n : ℝ)) ≤
            (ρ j) ^ n * Real.exp (-(n : ℝ) * R_vec j) := by
          rw [h2_pow, mul_comm _ ((Real.exp (Δ_min / 4)) ^ n)]
          exact ((mul_le_mul_of_nonneg_left hle1 (by positivity)).trans
            (mul_le_mul_of_nonneg_left hsmall' (by positivity))).trans hexp_gap
        rw [show (2 : ℝ) ^ (δ * (n : ℝ)) * B_jn = (1 / 8 : ℝ) * ((8 * C_err * (ρ j) ^ d) *
            ((k + 1 : ℝ) ^ (r - 1)) * (2 : ℝ) ^ (δ * (n : ℝ))) * (ρ j)⁻¹ ^ n by
          dsimp only [B_jn]; rw [show (ρ j)⁻¹ ^ k = (ρ j) ^ d * (ρ j)⁻¹ ^ n by
            rw [show n = d + k by dsimp [k]; omega, pow_add, ← mul_assoc, ← mul_pow,
              mul_inv_cancel₀ hρj_pos.ne', one_pow, one_mul]]; ring]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (by positivity)).trans_eq (by
          rw [show (1 / 8 : ℝ) * ((ρ j) ^ n * Real.exp (-(n : ℝ) * R_vec j)) * (ρ j)⁻¹ ^ n =
            (1 / 8 : ℝ) * Real.exp (-(n : ℝ) * R_vec j) * ((ρ j) ^ n * (ρ j)⁻¹ ^ n) by ring,
            ← mul_pow, mul_inv_cancel₀ hρj_pos.ne', one_pow, mul_one])
      have hratio :
          (2 : ℝ) ^ (δ * (n : ℝ)) * B_jn ≤ d_half - |-(((J⁻¹ ^ k * JY ^ k) *ᵥ a_msg) j)| := by
        have h2_ge1 : 1 ≤ (2 : ℝ) ^ (δ * (n : ℝ)) :=
          Real.one_le_rpow one_le_two (mul_nonneg hδ_pos.le (Nat.cast_nonneg n))
        have : (1 / 4 : ℝ) * Real.exp (-(n : ℝ) * R_vec j) ≤ d_half := by
          dsimp only [d_half]; linarith [pamSpacing_ge_half_exp hRj n]
        linarith [mul_le_mul_of_nonneg_right h2_ge1 hB_pos.le]
      have hsub_err : {ω : Ω | decode n (skClosedLoopOutputs F H Kp KY Γ Sigmahat W
            (pamVector R_vec n θ) (fun m ↦ e m ω)) j ≠ θ j} ⊆
          {ω : Ω | d_half ≤ |skDecoderStat F H Kp KY Γ Sigmahat W J a_msg
            (fun s ↦ e (d + s) ω) k j - a_msg j|} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra hlt; push Not at hlt; apply hω
        have hcoup := (skAlgorithm1_closed_loop_coupling (Γ := Γ) (Sigmahat := Sigmahat)
          (KY := KY) (J := J) (hemb_all a_msg) (fun m ↦ e m ω)).2 k
        have hdk : d + k = n := by change d + (n - d) = n; omega
        rw [hdk] at hcoup; dsimp only [decode, skAlgorithm1Decode, W, a_msg]; rw [hcoup.2]
        exact nearestNeighborDecode_eq_of_lt (R_vec j) n _ (θ j) (Or.inr hlt)
      refine (measureReal_mono hsub_err).trans ?_
      rw [hlaw_j.measureReal_eq (p := fun x ↦ d_half ≤ |x|)
        (measurableSet_le measurable_const measurable_norm)]
      have hμ_lt : |-(((J⁻¹ ^ k * JY ^ k) *ᵥ a_msg) j)| < d_half := by
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (δ * (n : ℝ)) * B_jn by positivity]
      refine (gaussianReal_abs_ge_le hμ_lt hB_pos hv_bound).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hdiv_ge := (le_div_iff₀ hB_pos).mpr hratio
      have hpow2 : ((2 : ℝ) ^ (δ * (n : ℝ))) ^ 2 = (2 : ℝ) ^ (2 * δ * (n : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (δ * (n : ℝ))) 2, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      dsimp only [JY] at hdiv_ge; nlinarith [Real.rpow_nonneg two_pos.le (δ * (n : ℝ))]

end CodingHelpers

/-! ### Section 3: Main capacity-achieving Schalkwijk–Kailath coding theorem -/

/-- For every rate $R < C_{\mathrm{FB}}(P)$, the two-phase generalized Schalkwijk–Kailath coding
scheme achieves rate $\ge R$ for all $n \ge d + 1$, exhibits doubly-exponential error decay
$P_{e,\max}^{(n)} \le a \exp(-b \, 2^{c n})$ for large $n$, and satisfies total input energy
$\le (n - d) P + K$ (plus average power $\le P$ under finite zero-padding when $P > 0$). -/
theorem exists_doubly_exponential_sk_scheme {d q : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    {G : Matrix (Fin d) (Fin q) ℝ} {H : Matrix (Fin 1) (Fin d) ℝ} {U : Matrix (Fin q) (Fin q) ℝ}
    {L : Matrix (Fin q) (Fin 1) ℝ} {R_noise : ℝ} {Sigma_star : Matrix (Fin d) (Fin d) ℝ}
    {P : ℝ} {Γ : Matrix (Fin 1) (Fin d) ℝ} {Sigmahat₀ : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsSchurStable) (hcov : (noiseCovMatrix U L R_noise).PosSemidef)
    (hR_noise : 0 < R_noise) (hmax : IsMaximalFilteringDARE F G H U L R_noise Sigma_star)
    (hnw : IsNonWhiteObserver F H (kalmanGainP F G H L R_noise Sigma_star))
    (hopt : IsOptimalPair F H (kalmanGainP F G H L R_noise Sigma_star)
      (kalmanPsi H R_noise Sigma_star) P Γ Sigmahat₀)
    {R : ℝ} (hR : R < capacityObj H (kalmanPsi H R_noise Sigma_star) P Γ Sigmahat₀) :
    let Kp := kalmanGainP F G H L R_noise Sigma_star; let Ψ := kalmanPsi H R_noise Sigma_star
    ∃ (r : ℕ) (R_vec : Fin r → ℝ) (W : Matrix (Fin d) (Fin r) ℝ)
      (J : Matrix (Fin r) (Fin r) ℝ) (KY : Matrix (Fin d) (Fin 1) ℝ)
      (Sigmahat : Matrix (Fin d) (Fin d) ℝ) (a b c K : ℝ) (N₀ : ℕ),
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 ≤ K ∧ d + 1 ≤ N₀ ∧
      (∀ n : ℕ, d + 1 ≤ n → R ≤ (1 / (n : ℝ)) *
          Real.log (Fintype.card (∀ j : Fin r, Fin (pamCard (R_vec j) n)) : ℝ)) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω} {e : ℕ → Ω → ℝ}, iIndepFun e Prob →
        (∀ m : ℕ, HasLaw (e m) (gaussianReal 0 ⟨Ψ, (kalmanPsi_pos H hmax.1.1 hR_noise).le⟩) Prob) →
        ∀ (n : ℕ), N₀ ≤ n → ∀ (θ : ∀ j : Fin r, Fin (pamCard (R_vec j) n)),
          let y := fun ω ↦ skClosedLoopOutputs F H Kp KY Γ Sigmahat W (pamVector R_vec n θ)
            (fun m ↦ e m ω)
          Prob.real {ω : Ω | skAlgorithm1Decode F H Kp KY W J R_vec n (y ω) ≠ θ} ≤
            a * Real.exp (-b * (2 : ℝ) ^ (c * (n : ℝ)))) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω} {e : ℕ → Ω → ℝ}, iIndepFun e Prob →
        (∀ m : ℕ, HasLaw (e m) (gaussianReal 0 ⟨Ψ, (kalmanPsi_pos H hmax.1.1 hR_noise).le⟩) Prob) →
        ∀ (n : ℕ), d + 1 ≤ n → ∀ (θ : ∀ j : Fin r, Fin (pamCard (R_vec j) n)),
          let a_msg := pamVector R_vec n θ; let E_tot :=
            (∑ t : Fin d, (embeddingInput F H Kp W a_msg t) ^ 2) +
            (∑ m ∈ Finset.range (n - d), ∫ ω, (((Γ * Sigmahat.hermitianPseudoInverse) *ᵥ
                skRefinementMismatch F H Kp KY Γ Sigmahat W a_msg (fun s ↦ e (d + s) ω) m) 0) ^ 2
                ∂Prob)
          E_tot ≤ ((n - d : ℕ) : ℝ) * P + K ∧
          (0 < P → N₀ ≤ n → let n_tot := n + ⌈K / P⌉₊; R ≤ (1 / (n_tot : ℝ)) *
              Real.log (Fintype.card (∀ j : Fin r, Fin (pamCard (R_vec j) n)) : ℝ) ∧
            (1 / (n_tot : ℝ)) * E_tot ≤ P)) := by
  intro Kp Ψ; change IsOptimalPair F H Kp Ψ P Γ Sigmahat₀ at hopt
  change R < capacityObj H Ψ P Γ Sigmahat₀ at hR; have hΨ := kalmanPsi_pos H hmax.1.1 hR_noise
  obtain ⟨Z_plus, hZp_psd, hfeasQ_star, hschurLMI, _⟩ :=
    exists_maximal_schurLMI_eq_zero hF hΨ (isFeasiblePair_iff_isFeasibleQ.mp hopt.1)
  set Sigmahat := Sigmahat₀ + Z_plus; have hHZH_nn := psd_quad_mul_transpose_diag_nonneg hZp_psd H 0
  have hpsiY_ge : psiY H Ψ P Γ Sigmahat₀ ≤ psiY H Ψ P Γ Sigmahat := by
    rw [psiY_def, psiY_def, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.add_apply]; linarith
  have hopt_star : IsOptimalPair F H Kp Ψ P Γ Sigmahat :=
    isOptimalPair_iff_isOptimalQ.mpr ⟨hfeasQ_star, fun p' Γ' Sigmahat' hfeas' ↦
      ((isOptimalPair_iff_isOptimalQ.mp hopt).2 p' Γ' Sigmahat' hfeas').trans hpsiY_ge⟩
  have hM0 := feedbackIndepVar_eq_zero_of_isOptimalPair hF hnw hΨ hopt_star
  obtain ⟨r, U_eig, Lambda, hUtU, hLambda_pos, hSigma_fac, hSigma_range, hSigma_pinv, _⟩ :=
    exists_reduced_eigendecomp_of_posSemidef (posSemidef_decisionMatrix_iff.mp hopt_star.1.1).1
  set Fp := activeClosedLoopFp F H Kp Γ Sigmahat
  let ρ0 : Fin r → ℝ := fun j ↦ if j.val = 0 then |(U_eigᵀ * Fp * U_eig).det| else 1
  have hρ0 : ∑ j : Fin r, Real.log (ρ0 j) = Real.log |(U_eigᵀ * Fp * U_eig).det| := by
    rcases Nat.eq_zero_or_pos r with rfl | hr; · simp
    · exact (Finset.sum_eq_single ⟨0, hr⟩ (fun b _ hb0 ↦ by simp [ρ0, Fin.ext_iff.not.mp hb0])
        (by simp)).trans (by simp [ρ0])
  obtain ⟨T, J, ρ, hT_unit, hA_modal, hρ_gt, hρ_log, c_J, hc_J_pos, hJ_col⟩ :=
    exists_real_modal_decomp (activeModes_properties (T := 1) (J := U_eigᵀ * Fp * U_eig)
      hF hΨ hopt_star hschurLMI hM0 hUtU hLambda_pos hSigma_fac hSigma_range hSigma_pinv
      (isUnit_one (M := Matrix (Fin r) (Fin r) ℝ))
      (by dsimp only [Fp]; simp only [Matrix.one_mul, inv_one, Matrix.mul_one])
      (by dsimp only [Fp] at hρ0; exact hρ0)).2.1
  obtain ⟨⟨hFpW, hJ_unit⟩, hJ_anti, hJY_schur, ⟨_, hcap_sum⟩⟩ :=
    activeModes_properties hF hΨ hopt_star hschurLMI hM0 hUtU hLambda_pos hSigma_fac
      hSigma_range hSigma_pinv hT_unit hA_modal hρ_log
  set W := U_eig * T; set KY := gainY F H Kp Ψ P Γ Sigmahat
  set R_target := (R + capacityObj H Ψ P Γ Sigmahat) / 2
  have hcap_eq : capacityObj H Ψ P Γ Sigmahat₀ = capacityObj H Ψ P Γ Sigmahat := by
    rw [capacityObj_def, capacityObj_def, le_antisymm hpsiY_ge
      (hopt.2 Γ Sigmahat (isFeasiblePair_iff_isFeasibleQ.mpr hfeasQ_star))]
  obtain ⟨R_vec, hR_vec_bounds, _, hR_target_le_sum⟩ := exists_rate_allocation (R := R_target) hρ_gt
    (by dsimp only [R_target]; rw [← hcap_sum, ← hcap_eq]; linarith)
  obtain ⟨C_JY, q_JY, hC_JY_pos, hq_JY_nn, hq_JY_lt1, hJY_pow_norm⟩ :=
    schurStable_geometric_norm_bound hJY_schur
  let hb : SKContractionBound F H Kp Ψ P Γ Sigmahat U_eig T J := ⟨hschurLMI, hJ_unit, C_JY,
    q_JY, hC_JY_pos, hq_JY_nn, hq_JY_lt1, hJY_pow_norm⟩
  set K := (‖(embeddingControlMatrix F H Kp).pinv * W‖ * (Real.sqrt (r : ℝ) / 2)) ^ 2 +
    (‖Γ * Sigmahat.hermitianPseudoInverse * W‖ * C_JY * (Real.sqrt (r : ℝ) / 2)) ^ 2 *
      (1 - q_JY ^ 2)⁻¹
  have hR_lt_target : R < R_target := by change R < (R + capacityObj H Ψ P Γ Sigmahat) / 2; linarith
  obtain ⟨hrate_unpadded, N_rate, hN_rate⟩ := sk_rate_and_padding_bounds (d := d) (K := K) (P := P)
    (hR_lt_target.trans_le hR_target_le_sum) rfl
  obtain ⟨a_err, b_err, c_err, N_err, ha_pos, hb_pos, hc_pos, herr_bound⟩ :=
    exists_doubly_exponential_error_bound hopt_star.1.1 hΨ hM0 hUtU hLambda_pos hSigma_fac
      hSigma_range hSigma_pinv hT_unit hFpW hb hρ_gt hc_J_pos hJ_col
      (fun j ↦ (hR_vec_bounds j).2) (embedding_mismatch_eq hF hcov hR_noise hmax hFpW hJ_unit
        hJ_anti)
  refine ⟨r, R_vec, W, J, KY, Sigmahat, a_err, b_err, c_err, K, max (max (d + 1) N_err) N_rate,
    ha_pos, hb_pos, hc_pos, add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr
      (by nlinarith))), (le_max_left _ _).trans (le_max_left _ _), hrate_unpadded,
    fun {Ω} _ {Prob} {e} he_indep he_law n hn θ ↦ herr_bound he_indep he_law n
      ((le_max_left _ _).trans hn) θ, fun {Ω} _ {Prob} {e} he_indep he_law n _ θ ↦
      ⟨sk_total_energy_bound hopt_star.1.1 hΨ hM0 hUtU hLambda_pos hSigma_fac hSigma_range
        hSigma_pinv hT_unit hFpW hb R_vec he_indep he_law n θ, fun hP_pos hn ↦ ⟨hN_rate n
        ((le_max_right _ _).trans hn), ?_⟩⟩⟩
  have hceil : K ≤ (⌈K / P⌉₊ : ℝ) * P := (div_le_iff₀ hP_pos).mp (Nat.le_ceil _)
  have he_tot := sk_total_energy_bound hopt_star.1.1 hΨ hM0 hUtU hLambda_pos hSigma_fac hSigma_range
    hSigma_pinv hT_unit hFpW hb R_vec he_indep he_law n θ
  dsimp only [W, KY, hb] at he_tot ⊢
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]; push_cast
  have hceil_exp : ((‖(embeddingControlMatrix F H Kp).pinv * (U_eig * T)‖ *
      (Real.sqrt (r : ℝ) / 2)) ^ 2 + (‖Γ * Sigmahat.hermitianPseudoInverse * (U_eig * T)‖ *
      C_JY * (Real.sqrt (r : ℝ) / 2)) ^ 2 * (1 - q_JY ^ 2)⁻¹) ≤ (⌈K / P⌉₊ : ℝ) * P := hceil
  linarith [show ((n - d : ℕ) : ℝ) * P ≤ (n : ℝ) * P by gcongr; exact Nat.sub_le n d,
    show P * ((n : ℝ) + (⌈K / P⌉₊ : ℝ)) = (n : ℝ) * P + (⌈K / P⌉₊ : ℝ) * P by ring]

end Papers.arxiv_2609_12069
