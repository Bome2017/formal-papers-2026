module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23362.KnownUpper

/-!
# Two-Phase Trajectory Factorization and Shared Algebraic Infrastructure

Shared two-phase factorization and analytical lemmas across **Est-IVWE** (`004UnknownUpper.tex`,
`902Proof-Unknown.tex`) and **Est-IVWE-Gaussian** (`906Gaussian.tex`, `907Proof-Gaussian.tex`):

1. **Algebraic inequality (`\label{lem:algebraic-inequality}`, `902Proof-Unknown.tex:195-206`)**:
   `rpow_neg_half_one_sub_le` proving `(1 - x) ^ (-1 / 2) ≤ 1 + x` on `[0, 1 / 2]`.
2. **`PiLp` & schedule index helpers**: `measurable_piLp_norm`, `piLp_norm_mono`,
   `piLp_norm_const_mul`, `scheduledAction_const_block`, `phaseOne_idx`, `phaseOne_idx_inj`,
   `ae_pullCount_ivwe`.
3. **Two-phase trajectory kernel & disintegration**: `joinHist`, `measurable_joinHist`,
   `phaseOneStdDev_joinHist`, `prefixPhaseOneStdDev_joinHist`, `phaseTwoHist_joinHist`,
   `twoPhaseKernel`, `trajPrefixMeasure_twoPhase_phaseOne`,
   `trajPrefixMeasure_twoPhase_phaseTwo`, `phaseTwo_cost_le`, `ae_totalCost_twoPhase_le`,
   `trajMeasure_estIvweAlgorithm`, and `trajMeasure_estIvweGaussianAlgorithm`.

## Source correspondence

- `902Proof-Unknown.tex`: `rpow_neg_half_one_sub_le`.
- `004UnknownUpper.tex` (Algorithm 1) & `906Gaussian.tex` (Algorithm 2): unified two-phase Markov
  disintegration (`twoPhaseKernel`, `trajPrefixMeasure_twoPhase_phaseTwo`,
  `trajMeasure_estIvweAlgorithm`, `trajMeasure_estIvweGaussianAlgorithm`,
  `ae_totalCost_twoPhase_le`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Algebraic inequality and `PiLp` helpers -/

/-- **Algebraic inequality (`\label{lem:algebraic-inequality}`, `902Proof-Unknown.tex:195-206`)**:
for every `x ∈ [0, 1 / 2]`, `(1 - x) ^ (-(1 / 2 : ℝ)) ≤ 1 + x`. -/
theorem rpow_neg_half_one_sub_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    (1 - x) ^ (-(1 / 2 : ℝ)) ≤ 1 + x := by
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hsq : 1 ≤ (1 + x) ^ 2 * (1 - x) := by
    have : (1 + x) ^ 2 * (1 - x) - 1 = x * (1 - x - x ^ 2) := by ring
    nlinarith [hx.1, hx.2]
  have h2 : √((1 - x)⁻¹) ≤ √((1 + x) ^ 2) :=
    Real.sqrt_le_sqrt ((inv_le_iff_one_le_mul₀ h1x).mpr hsq)
  rwa [Real.sqrt_sq (by linarith [hx.1]), Real.sqrt_eq_rpow, Real.inv_rpow h1x.le,
    ← Real.rpow_neg h1x.le] at h2

lemma measurable_piLp_norm {K : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Measurable fun v : Fin K → ℝ ↦ ‖WithLp.toLp p v‖ :=
  continuous_norm.measurable.comp (PiLp.continuous_toLp p (fun _ : Fin K ↦ ℝ)).measurable

lemma piLp_norm_mono {K : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : Fin K → ℝ}
    (h : ∀ k, |f k| ≤ g k) : ‖WithLp.toLp p f‖ ≤ ‖WithLp.toLp p g‖ := by
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ (abs_nonneg _).trans (h k)
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty (Fin K) with _ | _
    · simp
    · exact ciSup_mono (Finite.bddAbove_range _) fun k ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hg_nn k)] using h k
  · have hr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [PiLp.norm_eq_sum hr_pos, PiLp.norm_eq_sum hr_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_le_sum fun k _ ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hg_nn k)] using
          Real.rpow_le_rpow (abs_nonneg _) (h k) hr_pos.le) (by positivity)

lemma piLp_norm_const_mul {K : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℝ} (ha : 0 ≤ a)
    (g : Fin K → ℝ) : ‖WithLp.toLp p (fun k ↦ a * g k)‖ = a * ‖WithLp.toLp p g‖ := by
  change ‖a • WithLp.toLp p g‖ = a * ‖WithLp.toLp p g‖; rw [norm_smul, Real.norm_of_nonneg ha]

lemma log_div_pos_of_Ioo {a : ℝ} (ha : 1 ≤ a) {m n : ℕ} [NeZero m] [NeZero n]
    {δ : ℝ} (hδ : δ ∈ Ioo 0 1) : 0 < Real.log (a * (m : ℝ) * (n : ℝ) / δ) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : 1 ≤ a * (m : ℝ) * (n : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hm) hn
  exact Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])

lemma log_mul_pos_of_Ioo {a : ℝ} (ha : 1 ≤ a) {m : ℕ} [NeZero m] {δ : ℝ}
    (hδ : δ ∈ Ioo 0 1) : 0 < Real.log (a * (m : ℝ) / δ) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : 1 ≤ a * (m : ℝ) := one_le_mul_of_one_le_of_one_le ha hm
  exact Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])

/-! ### 2. Fixed-schedule trajectory pull-count and Phase-I block indexing -/

/-- Under `ivweAlgorithm N σ_proxy T` with `∑ k, ∑ j, N k j ≤ T`, `pullCount h k j = N k j` holds
almost surely. -/
theorem ae_pullCount_ivwe {K J T : ℕ} {N : Fin K → Fin J → ℕ}
    (σ_proxy : Fin K → Fin J → ℝ) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T) :
    ∀ᵐ h ∂trajMeasure (ivweAlgorithm N σ_proxy T) ν, ∀ k j, pullCount h k j = N k j := by
  have hmeas : MeasurableSet {h : Hist K J T | ∀ k j, pullCount h k j = N k j} := by
    rw [show {h : Hist K J T | ∀ k j, pullCount h k j = N k j} =
        ⋂ k : Fin K, ⋂ j : Fin J, (fun h ↦ pullCount h k j) ⁻¹' {N k j} by ext h; simp]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦
      measurable_pullCount k j (MeasurableSet.singleton _)
  have hemb : Measurable fun (x : Fin T → ℝ) (i : Fin T) ↦ (scheduledAction N i.1, x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  rw [trajMeasure_ivweAlgorithm, ae_map_iff hemb.aemeasurable hmeas]
  exact ae_of_all _ fun _ k j ↦ pullCount_of_scheduledAction hT (fun _ ↦ rfl) k j

private lemma getElem_flatMap_const {α β : Type*} {m : ℕ} (f : α → List β)
    (hf : ∀ a, (f a).length = m) :
    ∀ (l : List α) {i r : ℕ} (hi : i < l.length) (hr : r < m),
      (l.flatMap f)[i * m + r]'(by rw [List.length_flatMap]; simp [hf]; nlinarith) =
        (f (l[i]'hi))[r]'(by rw [hf]; exact hr)
  | [], _, _, hi, _ => nomatch hi
  | _ :: _, 0, r, _, hr => by
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [hf]; exact hr)
  | a :: as, i + 1, r, hi, hr => by
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hf]; nlinarith)]
      simp_rw [show (i + 1) * m + r - (f a).length = i * m + r by rw [hf, Nat.succ_mul]; omega]
      exact getElem_flatMap_const f hf as (Nat.succ_lt_succ_iff.mp hi) hr

/-- Lexicographic block indexing for uniform `N₀` pulls per `(k, j)` pair in Phase I. -/
def phaseOneIdx {K J N₀ : ℕ} (k : Fin K) (j : Fin J) (n : Fin N₀) : Fin (K * J * N₀) :=
  ⟨(k.1 * J + j.1) * N₀ + n.1, by
    have hk : k.1 + 1 ≤ K := k.2
    have hj : j.1 + 1 ≤ J := j.2
    have hn : n.1 + 1 ≤ N₀ := n.2
    have h1 : k.1 * J + j.1 + 1 ≤ K * J := by nlinarith
    nlinarith⟩

@[simp]
lemma phaseOneIdx_val {K J N₀ : ℕ} (k : Fin K) (j : Fin J) (n : Fin N₀) :
    (phaseOneIdx k j n).1 = (k.1 * J + j.1) * N₀ + n.1 := by rfl

/-- Injectivity of `(k, j, n) ↦ phaseOneIdx k j n`. -/
lemma phaseOne_idx_inj {K J N₀ : ℕ} :
    Function.Injective fun q : (Fin K × Fin J) × Fin N₀ ↦
      phaseOneIdx (K := K) (J := J) (N₀ := N₀) q.1.1 q.1.2 q.2 := by
  rintro ⟨⟨k₁, j₁⟩, n₁⟩ ⟨⟨k₂, j₂⟩, n₂⟩ h
  have hval : (k₁.1 * J + j₁.1) * N₀ + n₁.1 = (k₂.1 * J + j₂.1) * N₀ + n₂.1 := congrArg Fin.val h
  have hN₀ : 0 < N₀ := lt_of_le_of_lt (Nat.zero_le _) n₁.2
  have hJ : 0 < J := lt_of_le_of_lt (Nat.zero_le _) j₁.2
  have hn : n₁.1 = n₂.1 := by
    simpa [Nat.mod_eq_of_lt n₁.2, Nat.mod_eq_of_lt n₂.2] using congrArg (· % N₀) hval
  have hkj : k₁.1 * J + j₁.1 = k₂.1 * J + j₂.1 := by
    have hdiv := congrArg (· / N₀) hval
    rw [show (k₁.1 * J + j₁.1) * N₀ + n₁.1 = n₁.1 + N₀ * (k₁.1 * J + j₁.1) by ring,
      show (k₂.1 * J + j₂.1) * N₀ + n₂.1 = n₂.1 + N₀ * (k₂.1 * J + j₂.1) by ring,
      Nat.add_mul_div_left _ _ hN₀, Nat.add_mul_div_left _ _ hN₀,
      Nat.div_eq_of_lt n₁.2, Nat.div_eq_of_lt n₂.2] at hdiv
    simpa using hdiv
  have hj : j₁.1 = j₂.1 := by
    simpa [Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] using congrArg (· % J) hkj
  have hk : k₁.1 = k₂.1 := by
    have hdiv := congrArg (· / J) hkj
    rw [show k₁.1 * J + j₁.1 = j₁.1 + J * k₁.1 by ring,
      show k₂.1 * J + j₂.1 = j₂.1 + J * k₂.1 by ring,
      Nat.add_mul_div_left _ _ hJ, Nat.add_mul_div_left _ _ hJ,
      Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2] at hdiv
    simpa using hdiv
  exact Prod.ext (Prod.ext (Fin.ext hk) (Fin.ext hj)) (Fin.ext hn)

/-- At step `(k * J + j) * N₀ + n`, the constant-block Phase-I schedule queries `(k, j)`. -/
lemma scheduledAction_const_block {K J N₀ : ℕ} (k : Fin K) (j : Fin J) (n : Fin N₀) :
    scheduledAction (K := K) (J := J) (fun _ _ ↦ N₀) ((k.1 * J + j.1) * N₀ + n.1) =
      QueryAct.query k j := by
  have hlen : (scheduleList (K := K) (J := J) (fun _ _ ↦ N₀)).length = K * J * N₀ := by
    rw [scheduleList_length]
    simp [Finset.sum_const, Finset.card_univ, mul_assoc]
  have hlt : (k.1 * J + j.1) * N₀ + n.1 <
      (scheduleList (K := K) (J := J) (fun _ _ ↦ N₀)).length := by
    rw [hlen]; exact (phaseOneIdx k j n).2
  have hidx : (k.1 * J + j.1) * N₀ + n.1 = k.1 * (J * N₀) + (j.1 * N₀ + n.1) := by ring
  let f₁ : Fin K → List (Fin K × Fin J) := fun k' ↦
    (List.finRange J).flatMap fun j' ↦ List.replicate N₀ (k', j')
  have h1 : ∀ k' : Fin K, (f₁ k').length = J * N₀ := fun _ ↦ by
    simp [f₁, List.length_flatMap]
  have hget : (scheduleList (K := K) (J := J) (fun _ _ ↦ N₀))[(k.1 * J + j.1) * N₀ + n.1]'hlt =
      (k, j) := by
    have hlt_l : k.1 * (J * N₀) + (j.1 * N₀ + n.1) < ((List.finRange K).flatMap f₁).length := by
      rw [← scheduleList_def, ← hidx]; exact hlt
    have hsub : ((List.finRange K).flatMap f₁)[k.1 * (J * N₀) + (j.1 * N₀ + n.1)]'hlt_l =
        (k, j) := by
      rw [getElem_flatMap_const f₁ h1 (List.finRange K) (by simp) (by nlinarith [j.2, n.2])]
      simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, f₁]
      rw [getElem_flatMap_const (fun j' : Fin J ↦ List.replicate N₀ (k, j'))
        (fun _ ↦ List.length_replicate) (List.finRange J) (by simp) n.2]
      simp
    simpa only [scheduleList_def, hidx] using hsub
  rw [scheduledAction_def, List.getElem?_eq_getElem hlt, hget]

/-! ### 3. History concatenation and two-phase Markov disintegration -/

/-- Concatenate a `t₁`-round prefix history `h₁` with a `t₂`-round suffix history `h₂`. -/
def joinHist {K J t₁ t₂ : ℕ} (h₁ : Hist K J t₁) (h₂ : Hist K J t₂) : Hist K J (t₁ + t₂) :=
  fun i ↦ if hi : i.1 < t₁ then h₁ ⟨i.1, hi⟩ else h₂ ⟨i.1 - t₁, by omega⟩

lemma joinHist_def {K J t₁ t₂ : ℕ} (h₁ : Hist K J t₁) (h₂ : Hist K J t₂) :
    joinHist h₁ h₂ = fun i ↦ if hi : i.1 < t₁ then h₁ ⟨i.1, hi⟩ else h₂ ⟨i.1 - t₁, by omega⟩ :=
  by rfl

lemma measurable_joinHist {K J t₁ t₂ : ℕ} :
    Measurable (Function.uncurry (@joinHist K J t₁ t₂)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; dsimp [Function.uncurry, joinHist]; split_ifs with hi
  · exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin t₁)).comp measurable_fst
  · exact (measurable_pi_apply (⟨i.1 - t₁, by omega⟩ : Fin t₂)).comp measurable_snd

@[simp]
lemma phaseTwoHist_joinHist {K J N₀ T₂ : ℕ} (h₁ : Hist K J (K * J * N₀)) (h₂ : Hist K J T₂) :
    phaseTwoHist (joinHist h₁ h₂) = h₂ := by
  funext i
  rw [phaseTwoHist_apply, joinHist_def]
  have hnot : ¬ (K * J * N₀ + i.1 < K * J * N₀) := by omega
  simp [hnot]

@[simp]
lemma phaseOneStdDev_joinHist {K J N₀ T₂ : ℕ} (h₁ : Hist K J (K * J * N₀))
    (h₂ : Hist K J T₂) (k : Fin K) (j : Fin J) :
    phaseOneStdDev (joinHist h₁ h₂) k j = prefixPhaseOneStdDev le_rfl h₁ k j := by
  rw [phaseOneStdDev_def, prefixPhaseOneStdDev_apply]
  congr 3; funext n
  have hlt : (k.1 * J + j.1) * N₀ + n.1 < K * J * N₀ := (phaseOneIdx k j n).2
  rw [phaseOneSample_apply _ _ _ _ (lt_of_lt_of_le hlt (Nat.le_add_right _ _)), joinHist_def]
  simp [hlt]

lemma prefixPhaseOneStdDev_joinHist {K J N₀ t₂ : ℕ} (h₁ : Hist K J (K * J * N₀))
    (h₂ : Hist K J t₂) (k : Fin K) (j : Fin J) :
    prefixPhaseOneStdDev (Nat.le_add_right (K * J * N₀) t₂) (joinHist h₁ h₂) k j =
      prefixPhaseOneStdDev le_rfl h₁ k j := by
  rw [prefixPhaseOneStdDev_apply, prefixPhaseOneStdDev_apply]
  congr 3; funext n
  have hlt : (k.1 * J + j.1) * N₀ + n.1 < K * J * N₀ := (phaseOneIdx k j n).2
  simp [joinHist_def, hlt]

lemma pullCount_joinHist {K J t₁ t₂ : ℕ} (h₁ : Hist K J t₁) (h₂ : Hist K J t₂)
    (k : Fin K) (j : Fin J) :
    pullCount (joinHist h₁ h₂) k j = pullCount h₁ k j + pullCount h₂ k j := by
  rw [pullCount_def, pullCount_def, pullCount_def]
  simp_rw [Finset.card_filter, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Fin.castAdd t₂ i).1 < t₁ := i.2
    simp [joinHist_def]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ¬ ((Fin.natAdd t₁ i).1 < t₁) := by simp
    simp [joinHist_def]

/-- Conditional Phase-II prefix trajectory Markov kernel parameterized by a measurable
standard-deviation proxy map `F`. -/
noncomputable def twoPhaseKernel {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (F : (Fin K → Fin J → ℝ) → Fin K → Fin J → ℝ) (hF : Measurable F)
    (ν : Fin K → Fin J → Measure ℝ) (t₂ : ℕ) (ht₂ : t₂ ≤ phaseTwoHorizon K c B N₀) :
    Kernel (Hist K J (K * J * N₀)) (Hist K J t₂) where
  toFun h₁ :=
    trajPrefixMeasure
      (ivweAlgorithm (phaseTwoPulls p c (B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j)
        (F (prefixPhaseOneStdDev le_rfl h₁))) (fun _ _ ↦ 1) (phaseTwoHorizon K c B N₀))
      ν t₂ ht₂
  measurable' :=
    (Measurable.of_discrete (f := fun N₂ : Fin K → Fin J → ℕ ↦
      trajPrefixMeasure (ivweAlgorithm N₂ (fun _ _ ↦ 1) (phaseTwoHorizon K c B N₀)) ν t₂ ht₂)).comp
      ((measurable_phaseTwoPulls p c _).comp
        (hF.comp (measurable_prefixPhaseOneStdDev le_rfl)))

lemma twoPhaseKernel_apply {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (F : (Fin K → Fin J → ℝ) → Fin K → Fin J → ℝ) (hF : Measurable F)
    (ν : Fin K → Fin J → Measure ℝ) (t₂ : ℕ) (ht₂ : t₂ ≤ phaseTwoHorizon K c B N₀)
    (h₁ : Hist K J (K * J * N₀)) :
    twoPhaseKernel p c B N₀ F hF ν t₂ ht₂ h₁ =
      trajPrefixMeasure
        (ivweAlgorithm (phaseTwoPulls p c (B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j)
          (F (prefixPhaseOneStdDev le_rfl h₁))) (fun _ _ ↦ 1) (phaseTwoHorizon K c B N₀))
        ν t₂ ht₂ := by rfl

/-- `twoPhaseKernel` is a Markov kernel whenever all observation laws `ν k j` are probability
measures. -/
instance instIsMarkovKernelTwoPhaseKernel {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    (c : Fin J → ℝ) (B : ℝ) (N₀ : ℕ) (F : (Fin K → Fin J → ℝ) → Fin K → Fin J → ℝ)
    (hF : Measurable F) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] (t₂ : ℕ) (ht₂ : t₂ ≤ phaseTwoHorizon K c B N₀) :
    IsMarkovKernel (twoPhaseKernel p c B N₀ F hF ν t₂ ht₂) where
  isProbabilityMeasure _ := instIsProbabilityMeasureTrajPrefix _ _ _ _

/-- Phase-I prefix equivalence for any two-phase scheduled algorithm agreeing with uniform `N₀`
queries during the first `K * J * N₀` rounds. -/
theorem trajPrefixMeasure_twoPhase_phaseOne {K J T : ℕ} {N₀ : ℕ} (hTN : K * J * N₀ ≤ T)
    (alg : SequentialAlgorithm K J T) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)]
    (hpol₁ : ∀ (t : Fin T), t.1 < K * J * N₀ → ∀ (h : Hist K J t),
      alg.policy t h = Measure.dirac (scheduledAction (fun _ _ ↦ N₀) t.1)) :
    ∀ (t : ℕ) (ht : t ≤ K * J * N₀),
      trajPrefixMeasure alg ν t (ht.trans hTN) =
        trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1)
          (K * J * N₀)) ν t ht
  | 0, _ => by rw [trajPrefixMeasure_zero, trajPrefixMeasure_zero]
  | t + 1, ht => by
      rw [trajPrefixMeasure_succ, trajPrefixMeasure_succ,
        trajPrefixMeasure_twoPhase_phaseOne hTN alg ν hpol₁ t (Nat.le_of_succ_le ht)]
      congr 2; ext h s hs; rw [stepKernel_apply, stepKernel_apply]
      rw [hpol₁ ⟨t, ht.trans hTN⟩ ht h, ivweAlgorithm_policy, Kernel.deterministic_apply]

/-- General two-phase trajectory disintegration into Phase-I prefix law `⊗ₘ twoPhaseKernel` pushed
forward along `joinHist`. -/
theorem trajPrefixMeasure_twoPhase_phaseTwo {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (F : (Fin K → Fin J → ℝ) → Fin K → Fin J → ℝ) (hF : Measurable F)
    (alg : SequentialAlgorithm K J (K * J * N₀ + phaseTwoHorizon K c B N₀))
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)]
    (hpol₁ : ∀ (t : Fin (K * J * N₀ + phaseTwoHorizon K c B N₀)), t.1 < K * J * N₀ →
      ∀ (h : Hist K J t), alg.policy t h = Measure.dirac (scheduledAction (fun _ _ ↦ N₀) t.1))
    (hpol₂ : ∀ (t : Fin (K * J * N₀ + phaseTwoHorizon K c B N₀)) (ht : ¬ t.1 < K * J * N₀)
      (h : Hist K J t),
      alg.policy t h =
        Measure.dirac (scheduledAction (phaseTwoPulls p c
          (B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j)
          (F (prefixPhaseOneStdDev (Nat.le_of_not_lt ht) h))) (t.1 - K * J * N₀))) :
    ∀ (t₂ : ℕ) (ht₂ : t₂ ≤ phaseTwoHorizon K c B N₀),
      trajPrefixMeasure alg ν (K * J * N₀ + t₂) (Nat.add_le_add_left ht₂ _) =
        (trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1)
            (K * J * N₀)) ν (K * J * N₀) le_rfl ⊗ₘ
          twoPhaseKernel p c B N₀ F hF ν t₂ ht₂).map (Function.uncurry joinHist)
  | 0, ht₂ => by
      have hker : twoPhaseKernel p c B N₀ F hF ν 0 ht₂ =
          Kernel.deterministic (fun _ ↦ (Fin.elim0 : Hist K J 0)) measurable_const := by
        ext h _ _; rw [twoPhaseKernel_apply, Kernel.deterministic_apply, trajPrefixMeasure_zero]
      have hjoin0 : (Function.uncurry (@joinHist K J (K * J * N₀) 0) ∘
          fun h : Hist K J (K * J * N₀) ↦ (h, (Fin.elim0 : Hist K J 0))) = id :=
        funext fun h ↦ funext fun i ↦ by simp [joinHist_def]
      have hpair0 : Measurable (fun h : Hist K J (K * J * N₀) ↦ (h, (Fin.elim0 : Hist K J 0))) :=
        measurable_id.prodMk measurable_const
      rw [hker, Measure.compProd_deterministic measurable_const,
        Measure.map_map measurable_joinHist hpair0, hjoin0, Measure.map_id]
      exact trajPrefixMeasure_twoPhase_phaseOne (Nat.le_add_right _ _) alg ν hpol₁ (K * J * N₀)
        le_rfl
  | t₂ + 1, ht₂ => by
      let κ := stepKernel alg ν ⟨K * J * N₀ + t₂, by omega⟩
      have _ : IsMarkovKernel κ := instIsMarkovKernelStepKernel alg ν ⟨K * J * N₀ + t₂, by omega⟩
      have ih := trajPrefixMeasure_twoPhase_phaseTwo p c B N₀ F hF alg ν hpol₁ hpol₂ t₂
        (Nat.le_of_succ_le ht₂)
      have hsucc : trajPrefixMeasure alg ν (K * J * N₀ + (t₂ + 1)) (Nat.add_le_add_left ht₂ _) =
          ((trajPrefixMeasure alg ν (K * J * N₀ + t₂)
              (Nat.add_le_add_left (Nat.le_of_succ_le ht₂) _)) ⊗ₘ κ).map snocHist :=
        trajPrefixMeasure_succ alg ν (K * J * N₀ + t₂) _
      rw [hsucc]; ext S hS
      have hS_snoc : MeasurableSet (snocHist ⁻¹' S) := measurable_snocHist hS
      have hS_join : MeasurableSet
          (Function.uncurry (@joinHist K J (K * J * N₀) (t₂ + 1)) ⁻¹' S) := measurable_joinHist hS
      have hkm : Measurable fun h : Hist K J (K * J * N₀ + t₂) ↦
          κ h (Prod.mk h ⁻¹' (snocHist ⁻¹' S)) :=
        Kernel.measurable_kernel_prodMk_left hS_snoc
      have hmap_j : (trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀)
            (fun _ _ ↦ 1) (K * J * N₀)) ν (K * J * N₀) le_rfl ⊗ₘ
          twoPhaseKernel p c B N₀ F hF ν (t₂ + 1) ht₂).map (Function.uncurry joinHist) S =
          (trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1)
            (K * J * N₀)) ν (K * J * N₀) le_rfl ⊗ₘ
          twoPhaseKernel p c B N₀ F hF ν (t₂ + 1) ht₂) (Function.uncurry joinHist ⁻¹' S) :=
        Measure.map_apply measurable_joinHist hS
      have hkm_join : Measurable fun a : Hist K J (K * J * N₀) × Hist K J t₂ ↦
          κ (Function.uncurry joinHist a) (Prod.mk (Function.uncurry joinHist a) ⁻¹'
            (snocHist ⁻¹' S)) :=
        hkm.comp measurable_joinHist
      rw [Measure.map_apply measurable_snocHist hS, Measure.compProd_apply hS_snoc, ih,
        lintegral_map hkm measurable_joinHist,
        Measure.lintegral_compProd hkm_join,
        hmap_j, Measure.compProd_apply hS_join]
      refine lintegral_congr fun h₁ ↦ ?_
      dsimp only [Function.uncurry]
      let N₂ := phaseTwoPulls p c (B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j)
        (F (prefixPhaseOneStdDev le_rfl h₁))
      have _ := instIsMarkovKernelStepKernel
        (ivweAlgorithm N₂ (fun _ _ ↦ 1) (phaseTwoHorizon K c B N₀)) ν ⟨t₂, ht₂⟩
      have hS_h1 : MeasurableSet (Prod.mk h₁ ⁻¹'
          (Function.uncurry (@joinHist K J (K * J * N₀) (t₂ + 1)) ⁻¹' S)) :=
        hS_join.preimage (measurable_const.prodMk measurable_id)
      rw [twoPhaseKernel_apply, twoPhaseKernel_apply, trajPrefixMeasure_succ,
        Measure.map_apply measurable_snocHist hS_h1,
        Measure.compProd_apply (measurable_snocHist hS_h1)]
      refine lintegral_congr fun h₂ ↦ ?_
      have hstep_eq : κ (joinHist h₁ h₂) =
          stepKernel (ivweAlgorithm N₂ (fun _ _ ↦ 1) (phaseTwoHorizon K c B N₀)) ν
            ⟨t₂, ht₂⟩ h₂ := by
        dsimp [κ]; rw [stepKernel_apply, stepKernel_apply]; congr 1
        have hnot : ¬ (K * J * N₀ + t₂ < K * J * N₀) := by omega
        rw [hpol₂ ⟨K * J * N₀ + t₂, by omega⟩ hnot (joinHist h₁ h₂), ivweAlgorithm_policy,
          Kernel.deterministic_apply]
        simp only [Nat.add_sub_cancel_left]
        rw [show prefixPhaseOneStdDev (Nat.le_of_not_lt hnot) (joinHist h₁ h₂) =
          prefixPhaseOneStdDev le_rfl h₁ from funext₂ fun k j ↦
            prefixPhaseOneStdDev_joinHist h₁ h₂ k j]
      have hset_eq : Prod.mk (joinHist h₁ h₂) ⁻¹' (snocHist ⁻¹' S) =
          Prod.mk h₂ ⁻¹' (snocHist ⁻¹'
            (Prod.mk h₁ ⁻¹' (Function.uncurry (@joinHist K J (K * J * N₀) (t₂ + 1)) ⁻¹' S))) := by
        ext step; simp only [mem_preimage, Function.uncurry]
        have hjs : snocHist (joinHist h₁ h₂, step) = joinHist h₁ (snocHist (h₂, step)) := by
          funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [snocHist_last, joinHist_def]
            have hnot : ¬ (K * J * N₀ + t₂ < K * J * N₀) := by omega
            simp only [Fin.val_last, hnot, ↓reduceDIte]
            rw [show (⟨K * J * N₀ + t₂ - K * J * N₀, by omega⟩ : Fin (t₂ + 1)) =
              Fin.last t₂ from Fin.ext (by simp), snocHist_last]
          · rw [snocHist_castSucc, joinHist_def, joinHist_def]
            dsimp only [Fin.val_castSucc]; split_ifs with hlt
            · rfl
            · rw [← snocHist_castSucc h₂ step ⟨j.1 - K * J * N₀, by omega⟩]; rfl
        rw [hjs]
      rw [hstep_eq, hset_eq]

/-- Specialization of `trajPrefixMeasure_twoPhase_phaseTwo` to `estIvweAlgorithm`. -/
theorem trajMeasure_estIvweAlgorithm {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (τ : ℝ) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] :
    let T₁ := K * J * N₀
    let T₂ := phaseTwoHorizon K c B N₀
    trajMeasure (estIvweAlgorithm p c B N₀ τ) ν =
      (trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1) T₁)
          ν T₁ le_rfl ⊗ₘ
        twoPhaseKernel p c B N₀ (fun σ_hat k j ↦ τ + σ_hat k j)
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
            measurable_const.add ((measurable_pi_apply j).comp (measurable_pi_apply k)))
          ν T₂ le_rfl).map (Function.uncurry joinHist) := by
  rw [trajMeasure_def]
  exact trajPrefixMeasure_twoPhase_phaseTwo p c B N₀ (fun σ_hat k j ↦ τ + σ_hat k j) _
    (estIvweAlgorithm p c B N₀ τ) ν
    (fun t ht h ↦ estIvweAlgorithm_policy_phaseOne p c B N₀ τ ht h)
    (fun t ht h ↦ estIvweAlgorithm_policy_phaseTwo p c B N₀ τ ht h) _ le_rfl

/-- Specialization of `trajPrefixMeasure_twoPhase_phaseTwo` to `estIvweGaussianAlgorithm`. -/
theorem trajMeasure_estIvweGaussianAlgorithm {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)] :
    let T₁ := K * J * N₀
    let T₂ := phaseTwoHorizon K c B N₀
    trajMeasure (estIvweGaussianAlgorithm p c B N₀) ν =
      (trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1) T₁)
          ν T₁ le_rfl ⊗ₘ
        twoPhaseKernel p c B N₀ id measurable_id ν T₂ le_rfl).map
          (Function.uncurry joinHist) := by
  rw [trajMeasure_def]
  exact trajPrefixMeasure_twoPhase_phaseTwo p c B N₀ id measurable_id
    (estIvweGaussianAlgorithm p c B N₀) ν
    (fun t ht h ↦ estIvweGaussianAlgorithm_policy_phaseOne p c B N₀ ht h)
    (fun t ht h ↦ estIvweGaussianAlgorithm_policy_phaseTwo p c B N₀ ht h) _ le_rfl

/-- Pull-count horizon and total-cost budget feasibility of `phaseTwoPulls` when `0 ≤ B'`. -/
theorem phaseTwo_cost_le {K J : ℕ} [NeZero J] {p : ℝ≥0∞} {c : Fin J → ℝ}
    {B B' : ℝ} {N₀ : ℕ} (hc : ∀ j, 0 < c j) (hB' : 0 ≤ B')
    (hB'_eq : B' = B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j) (σ_hat : Fin K → Fin J → ℝ) :
    let N₂ := phaseTwoPulls p c B' σ_hat
    (∑ k : Fin K, ∑ j : Fin J, N₂ k j ≤ phaseTwoHorizon K c B N₀) ∧
      (N₀ : ℝ) * (K : ℝ) * (∑ j : Fin J, c j) +
        ∑ j : Fin J, c j * ∑ k : Fin K, (N₂ k j : ℝ) ≤ B := by
  intro N₂
  let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcmin_pos : 0 < cmin := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
    rw [show cmin = c j₀ from hj₀]; exact hc j₀
  have hsum_ω_le : ∑ k : Fin K, ∑ j : Fin J, oracleAlloc p σ_hat c k j ≤ 1 := by
    let den : ℝ := ∑ k' : Fin K, (minCostVar σ_hat c k') ^ (allocExp p)
    have hk_sum : ∀ k : Fin K, ∑ j : Fin J, oracleAlloc p σ_hat c k j =
        (minCostVar σ_hat c k) ^ (allocExp p) / den := fun k ↦ by
      rw [Finset.sum_eq_single (optimalJudge σ_hat c k)
        (fun _ _ hj ↦ by simp [oracleAlloc_apply, hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [oracleAlloc_apply, den]
    simp_rw [hk_sum, ← Finset.sum_div]
    by_cases hden : den = 0
    · simp [hden]
    · exact le_of_eq (div_self hden)
  have hcost2_le : ∑ j : Fin J, c j * ∑ k : Fin K, (N₂ k j : ℝ) ≤ B' := by
    have hterm_le : ∀ k j, c j * (N₂ k j : ℝ) ≤ B' * oracleAlloc p σ_hat c k j := fun k j ↦ by
      have hnn : 0 ≤ oracleAlloc p σ_hat c k j := oracleAlloc_nonneg p (fun i ↦ (hc i).le) k j
      calc c j * (N₂ k j : ℝ)
          ≤ c j * (B' * oracleAlloc p σ_hat c k j / c j) := by
            dsimp only [N₂]; rw [phaseTwoPulls_apply]
            exact mul_le_mul_of_nonneg_left
              (Nat.floor_le (div_nonneg (mul_nonneg hB' hnn) (hc j).le)) (hc j).le
        _ = B' * oracleAlloc p σ_hat c k j := mul_div_cancel₀ _ (hc j).ne'
    calc ∑ j : Fin J, c j * ∑ k : Fin K, (N₂ k j : ℝ)
        = ∑ k : Fin K, ∑ j : Fin J, c j * (N₂ k j : ℝ) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ k : Fin K, ∑ j : Fin J, B' * oracleAlloc p σ_hat c k j :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le k j
      _ = B' * ∑ k : Fin K, ∑ j : Fin J, oracleAlloc p σ_hat c k j := by simp_rw [← Finset.mul_sum]
      _ ≤ B' := by simpa using mul_le_mul_of_nonneg_left hsum_ω_le hB'
  have hpulls_le : ((∑ k : Fin K, ∑ j : Fin J, N₂ k j : ℕ) : ℝ) ≤ B' / cmin := by
    rw [le_div_iff₀ hcmin_pos]
    calc ((∑ k : Fin K, ∑ j : Fin J, N₂ k j : ℕ) : ℝ) * cmin
        = ∑ k : Fin K, ∑ j : Fin J, cmin * (N₂ k j : ℝ) := by
          push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ k : Fin K, ∑ j : Fin J, c j * (N₂ k j : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Finset.inf'_le c (Finset.mem_univ j)) (Nat.cast_nonneg _)
      _ = ∑ j : Fin J, c j * ∑ k : Fin K, (N₂ k j : ℝ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ B' := hcost2_le
  exact ⟨by rw [phaseTwoHorizon_def, ← hB'_eq]; exact Nat.le_floor hpulls_le, by linarith⟩

/-- Almost-sure total-cost budget feasibility for any disintegrated two-phase trajectory
`(μ₁ ⊗ₘ twoPhaseKernel).map (uncurry joinHist)` when `0 ≤ B - N₀ K ∑ c_j`. -/
theorem ae_totalCost_twoPhase_le {K J : ℕ} [NeZero J] {p : ℝ≥0∞}
    {c : Fin J → ℝ} {B : ℝ} {N₀ : ℕ} (F : (Fin K → Fin J → ℝ) → Fin K → Fin J → ℝ)
    (hF : Measurable F) (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)]
    (hc : ∀ j, 0 < c j) (hB' : 0 ≤ B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j) :
    let T₁ := K * J * N₀
    let T₂ := phaseTwoHorizon K c B N₀
    let μ₁ := trajPrefixMeasure (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1) T₁)
      ν T₁ le_rfl
    let ker₂ := twoPhaseKernel p c B N₀ F hF ν T₂ le_rfl
    ∀ᵐ h ∂((μ₁ ⊗ₘ ker₂).map (Function.uncurry joinHist)), totalCost c h ≤ B := by
  intro T₁ T₂ μ₁ ker₂
  have hcost_h : MeasurableSet {h : Hist K J (T₁ + T₂) | totalCost c h ≤ B} :=
    measurableSet_le (measurable_totalCost c) measurable_const
  rw [ae_map_iff measurable_joinHist.aemeasurable hcost_h]
  have hmeas_bad : MeasurableSet {q : Hist K J T₁ × Hist K J T₂ |
      ¬ totalCost c (Function.uncurry joinHist q) ≤ B} :=
    (measurableSet_le ((measurable_totalCost c).comp measurable_joinHist) measurable_const).compl
  refine ae_iff.mpr ?_
  rw [Measure.compProd_apply hmeas_bad,
    lintegral_eq_zero_iff' (Kernel.measurable_kernel_prodMk_left hmeas_bad).aemeasurable]
  have hT₁_eq : ∑ _ : Fin K, ∑ _ : Fin J, N₀ ≤ T₁ := by simp [T₁, mul_assoc]
  have hpull₁ : ∀ᵐ h₁ ∂μ₁, ∀ k j, pullCount h₁ k j = N₀ := by
    dsimp only [μ₁]; rw [← trajMeasure_def]
    exact ae_pullCount_ivwe (K := K) (J := J) (T := T₁) (N := fun _ _ ↦ N₀) (fun _ _ ↦ 1) ν hT₁_eq
  filter_upwards [hpull₁] with h₁ hh₁
  let B' : ℝ := B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j
  let N₂ := phaseTwoPulls p c B' (F (prefixPhaseOneStdDev le_rfl h₁))
  have hcost_bound := phaseTwo_cost_le (p := p) hc hB' rfl (F (prefixPhaseOneStdDev le_rfl h₁))
  have hker_eq : ker₂ h₁ =
      (Measure.pi fun i : Fin T₂ ↦ obsKernel ν (scheduledAction N₂ i.1)).map
        (fun x i ↦ (scheduledAction N₂ i.1, x i)) := by
    rw [twoPhaseKernel_apply, trajPrefixMeasure_ivweAlgorithm]
  have hemb₂ : Measurable fun (x : Fin T₂ → ℝ) (i : Fin T₂) ↦ (scheduledAction N₂ i.1, x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  rw [hker_eq, Measure.map_apply hemb₂ (hmeas_bad.preimage measurable_prodMk_left)]
  have hemp : (fun (x : Fin T₂ → ℝ) (i : Fin T₂) ↦ (scheduledAction N₂ i.1, x i)) ⁻¹'
      (Prod.mk h₁ ⁻¹' {q | ¬ totalCost c (Function.uncurry joinHist q) ≤ B}) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ hx ?_
    have hpc_join : ∀ k j, pullCount (joinHist h₁ fun i ↦ (scheduledAction N₂ i.1, x i)) k j =
        N₀ + N₂ k j := fun k j ↦ by
      rw [pullCount_joinHist, hh₁ k j,
        pullCount_of_scheduledAction hcost_bound.1 (fun _ ↦ rfl) k j]
    change totalCost c (joinHist h₁ fun i ↦ (scheduledAction N₂ i.1, x i)) ≤ B
    rw [totalCost_def]
    simp_rw [hpc_join, Nat.cast_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin J, c j * ∑ _ : Fin K, (N₀ : ℝ) =
        (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul]; ring
    rw [h1]; exact hcost_bound.2
  rw [hemp, measure_empty]; rfl

end Papers.arxiv_2605_23362
