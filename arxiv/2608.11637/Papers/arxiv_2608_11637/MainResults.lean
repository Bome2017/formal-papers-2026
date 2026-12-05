module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.MainTheorem
public import Papers.arxiv_2608_11637.RegularVariationEquivalence

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Post-Theorem Consequences, Corollary 1.4, Pareto Witnesses, and Proposition 3.7 Counterexample

Formalizes the remaining main-section results of `arXiv:2608.11637` under standard Lean axioms:
1. Post-Theorem 1.3 one-unit and shifted/unshifted probability-ratio consequences
   (`tendsto_prob_one_div_levy_window`, `main_theorem_prob_one_unshifted`, `main_theorem_prob_one`,
   Section 1.1 lines 317–323 and Abstract lines 119–121).
2. **Corollary 1.4** (`main_corollary`, `\label{MainCorollary}`, `\label{eqn.323}`, lines 330–337
   and proof lines 1057–1074) for all regular-variation exponents $\alpha > 1$ (including
   $\alpha > 2$).
3. Concrete Pareto pure-jump centered Lévy-process non-vacuity witnesses
   (`main_theorem_pareto_witness` at $\alpha = 2$ and `main_corollary_pareto_witness` at
   $\alpha = 3$).
4. Explicit counterexample refuting the unrestricted $x \ge \theta n$ formulation of
   Proposition 3.7 (`\label{Prop.305}`, `\label{eqn.3262}`, lines 1396–1408) when no large-level
   threshold $x \ge x_0$ is assumed (`erratum_prop_305_unrestricted_counterexample`).

## Main declarations

- `Papers.«arxiv-2608.11637».tendsto_prob_one_div_levy_window`
- `Papers.«arxiv-2608.11637».main_theorem_prob_one_unshifted`
- `Papers.«arxiv-2608.11637».main_theorem_prob_one`
- `Papers.«arxiv-2608.11637».main_corollary`
- `Papers.«arxiv-2608.11637».main_theorem_pareto_witness`
- `Papers.«arxiv-2608.11637».main_corollary_pareto_witness`
- `Papers.«arxiv-2608.11637».erratum_prop_305_unrestricted_counterexample`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Abstract (lines 119–121), Section 1.1
  (lines 317–337), Section 3 (lines 1057–1074), and Proposition 3.7 (lines 1396–1408).

## Formalization notes

- `26LocalProbSub1001.tex` Proposition 3.7 (3.40) (L1396–1408)
  omits a large-level threshold $x \ge x_0$; refuted by
  `erratum_prop_305_unrestricted_counterexample` on `paretoProcess` / `paretoLevyMeasure 3` and
  repaired by `prop_305_bound` in `CenteredBigJumpWalk.lean`. See
  `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology Asymptotics

/-! ### 1. Post-Theorem 1.3 Probability-Ratio Consequences (L119–121 and L317–323) -/

private lemma tendsto_enorm_zero_res {ι : Type*} {l : Filter ι} {g : ι → ℝ≥0∞}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ x in l, g x ≤ ENNReal.ofReal ε) : Tendsto g l (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
    rcases eq_or_ne ε ∞ with rfl | ht; · exact Eventually.of_forall fun _ ↦ le_top
    simpa only [ENNReal.ofReal_toReal ht] using h ε.toReal (ENNReal.toReal_pos hε.ne' ht)

private lemma levy_localWindow_pos_res {ν : Measure ℝ} (hν : IsLevyMeasure ν) {x δ₀ : ℝ}
    (hx0 : 0 < x) (hδ₀ : 0 ≤ δ₀) (hνx : 0 < ν.real (Ioc x (x + δ₀))) {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal δ₀ ≤ δ) : 0 < ν.real (localWindow x δ) := by
  have hfin : ν (localWindow x δ) ≠ ∞ := by
    have hsub : localWindow x δ ⊆ {y : ℝ | x ≤ ‖y‖} := fun y hy ↦ by
      have hyx : x < y := localWindow_subset_Ioi x δ hy
      change x ≤ ‖y‖; rw [Real.norm_eq_abs, abs_of_pos (hx0.trans hyx)]; exact hyx.le
    exact ne_top_of_le_ne_top (hν.measure_norm_ge_lt_top hx0).ne (measure_mono hsub)
  have hwin := localWindow_mono x hδ
  rw [localWindow_ofReal_of_nonneg x hδ₀] at hwin
  exact hνx.trans_le (measureReal_mono hwin hfin)

private lemma abs_div_mul_sub_one_le {A B C s η ε : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hA : |A / (s * C) - 1| ≤ η) (hB : |B / C - 1| ≤ η) (hη : η ≤ 1 / 2)
    (hηε : 4 * η ≤ ε) : |A / (s * B) - 1| ≤ ε := by
  have hB_lo : 1 / 2 ≤ B / C := by linarith [(abs_le.mp hB).1]
  have hB_pos : 0 < B := (mul_pos (by positivity) hC).trans_le ((le_div_iff₀ hC).mp hB_lo)
  have hCB_nn : 0 ≤ C / B := div_nonneg hC.le hB_pos.le
  have hCB_le : C / B ≤ 2 := by
    rw [div_le_iff₀ hB_pos]
    linarith [(le_div_iff₀ hC).mp hB_lo]
  have hCB_sub : |C / B - 1| ≤ 2 * η := by
    have h_id : C / B - 1 = -(B / C - 1) * (C / B) := by
      field_simp [hC.ne', hB_pos.ne']; ring
    rw [h_id, abs_mul, abs_neg, abs_of_nonneg hCB_nn]
    exact (mul_le_mul hB hCB_le hCB_nn ((abs_nonneg _).trans hB)).trans_eq (mul_comm η 2)
  have hid : A / (s * B) - 1 = (A / (s * C) - 1) * (C / B) + (C / B - 1) := by
    field_simp [hs.ne', hB_pos.ne', hC.ne']; ring
  rw [hid]
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hA
  calc |(A / (s * C) - 1) * (C / B) + (C / B - 1)|
      ≤ |A / (s * C) - 1| * |C / B| + |C / B - 1| :=
        (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ η * 2 + 2 * η := by
        rw [abs_of_nonneg hCB_nn]
        exact add_le_add (mul_le_mul hA hCB_le hCB_nn hη0) hCB_sub
    _ ≤ ε := by linarith

/-- **Section 1.1 consequence** (`26LocalProbSub1001.tex` L317–318): uniform unit-time local
asymptotics $\mathbf{P}(X_1 \in x + \varDelta_\delta) / \nu(x + \varDelta_\delta) \to 1$ over
$\delta \in [\delta_0, \infty]$ as $x \to \infty$. -/
theorem tendsto_prob_one_div_levy_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}
    (hX : IsCenteredLevyProcess P X σ ν) (hmain : SatisfiesMainCondition P X α b ν)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    Tendsto (fun x : ℝ ↦ ⨆ δ ∈ Ici (ENNReal.ofReal δ₀),
      ‖P.real {ω | X 1 ω ∈ localWindow x δ} / ν.real (localWindow x δ) - 1‖ₑ)
      atTop (𝓝 0) := by
  refine tendsto_enorm_zero_res fun ε hε ↦ ?_
  have hm := (ENNReal.tendsto_nhds_zero.mp
    (main_theorem hX hmain (θ := 1) (K := 0) (δ₀ := δ₀) zero_lt_one le_rfl hδ₀))
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hm] with x hx hmx
  refine iSup₂_le fun δ hδ ↦ ?_
  have hx1 : 1 * x ≤ x := by linarith
  have hy0 : (0 : ℝ) ∈ Icc (-0 * b x) (0 * b x) := by simp
  have hs1 : (1 : ℝ) ∈ Ioc (0 : ℝ) x := ⟨zero_lt_one, by linarith⟩
  have hstep := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
    ((iSup₂_le_iff.mp hmx) x hx1)) 0 hy0)) δ hδ)) 1 hs1
  simpa only [sub_zero, one_mul] using hstep

/-- **Abstract display consequence** (`26LocalProbSub1001.tex` L119–121): uniform local
probability ratio with $s \cdot \mathbf{P}(X_1 \in x + \varDelta_\delta)$ in the denominator. -/
theorem main_theorem_prob_one_unshifted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}
    (hX : IsCenteredLevyProcess P X σ ν) (hmain : SatisfiesMainCondition P X α b ν)
    {θ K δ₀ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) :
    Tendsto (fun t : ℝ ↦ ⨆ x ∈ Ici (θ * t), ⨆ y ∈ Icc (-K * b x) (K * b x),
      ⨆ δ ∈ Ici (ENNReal.ofReal δ₀), ⨆ s ∈ Ioc (0 : ℝ) t,
        ‖P.real {ω | X s ω ∈ localWindow (x - y) δ} /
          (s * P.real {ω | X 1 ω ∈ localWindow x δ}) - 1‖ₑ) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hloc⟩ := satisfiesMainCondition_iff.mp hmain
  refine tendsto_enorm_zero_res fun ε hε ↦ ?_
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hmain_ev := (ENNReal.tendsto_nhds_zero.mp
    (main_theorem hX hmain hθ hK hδ₀)) (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have hp1_ev := (ENNReal.tendsto_nhds_zero.mp
    (tendsto_prob_one_div_levy_window hX hmain hδ₀))
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨X_p, hXp⟩ := eventually_atTop.mp hp1_ev
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  filter_upwards [eventually_ge_atTop (max 1 (max (X_p / θ) (X_ν / θ))), hmain_ev]
    with t ht hmt
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦ iSup₂_le fun s hs ↦ ?_
  have hx0 : 0 < x := (mul_pos hθ ht_pos).trans_le hx
  have hx_Xp : X_p ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ht))).trans hx
  have hx_Xν : X_ν ≤ x := ((div_le_iff₀' hθ).mp ((le_max_right _ _).trans
    ((le_max_right _ _).trans ht))).trans hx
  have hC_pos : 0 < ν.real (localWindow x δ) :=
    levy_localWindow_pos_res hX.isLevyMeasure hx0 hδ₀.le (hX_ν x hx_Xν) hδ
  have hA := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
    ((iSup₂_le_iff.mp hmt) x hx)) y hy)) δ hδ)) s hs
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at hA
  have hB := (iSup₂_le_iff.mp (hXp x hx_Xp)) δ hδ
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at hB
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_div_mul_sub_one_le hs.1 hC_pos hA hB
    (min_le_right _ _) (by linarith [min_le_left (ε / 4) (1 / 2)]))

/-- **Section 1.1 shifted consequence** (`26LocalProbSub1001.tex` L320–322): uniform local
asymptotics $\mathbf{P}(X_s \in x - y + \varDelta_\delta) /
(s \cdot \mathbf{P}(X_1 \in x - y + \varDelta_\delta)) \to 1$. -/
theorem main_theorem_prob_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}
    (hX : IsCenteredLevyProcess P X σ ν) (hmain : SatisfiesMainCondition P X α b ν)
    {θ K δ₀ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) :
    Tendsto (fun t : ℝ ↦ ⨆ x ∈ Ici (θ * t), ⨆ y ∈ Icc (-K * b x) (K * b x),
      ⨆ δ ∈ Ici (ENNReal.ofReal δ₀), ⨆ s ∈ Ioc (0 : ℝ) t,
        ‖P.real {ω | X s ω ∈ localWindow (x - y) δ} /
          (s * P.real {ω | X 1 ω ∈ localWindow (x - y) δ}) - 1‖ₑ) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hloc⟩ := satisfiesMainCondition_iff.mp hmain
  refine tendsto_enorm_zero_res fun ε hε ↦ ?_
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hmain_ev := (ENNReal.tendsto_nhds_zero.mp
    (main_theorem hX hmain hθ hK hδ₀)) (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  filter_upwards [eventually_ge_atTop (max 1 (X_ν / θ)), hmain_ev] with t ht hmt
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have h1_mem : (1 : ℝ) ∈ Ioc (0 : ℝ) t := ⟨zero_lt_one, (le_max_left _ _).trans ht⟩
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦ iSup₂_le fun s hs ↦ ?_
  have hx0 : 0 < x := (mul_pos hθ ht_pos).trans_le hx
  have hx_Xν : X_ν ≤ x := ((div_le_iff₀' hθ).mp ((le_max_right _ _).trans ht)).trans hx
  have hC_pos : 0 < ν.real (localWindow x δ) :=
    levy_localWindow_pos_res hX.isLevyMeasure hx0 hδ₀.le (hX_ν x hx_Xν) hδ
  have hA := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
    ((iSup₂_le_iff.mp hmt) x hx)) y hy)) δ hδ)) s hs
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at hA
  have hB := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
    ((iSup₂_le_iff.mp hmt) x hx)) y hy)) δ hδ)) 1 h1_mem
  rw [one_mul, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at hB
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_div_mul_sub_one_le hs.1 hC_pos hA hB
    (min_le_right _ _) (by linarith [min_le_left (ε / 4) (1 / 2)]))

/-! ### 2. Corollary 1.4 (`MainCorollary`) Helpers -/

private lemma measurable_levy_Ioc_Ici_res {ν : Measure ℝ} (hν : IsLevyMeasure ν) {δ : ℝ}
    (hδ : 0 < δ) : Measurable (fun x : ℝ ↦ if 1 ≤ x then ν.real (Ioc x (x + δ)) else 0) := by
  have h_top : ∀ a : ℝ, 0 < a → ν (Ioi a) < ∞ := fun a ha ↦
    (measure_mono fun y hy ↦ by
      change a ≤ ‖y‖; rw [Real.norm_eq_abs, abs_of_pos (ha.trans hy)]; exact hy.le).trans_lt
      (hν.measure_norm_ge_lt_top ha)
  let F : ℝ → ℝ := fun t ↦ ν.real (Ioc 1 t)
  have hF_mono : Monotone F := fun a b hab ↦ by
    dsimp only [F]
    rcases le_or_gt b 1 with hb1 | hb1
    · rw [Ioc_eq_empty (by linarith), Ioc_eq_empty (by linarith)]
    · rcases le_or_gt a 1 with ha1 | ha1
      · rw [Ioc_eq_empty (by linarith), measureReal_empty]; exact measureReal_nonneg
      · exact measureReal_mono (Ioc_subset_Ioc_right hab)
          (ne_top_of_le_ne_top (h_top 1 zero_lt_one).ne (measure_mono Ioc_subset_Ioi_self))
  have heq : (fun x : ℝ ↦ if 1 ≤ x then ν.real (Ioc x (x + δ)) else 0) =
      fun x : ℝ ↦ if 1 ≤ x then F (x + δ) - F x else 0 := by
    ext x; split_ifs with hx
    · have hfin1 : ν (Ioc 1 x) ≠ ∞ :=
        ne_top_of_le_ne_top (h_top 1 zero_lt_one).ne (measure_mono Ioc_subset_Ioi_self)
      have hfin2 : ν (Ioc x (x + δ)) ≠ ∞ :=
        ne_top_of_le_ne_top (h_top x (zero_lt_one.trans_le hx)).ne
          (measure_mono Ioc_subset_Ioi_self)
      have hadd : F (x + δ) = F x + ν.real (Ioc x (x + δ)) := by
        dsimp only [F]
        rw [← Ioc_union_Ioc_eq_Ioc hx (by linarith),
          measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hfin1 hfin2]
      linarith
    · rfl
  rw [heq]
  exact Measurable.ite measurableSet_Ici
    ((hF_mono.measurable.comp (measurable_id.add_const δ)).sub hF_mono.measurable) measurable_const

private lemma integrableOn_rpow_of_isRegularlyVarying_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {σ α α' : ℝ} {ν : Measure ℝ}
    (hX : IsCenteredLevyProcess P X σ ν)
    (hIoi_rv : IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioi x)) (-α))
    (hα'0 : 0 ≤ α') (hα'_lt : α' < α) :
    IntegrableOn (fun x : ℝ ↦ x ^ α') (Ioi 1) ν := by
  let f₁ : ℝ → ℝ := fun x ↦ ν.real (Ioi (max x 1))
  have hf₁_ant : Antitone f₁ := fun a b hab ↦
    measureReal_mono (Ioi_subset_Ioi (max_le_max hab le_rfl))
      (hX.measure_Ioi_lt_top (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).ne
  have hf₁_eq : f₁ =ᶠ[atTop] fun x ↦ ν.real (Ioi x) :=
    (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by dsimp only [f₁]; rw [max_eq_left hx]
  have hf₁_rv : IsRegularlyVarying f₁ (-α) := hIoi_rv.congr hf₁_eq.symm
  let δ : ℝ := (α - α') / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A, hA, T₀, _, hf₁_pos_ge, hpot⟩ := hf₁_rv.hasPotterBound hf₁_ant.measurable δ hδ
  let T : ℝ := max T₀ 2
  have hT_ge2 : 2 ≤ T := le_max_right _ _
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have h_tail_bd : ∀ k : ℕ, ν.real (Ioi (T * (2 : ℝ) ^ k)) ≤
      (A * f₁ T) * ((2 : ℝ) ^ (-α + δ)) ^ k := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hyT : T ≤ T * (2 : ℝ) ^ k := le_mul_of_one_le_right hT_pos.le hk1
    have hT_T₀ : T₀ ≤ T := le_max_left _ _
    have hp := hpot T hT_T₀ (T * (2 : ℝ) ^ k) (hT_T₀.trans hyT)
    have hf₁_pos : 0 < f₁ T := hf₁_pos_ge T hT_T₀
    have hdiv : T * (2 : ℝ) ^ k / T = (2 : ℝ) ^ k := mul_div_cancel_left₀ _ hT_pos.ne'
    have h_max : max ((T * (2 : ℝ) ^ k / T) ^ δ) ((T * (2 : ℝ) ^ k / T) ^ (-δ)) =
        ((2 : ℝ) ^ k) ^ δ := by
      rw [hdiv]
      exact max_eq_left (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith))
    rw [h_max, hdiv] at hp
    have h_mul := (div_le_iff₀ hf₁_pos).mp hp
    have heq : f₁ (T * (2 : ℝ) ^ k) = ν.real (Ioi (T * (2 : ℝ) ^ k)) := by
      dsimp only [f₁]; rw [max_eq_left (hT_ge1.trans hyT)]
    rw [← heq]
    have hp2 : ((2 : ℝ) ^ k) ^ (-α) * ((2 : ℝ) ^ k) ^ δ = ((2 : ℝ) ^ (-α + δ)) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-α + δ)) k, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    calc f₁ (T * (2 : ℝ) ^ k)
        ≤ A * ((2 : ℝ) ^ k) ^ (-α) * ((2 : ℝ) ^ k) ^ δ * f₁ T := h_mul
      _ = (A * f₁ T) * (((2 : ℝ) ^ k) ^ (-α) * ((2 : ℝ) ^ k) ^ δ) := by ring
      _ = (A * f₁ T) * ((2 : ℝ) ^ (-α + δ)) ^ k := by rw [hp2]
  have h1 : IntegrableOn (fun x : ℝ ↦ x ^ α') (Ioc 1 T) ν := by
    let : IsFiniteMeasure (ν.restrict (Ioc 1 T)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono Ioc_subset_Ioi_self).trans_lt (hX.measure_Ioi_lt_top zero_lt_one)⟩
    refine Integrable.of_bound
      ((continuousOn_id.rpow_const fun x (hx : x ∈ Ioc 1 T) ↦
        Or.inl (zero_lt_one.trans hx.1).ne').aestronglyMeasurable measurableSet_Ioc)
      (T ^ α') (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx.1).le α')]
    exact Real.rpow_le_rpow (zero_lt_one.trans hx.1).le hx.2 hα'0
  have h2 : IntegrableOn (fun x : ℝ ↦ x ^ α') (Ioi T) ν := by
    refine ⟨(continuousOn_id.rpow_const fun x (hx : x ∈ Ioi T) ↦
      Or.inl (hT_pos.trans hx).ne').aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [HasFiniteIntegral]
    let S (k : ℕ) : Set ℝ := Ioc (T * (2 : ℝ) ^ k) (T * (2 : ℝ) ^ (k + 1))
    have hcov : Ioi T ⊆ ⋃ k : ℕ, S k := fun x (hx : T < x) ↦ by
      obtain ⟨n, hn⟩ := eventually_atTop.mp
        (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hT_pos).eventually_ge_atTop
          x)
      have hex : ∃ k : ℕ, x ≤ T * (2 : ℝ) ^ (k + 1) :=
        ⟨n, (hn n le_rfl).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ one_le_two n.le_succ) hT_pos.le)⟩
      let k := Nat.find hex
      refine mem_iUnion.mpr ⟨k, ?_, Nat.find_spec hex⟩
      by_cases hk0 : k = 0
      · simpa [hk0] using hx
      · have hlt : k - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one
        have hmin := not_le.mp (Nat.find_min hex hlt)
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hmin
    let C : ℝ := (2 * T) ^ α' * (A * f₁ T)
    have hC_nn : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by positivity) α')
      (mul_nonneg hA.le measureReal_nonneg)
    let r : ℝ := (2 : ℝ) ^ (-δ)
    have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_two _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
    have hterm (k : ℕ) :
        ∫⁻ x in S k, ‖x ^ α'‖ₑ ∂ν ≤ ENNReal.ofReal (C * r ^ k) := by
      have h_le : ∫⁻ x in S k, ‖x ^ α'‖ₑ ∂ν ≤
          ENNReal.ofReal ((T * (2 : ℝ) ^ (k + 1)) ^ α') * ν (S k) := by
        calc ∫⁻ x in S k, ‖x ^ α'‖ₑ ∂ν
            ≤ ∫⁻ _ in S k, ENNReal.ofReal ((T * (2 : ℝ) ^ (k + 1)) ^ α') ∂ν := by
              refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
              have hx0 : 0 < x := (mul_pos hT_pos (by positivity)).trans hx.1
              rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hx0.le α')]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hx0.le hx.2 hα'0)
          _ = ENNReal.ofReal ((T * (2 : ℝ) ^ (k + 1)) ^ α') * ν (S k) := by
              rw [setLIntegral_const]
      have hν_fin : ν (Ioi (T * (2 : ℝ) ^ k)) < ∞ :=
        hX.measure_Ioi_lt_top (mul_pos hT_pos (by positivity))
      have hν_Sk : ν (S k) ≤ ENNReal.ofReal (ν.real (Ioi (T * (2 : ℝ) ^ k))) :=
        (measure_mono Ioc_subset_Ioi_self).trans_eq (by
          rw [measureReal_def, ENNReal.ofReal_toReal hν_fin.ne])
      have h_alg : (T * (2 : ℝ) ^ (k + 1)) ^ α' * ((A * f₁ T) * ((2 : ℝ) ^ (-α + δ)) ^ k) =
          C * r ^ k := by
        have h1 : (T * (2 : ℝ) ^ (k + 1)) ^ α' = (2 * T) ^ α' * ((2 : ℝ) ^ α') ^ k := by
          rw [show T * (2 : ℝ) ^ (k + 1) = (2 * T) * (2 : ℝ) ^ k by rw [pow_succ]; ring,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) α', Real.rpow_mul zero_le_two,
            Real.rpow_natCast]
        have h2 : (2 : ℝ) ^ α' * (2 : ℝ) ^ (-α + δ) = r := by
          dsimp only [r, δ]; rw [← Real.rpow_add zero_lt_two]; congr 1; ring
        calc (T * (2 : ℝ) ^ (k + 1)) ^ α' * ((A * f₁ T) * ((2 : ℝ) ^ (-α + δ)) ^ k)
            = (2 * T) ^ α' * (A * f₁ T) * (((2 : ℝ) ^ α') ^ k * ((2 : ℝ) ^ (-α + δ)) ^ k) := by
              rw [h1]; ring
          _ = C * (((2 : ℝ) ^ α' * (2 : ℝ) ^ (-α + δ)) ^ k) := by rw [← mul_pow]
          _ = C * r ^ k := by rw [h2]
      calc ∫⁻ x in S k, ‖x ^ α'‖ₑ ∂ν
          ≤ ENNReal.ofReal ((T * (2 : ℝ) ^ (k + 1)) ^ α') * ν (S k) := h_le
        _ ≤ ENNReal.ofReal ((T * (2 : ℝ) ^ (k + 1)) ^ α') *
              ENNReal.ofReal (ν.real (Ioi (T * (2 : ℝ) ^ k))) :=
            mul_le_mul_of_nonneg_left hν_Sk zero_le
        _ ≤ ENNReal.ofReal ((T * (2 : ℝ) ^ (k + 1)) ^ α') *
              ENNReal.ofReal ((A * f₁ T) * ((2 : ℝ) ^ (-α + δ)) ^ k) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (h_tail_bd k)) zero_le
        _ = ENNReal.ofReal (C * r ^ k) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) α'), h_alg]
    have hsum : Summable (fun k : ℕ ↦ C * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left C
    calc ∫⁻ x in Ioi T, ‖x ^ α'‖ₑ ∂ν
        ≤ ∫⁻ x in ⋃ k : ℕ, S k, ‖x ^ α'‖ₑ ∂ν := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ x in S k, ‖x ^ α'‖ₑ ∂ν := lintegral_iUnion_le S _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * r ^ k) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k : ℕ, C * r ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC_nn (pow_nonneg hr0 k)) hsum).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  rw [show Ioi (1 : ℝ) = Ioc 1 T ∪ Ioi T from (Ioc_union_Ioi_eq_Ioi hT_ge1).symm]
  exact h1.union h2

private lemma uniform_ratio_tendsto_of_rv {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f ρ)
    (hmeas : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ X₀ ≥ (1 : ℝ), ∀ x ≥ X₀, ∀ c ∈ Icc (1 - η) (1 + η),
      0 < f x ∧ 0 < f (c * x) ∧ |f (c * x) / f x - 1| < ε := by
  have hcont : ContinuousAt (fun c : ℝ ↦ c ^ ρ) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  obtain ⟨η₀, hη₀, hη_cont⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let η : ℝ := min (η₀ / 2) (1 / 4)
  have hη_mem : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨lt_min (half_pos hη₀) (by norm_num), by
    linarith [min_le_right (η₀ / 2) (1 / 4)]⟩
  have h_unif := Metric.tendstoUniformlyOn_iff.mp
    (hf.tendstoUniformlyOn_div hmeas (a := 1 - η) (b := 1 + η) (by linarith [hη_mem.2]))
    (ε / 2) (half_pos hε)
  obtain ⟨X_u, hXu⟩ := eventually_atTop.mp h_unif
  obtain ⟨X_p, hXp⟩ := eventually_atTop.mp hf.eventually_pos
  let X₀ : ℝ := max 1 (max X_u (2 * max X_p 0))
  refine ⟨η, hη_mem, X₀, le_max_left _ _, fun x hx c hc ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxXu : X_u ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hXp2 : 2 * max X_p 0 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hxXp : X_p ≤ x := (le_max_left _ _).trans
    ((by linarith only [le_max_right X_p (0 : ℝ)] : max X_p 0 ≤ 2 * max X_p 0).trans hXp2)
  have hcxXp : X_p ≤ c * x := by
    have hc_half : 1 / 2 ≤ c := by linarith only [hc.1, hη_mem.2]
    have h_m_nn : 0 ≤ max X_p 0 := le_max_right _ _
    have h_cx : max X_p 0 ≤ c * x := by nlinarith only [hc_half, hXp2, h_m_nn]
    exact (le_max_left _ _).trans h_cx
  have hd1 := hXu x hxXu c hc
  have hd2 : dist (c ^ ρ) 1 < ε / 2 := by
    rw [show (1 : ℝ) = (1 : ℝ) ^ ρ by simp]
    exact hη_cont (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hc.1, hc.2, min_le_left (η₀ / 2) (1 / 4)])
  rw [Real.dist_eq, abs_sub_comm] at hd1
  rw [Real.dist_eq] at hd2
  refine ⟨hXp x hxXp, hXp (c * x) hcxXp, ?_⟩
  calc |f (c * x) / f x - 1|
      ≤ |f (c * x) / f x - c ^ ρ| + |c ^ ρ - 1| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
    _ = ε := add_halves ε

private lemma localHeavyTail_of_isRegularlyVarying {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {α α' : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}
    (hν : IsLevyMeasure ν) (hα : 1 < α) (hb : SatisfiesFluctuationScale P X α' b)
    (hν_rv : ∀ δ > (0 : ℝ), IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) (-α - 1)) :
    SatisfiesLocalHeavyTail ν α' b := by
  refine satisfiesLocalHeavyTail_iff.mpr fun δ hδ ↦ ?_
  let g₁ : ℝ → ℝ := fun x ↦ if 1 ≤ x then ν.real (Ioc x (x + δ)) else 0
  have hg₁_meas : Measurable g₁ := measurable_levy_Ioc_Ici_res hν hδ
  have hg₁_eq : g₁ =ᶠ[atTop] fun x : ℝ ↦ ν.real (Ioc x (x + δ)) :=
    (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hg₁_rv : IsRegularlyVarying g₁ (-α - 1) := (hν_rv δ hδ).congr hg₁_eq.symm
  refine ⟨?_, Or.inr (((isRegularlyVarying_rpow α').mul (hν_rv δ hδ)).isORegularlyVarying), ?_⟩
  · have hg₁_ad := hg₁_rv.isAlmostDecreasing hg₁_meas
      (fun x _ ↦ by dsimp only [g₁]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl])
      (by linarith)
    obtain ⟨c, hc_pos, x₀, hx₀, had⟩ := hg₁_ad.exists_bound
    refine ⟨fun _ _ ↦ measureReal_nonneg, c, hc_pos, max x₀ 1, by positivity, fun x hx y hxy ↦ ?_⟩
    have h1 := had x ((le_max_left _ _).trans hx) y hxy
    dsimp only [g₁] at h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ((le_max_right _ _).trans hx) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (((le_max_right _ _).trans hx).trans hxy) h] at h1
    exact h1
  · refine Tendsto.limsup_eq (tendsto_enorm_zero_res fun ε hε ↦ ?_)
    obtain ⟨η, hη_mem, X₀, hX₀_ge1, h_unif⟩ := uniform_ratio_tendsto_of_rv hg₁_rv hg₁_meas hε
    obtain ⟨X_b, hXb⟩ := eventually_atTop.mp
      (hb.tendsto_div_id_zero.eventually (gt_mem_nhds hη_mem.1))
    filter_upwards [eventually_ge_atTop (max (2 * X₀) X_b)] with x hx
    have hx_X₀ : X₀ ≤ x := (by linarith [hX₀_ge1] : X₀ ≤ 2 * X₀).trans ((le_max_left _ _).trans hx)
    have hx0 : 0 < x := zero_lt_one.trans_le (hX₀_ge1.trans hx_X₀)
    have hbx_le : b x / x < η := hXb x ((le_max_right _ _).trans hx)
    refine iSup₂_le fun y hy ↦ ?_
    have hy_abs : |y| ≤ b x := abs_le.mpr hy
    let c : ℝ := (x - y) / x
    have hc_dist : |c - 1| < η := by
      rw [show c - 1 = -(y / x) by dsimp [c]; field_simp [hx0.ne']; ring,
        abs_neg, abs_div, abs_of_pos hx0]
      exact (div_le_div_of_nonneg_right hy_abs hx0.le).trans_lt hbx_le
    have hc_mem : c ∈ Icc (1 - η) (1 + η) := by
      have := abs_lt.mp hc_dist; exact ⟨by linarith, by linarith⟩
    have hcx_eq : c * x = x - y := by dsimp [c]; field_simp [hx0.ne']
    have hx1 : 1 ≤ x := hX₀_ge1.trans hx_X₀
    have hxy1 : 1 ≤ x - y := by
      have h1 : x / 2 ≤ x - y := by
        have := (div_lt_iff₀ hx0).mp (hbx_le.trans hη_mem.2)
        linarith [hy.2]
      linarith [hX₀_ge1, (le_max_left (2 * X₀) X_b).trans hx]
    have hrat := (h_unif x hx_X₀ c hc_mem).2.2
    dsimp only [g₁] at hrat
    rw [hcx_eq, ite_eq_left_iff.mpr fun h ↦ absurd hxy1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hx1 h] at hrat
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hrat.le

private lemma compact_shift_Ioc_bound {ν : Measure ℝ} (hν : IsLevyMeasure ν) {α : ℝ}
    (hα : 1 < α)
    (hν_rv : ∀ δ > (0 : ℝ), IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) (-α - 1))
    {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε : 0 < ε) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ X₁ ≥ (1 : ℝ), ∀ x' ≥ X₁, ∀ y : ℝ, |y| ≤ η * x' →
      ∀ d ∈ Icc δ₀ (2 * δ₀), 0 < ν.real (Ioc x' (x' + d)) ∧
        |ν.real (Ioc (x' - y) (x' - y + d)) / ν.real (Ioc x' (x' + d)) - 1| ≤ ε := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨hIoi_rv, heq_Ioc⟩ := (prop_ConditionEquivalence hν hα).mp hν_rv
  let q₁ : ℝ → ℝ := fun z ↦ ν.real (Ioi (max z 1)) / max z 1
  have hq₁_meas : Measurable q₁ := by
    have hant : Antitone (fun z : ℝ ↦ ν.real (Ioi (max z 1))) := fun a b hab ↦
      measureReal_mono (Ioi_subset_Ioi (max_le_max hab le_rfl))
        ((measure_mono fun y hy ↦ by
          change max a 1 ≤ ‖y‖
          rw [Real.norm_eq_abs, abs_of_pos ((lt_of_lt_of_le zero_lt_one (le_max_right a 1)).trans
            hy)]
          exact hy.le).trans_lt (hν.measure_norm_ge_lt_top (lt_of_lt_of_le zero_lt_one
            (le_max_right a 1)))).ne
    exact hant.measurable.div (continuous_id.max continuous_const).measurable
  have hq₁_rv : IsRegularlyVarying q₁ (-α - 1) := by
    have hprod := (hIoi_rv.mul (isRegularlyVarying_rpow (-1))).congr
      (f₂ := q₁) ((eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ by
        dsimp only [q₁]; rw [max_eq_left hz, Real.rpow_neg_one, ← div_eq_mul_inv])
    simpa only [← sub_eq_add_neg] using hprod
  let κ : ℝ := min (ε / 12) (1 / 12)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ_le : κ ≤ 1 / 12 := min_le_right _ _
  let N : ℕ := ⌈1 / κ⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let s : ℝ := δ₀ / (N : ℝ)
  have hs_pos : 0 < s := div_pos hδ₀ hN_real
  have h1 : 1 / κ < (N : ℝ) := by dsimp only [N]; push_cast; linarith [Nat.le_ceil (1 / κ)]
  have hs_lt : s < κ * δ₀ := by
    rw [show s = δ₀ / (N : ℝ) from rfl, div_lt_iff₀ hN_real]
    nlinarith only [hδ₀, hκ, h1, (div_lt_iff₀ hκ).mp h1]
  let r (j : ℕ) : ℝ := δ₀ + (j : ℝ) * s
  have hr_pos (j : ℕ) : 0 < r j := by
    dsimp only [r]; linarith [mul_nonneg (Nat.cast_nonneg j) hs_pos.le]
  obtain ⟨η, hη_mem, X_q, hXq_ge1, h_qunif⟩ := uniform_ratio_tendsto_of_rv hq₁_rv hq₁_meas hκ
  have h_grid (j : Fin (N + 1)) : ∀ᶠ z : ℝ in atTop,
      |ν.real (Ioc z (z + r j.1)) / (α * q₁ z * r j.1) - 1| < κ := by
    have hev := (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_ge_atTop (max X_q 1)] with z hz
      have hqp := (h_qunif z ((le_max_left _ _).trans hz) 1
        ⟨by linarith [hη_mem.1], by linarith [hη_mem.1]⟩).1
      have hz1 : 1 ≤ z := (le_max_right _ _).trans hz
      dsimp only [q₁] at hqp
      rw [max_eq_left hz1] at hqp
      exact mul_ne_zero (mul_ne_zero hα0.ne' hqp.ne') (hr_pos j.1).ne')).mp
      (heq_Ioc (r j.1) (hr_pos j.1))
    have hsub := hev.eventually (Metric.ball_mem_nhds 1 hκ)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hsub] with z hz1 hzd
    dsimp only [Pi.div_apply] at hzd
    dsimp only [q₁]
    rw [max_eq_left hz1]
    rwa [Real.dist_eq] at hzd
  obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp (Filter.eventually_all.mpr h_grid)
  let X₁ : ℝ := 2 * max X_q (max Z₁ 1)
  have hX₁_ge1 : 1 ≤ X₁ := by dsimp [X₁]; linarith [le_max_right Z₁ 1, le_max_right X_q (max Z₁ 1)]
  refine ⟨η, hη_mem, X₁, hX₁_ge1, fun x' hx' y hy d hd ↦ ?_⟩
  have h_half_ge : max X_q (max Z₁ 1) ≤ x' / 2 := by dsimp [X₁] at hx'; linarith
  have hx'_Xq : X_q ≤ x' :=
    (le_max_left X_q _).trans (h_half_ge.trans (by
      linarith [hXq_ge1, le_max_left X_q (max Z₁ 1), h_half_ge]))
  have hx'_Z₁ : Z₁ ≤ x' := (le_max_left Z₁ 1).trans ((le_max_right X_q _).trans
    (h_half_ge.trans (by linarith [le_max_right Z₁ 1, h_half_ge])))
  have hx'_pos : 0 < x' := zero_lt_one.trans_le (hXq_ge1.trans hx'_Xq)
  have hxy_ge_half : x' / 2 ≤ x' - y := by
    have hya := (abs_le.mp hy).2
    nlinarith only [hx'_pos, hη_mem.2, hya]
  have hxy_Xq : X_q ≤ x' - y := (le_max_left X_q _).trans (h_half_ge.trans hxy_ge_half)
  have hxy_Z₁ : Z₁ ≤ x' - y :=
    (le_max_left Z₁ 1).trans ((le_max_right X_q _).trans (h_half_ge.trans hxy_ge_half))
  have hxy_pos : 0 < x' - y := zero_lt_one.trans_le (hXq_ge1.trans hxy_Xq)
  have hx'_1 : 1 ≤ x' := hXq_ge1.trans hx'_Xq
  have h_top : ∀ u : ℝ, 0 < u → ∀ b : ℝ, ν (Ioc u b) ≠ ∞ := fun u hu b ↦
    ne_top_of_le_ne_top (hν.measure_norm_ge_lt_top hu).ne (measure_mono fun z hz ↦ by
      change u ≤ ‖z‖; rw [Real.norm_eq_abs, abs_of_pos (hu.trans hz.1)]; exact hz.1.le)
  have hν_x'_pos : 0 < ν.real (Ioc x' (x' + d)) := by
    have hj0 := abs_lt.mp (hZ₁ x' hx'_Z₁ 0)
    dsimp at hj0
    have hq_pos := (h_qunif x' hx'_Xq 1 ⟨by linarith [hη_mem.1], by linarith [hη_mem.1]⟩).1
    have hden_pos : 0 < α * q₁ x' * r 0 := mul_pos (mul_pos hα0 hq_pos) (hr_pos 0)
    have h0_pos : 0 < ν.real (Ioc x' (x' + r 0)) :=
      (mul_pos (by linarith only [hκ_le] : (0 : ℝ) < 1 - κ) hden_pos).trans
        ((lt_div_iff₀ hden_pos).mp (by linarith only [hj0.1]))
    have hr0_d : r 0 ≤ d := by simpa [r] using hd.1
    exact h0_pos.trans_le (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hr0_d x'))
      (h_top x' hx'_pos _))
  refine ⟨hν_x'_pos, ?_⟩
  let k : ℕ := min ⌊(d - δ₀) / s⌋₊ (N - 1)
  have hk_lt : k < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN_pos zero_lt_one)
  have hk_lo : r k ≤ d := by
    have h1 : k ≤ ⌊(d - δ₀) / s⌋₊ := min_le_left _ _
    have h2 : (k : ℝ) * s ≤ (⌊(d - δ₀) / s⌋₊ : ℝ) * s :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hs_pos.le
    have h3 : (⌊(d - δ₀) / s⌋₊ : ℝ) * s ≤ d - δ₀ :=
      (le_div_iff₀ hs_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hd.1) hs_pos.le))
    dsimp only [r]; linarith only [h2, h3]
  have hk_hi : d ≤ r (k + 1) := by
    rcases le_or_gt ⌊(d - δ₀) / s⌋₊ (N - 1) with hle | hgt
    · have hk_eq : k = ⌊(d - δ₀) / s⌋₊ := min_eq_left hle
      dsimp only [r]; rw [hk_eq]; push_cast
      linarith only [(div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one ((d - δ₀) / s))]
    · have hN1 : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN_pos
      have hk_eq : k = N - 1 := min_eq_right hgt.le
      dsimp only [r]; rw [hk_eq, hN1]
      have hNs : (N : ℝ) * s = δ₀ := by dsimp [s]; field_simp [hN_real.ne']
      linarith only [hd.2, hNs]
  let j₀ : Fin (N + 1) := ⟨k, by omega⟩
  let j₁ : Fin (N + 1) := ⟨k + 1, by omega⟩
  let c : ℝ := (x' - y) / x'
  have hc_mem : c ∈ Icc (1 - η) (1 + η) := by
    have hc_d : |c - 1| ≤ η := by
      rw [show c - 1 = -(y / x') by dsimp [c]; field_simp [hx'_pos.ne']; ring,
        abs_neg, abs_div, abs_of_pos hx'_pos]
      exact (div_le_iff₀ hx'_pos).mpr hy
    have := abs_le.mp hc_d; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hcx'_eq : c * x' = x' - y := by dsimp [c]; field_simp [hx'_pos.ne']
  obtain ⟨hq_x', hq_xy, hq_rat⟩ := h_qunif x' hx'_Xq c hc_mem
  rw [hcx'_eq] at hq_xy hq_rat
  have h_fac (u : ℝ) (huZ : Z₁ ≤ u) (huq : 0 < q₁ u) (j : Fin (N + 1)) :
      1 - κ ≤ ν.real (Ioc u (u + r j.1)) / (α * q₁ u * r j.1) ∧
      ν.real (Ioc u (u + r j.1)) / (α * q₁ u * r j.1) ≤ 1 + κ ∧
      0 < ν.real (Ioc u (u + r j.1)) := by
    have hbd := abs_lt.mp (hZ₁ u huZ j)
    have hden : 0 < α * q₁ u * r j.1 := mul_pos (mul_pos hα0 huq) (hr_pos j.1)
    exact ⟨by linarith only [hbd.1], by linarith only [hbd.2],
      (mul_pos (by linarith only [hκ_le] : (0 : ℝ) < 1 - κ) hden).trans
        ((lt_div_iff₀ hden).mp (by linarith only [hbd.1]))⟩
  obtain ⟨h_x0_lo, h_x0_hi, h_x0_pos⟩ := h_fac x' hx'_Z₁ hq_x' j₀
  obtain ⟨h_x1_lo, h_x1_hi, h_x1_pos⟩ := h_fac x' hx'_Z₁ hq_x' j₁
  obtain ⟨h_y0_lo, h_y0_hi, _⟩ := h_fac (x' - y) hxy_Z₁ hq_xy j₀
  obtain ⟨h_y1_lo, h_y1_hi, _⟩ := h_fac (x' - y) hxy_Z₁ hq_xy j₁
  have h_grid_up : r j₁.1 / r j₀.1 ≤ 1 + κ := by
    have hj_eq : r j₁.1 = r j₀.1 + s := by dsimp only [r, j₀, j₁]; push_cast; ring
    have hr_δ₀ : δ₀ ≤ r j₀.1 := by
      dsimp only [r, j₀]; linarith [mul_nonneg (Nat.cast_nonneg k) hs_pos.le]
    rw [hj_eq, add_div, div_self (hr_pos j₀.1).ne']
    have hsd : s / r j₀.1 ≤ s / δ₀ := div_le_div_of_nonneg_left hs_pos.le hδ₀ hr_δ₀
    have hsk : s / δ₀ < κ := (div_lt_iff₀ hδ₀).mpr (by linarith only [hs_lt])
    linarith only [hsd, hsk]
  have h_grid_dn : 1 - κ ≤ r j₀.1 / r j₁.1 := by
    have hj_eq : r j₁.1 = r j₀.1 + s := by dsimp only [r, j₀, j₁]; push_cast; ring
    have hr_δ₀ : δ₀ ≤ r j₁.1 := by
      dsimp only [r, j₁]; linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hs_pos.le]
    rw [le_div_iff₀ (hr_pos j₁.1), hj_eq]
    have hs_r1 : s < κ * r j₁.1 := hs_lt.trans_le (mul_le_mul_of_nonneg_left hr_δ₀ hκ.le)
    nlinarith only [hκ, hs_r1, hr_pos j₁.1, hj_eq]
  have hq_lo : 1 - κ ≤ q₁ (x' - y) / q₁ x' := by linarith only [(abs_lt.mp hq_rat).1]
  have hq_hi : q₁ (x' - y) / q₁ x' ≤ 1 + κ := by linarith only [(abs_lt.mp hq_rat).2]
  have h_inv_lo : (1 + κ)⁻¹ ≤ (ν.real (Ioc x' (x' + r j₁.1)) / (α * q₁ x' * r j₁.1))⁻¹ := by
    rw [inv_le_inv₀ (by linarith only [hκ])
      (div_pos h_x1_pos (mul_pos (mul_pos hα0 hq_x') (hr_pos j₁.1)))]
    exact h_x1_hi
  have h_inv_hi : (ν.real (Ioc x' (x' + r j₀.1)) / (α * q₁ x' * r j₀.1))⁻¹ ≤ (1 - κ)⁻¹ := by
    rw [inv_le_inv₀ (div_pos h_x0_pos (mul_pos (mul_pos hα0 hq_x') (hr_pos j₀.1)))
      (by linarith only [hκ_le])]
    exact h_x0_lo
  have h_mono_up : ν.real (Ioc (x' - y) (x' - y + d)) / ν.real (Ioc x' (x' + d)) ≤
      ν.real (Ioc (x' - y) (x' - y + r j₁.1)) / ν.real (Ioc x' (x' + r j₀.1)) :=
    div_le_div₀ measureReal_nonneg
      (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hk_hi _)) (h_top _ hxy_pos _))
      h_x0_pos
      (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hk_lo _)) (h_top _ hx'_pos _))
  have h_mono_dn : ν.real (Ioc (x' - y) (x' - y + r j₀.1)) / ν.real (Ioc x' (x' + r j₁.1)) ≤
      ν.real (Ioc (x' - y) (x' - y + d)) / ν.real (Ioc x' (x' + d)) :=
    div_le_div₀ measureReal_nonneg
      (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hk_lo _)) (h_top _ hxy_pos _))
      hν_x'_pos
      (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hk_hi _)) (h_top _ hx'_pos _))
  have h_id_up : ν.real (Ioc (x' - y) (x' - y + r j₁.1)) / ν.real (Ioc x' (x' + r j₀.1)) =
      (ν.real (Ioc (x' - y) (x' - y + r j₁.1)) / (α * q₁ (x' - y) * r j₁.1)) *
        (q₁ (x' - y) / q₁ x') *
        (ν.real (Ioc x' (x' + r j₀.1)) / (α * q₁ x' * r j₀.1))⁻¹ *
        (r j₁.1 / r j₀.1) := by
    field_simp [hα0.ne', hq_x'.ne', hq_xy.ne', (hr_pos j₀.1).ne', (hr_pos j₁.1).ne', h_x0_pos.ne']
  have h_id_dn : ν.real (Ioc (x' - y) (x' - y + r j₀.1)) / ν.real (Ioc x' (x' + r j₁.1)) =
      (ν.real (Ioc (x' - y) (x' - y + r j₀.1)) / (α * q₁ (x' - y) * r j₀.1)) *
        (q₁ (x' - y) / q₁ x') *
        (ν.real (Ioc x' (x' + r j₁.1)) / (α * q₁ x' * r j₁.1))⁻¹ *
        (r j₀.1 / r j₁.1) := by
    field_simp [hα0.ne', hq_x'.ne', hq_xy.ne', (hr_pos j₀.1).ne', (hr_pos j₁.1).ne', h_x1_pos.ne']
  have hκ_def : κ ≤ ε / 12 := min_le_left _ _
  have h_up_alg : (1 + κ) * (1 + κ) * (1 - κ)⁻¹ * (1 + κ) ≤ 1 + ε := by
    have hκ2 : (1 - κ)⁻¹ ≤ 1 + 2 * κ := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith only [hκ_le])]
      nlinarith only [hκ, hκ_le]
    have hκ_sq : κ * κ ≤ κ / 12 := by nlinarith only [hκ, hκ_le]
    have hκ_cu : κ * (κ * κ) ≤ κ / 12 := by nlinarith only [hκ, hκ_sq, hκ_le]
    have hκ3 : (1 + κ) * (1 + κ) * (1 + κ) ≤ 1 + 4 * κ := by
      have hid3 : (1 + κ) * (1 + κ) * (1 + κ) = 1 + 3 * κ + 3 * (κ * κ) + κ * (κ * κ) := by ring
      linarith only [hid3, hκ_sq, hκ_cu, hκ]
    have h1 : (1 + κ) * (1 + κ) * (1 - κ)⁻¹ * (1 + κ) =
        ((1 + κ) * (1 + κ) * (1 + κ)) * (1 - κ)⁻¹ := by ring
    rw [h1]
    calc ((1 + κ) * (1 + κ) * (1 + κ)) * (1 - κ)⁻¹
        ≤ (1 + 4 * κ) * (1 + 2 * κ) :=
          mul_le_mul hκ3 hκ2 (inv_nonneg.mpr (by linarith only [hκ_le])) (by linarith only [hκ])
      _ ≤ 1 + 12 * κ := by nlinarith only [hκ, hκ_le]
      _ ≤ 1 + ε := by linarith only [hκ_def]
  have h_dn_alg : 1 - ε ≤ (1 - κ) * (1 - κ) * (1 + κ)⁻¹ * (1 - κ) := by
    have hκ1 : 1 - κ ≤ (1 + κ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by linarith only [hκ])]
      nlinarith only [hκ]
    have hsq_le : 1 - 2 * κ ≤ (1 - κ) * (1 - κ) := by nlinarith only [hκ]
    have h4_le : (1 - 2 * κ) * (1 - 2 * κ) ≤ ((1 - κ) * (1 - κ)) * ((1 - κ) * (1 - κ)) :=
      mul_self_le_mul_self (by linarith only [hκ_le]) hsq_le
    have h1 : 1 - 12 * κ ≤ (1 - κ) * (1 - κ) * (1 - κ) * (1 - κ) := by
      nlinarith only [hκ, hκ_le, h4_le]
    have h2 : (1 - κ) * (1 - κ) * (1 - κ) * (1 - κ) ≤
        (1 - κ) * (1 - κ) * (1 + κ)⁻¹ * (1 - κ) := by
      have hsq : 0 ≤ (1 - κ) * (1 - κ) := mul_self_nonneg _
      have h3 : (1 - κ) * (1 - κ) * (1 - κ) ≤ (1 - κ) * (1 - κ) * (1 + κ)⁻¹ :=
        mul_le_mul_of_nonneg_left hκ1 hsq
      exact mul_le_mul_of_nonneg_right h3 (by linarith only [hκ_le])
    linarith only [h1, h2, hκ_def]
  have h_inv_nn : 0 ≤ (ν.real (Ioc x' (x' + r j₀.1)) / (α * q₁ x' * r j₀.1))⁻¹ :=
    inv_nonneg.mpr (div_nonneg h_x0_pos.le (mul_pos (mul_pos hα0 hq_x') (hr_pos j₀.1)).le)
  have h_prod_up : ν.real (Ioc (x' - y) (x' - y + r j₁.1)) / ν.real (Ioc x' (x' + r j₀.1)) ≤
      1 + ε := by
    rw [h_id_up]
    refine (mul_le_mul (mul_le_mul (mul_le_mul h_y1_hi hq_hi
      (by linarith only [hκ_le, hq_lo]) (by linarith only [hκ]))
      h_inv_hi h_inv_nn (by nlinarith only [hκ])) h_grid_up
      (div_nonneg (hr_pos j₁.1).le (hr_pos j₀.1).le)
      (mul_nonneg (by nlinarith only [hκ]) (inv_nonneg.mpr (by linarith only [hκ_le])))).trans
      h_up_alg
  have hy0_nn : 0 ≤ ν.real (Ioc (x' - y) (x' - y + r j₀.1)) / (α * q₁ (x' - y) * r j₀.1) :=
    div_nonneg measureReal_nonneg (mul_pos (mul_pos hα0 hq_xy) (hr_pos j₀.1)).le
  have hq_nn : 0 ≤ q₁ (x' - y) / q₁ x' := div_nonneg hq_xy.le hq_x'.le
  have h_inv_x1_nn : 0 ≤ (ν.real (Ioc x' (x' + r j₁.1)) / (α * q₁ x' * r j₁.1))⁻¹ :=
    inv_nonneg.mpr (div_nonneg h_x1_pos.le (mul_pos (mul_pos hα0 hq_x') (hr_pos j₁.1)).le)
  have h_prod_dn : 1 - ε ≤
      ν.real (Ioc (x' - y) (x' - y + r j₀.1)) / ν.real (Ioc x' (x' + r j₁.1)) := by
    rw [h_id_dn]
    have h_1mk_nn : 0 ≤ 1 - κ := by linarith only [hκ_le]
    have h_inv_1pk_nn : 0 ≤ (1 + κ)⁻¹ := inv_nonneg.mpr (by linarith only [hκ])
    refine h_dn_alg.trans (mul_le_mul (mul_le_mul (mul_le_mul h_y0_lo hq_lo h_1mk_nn hy0_nn)
      h_inv_lo h_inv_1pk_nn (mul_nonneg hy0_nn hq_nn)) h_grid_dn h_1mk_nn
      (mul_nonneg (mul_nonneg hy0_nn hq_nn) h_inv_x1_nn))
  exact abs_le.mpr ⟨by linarith only [h_prod_dn, h_mono_dn],
    by linarith only [h_prod_up, h_mono_up]⟩

private lemma levyReal_Ioc_add_split_res {ν : Measure ℝ} {z d δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hm_fin : ν (Ioc z (z + d)) ≠ ∞) (m : ℕ) (hm : (m : ℝ) * δ₀ ≤ d) :
    ν.real (Ioc z (z + d)) =
      (∑ k ∈ Finset.range m, ν.real (Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀))) +
      ν.real (Ioc (z + (m : ℝ) * δ₀) (z + d)) := by
  have h_fin_sub : ∀ a b : ℝ, z ≤ a → b ≤ z + d → ν (Ioc a b) ≠ ∞ := fun a b ha hb ↦
    ne_top_of_le_ne_top hm_fin (measure_mono (Ioc_subset_Ioc ha hb))
  have h_pref : ∀ n : ℕ, (n : ℝ) * δ₀ ≤ d →
      ν.real (Ioc z (z + (n : ℝ) * δ₀)) =
        ∑ k ∈ Finset.range n, ν.real (Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_le : (n : ℝ) * δ₀ ≤ d :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hδ₀).trans hn
      have hunion : Ioc z (z + (n : ℝ) * δ₀) ∪ Ioc (z + (n : ℝ) * δ₀) (z + (n : ℝ) * δ₀ + δ₀) =
          Ioc z (z + ((n + 1 : ℕ) : ℝ) * δ₀) := by
        rw [Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ₀))
          (by linarith)]
        push_cast; ring_nf
      have hbd : z + (n : ℝ) * δ₀ + δ₀ ≤ z + d := by push_cast at hn; linarith
      rw [← hunion, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (h_fin_sub z (z + (n : ℝ) * δ₀) le_rfl (by linarith))
        (h_fin_sub (z + (n : ℝ) * δ₀) (z + (n : ℝ) * δ₀ + δ₀)
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ₀)) hbd),
        ih hn_le, Finset.sum_range_succ]
  have hunion_tot : Ioc z (z + (m : ℝ) * δ₀) ∪ Ioc (z + (m : ℝ) * δ₀) (z + d) = Ioc z (z + d) :=
    Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hδ₀))
      (by linarith)
  rw [← hunion_tot, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (h_fin_sub z (z + (m : ℝ) * δ₀) le_rfl (by linarith))
    (h_fin_sub (z + (m : ℝ) * δ₀) (z + d)
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hδ₀)) le_rfl),
    h_pref m hm]

private lemma levyReal_Ioi_tsum_Ioc_res {ν : Measure ℝ} {z δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hm_fin : ν (Ioi z) ≠ ∞) :
    ν.real (Ioi z) = ∑' k : ℕ, ν.real (Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀)) ∧
      Summable (fun k : ℕ ↦ ν.real (Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀))) := by
  let A (k : ℕ) : Set ℝ := Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀)
  have hu : Ioi z = ⋃ k : ℕ, A k := by
    ext y; simp only [mem_Ioi, mem_iUnion, mem_Ioc, A]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ ↦
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hk.1⟩
    have hq : 0 < (y - z) / δ₀ := div_pos (sub_pos.mpr hy) hδ₀
    have hcast : ((⌈(y - z) / δ₀⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈(y - z) / δ₀⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.ceil_pos.mpr hq)
    refine ⟨⌈(y - z) / δ₀⌉₊ - 1, ?_, ?_⟩
    · have h1 : ((⌈(y - z) / δ₀⌉₊ - 1 : ℕ) : ℝ) < (y - z) / δ₀ := by
        linarith [Nat.ceil_lt_add_one hq.le]
      linarith [(lt_div_iff₀ hδ₀).mp h1]
    · linarith [(div_le_iff₀ hδ₀).mp ((Nat.le_ceil _).trans_eq hcast.symm)]
  have hd : Pairwise fun j k ↦ Disjoint (A j) (A k) := fun j k hjk ↦ by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact Ioc_disjoint_Ioc_of_le (by
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith)
    · exact (Ioc_disjoint_Ioc_of_le (by
        have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith)).symm
  have hm : ν (Ioi z) = ∑' k : ℕ, ν (A k) := by
    rw [hu, measure_iUnion hd fun _ ↦ measurableSet_Ioc]
  have hfin : ∑' k : ℕ, ν (A k) ≠ ∞ := hm ▸ hm_fin
  refine ⟨?_, ENNReal.summable_toReal hfin⟩
  simpa only [measureReal_def, hm] using ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)

private lemma uniform_shift_localWindow_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ α : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν)
    (hα : 1 < α)
    (hν_rv : ∀ δ > (0 : ℝ), IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) (-α - 1))
    {lam δ₀ : ℝ} (hlam : 0 < lam) (hδ₀ : 0 < δ₀)
    {ϑ : ℝ → ℝ} (hϑ_pos : ∀ x ≥ (0 : ℝ), 0 < ϑ x)
    (hϑ : Tendsto (fun x : ℝ ↦ ϑ x / x) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ⨆ x ∈ Ici (lam * t), ⨆ y ∈ Icc (-ϑ x) (ϑ x),
      ⨆ δ ∈ Ici (ENNReal.ofReal δ₀),
        ‖ν.real (localWindow (x - y) δ) / ν.real (localWindow x δ) - 1‖ₑ)
      atTop (𝓝 0) := by
  refine tendsto_enorm_zero_res fun ε hε ↦ ?_
  let ε' : ℝ := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨η, hη_mem, X₁, hX₁_ge1, hcomp⟩ :=
    compact_shift_Ioc_bound hX.isLevyMeasure hα hν_rv hδ₀ hε'
  obtain ⟨X_ϑ, hXϑ⟩ := Metric.tendsto_atTop.mp hϑ η hη_mem.1
  let X₀ : ℝ := max X₁ (max X_ϑ 1)
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _ |>.trans (le_max_right _ _))
  filter_upwards [eventually_ge_atTop (max (X₀ / lam) 1)] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦ ?_
  have hx_X₀ : X₀ ≤ x := ((div_le_iff₀' hlam).mp ((le_max_left _ _).trans ht)).trans hx
  have hx_X₁ : X₁ ≤ x := (le_max_left _ _).trans hx_X₀
  have hx_Xϑ : X_ϑ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_X₀
  have hx0 : 0 < x := hX₀_pos.trans_le hx_X₀
  have hϑx_pos : 0 < ϑ x := hϑ_pos x hx0.le
  have hϑ_ratio : ϑ x / x < η := by
    have hd := hXϑ x hx_Xϑ
    rwa [Real.dist_eq, sub_zero, abs_div, abs_of_pos hϑx_pos, abs_of_pos hx0] at hd
  have hy_abs : |y| ≤ ϑ x := abs_le.mpr hy
  have hy_ηx : |y| ≤ η * x := hy_abs.trans ((div_lt_iff₀ hx0).mp hϑ_ratio).le
  have hxy_pos : 0 < x - y := by
    have hη_lt : η < 1 / 2 := hη_mem.2
    have hy_le : y ≤ η * x := (abs_le.mp hy_ηx).2
    nlinarith only [hx0, hη_lt, hy_le]
  have hcell : ∀ (k : ℕ) (d : ℝ), d ∈ Icc δ₀ (2 * δ₀) →
      |ν.real (Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + d)) -
          ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + d))| ≤
        ε' * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + d)) := fun k d hd ↦ by
    let x' := x + (k : ℝ) * δ₀
    have hx' : x ≤ x' := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hδ₀.le)
    have hy' : |y| ≤ η * x' := hy_ηx.trans (mul_le_mul_of_nonneg_left hx' hη_mem.1.le)
    obtain ⟨hν'_pos, hrat⟩ := hcomp x' (hx_X₁.trans hx') y hy' d hd
    rw [show ν.real (Ioc (x' - y) (x' - y + d)) / ν.real (Ioc x' (x' + d)) - 1 =
        (ν.real (Ioc (x' - y) (x' - y + d)) - ν.real (Ioc x' (x' + d))) /
          ν.real (Ioc x' (x' + d)) by field_simp [hν'_pos.ne'],
      abs_div, abs_of_pos hν'_pos] at hrat
    have hmul := (div_le_iff₀ hν'_pos).mp hrat
    simpa only [x', show x + (k : ℝ) * δ₀ - y = x - y + (k : ℝ) * δ₀ by ring] using hmul
  have hν_x_pos : 0 < ν.real (localWindow x δ) :=
    levy_localWindow_pos_res hX.isLevyMeasure hx0 hδ₀.le
      (hcomp x hx_X₁ y hy_ηx δ₀ ⟨le_rfl, by linarith⟩).1 hδ
  have h_fin : |ν.real (localWindow (x - y) δ) - ν.real (localWindow x δ)| ≤
      ε' * ν.real (localWindow x δ) := by
    by_cases hδ_top : δ = ∞
    · subst hδ_top
      rw [localWindow_top, localWindow_top]
      obtain ⟨hνy_eq, hνy_sum⟩ := levyReal_Ioi_tsum_Ioc_res (ν := ν) hδ₀
        (hX.measure_Ioi_lt_top hxy_pos).ne
      obtain ⟨hνx_eq, hνx_sum⟩ := levyReal_Ioi_tsum_Ioc_res (ν := ν) hδ₀
        (hX.measure_Ioi_lt_top hx0).ne
      let diff (k : ℕ) : ℝ :=
        ν.real (Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + δ₀)) -
          ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀))
      have h_rhs_sum : Summable (fun k : ℕ ↦
          ε' * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀))) :=
        hνx_sum.mul_left ε'
      have h_norm_sum : Summable (fun k : ℕ ↦ ‖diff k‖) :=
        h_rhs_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ (Real.norm_eq_abs _).symm ▸ hcell k δ₀ ⟨le_rfl, by linarith⟩)
      have h_sub_eq : ν.real (Ioi (x - y)) - ν.real (Ioi x) = ∑' k : ℕ, diff k := by
        rw [hνy_eq, hνx_eq, ← hνy_sum.tsum_sub hνx_sum]
      rw [h_sub_eq, ← Real.norm_eq_abs]
      calc ‖∑' k : ℕ, diff k‖
          ≤ ∑' k : ℕ, ‖diff k‖ := norm_tsum_le_tsum_norm h_norm_sum
        _ ≤ ∑' k : ℕ, ε' * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀)) :=
            h_norm_sum.tsum_le_tsum
              (fun k ↦ (Real.norm_eq_abs _).symm ▸ hcell k δ₀ ⟨le_rfl, by linarith⟩) h_rhs_sum
        _ = ε' * ν.real (Ioi x) := by rw [tsum_mul_left, hνx_eq]
    · let d := δ.toReal
      have hd_lo : δ₀ ≤ d := by
        simpa [d, ENNReal.toReal_ofReal hδ₀.le] using ENNReal.toReal_mono hδ_top hδ
      rw [localWindow_of_ne_top _ hδ_top, localWindow_of_ne_top _ hδ_top]
      change |ν.real (Ioc (x - y) (x - y + d)) - ν.real (Ioc x (x + d))| ≤
        ε' * ν.real (Ioc x (x + d))
      rcases le_or_gt d (2 * δ₀) with hd_hi | hd_gt
      · simpa using hcell 0 d ⟨hd_lo, hd_hi⟩
      · let m : ℕ := ⌊d / δ₀⌋₊ - 1
        have h2d : 2 ≤ ⌊d / δ₀⌋₊ := Nat.le_floor (by norm_num; rw [le_div_iff₀ hδ₀]; linarith)
        have hm1 : (m : ℝ) + 1 = (⌊d / δ₀⌋₊ : ℝ) := by
          dsimp only [m]; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ ⌊d / δ₀⌋₊)
        have hmδ_le : (m : ℝ) * δ₀ + δ₀ ≤ d := by
          have := Nat.floor_le (div_nonneg (hδ₀.le.trans hd_lo) hδ₀.le)
          rw [← hm1, le_div_iff₀ hδ₀] at this; linarith
        have h_rem_mem : d - (m : ℝ) * δ₀ ∈ Icc δ₀ (2 * δ₀) := by
          refine ⟨by linarith, ?_⟩
          have hlt := Nat.lt_floor_add_one (d / δ₀)
          rw [← hm1, div_lt_iff₀ hδ₀] at hlt; linarith
        have hm_nn : (m : ℝ) * δ₀ ≤ d := by linarith
        have hνy_fin : ν (Ioc (x - y) (x - y + d)) ≠ ∞ :=
          ne_top_of_le_ne_top (hX.measure_Ioi_lt_top hxy_pos).ne (measure_mono Ioc_subset_Ioi_self)
        have hνx_fin : ν (Ioc x (x + d)) ≠ ∞ :=
          ne_top_of_le_ne_top (hX.measure_Ioi_lt_top hx0).ne (measure_mono Ioc_subset_Ioi_self)
        have hνy_split := levyReal_Ioc_add_split_res (ν := ν) (z := x - y) hδ₀.le hνy_fin m hm_nn
        have hνx_split := levyReal_Ioc_add_split_res (ν := ν) (z := x) hδ₀.le hνx_fin m hm_nn
        have h_sub_eq : ν.real (Ioc (x - y) (x - y + d)) - ν.real (Ioc x (x + d)) =
            (∑ k ∈ Finset.range m,
              (ν.real (Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + δ₀)) -
                ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀)))) +
              (ν.real (Ioc (x - y + (m : ℝ) * δ₀) (x - y + d)) -
                ν.real (Ioc (x + (m : ℝ) * δ₀) (x + d))) := by
          rw [hνy_split, hνx_split, Finset.sum_sub_distrib]; ring
        have hrem_cell := hcell m (d - (m : ℝ) * δ₀) h_rem_mem
        rw [show x - y + (m : ℝ) * δ₀ + (d - (m : ℝ) * δ₀) = x - y + d by ring,
          show x + (m : ℝ) * δ₀ + (d - (m : ℝ) * δ₀) = x + d by ring] at hrem_cell
        rw [h_sub_eq]
        calc |(∑ k ∈ Finset.range m, _) + _|
            ≤ |∑ k ∈ Finset.range m,
                (ν.real (Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + δ₀)) -
                  ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀)))| +
              |ν.real (Ioc (x - y + (m : ℝ) * δ₀) (x - y + d)) -
                ν.real (Ioc (x + (m : ℝ) * δ₀) (x + d))| := abs_add_le _ _
          _ ≤ (∑ k ∈ Finset.range m,
                |ν.real (Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + δ₀)) -
                  ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀))|) +
              |ν.real (Ioc (x - y + (m : ℝ) * δ₀) (x - y + d)) -
                ν.real (Ioc (x + (m : ℝ) * δ₀) (x + d))| :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
          _ ≤ (∑ k ∈ Finset.range m,
                ε' * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀))) +
              ε' * ν.real (Ioc (x + (m : ℝ) * δ₀) (x + d)) :=
              add_le_add (Finset.sum_le_sum fun k _ ↦ hcell k δ₀ ⟨le_rfl, by linarith⟩) hrem_cell
          _ = ε' * ν.real (Ioc x (x + d)) := by
              simp_rw [hνx_split, mul_add, Finset.mul_sum]
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show ν.real (localWindow (x - y) δ) / ν.real (localWindow x δ) - 1 =
      (ν.real (localWindow (x - y) δ) - ν.real (localWindow x δ)) / ν.real (localWindow x δ) by
      field_simp [hν_x_pos.ne'], abs_div, abs_of_pos hν_x_pos]
  exact ((div_le_iff₀ hν_x_pos).mpr h_fin).trans (min_le_left _ _)

/-! ### 3. Corollary 1.4 (`MainCorollary`) -/

/-- **Corollary 1.4** (`\label{MainCorollary}`, `\label{eqn.323}`, L330–337 and proof
L1057–1074): if $x \mapsto \nu((x, x + \delta]) \in \mathrm{RV}_{-\alpha - 1}^\infty$ for every
$\delta > 0$ with $\alpha > 1$ (without requiring $\alpha \le 2$), then for all $\lambda, \delta_0 >
0$ and every positive function $\vartheta$ on $\mathbb{R}_+$ satisfying $\vartheta(x) / x \to 0$,
$\mathbf{P}(X_s \in x - y + \varDelta_\delta) / (s \cdot \nu(x + \varDelta_\delta)) \to 1$
uniformly over $s \in (0, t]$, $x \ge \lambda t$, $|y| \le \vartheta(x)$, and
$\delta \in [\delta_0, \infty]$ as $t \to \infty$. -/
theorem main_corollary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ α : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) (hα : 1 < α)
    (hν_rv : ∀ δ > (0 : ℝ), IsRegularlyVarying (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) (-α - 1))
    {lam δ₀ : ℝ} (hlam : 0 < lam) (hδ₀ : 0 < δ₀)
    {ϑ : ℝ → ℝ} (hϑ_pos : ∀ x ≥ (0 : ℝ), 0 < ϑ x)
    (hϑ : Tendsto (fun x : ℝ ↦ ϑ x / x) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ⨆ s ∈ Ioc (0 : ℝ) t, ⨆ x ∈ Ici (lam * t),
      ⨆ y ∈ Icc (-ϑ x) (ϑ x), ⨆ δ ∈ Ici (ENNReal.ofReal δ₀),
        ‖P.real {ω | X s ω ∈ localWindow (x - y) δ} /
          (s * ν.real (localWindow x δ)) - 1‖ₑ) atTop (𝓝 0) := by
  let α' : ℝ := (1 + min α 2) / 2
  have hα'_def : α' = (1 + min α 2) / 2 := rfl
  have hα' : α' ∈ Ioc (1 : ℝ) 2 :=
    ⟨by linarith only [hα'_def, lt_min hα one_lt_two],
     by linarith only [hα'_def, min_le_right α 2]⟩
  have hα'_lt : α' < α := by linarith only [hα'_def, min_le_left α 2, lt_min hα one_lt_two]
  have hIoi_rv := ((prop_ConditionEquivalence hX.isLevyMeasure hα).mp hν_rv).1
  have hν_mom : IntegrableOn (fun x : ℝ ↦ x ^ α') (Ioi 1) ν :=
    integrableOn_rpow_of_isRegularlyVarying_Ioi hX hIoi_rv (zero_le_one.trans hα'.1.le) hα'_lt
  have hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α') P :=
    (integrable_posPart_rpow_iff hX hα').mpr hν_mom
  obtain ⟨b, _, _, hb⟩ := exists_fluctuationScale_of_centeredLevy hX hα'
  have hloc : SatisfiesLocalHeavyTail ν α' b :=
    localHeavyTail_of_isRegularlyVarying hX.isLevyMeasure hα hb hν_rv
  have hmain : SatisfiesMainCondition P X α' b ν :=
    satisfiesMainCondition_iff.mpr ⟨hα', hmom, hb, hloc⟩
  refine tendsto_enorm_zero_res fun ε hε ↦ ?_
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have h_mt := (ENNReal.tendsto_nhds_zero.mp
    (main_theorem hX hmain (half_pos hlam) le_rfl hδ₀))
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have h_sh := (ENNReal.tendsto_nhds_zero.mp
    (uniform_shift_localWindow_tendsto hX hα hν_rv hlam hδ₀ hϑ_pos hϑ))
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨X_ϑ, hXϑ⟩ := Metric.tendsto_atTop.mp hϑ (1 / 2) (by norm_num)
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  filter_upwards [eventually_ge_atTop (max 1 (max (X_ϑ / lam) (2 * X_ν / lam))), h_mt, h_sh]
    with t ht hmt hsh
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  refine iSup₂_le fun s hs ↦ iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦ ?_
  have hx_Xϑ : X_ϑ ≤ x := ((div_le_iff₀' hlam).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ht))).trans hx
  have hx0 : 0 < x := (mul_pos hlam ht_pos).trans_le hx
  have hϑ_half : ϑ x / x < 1 / 2 := by
    have hd := hXϑ x hx_Xϑ
    rwa [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hϑ_pos x hx0.le), abs_of_pos hx0] at hd
  have hy_half : y ≤ x / 2 := by linarith only [hy.2, (div_lt_iff₀ hx0).mp hϑ_half]
  have hx_Xν : X_ν ≤ x - y := by
    have h1 := ((div_le_iff₀' hlam).mp ((le_max_right _ _).trans
      ((le_max_right _ _).trans ht))).trans hx
    linarith only [h1, hy_half]
  have hxy_pos : 0 < x - y := by linarith only [hx0, hy_half]
  have hxy_mem : x - y ∈ Ici ((lam / 2) * t) := by
    change (lam / 2) * t ≤ x - y; linarith only [mem_Ici.mp hx, hy_half]
  have hA := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
    ((iSup₂_le_iff.mp hmt) (x - y) hxy_mem)) 0 (by simp))) δ hδ)) s hs
  rw [sub_zero, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at hA
  have hB := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp hsh) x hx)) y hy)) δ hδ
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at hB
  have hν_x_pos : 0 < ν.real (localWindow x δ) := by
    have h1 : 1 / 2 ≤ ν.real (localWindow (x - y) δ) / ν.real (localWindow x δ) := by
      linarith [(abs_le.mp hB).1, min_le_right (ε / 4) (1 / 2)]
    by_contra h0
    have heq : ν.real (localWindow x δ) = 0 := le_antisymm (not_lt.mp h0) measureReal_nonneg
    rw [heq, div_zero] at h1; norm_num at h1
  have hν_xy_pos : 0 < ν.real (localWindow (x - y) δ) :=
    levy_localWindow_pos_res hX.isLevyMeasure hxy_pos hδ₀.le (hX_ν (x - y) hx_Xν) hδ
  have hid : P.real {ω | X s ω ∈ localWindow (x - y) δ} / (s * ν.real (localWindow x δ)) - 1 =
      (P.real {ω | X s ω ∈ localWindow (x - y) δ} / (s * ν.real (localWindow (x - y) δ)) - 1) *
        (ν.real (localWindow (x - y) δ) / ν.real (localWindow x δ)) +
      (ν.real (localWindow (x - y) δ) / ν.real (localWindow x δ) - 1) := by
    field_simp [hs.1.ne', hν_x_pos.ne', hν_xy_pos.ne']; ring
  have hrat_nn : 0 ≤ ν.real (localWindow (x - y) δ) / ν.real (localWindow x δ) := by positivity
  have hrat_le : ν.real (localWindow (x - y) δ) / ν.real (localWindow x δ) ≤ 3 / 2 := by
    linarith [(abs_le.mp hB).2, min_le_right (ε / 4) (1 / 2)]
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hid]
  calc |(_ : ℝ) * _ + _|
      ≤ |P.real {ω | X s ω ∈ localWindow (x - y) δ} /
            (s * ν.real (localWindow (x - y) δ)) - 1| *
          |ν.real (localWindow (x - y) δ) / ν.real (localWindow x δ)| +
        |ν.real (localWindow (x - y) δ) / ν.real (localWindow x δ) - 1| :=
        (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ η * (3 / 2) + η := by
        rw [abs_of_nonneg hrat_nn]
        exact add_le_add (mul_le_mul hA hrat_le hrat_nn hη.le) hB
    _ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 2)]

/-! ### 4. Intended-Domain Non-Vacuity Witnesses and Proposition 3.7 Erratum Counterexample -/

/-- Concrete intended-domain non-vacuity witness for Theorem 1.3 (`main_theorem`) instantiated on
the compensated Pareto Lévy process `paretoProcess` with $\alpha = 2$, $\theta = 1$, $K = 1$, and
$\delta_0 = 1$. -/
theorem main_theorem_pareto_witness :
    ∃ b : ℝ → ℝ, IsNormalizedScale b ∧ IsRegularlyVarying b 1 ∧
      SatisfiesMainCondition paretoLaw paretoProcess 2 b (paretoLevyMeasure 3) ∧
      Tendsto (fun t : ℝ ↦ ⨆ x ∈ Ici (1 * t), ⨆ y ∈ Icc (-1 * b x) (1 * b x),
        ⨆ δ ∈ Ici (ENNReal.ofReal 1), ⨆ s ∈ Ioc (0 : ℝ) t,
          ‖paretoLaw.real {ω | paretoProcess s ω ∈ localWindow (x - y) δ} /
            (s * (paretoLevyMeasure 3).real (localWindow x δ)) - 1‖ₑ) atTop (𝓝 0) := by
  obtain ⟨b, hbn, hbrv, hmain⟩ := exists_satisfiesMainCondition_paretoProcess
  exact ⟨b, hbn, hbrv, hmain,
    main_theorem isCenteredLevyProcess_paretoProcess hmain zero_lt_one zero_le_one zero_lt_one⟩

/-- Concrete intended-domain non-vacuity witness for Corollary 1.4 (`main_corollary`) instantiated
on the compensated Pareto Lévy process `paretoProcess` with $\alpha = 3 > 2$, $\lambda = 1$,
$\delta_0 = 1$, and $\vartheta(x) = \sqrt{\max(x, 1)}$. -/
theorem main_corollary_pareto_witness :
    Tendsto (fun t : ℝ ↦ ⨆ s ∈ Ioc (0 : ℝ) t, ⨆ x ∈ Ici (1 * t),
      ⨆ y ∈ Icc (-Real.sqrt (max x 1)) (Real.sqrt (max x 1)),
        ⨆ δ ∈ Ici (ENNReal.ofReal 1),
          ‖paretoLaw.real {ω | paretoProcess s ω ∈ localWindow (x - y) δ} /
            (s * (paretoLevyMeasure 3).real (localWindow x δ)) - 1‖ₑ) atTop (𝓝 0) := by
  refine main_corollary isCenteredLevyProcess_paretoProcess (α := 3) (by norm_num)
    (fun _ hδ ↦ isRegularlyVarying_paretoLevyMeasure_Ioc hδ) zero_lt_one zero_lt_one
    (fun x _ ↦ Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right x 1))) ?_
  refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr'
    ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  dsimp only
  rw [max_eq_left hx, Real.sqrt_eq_rpow, show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num,
    Real.rpow_sub hx0, Real.rpow_one]

/-- Counterexample refuting the paper's unrestricted $x \ge \theta n$ formulation of
**Proposition 3.7** (`\label{Prop.305}`, `\label{eqn.3262}`, lines 1396–1408) on the valid
standing-condition instance `paretoLaw` / `paretoProcess` / `paretoLevyMeasure 3` with
$\theta = 1 / 10$, $K = 0$, $\delta_0 = 1 / 2$, and $\delta_1 = 1$: at $n = 1$, $x = 1 / 10$,
$\delta = 1 / 2$, and $y = 0$, the right-hand side vanishes because $(1/10, 3/5] \subseteq (-\infty,
1]$ has zero `paretoLevyMeasure 3`-mass, whereas the left-hand side equals
$\mathbf{P}(\widetilde{Y}_1 \in (1/10, 3/5]) > 0$. -/
theorem erratum_prop_305_unrestricted_counterexample :
    ∃ (b : ℝ → ℝ),
      IsNormalizedScale b ∧
      IsCenteredLevyProcess paretoLaw paretoProcess 0 (paretoLevyMeasure 3) ∧
      SatisfiesMainCondition paretoLaw paretoProcess 2 b (paretoLevyMeasure 3) ∧
      (paretoLevyMeasure 3).real (Ioi 1) = 1 ∧
      ¬ ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ≥ (1 / 10 : ℝ) * (n : ℝ),
        ∀ δ ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ Icc (-0 * b x) (0 * b x),
          ((centeredBigJumpProbMeasure (paretoLevyMeasure 3)).convolutionPower n).real
            (Ioc (x - y) (x - y + δ)) ≤
            C * (n : ℝ) * (paretoLevyMeasure 3).real (Ioc x (x + δ)) := by
  let ν := paretoLevyMeasure 3
  obtain ⟨b, hbn, _, hmain⟩ := exists_satisfiesMainCondition_paretoProcess
  obtain ⟨_, hmom, _, hloc⟩ := satisfiesMainCondition_iff.mp hmain
  have hν_Iic : ν (Iic 1) = 0 := by
    rw [show ν = paretoLevyMeasure 3 from rfl, paretoLevyMeasure_def,
      withDensity_apply _ measurableSet_Iic]
    exact (setLIntegral_congr_fun measurableSet_Iic fun z hz ↦ by
      simp [not_lt_of_ge (mem_Iic.mp hz)]).trans lintegral_zero
  have hν_fin : ν (Ioi 1) < ∞ :=
    isCenteredLevyProcess_paretoProcess.measure_Ioi_lt_top zero_lt_one
  have hν_Ioi_one : ν (Ioi 1) = 1 := by
    have h1 := measure_add_measure_compl (s := Iic (1 : ℝ)) measurableSet_Iic (μ := ν)
    rw [compl_Iic, hν_Iic, zero_add] at h1
    simpa [ν, measure_univ] using h1
  have hν_mass_one : ν.real (Ioi 1) = 1 := by
    rw [measureReal_def, hν_Ioi_one, ENNReal.toReal_one]
  refine ⟨b, hbn, isCenteredLevyProcess_paretoProcess, hmain, hν_mass_one, ?_⟩
  rintro ⟨C, _, hC⟩
  have hstep := hC 1 le_rfl (1 / 10) (by norm_num) (1 / 2) ⟨le_rfl, by norm_num⟩ 0 (by simp)
  have hν_rhs : ν.real (Ioc (1 / 10) (1 / 10 + 1 / 2)) = 0 := by
    rw [measureReal_def, measure_mono_null (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr
      (by norm_num))) hν_Iic, ENNReal.toReal_zero]
  let : IsProbabilityMeasure (centeredBigJumpProbMeasure ν) :=
    isProbabilityMeasure_centeredBigJumpProbMeasure isCenteredLevyProcess_paretoProcess hloc
  rw [sub_zero, Measure.convolutionPower_one, centeredBigJumpProbMeasure_real_Ioc_eq,
    Nat.cast_one, mul_one, hν_rhs, mul_zero] at hstep
  let m : ℝ := bigJumpMean ν
  have hm_ge : 1 ≤ m := (bigJumpMean_ge_one isCenteredLevyProcess_paretoProcess
    ⟨one_lt_two, le_rfl⟩ hmom hloc).2
  have h_sub : Ioc (1 / 10 + m) (1 / 10 + m + 1 / 2) ⊆ Ioi (1 : ℝ) := fun z hz ↦ by
    change 1 < z; linarith [hz.1]
  have hν_mass_pos : 0 < ν.real (Ioi 1) := by rw [hν_mass_one]; norm_num
  have hν_cell_pos : 0 < ν.real (Ioc (1 / 10 + m) (1 / 10 + m + 1 / 2)) := by
    let c : ℝ := 3 * (1 / 10 + m + 1 / 2) ^ (-4 : ℝ)
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have h_lb : ENNReal.ofReal c * ENNReal.ofReal (1 / 2) ≤
        ν (Ioc (1 / 10 + m) (1 / 10 + m + 1 / 2)) := by
      rw [show ν = paretoLevyMeasure 3 from rfl, paretoLevyMeasure_def,
        withDensity_apply _ measurableSet_Ioc]
      calc ENNReal.ofReal c * ENNReal.ofReal (1 / 2)
          = ENNReal.ofReal c * volume (Ioc (1 / 10 + m) (1 / 10 + m + 1 / 2)) := by
            rw [Real.volume_Ioc]; norm_num
        _ = ∫⁻ _ in Ioc (1 / 10 + m) (1 / 10 + m + 1 / 2), ENNReal.ofReal c ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in Ioc (1 / 10 + m) (1 / 10 + m + 1 / 2),
              (if 1 < z then ENNReal.ofReal (3 * z ^ (-3 - 1 : ℝ)) else 0) ∂volume := by
            refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦ ?_)
            have hz1 : 1 < z := h_sub hz
            have hz_pos : 0 < z := zero_lt_one.trans hz1
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hz1 h, show (-3 - 1 : ℝ) = -4 by norm_num]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hz_pos hz.2 (by norm_num)) zero_le_three)
    have hfin_cell : ν (Ioc (1 / 10 + m) (1 / 10 + m + 1 / 2)) ≠ ∞ :=
      ne_top_of_le_ne_top hν_fin.ne (measure_mono h_sub)
    rw [measureReal_def]
    exact ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne') h_lb).ne' hfin_cell
  have hq_pos : 0 < (bigJumpProbMeasure ν).real (Ioc (1 / 10 + m) (1 / 10 + m + 1 / 2)) := by
    rw [bigJumpProbMeasure_real_Ioc_of_one_le ν (by linarith)]
    exact mul_pos (inv_pos.mpr hν_mass_pos) hν_cell_pos
  exact hq_pos.not_ge hstep

end Papers.arxiv_2608_11637
