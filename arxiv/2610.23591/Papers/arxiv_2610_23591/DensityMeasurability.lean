module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.GaussianConcentration
public import Papers.arxiv_2610_23591.LocalWellPosedness
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Lebesgue Density Points and `(M4)` / `(M5)` Flow-Pullback Measurability

Formalizes the Lebesgue density infrastructure and the joint/time-slice Borel measurability
properties `(M4)` and `(M5)` of Section 5 from Niko Nikov
and Leonardo Tolomeo, *"Gaussian measures under the Navier--Stokes and heat flows are mutually
singular"*, `arXiv:2610.23591`, under standard Lean axioms:
* Lebesgue density points on $\mathbb{R}$ (`IsLebesguePoint`, `exists_isLebesguePoint`,
  `exists_isLebesguePoint_Ioo`, `lebesguePoint_sub_interval_measure_ge`).
* Joint Borel measurability of the good-event pullbacks `goodEventMk0Hdot`, `goodEventHdot`, and
  `goodEventMk0Dist`.
* Borel measurability of $t \mapsto \nu_t(\mathscr{G}_{s_0 + t; \vec M, k_0})$ and
  $t \mapsto \nu_t(\mathscr{G}_{s_0 + t})$ (`measurable_flowMeasure_goodSetMk0`,
  `measurable_flowMeasure_goodSet`).

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 5.1 (Lebesgue density step in `\label{prop:lower bound}`, line 1107) and Section 5.2
  (`\label{item:M4}`, lines 1209–1216).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

/-! ### 1. Lebesgue Density Points on $\mathbb{R}$ -/

/-- A point $t_0 \in S$ is a Lebesgue density point of $S \subseteq \mathbb{R}$ if
$\frac{|S \cap [t_0 - r, t_0 + r]|}{2r} \to 1$ as $r \downarrow 0$. -/
def IsLebesguePoint (S : Set ℝ) (t₀ : ℝ) : Prop :=
  t₀ ∈ S ∧ Tendsto (fun r : ℝ ↦
    volume (S ∩ Metric.closedBall t₀ r) / volume (Metric.closedBall t₀ r)) (𝓝[>] 0) (𝓝 1)

theorem isLebesguePoint_iff {S : Set ℝ} {t₀ : ℝ} :
    IsLebesguePoint S t₀ ↔ t₀ ∈ S ∧ Tendsto (fun r : ℝ ↦
      volume (S ∩ Metric.closedBall t₀ r) / volume (Metric.closedBall t₀ r)) (𝓝[>] 0) (𝓝 1) :=
  Iff.rfl

theorem IsLebesguePoint.mem {S : Set ℝ} {t₀ : ℝ} (h : IsLebesguePoint S t₀) : t₀ ∈ S :=
  (isLebesguePoint_iff.mp h).1

theorem IsLebesguePoint.tendsto {S : Set ℝ} {t₀ : ℝ} (h : IsLebesguePoint S t₀) :
    Tendsto (fun r : ℝ ↦
      volume (S ∩ Metric.closedBall t₀ r) / volume (Metric.closedBall t₀ r)) (𝓝[>] 0) (𝓝 1) :=
  (isLebesguePoint_iff.mp h).2

theorem exists_isLebesguePoint {S : Set ℝ} (hS : MeasurableSet S) (hvol : volume S ≠ 0) :
    ∃ t₀, IsLebesguePoint S t₀ := by
  have h1 := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) S
  have h2 := ae_restrict_mem (μ := (volume : Measure ℝ)) hS
  have _hne : NeZero (volume.restrict S) :=
    ⟨fun h ↦ hvol (by simpa [Measure.restrict_eq_zero] using h)⟩
  exact (h2.and h1).exists

theorem exists_isLebesguePoint_Ioo {S : Set ℝ} {T₀ T : ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.Icc T₀ T) (hvol : volume S ≠ 0) :
    ∃ t₀ ∈ Set.Ioo T₀ T, IsLebesguePoint S t₀ := by
  let S' := S ∩ Set.Ioo T₀ T
  have hS' : MeasurableSet S' := hS.inter measurableSet_Ioo
  have hdiff : S \ S' ⊆ ({T₀, T} : Set ℝ) := fun x ⟨hxS, hxI⟩ ↦ by
    have hcc := hsub hxS
    rcases eq_or_lt_of_le hcc.1 with rfl | h1
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hcc.2 with rfl | h2
      · exact Or.inr rfl
      · exact False.elim (hxI ⟨hxS, h1, h2⟩)
  have hfin : ({T₀, T} : Set ℝ).Finite := Set.Finite.insert T₀ (Set.finite_singleton T)
  have hvol_diff : volume (S \ S') = 0 := measure_mono_null hdiff (hfin.measure_zero volume)
  have hvol' : volume S' ≠ 0 := by
    intro h0; apply hvol
    have hsub_u : S ⊆ S' ∪ (S \ S') := fun x hx ↦ (em (x ∈ S')).imp_right fun hnot ↦ ⟨hx, hnot⟩
    exact measure_mono_null hsub_u (measure_union_null h0 hvol_diff)
  obtain ⟨t₀, ht₀_mem, ht₀_tend⟩ := exists_isLebesguePoint hS' hvol'
  refine ⟨t₀, ht₀_mem.2, ht₀_mem.1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht₀_tend tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun r ↦ ENNReal.div_le_div_right
      (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)) _
  · filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
    exact ENNReal.div_le_of_le_mul' (by rw [mul_one]; exact measure_mono Set.inter_subset_right)

theorem lebesguePoint_sub_interval_measure_ge {S : Set ℝ} {t₀ : ℝ}
    (ht₀ : IsLebesguePoint S t₀) :
    ∃ h_star > 0, ∀ h : ℝ, 0 < h → h ≤ h_star →
      ENNReal.ofReal (h / 4) ≤ volume (S ∩ Set.Icc (t₀ - h) (t₀ - h / 2)) := by
  have hIoi : Set.Ioi (ENNReal.ofReal (7 / 8 : ℝ)) ∈ 𝓝 (1 : ℝ≥0∞) :=
    Ioi_mem_nhds (((ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)).trans_eq
      ENNReal.ofReal_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (ht₀.2 hIoi)
  refine ⟨δ / 2, half_pos hδ, fun h hh hhle ↦ ?_⟩
  have hmem : h ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
    ⟨by simpa [Real.dist_eq, abs_of_pos hh] using lt_of_le_of_lt hhle (half_lt_self hδ), hh⟩
  have hlt := hball hmem
  have hcb : Metric.closedBall t₀ h = Set.Icc (t₀ - h) (t₀ + h) := Real.closedBall_eq_Icc
  have hvol_cb : volume (Metric.closedBall t₀ h) = ENNReal.ofReal (2 * h) := by
    rw [hcb, Real.volume_Icc]; congr 1; ring
  have hne_zero : volume (Metric.closedBall t₀ h) ≠ 0 :=
    hvol_cb ▸ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hne_top : volume (Metric.closedBall t₀ h) ≠ ⊤ := hvol_cb ▸ ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal (7 / 8 : ℝ) * ENNReal.ofReal (2 * h) ≤
      volume (S ∩ Set.Icc (t₀ - h) (t₀ + h)) := by
    rw [← hcb, ← hvol_cb]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hne_zero) (Or.inl hne_top)).mp hlt |>.le
  have hsub : S ∩ Set.Icc (t₀ - h) (t₀ + h) ⊆
      (S ∩ Set.Icc (t₀ - h) (t₀ - h / 2)) ∪ Set.Ioc (t₀ - h / 2) (t₀ + h) :=
    fun x ⟨hxS, h1, h2⟩ ↦ by
      by_cases hx : x ≤ t₀ - h / 2
      · exact Or.inl ⟨hxS, h1, hx⟩
      · exact Or.inr ⟨not_le.mp hx, h2⟩
  have hle_sum : ENNReal.ofReal (h / 4) + ENNReal.ofReal (3 / 2 * h) ≤
      volume (S ∩ Set.Icc (t₀ - h) (t₀ - h / 2)) + ENNReal.ofReal (3 / 2 * h) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show h / 4 + 3 / 2 * h = 7 / 8 * (2 * h) by ring,
      ENNReal.ofReal_mul (by norm_num)]
    refine hmul.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
    refine add_le_add le_rfl ?_
    rw [Real.volume_Ioc]; exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle_sum

/-! ### 2. Joint Borel Measurability `(M4)` and Time-Slice Measurability `(M5)` -/

private theorem continuous_goodSetJoint_shellNormSq {d : ℕ} {σ s : ℝ} (hsσ : s ≤ σ)
    (lam s₀ : ℝ) (j : ℕ) :
    Continuous (fun p : ℝ × Hdot d σ ↦
      Real.exp (lam * (s₀ + p.1) * (j : ℝ)) * ‖projShell j (Hdot.embed hsσ p.2)‖ ^ 2) :=
  (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_const.add continuous_fst)).mul continuous_const)).mul
    (((projShell j).continuous.comp ((Hdot.embed hsσ).continuous.comp continuous_snd)).norm.pow 2)

private theorem continuous_goodSetJoint_derivAbs {d : ℕ} {σ s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam s₀ : ℝ) (j : ℕ) :
    Continuous (fun p : ℝ × Hdot d σ ↦
      Real.exp (lam * (s₀ + p.1) * (j : ℝ)) *
        |lam * (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) p.2)‖ ^ 2 -
          2 * ‖projShell j (Hdot.embed hsσ p.2)‖ ^ 2 +
          2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) p.2),
            nseB hs (Hdot.embed (by linarith : s ≤ σ) p.2) (Hdot.embed hsσ p.2)⟫_ℝ|) := by
  have hp : Continuous (fun p : ℝ × Hdot d σ ↦
      projShell j (Hdot.embed (by linarith : s ≤ σ) p.2)) :=
    (projShell j).continuous.comp
      ((Hdot.embed (by linarith : s ≤ σ)).continuous.comp continuous_snd)
  have hp1 : Continuous (fun p : ℝ × Hdot d σ ↦ projShell j (Hdot.embed hsσ p.2)) :=
    (projShell j).continuous.comp ((Hdot.embed hsσ).continuous.comp continuous_snd)
  have hb : Continuous (fun p : ℝ × Hdot d σ ↦
      nseB hs (Hdot.embed (by linarith : s ≤ σ) p.2) (Hdot.embed hsσ p.2)) :=
    (continuous_nseB_on_sigma hs hsσ).comp continuous_snd
  have hexp : Continuous (fun p : ℝ × Hdot d σ ↦ Real.exp (lam * (s₀ + p.1) * (j : ℝ))) :=
    Real.continuous_exp.comp
      ((continuous_const.mul (continuous_const.add continuous_fst)).mul continuous_const)
  exact hexp.mul (continuous_abs.comp (((continuous_const.mul (hp.norm.pow 2)).sub
    (continuous_const.mul (hp1.norm.pow 2))).add (continuous_const.mul (hp.inner hb))))

private theorem continuous_goodSetJoint_nseBSq {d : ℕ} {σ s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam s₀ : ℝ) (j : ℕ) :
    Continuous (fun p : ℝ × Hdot d σ ↦
      Real.exp (lam * (s₀ + p.1) * (j : ℝ)) *
        ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) p.2)
          (Hdot.embed hsσ p.2))‖ ^ 2) :=
  (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_const.add continuous_fst)).mul continuous_const)).mul
    (((projShell j).continuous.comp
      ((continuous_nseB_on_sigma hs hsσ).comp continuous_snd)).norm.pow 2)

/-- Joint $(t, v)$-Borel measurability of $v \in \mathscr{G}_{s_0 + t; \vec M, k_0}$. -/
theorem measurableSet_goodSetMk0Joint (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ) (M₀ M₁ k₀ : ℕ) :
    MeasurableSet {p : ℝ × Hdot d σ |
      p.2 ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1) M₀ M₁ k₀} := by
  have h1 (j : ℕ) : MeasurableSet {p : ℝ × Hdot d σ |
      p.2 ∈ goodSet1 d σ s hs hsσ lam η₀ η₁ (s₀ + p.1) M₀ M₁ j} := by
    have heq1 : {p : ℝ × Hdot d σ |
        p.2 ∈ goodSet1 d σ s hs hsσ lam η₀ η₁ (s₀ + p.1) M₀ M₁ j} =
        {p : ℝ × Hdot d σ |
          Real.exp (lam * (s₀ + p.1) * (j : ℝ)) *
            ‖projShell j (Hdot.embed (by linarith : s ≤ σ) p.2)‖ ^ 2 ≤
          (M₀ : ℝ) ^ 2 * (freqShell d j).card *
            Real.exp ((lam - 2 + η₀) * (s₀ + p.1) * (j : ℝ))} ∩
        {p : ℝ × Hdot d σ |
          Real.exp (lam * (s₀ + p.1) * (j : ℝ)) *
            |lam * (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) p.2)‖ ^ 2 -
              2 * ‖projShell j (Hdot.embed hsσ p.2)‖ ^ 2 +
              2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) p.2),
                nseB hs (Hdot.embed (by linarith : s ≤ σ) p.2) (Hdot.embed hsσ p.2)⟫_ℝ| ≤
          (M₁ : ℝ) ^ 2 * (freqShell d j).card *
            Real.exp ((lam - 3 / 2 + η₁) * (s₀ + p.1) * (j : ℝ))} := by
      ext p; simp only [Set.mem_ofPred_eq, mem_goodSet1_iff, Set.mem_inter_iff]
    rw [heq1]
    exact (isClosed_le (continuous_goodSetJoint_shellNormSq (by linarith : s ≤ σ) lam s₀ j)
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.add continuous_fst)).mul
          continuous_const)))).measurableSet.inter
      (isClosed_le (continuous_goodSetJoint_derivAbs hs hsσ lam s₀ j)
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_const.add continuous_fst)).mul
            continuous_const)))).measurableSet
  have h2 (j : ℕ) : MeasurableSet {p : ℝ × Hdot d σ |
      p.2 ∈ goodSet2 d σ s hs hsσ lam η₂ (s₀ + p.1) j} := by
    have heq2 : {p : ℝ × Hdot d σ | p.2 ∈ goodSet2 d σ s hs hsσ lam η₂ (s₀ + p.1) j} =
        {p : ℝ × Hdot d σ |
          (freqShell d j).card * Real.exp ((lam - 1 - η₂) * (s₀ + p.1) * (j : ℝ)) ≤
            Real.exp (lam * (s₀ + p.1) * (j : ℝ)) *
              ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) p.2)
                (Hdot.embed hsσ p.2))‖ ^ 2} := by
      ext p; simp only [Set.mem_ofPred_eq, mem_goodSet2_iff]
    rw [heq2]
    exact (isClosed_le (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_const.add continuous_fst)).mul continuous_const)))
      (continuous_goodSetJoint_nseBSq hs hsσ lam s₀ j)).measurableSet
  have heq : {p : ℝ × Hdot d σ |
      p.2 ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1) M₀ M₁ k₀} =
      (⋂ (j : ℕ) (_ : 1 ≤ j),
        {p : ℝ × Hdot d σ | p.2 ∈ goodSet1 d σ s hs hsσ lam η₀ η₁ (s₀ + p.1) M₀ M₁ j}) ∩
      (⋂ (k : ℕ) (_ : k₀ ≤ k),
        {p : ℝ × Hdot d σ |
          p.2 ∈ goodSet2 d σ s hs hsσ lam η₂ (s₀ + p.1) (goodShellSeq d hd k)}) := by
    ext p; simp [mem_goodSetMk0_iff]
  rw [heq]
  exact (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ h1 j).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ h2 (goodShellSeq d hd k))

/-- Joint $(t, v)$-Borel measurability of $v \in \mathscr{G}_{s_0 + t}$. -/
theorem measurableSet_goodSetJoint (d : ℕ) (hd : 2 ≤ d) (σ s : ℝ) (hs : (d : ℝ) / 2 < s)
    (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ) :
    MeasurableSet {p : ℝ × Hdot d σ |
      p.2 ∈ goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1)} := by
  have heq : {p : ℝ × Hdot d σ | p.2 ∈ goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1)} =
      ⋃ (M₀ : ℕ) (_ : 1 ≤ M₀) (M₁ : ℕ) (k₀ : ℕ) (_ : 1 ≤ k₀),
        {p : ℝ × Hdot d σ |
          p.2 ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1) M₀ M₁ k₀} := by
    ext ⟨t, v⟩
    simp only [Set.mem_ofPred_eq, goodSet_eq_iUnion_goodSetMk0, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact MeasurableSet.iUnion fun M₀ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun M₁ ↦ MeasurableSet.iUnion fun k₀ ↦
      MeasurableSet.iUnion fun _ ↦
        measurableSet_goodSetMk0Joint d hd σ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀

/-- Joint flow-pullback event $E_{s_0; \vec M, k_0}$ in $(0, \infty) \times \dot{H}^\sigma$. -/
def goodEventMk0Hdot (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ)
    (M₀ M₁ k₀ : ℕ) : Set (ℝ × Hdot d σ) :=
  {p | 0 < p.1 ∧ p.2 ∈ WPSet d σ hσ p.1 ∧
    nseFlow d σ hσ p.1 p.2 ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1) M₀ M₁ k₀}

/-- Joint flow-pullback event $E_{s_0}$ in $(0, \infty) \times \dot{H}^\sigma$. -/
def goodEventHdot (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ) :
    Set (ℝ × Hdot d σ) :=
  {p | 0 < p.1 ∧ p.2 ∈ WPSet d σ hσ p.1 ∧
    nseFlow d σ hσ p.1 p.2 ∈ goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1)}

theorem goodEventMk0Hdot_def (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ)
    (M₀ M₁ k₀ : ℕ) :
    goodEventMk0Hdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀ =
      {p | 0 < p.1 ∧ p.2 ∈ WPSet d σ hσ p.1 ∧
        nseFlow d σ hσ p.1 p.2 ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1) M₀ M₁ k₀} := by
  rw [goodEventMk0Hdot]

theorem goodEventHdot_def (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ) :
    goodEventHdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ =
      {p | 0 < p.1 ∧ p.2 ∈ WPSet d σ hσ p.1 ∧
        nseFlow d σ hσ p.1 p.2 ∈ goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1)} := by
  rw [goodEventHdot]

/-- Joint flow-pullback event $E_{s_0; \vec M, k_0}$ in $(0, \infty) \times \mathscr{D}'$. -/
def goodEventMk0Dist (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ)
    (M₀ M₁ k₀ : ℕ) : Set (ℝ × PeriodicVecDist d) :=
  {p | 0 < p.1 ∧ p.2 ∈ WPSetDist d σ hσ p.1 ∧
    Hdot.toDist (nseFlow d σ hσ p.1 (toHdotOrZero d σ p.2)) ∈
      goodSetMk0Dist d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + p.1) M₀ M₁ k₀}

theorem measurableSet_goodEventMk0Hdot (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ)
    (M₀ M₁ k₀ : ℕ) :
    MeasurableSet (goodEventMk0Hdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀) := by
  have heq : goodEventMk0Hdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀ =
      {p : ℝ × Hdot d σ | 0 < p.1 ∧ p.2 ∈ WPSet d σ hσ p.1} ∩
        ((fun p : ℝ × Hdot d σ ↦ (p.1, nseFlow d σ hσ p.1 p.2)) ⁻¹'
          {q : ℝ × Hdot d σ |
            q.2 ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + q.1) M₀ M₁ k₀}) := by
    ext ⟨t, u⟩; simp [goodEventMk0Hdot, and_assoc]
  rw [heq]
  exact (measurableSet_joint_WPSet hσ).inter
    ((measurableSet_goodSetMk0Joint d hd σ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀).preimage
      (measurable_fst.prodMk (measurable_joint_nseFlow hσ)))

theorem measurableSet_goodEventHdot (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ) :
    MeasurableSet (goodEventHdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀) := by
  have heq : goodEventHdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ =
      {p : ℝ × Hdot d σ | 0 < p.1 ∧ p.2 ∈ WPSet d σ hσ p.1} ∩
        ((fun p : ℝ × Hdot d σ ↦ (p.1, nseFlow d σ hσ p.1 p.2)) ⁻¹'
          {q : ℝ × Hdot d σ |
            q.2 ∈ goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + q.1)}) := by
    ext ⟨t, u⟩; simp [goodEventHdot, and_assoc]
  rw [heq]
  exact (measurableSet_joint_WPSet hσ).inter
    ((measurableSet_goodSetJoint d hd σ s hs hsσ lam η₀ η₁ η₂ s₀).preimage
      (measurable_fst.prodMk (measurable_joint_nseFlow hσ)))

/-- Property `(M4)`: $E_{s_0; \vec M, k_0}$ is measurable with respect to
$\mathcal{B}(\mathbb{R}) \otimes \mathcal{B}(\mathscr{D}')$. -/
theorem measurableSet_goodEventMk0Dist (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ)
    (M₀ M₁ k₀ : ℕ) :
    MeasurableSet (goodEventMk0Dist d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀) := by
  have heq : goodEventMk0Dist d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀ =
      {p : ℝ × PeriodicVecDist d | 0 < p.1 ∧ p.2 ∈ WPSetDist d σ hσ p.1} ∩
        ((fun p : ℝ × PeriodicVecDist d ↦
            (p.1, nseFlow d σ hσ p.1 (toHdotOrZero d σ p.2))) ⁻¹'
          {q : ℝ × Hdot d σ |
            q.2 ∈ goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + q.1) M₀ M₁ k₀}) := by
    ext ⟨t, T⟩
    simp only [goodEventMk0Dist, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      toDist_mem_goodSetMk0Dist_iff, and_assoc]
  rw [heq]
  exact (measurableSet_joint_WPSetDist hσ).inter
    ((measurableSet_goodSetMk0Joint d hd σ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀).preimage
      (measurable_fst.prodMk (measurable_joint_nseFlowDist hσ)))

/-- Property `(M5)`, parameterized version:
$t \mapsto \nu_t(\mathscr{G}_{s_0 + t; \vec M, k_0})$ is Borel measurable on $\mathbb{R}$. -/
theorem measurable_flowMeasure_goodSetMk0 {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ)
    (M₀ M₁ k₀ : ℕ) (ν₀ : Measure (Hdot d σ)) [IsFiniteMeasure ν₀] :
    Measurable (fun t : ℝ ↦
      ((ν₀.restrict (WPSet d σ hσ t)).map (nseFlow d σ hσ t))
        (goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀)) := by
  let E := goodEventMk0Hdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀
  let c₀ : ℝ≥0∞ := ((ν₀.restrict (WPSet d σ hσ 0)).map (nseFlow d σ hσ 0))
    (goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + 0) M₀ M₁ k₀)
  have heq : (fun t : ℝ ↦ ((ν₀.restrict (WPSet d σ hσ t)).map (nseFlow d σ hσ t))
        (goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀)) =
      fun t : ℝ ↦ if 0 < t then ν₀ (Prod.mk t ⁻¹' E) else if t = 0 then c₀ else 0 := by
    funext t
    rcases lt_trichotomy 0 t with ht | rfl | ht
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h,
        Measure.map_apply (measurable_nseFlow hσ t)
          (measurableSet_goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀),
        Measure.restrict_apply (measurable_nseFlow hσ t
          (measurableSet_goodSetMk0 d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t) M₀ M₁ k₀))]
      congr 1; ext u₀; simp [E, goodEventMk0Hdot, ht, and_comm]
    · simp [c₀]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne, WPSet_of_neg ht, Measure.restrict_empty,
        Measure.map_zero]
      rfl
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    (measurable_measure_prodMk_left_finite
      (measurableSet_goodEventMk0Hdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀ M₀ M₁ k₀))
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)

/-- Property `(M5)`, full-event version:
$t \mapsto \nu_t(\mathscr{G}_{s_0 + t})$ is Borel measurable on $\mathbb{R}$. -/
theorem measurable_flowMeasure_goodSet {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (s : ℝ) (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (lam η₀ η₁ η₂ s₀ : ℝ)
    (ν₀ : Measure (Hdot d σ)) [IsFiniteMeasure ν₀] :
    Measurable (fun t : ℝ ↦
      ((ν₀.restrict (WPSet d σ hσ t)).map (nseFlow d σ hσ t))
        (goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t))) := by
  let E := goodEventHdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀
  let c₀ : ℝ≥0∞ := ((ν₀.restrict (WPSet d σ hσ 0)).map (nseFlow d σ hσ 0))
    (goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + 0))
  have heq : (fun t : ℝ ↦ ((ν₀.restrict (WPSet d σ hσ t)).map (nseFlow d σ hσ t))
        (goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t))) =
      fun t : ℝ ↦ if 0 < t then ν₀ (Prod.mk t ⁻¹' E) else if t = 0 then c₀ else 0 := by
    funext t
    rcases lt_trichotomy 0 t with ht | rfl | ht
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h,
        Measure.map_apply (measurable_nseFlow hσ t)
          (measurableSet_goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t)),
        Measure.restrict_apply (measurable_nseFlow hσ t
          (measurableSet_goodSet d hd σ s hs hsσ lam η₀ η₁ η₂ (s₀ + t)))]
      congr 1; ext u₀; simp [E, goodEventHdot, ht, and_comm]
    · simp [c₀]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne, WPSet_of_neg ht, Measure.restrict_empty,
        Measure.map_zero]
      rfl
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    (measurable_measure_prodMk_left_finite
      (measurableSet_goodEventHdot d hd σ hσ s hs hsσ lam η₀ η₁ η₂ s₀))
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)

end Papers.arxiv_2610_23591
