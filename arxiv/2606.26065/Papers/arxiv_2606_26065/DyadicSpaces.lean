module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.TimeChaining
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Dyadic Sobolev--Besov Sequence Spaces and Finite-Shell Volterra Operators

Formalizes the Banach source space `DyadicSourceSpace d T σ` (`\mathbb{X}_T^\sigma`,
`\eqref{eq:Xspace}`), the Banach target space `DyadicTargetSpace d T β ζ`
(`\mathbb{Y}_T^{\beta,\zeta}`, `\eqref{eq:Yspace}`), continuous-time Volterra block integrals,
`finiteShellVolterraCLM` (`\eqref{eq:assembled}`), and the `L^p` (`2 ≤ p`) Minkowski estimate
used in Theorem `thm:Lp-assembly`.

## Main declarations

* `Papers.arxiv_2606_26065.DyadicSourceSpace`: Banach space `\mathbb{X}_T^\sigma`.
* `Papers.arxiv_2606_26065.DyadicTargetSpace`: Banach space `\mathbb{Y}_T^{\beta,\zeta}` and
  `mkOfFiniteSupport`.
* `Papers.arxiv_2606_26065.volterraKernelIntegral`,
  `Papers.arxiv_2606_26065.finiteShellVolterraCLM`,
  `Papers.arxiv_2606_26065.opNorm_finiteShellVolterraCLM_le`: Volterra block integrals and
  finite-shell operators from `\mathbb{X}_T^\sigma` to `\mathbb{Y}_T^{\beta,\zeta}`.
* `Papers.arxiv_2606_26065.eLpNorm_sqrt_finset_sum_sq_le`: `L^p` (`2 ≤ p`) Minkowski bound.

Source: Section 3.2 (`zgq123456.tex`, `arXiv:2606.26065`). Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26065

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set

/-! ### 1. Shared `ℓ²` and Interval-Extension Helpers -/

private lemma lp_two_enorm_eq {α E : Type*} [NormedAddCommGroup E]
    (x : lp (fun _ : α ↦ E) 2) :
    (∑' i : α, ‖x i‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = ‖x‖ₑ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm : (∑' i : α, ‖x i‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = ‖x‖ := by
    simpa using (lp.norm_eq_tsum_rpow hp x).symm
  have hs : Summable fun i : α ↦ ‖x i‖ ^ (2 : ℝ) := by
    simpa using (lp.memℓp x).summable hp
  calc (∑' i : α, ‖x i‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
      = (∑' i : α, ENNReal.ofReal (‖x i‖ ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
          congr 1; exact tsum_congr fun i ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    _ = (ENNReal.ofReal (∑' i : α, ‖x i‖ ^ (2 : ℝ))) ^ ((1 : ℝ) / 2) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
    _ = ENNReal.ofReal ((∑' i : α, ‖x i‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by norm_num)]
    _ = ‖x‖ₑ := by rw [hnorm, ofReal_norm]

private lemma continuous_lp_eval {α E : Type*} [NormedAddCommGroup E] (i : α) :
    Continuous (fun x : lp (fun _ : α ↦ E) 2 ↦ x i) :=
  (lp.lipschitzWith_one_eval 2 i).continuous

private lemma enorm_continuousMap_smul_le {d : ℕ} {T : ℝ} (c : ℝ)
    (s : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    ‖c • s‖ₑ ≤ ‖c‖ₑ * ‖s‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_)
  change ‖c • s t‖ ≤ ‖c‖ * ‖s‖
  rw [lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0) (s t)]
  exact mul_le_mul_of_nonneg_left (s.norm_coe_le_norm t) (norm_nonneg _)

private lemma tendsto_eval_lp_of_tendsto {d : ℕ} {T : ℝ}
    {s : ℕ → C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)}
    {s_lim : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)}
    (hs : Tendsto s atTop (𝓝 s_lim)) (t : ↥(Icc (0 : ℝ) T)) (j : ℕ) :
    Tendsto (fun m ↦ s m t j) atTop (𝓝 (s_lim t j)) :=
  (continuous_lp_eval j).continuousAt.tendsto.comp
    (Metric.tendsto_atTop.mpr fun δ hδ ↦ (Metric.tendsto_atTop.mp hs δ hδ).imp
      fun _ hN m hm ↦ (ContinuousMap.dist_apply_le_dist t).trans_lt (hN m hm))

private lemma measurable_iccc_extend {T : ℝ} {g : ↥(Icc (0 : ℝ) T) → ℝ≥0∞}
    (hg : Continuous g) :
    Measurable (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) T then g ⟨t, ht⟩ else 0) := by
  by_cases hT : 0 ≤ T
  · have heq : (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) T then g ⟨t, ht⟩ else 0) =
        (Icc (0 : ℝ) T).indicator (fun t ↦ g (Set.projIcc 0 T hT t)) := by
      ext t; by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht, Set.projIcc_of_mem]
    rw [heq]; exact (hg.measurable.comp continuous_projIcc.measurable).indicator measurableSet_Icc
  · simp [Set.Icc_eq_empty hT]

private lemma sum_attach_filter {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → β) :
    (∑ x ∈ s.attach.filter (fun x ↦ p x.1), f x.1) = ∑ x ∈ s with p x, f x := by
  rw [Finset.sum_filter, Finset.sum_attach s (fun a ↦ if p a then f a else 0),
    ← Finset.sum_filter]

private lemma toReal_add_le_of_enorm_le {a b c : ℝ≥0∞} (hb : b < ⊤) (hc : c < ⊤)
    (hle : a ≤ b + c) : a.toReal ≤ b.toReal + c.toReal :=
  (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hb, hc⟩).ne hle).trans_eq
    (ENNReal.toReal_add hb.ne hc.ne)

private lemma toReal_smul_le_of_enorm_le {c : ℝ} {a b : ℝ≥0∞} (hb : b < ⊤)
    (hle : a ≤ ‖c‖ₑ * b) : a.toReal ≤ ‖c‖ * b.toReal := by
  rw [← ENNReal.toReal_ofReal (norm_nonneg c), ofReal_norm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top eNorm_lt_top hb).ne hle

/-! ### 2. Banach Source Space `DyadicSourceSpace d T σ` (`\mathbb{X}_T^\sigma`) -/

/-- Source dyadic Sobolev--Besov space
`\mathbb{X}_T^\sigma = C_T L^2 \cap L_T^\infty B^\sigma_{2,\infty}` (`\eqref{eq:Xspace}`). -/
@[ext]
structure DyadicSourceSpace (d : ℕ) (T σ : ℝ) where
  /-- Continuous path `t ↦ (w_Q(t))_{Q ∈ 𝔻} ∈ ℓ²(ℕ; L²(ℝ^d))` on `[0, T]`. -/
  seq : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)
  /-- Finiteness of `sup_Q Q^σ sup_{t ∈ [0, T]} ‖w_Q(t)‖_{L²}`. -/
  besovFin :
    (⨆ jQ : ℕ, ENNReal.ofReal ((dyadicScale jQ) ^ σ) *
      ⨆ t : ↥(Icc (0 : ℝ) T), ‖seq t jQ‖ₑ) < ⊤

namespace DyadicSourceSpace

/-- Sequence coercion `w_Q(t) : ℕ → ℝ → L2Freq d` extended by `0` outside `[0, T]`. -/
def toSeq {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) (jQ : ℕ) (t : ℝ) : L2Freq d :=
  if ht : t ∈ Icc (0 : ℝ) T then w.seq ⟨t, ht⟩ jQ else 0

lemma toSeq_def {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) :
    w.toSeq = fun jQ t ↦ if ht : t ∈ Icc (0 : ℝ) T then w.seq ⟨t, ht⟩ jQ else 0 := by
  unfold toSeq; rfl

@[grind =]
lemma toSeq_apply {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) (jQ : ℕ) (t : ℝ) :
    w.toSeq jQ t = if ht : t ∈ Icc (0 : ℝ) T then w.seq ⟨t, ht⟩ jQ else 0 := by
  unfold toSeq; rfl

@[simp]
lemma toSeq_of_mem {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) {jQ : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : w.toSeq jQ t = w.seq ⟨t, ht⟩ jQ := by unfold toSeq; simp [ht]

@[simp]
lemma toSeq_of_not_mem {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) {jQ : ℕ} {t : ℝ}
    (ht : t ∉ Icc (0 : ℝ) T) : w.toSeq jQ t = 0 := by unfold toSeq; simp [ht]

/-- Besov supremum component of the `DyadicSourceSpace` norm in `ℝ≥0∞`. -/
def besovENorm {d : ℕ} (T σ : ℝ)
    (s : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) : ℝ≥0∞ :=
  ⨆ jQ : ℕ, ENNReal.ofReal ((dyadicScale jQ) ^ σ) * ⨆ t : ↥(Icc (0 : ℝ) T), ‖s t jQ‖ₑ

lemma besovENorm_def {d : ℕ} (T σ : ℝ)
    (s : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    besovENorm T σ s = ⨆ jQ : ℕ, ENNReal.ofReal ((dyadicScale jQ) ^ σ) *
      ⨆ t : ↥(Icc (0 : ℝ) T), ‖s t jQ‖ₑ := by unfold besovENorm; rfl

lemma besovENorm_zero {d : ℕ} (T σ : ℝ) : besovENorm (d := d) T σ 0 = 0 := by simp [besovENorm]

lemma besovENorm_neg {d : ℕ} (T σ : ℝ)
    (s : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    besovENorm T σ (-s) = besovENorm T σ s := by simp [besovENorm]

lemma besovENorm_add_le {d : ℕ} (T σ : ℝ)
    (s₁ s₂ : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    besovENorm T σ (s₁ + s₂) ≤ besovENorm T σ s₁ + besovENorm T σ s₂ := by
  refine iSup_le fun jQ ↦ ?_
  have hsup : (⨆ t : ↥(Icc (0 : ℝ) T), ‖(s₁ + s₂) t jQ‖ₑ) ≤
      (⨆ t : ↥(Icc (0 : ℝ) T), ‖s₁ t jQ‖ₑ) + ⨆ t : ↥(Icc (0 : ℝ) T), ‖s₂ t jQ‖ₑ :=
    iSup_le fun t ↦ (eNorm_add_le _ _).trans
      (add_le_add (le_iSup (fun u ↦ ‖s₁ u jQ‖ₑ) t) (le_iSup (fun u ↦ ‖s₂ u jQ‖ₑ) t))
  refine (mul_le_mul_of_nonneg_left hsup bot_le).trans ((mul_add _ _ _).trans_le ?_)
  exact add_le_add
    (le_iSup (fun j ↦ ENNReal.ofReal ((dyadicScale j) ^ σ) * ⨆ t, ‖s₁ t j‖ₑ) jQ)
    (le_iSup (fun j ↦ ENNReal.ofReal ((dyadicScale j) ^ σ) * ⨆ t, ‖s₂ t j‖ₑ) jQ)

lemma besovENorm_smul {d : ℕ} (T σ : ℝ) (c : ℝ)
    (s : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    besovENorm T σ (c • s) = ‖c‖ₑ * besovENorm T σ s := by
  rw [besovENorm_def, besovENorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun jQ ↦ ?_
  simp_rw [ContinuousMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, eNorm_smul,
    ← ENNReal.mul_iSup, mul_left_comm]

instance instZero {d : ℕ} {T σ : ℝ} : Zero (DyadicSourceSpace d T σ) :=
  ⟨⟨0, by rw [← besovENorm_def]; exact (besovENorm_zero T σ).trans_lt ENNReal.zero_lt_top⟩⟩

instance instAdd {d : ℕ} {T σ : ℝ} : Add (DyadicSourceSpace d T σ) :=
  ⟨fun w₁ w₂ ↦ ⟨w₁.seq + w₂.seq, by
    rw [← besovENorm_def]
    exact (besovENorm_add_le T σ _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨w₁.besovFin, w₂.besovFin⟩)⟩⟩

instance instNeg {d : ℕ} {T σ : ℝ} : Neg (DyadicSourceSpace d T σ) :=
  ⟨fun w ↦ ⟨-w.seq, by rw [← besovENorm_def, besovENorm_neg, besovENorm_def]; exact w.besovFin⟩⟩

instance instSub {d : ℕ} {T σ : ℝ} : Sub (DyadicSourceSpace d T σ) :=
  ⟨fun w₁ w₂ ↦ ⟨w₁.seq - w₂.seq, by
    rw [← besovENorm_def, sub_eq_add_neg]
    refine (besovENorm_add_le T σ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨w₁.besovFin, ?_⟩)
    rw [besovENorm_neg, besovENorm_def]; exact w₂.besovFin⟩⟩

instance instSMulReal {d : ℕ} {T σ : ℝ} : SMul ℝ (DyadicSourceSpace d T σ) :=
  ⟨fun c w ↦ ⟨c • w.seq, by
    rw [← besovENorm_def, besovENorm_smul, besovENorm_def]
    exact ENNReal.mul_lt_top eNorm_lt_top w.besovFin⟩⟩

@[simp] lemma seq_zero {d : ℕ} {T σ : ℝ} : (0 : DyadicSourceSpace d T σ).seq = 0 := rfl
@[simp] lemma seq_add {d : ℕ} {T σ : ℝ} (w₁ w₂ : DyadicSourceSpace d T σ) :
    (w₁ + w₂).seq = w₁.seq + w₂.seq := rfl
@[simp] lemma seq_neg {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) : (-w).seq = -w.seq := rfl
@[simp] lemma seq_sub {d : ℕ} {T σ : ℝ} (w₁ w₂ : DyadicSourceSpace d T σ) :
    (w₁ - w₂).seq = w₁.seq - w₂.seq := rfl
@[simp] lemma seq_smul {d : ℕ} {T σ : ℝ} (c : ℝ) (w : DyadicSourceSpace d T σ) :
    (c • w).seq = c • w.seq := rfl

/-- Canonical decomposition of `dyadicSourceENorm T σ w.toSeq` into `‖w.seq‖ₑ` and
`besovENorm T σ w.seq`. -/
theorem dyadicSourceENorm_eq {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) :
    dyadicSourceENorm T σ w.toSeq = ‖w.seq‖ₑ + besovENorm T σ w.seq := by
  rw [dyadicSourceENorm_def]; congr 1
  · rw [ContinuousMap.eNorm_eq_iSup_eNorm]
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup_le fun t ↦ le_iSup₂_of_le t.1 t.2 ?_)
    · simp_rw [w.toSeq_of_mem ht, lp_two_enorm_eq]
      exact le_iSup (fun s : ↥(Icc (0 : ℝ) T) ↦ ‖w.seq s‖ₑ) ⟨t, ht⟩
    · simp_rw [w.toSeq_of_mem t.2, lp_two_enorm_eq]; rfl
  · rw [besovENorm_def]; refine iSup_congr fun jQ ↦ ?_; congr 1
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup_le fun t ↦ le_iSup₂_of_le t.1 t.2 ?_)
    · rw [w.toSeq_of_mem ht]; exact le_iSup (fun s : ↥(Icc (0 : ℝ) T) ↦ ‖w.seq s jQ‖ₑ) ⟨t, ht⟩
    · rw [w.toSeq_of_mem t.2]

theorem dyadicSourceENorm_lt_top {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) :
    dyadicSourceENorm T σ w.toSeq < ⊤ := by
  rw [dyadicSourceENorm_eq]; exact ENNReal.add_lt_top.mpr ⟨eNorm_lt_top, w.besovFin⟩

instance instNormedAddCommGroup {d : ℕ} {T σ : ℝ} :
    NormedAddCommGroup (DyadicSourceSpace d T σ) where
  add := (· + ·); zero := 0; neg := (-·); sub := (· - ·); nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext1; simp [add_assoc]
  zero_add _ := by ext1; simp
  add_zero _ := by ext1; simp
  neg_add_cancel _ := by ext1; simp
  add_comm _ _ := by ext1; simp [add_comm]
  sub_eq_add_neg _ _ := by ext1; simp [sub_eq_add_neg]
  norm w := (dyadicSourceENorm T σ w.toSeq).toReal
  dist x y := (dyadicSourceENorm T σ (-x + y).toSeq).toReal
  dist_eq _ _ := rfl
  dist_self x := by
    have h0 : (-x + x).seq = 0 := by simp [neg_add_cancel]
    simp [dyadicSourceENorm_eq, h0, besovENorm_zero]
  dist_comm x y := by
    have hneg : -x.seq + y.seq = -(-y.seq + x.seq) := by abel
    simp only [dyadicSourceENorm_eq, seq_add, seq_neg, hneg, eNorm_neg, besovENorm_neg]
  dist_triangle x y z := by
    have hsum : (-x + z).seq = (-x + y).seq + (-y + z).seq := by
      simp [add_assoc, add_neg_cancel_left]
    have hle : dyadicSourceENorm T σ (-x + z).toSeq ≤
        dyadicSourceENorm T σ (-x + y).toSeq + dyadicSourceENorm T σ (-y + z).toSeq := by
      simp only [dyadicSourceENorm_eq, hsum]
      exact (add_le_add (eNorm_add_le _ _) (besovENorm_add_le T σ _ _)).trans_eq
        (add_add_add_comm _ _ _ _)
    exact toReal_add_le_of_enorm_le (-x + y).dyadicSourceENorm_lt_top
      (-y + z).dyadicSourceENorm_lt_top hle
  eq_of_dist_eq_zero {x y} h := by
    have h0 : dyadicSourceENorm T σ (-x + y).toSeq = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (-x + y).dyadicSourceENorm_lt_top.ne
    rw [dyadicSourceENorm_eq, add_eq_zero] at h0
    ext1; exact neg_add_eq_zero.mp (eNorm_eq_zero.mp h0.1)

theorem norm_eq_dyadicSourceENorm_toReal {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) :
    ‖w‖ = (dyadicSourceENorm T σ w.toSeq).toReal := rfl

theorem norm_smul_le_proof {d : ℕ} {T σ : ℝ} (c : ℝ) (w : DyadicSourceSpace d T σ) :
    ‖c • w‖ ≤ ‖c‖ * ‖w‖ := by
  have h3 : dyadicSourceENorm T σ (c • w).toSeq ≤ ‖c‖ₑ * dyadicSourceENorm T σ w.toSeq := by
    rw [dyadicSourceENorm_eq (c • w), dyadicSourceENorm_eq w, mul_add]
    exact add_le_add (by rw [seq_smul]; exact enorm_continuousMap_smul_le c w.seq)
      (by rw [seq_smul, besovENorm_smul])
  exact toReal_smul_le_of_enorm_le w.dyadicSourceENorm_lt_top h3

instance instNormedSpace {d : ℕ} {T σ : ℝ} : NormedSpace ℝ (DyadicSourceSpace d T σ) where
  smul := (· • ·)
  one_smul _ := by ext1; simp
  mul_smul _ _ _ := by ext1; simp [mul_smul]
  smul_zero _ := by ext1; simp
  smul_add _ _ _ := by ext1; simp [smul_add]
  add_smul _ _ _ := by ext1; simp [add_smul]
  zero_smul _ := by ext1; simp
  norm_smul_le := norm_smul_le_proof

@[simp] lemma toSeq_zero {d : ℕ} {T σ : ℝ} (jQ : ℕ) (t : ℝ) :
    (0 : DyadicSourceSpace d T σ).toSeq jQ t = 0 := by simp [toSeq]
@[simp] lemma toSeq_add {d : ℕ} {T σ : ℝ} (w₁ w₂ : DyadicSourceSpace d T σ) (jQ : ℕ) (t : ℝ) :
    (w₁ + w₂).toSeq jQ t = w₁.toSeq jQ t + w₂.toSeq jQ t := by
  by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht]
@[simp] lemma toSeq_neg {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) (jQ : ℕ) (t : ℝ) :
    (-w).toSeq jQ t = -w.toSeq jQ t := by by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht]
@[simp] lemma toSeq_sub {d : ℕ} {T σ : ℝ} (w₁ w₂ : DyadicSourceSpace d T σ) (jQ : ℕ) (t : ℝ) :
    (w₁ - w₂).toSeq jQ t = w₁.toSeq jQ t - w₂.toSeq jQ t := by
  by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht]
@[simp] lemma toSeq_smul {d : ℕ} {T σ : ℝ} (c : ℝ) (w : DyadicSourceSpace d T σ) (jQ : ℕ)
    (t : ℝ) : (c • w).toSeq jQ t = c • w.toSeq jQ t := by
  by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht]

theorem norm_seq_le {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) : ‖w.seq‖ ≤ ‖w‖ := by
  rw [norm_eq_dyadicSourceENorm_toReal, ← ENNReal.toReal_ofReal (norm_nonneg w.seq), ofReal_norm]
  exact ENNReal.toReal_mono w.dyadicSourceENorm_lt_top.ne
    (by rw [dyadicSourceENorm_eq]; exact le_self_add)

theorem dyadicScale_rpow_mul_norm_toSeq_le {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ)
    (jQ : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (dyadicScale jQ) ^ σ * ‖w.toSeq jQ t‖ ≤ ‖w‖ := by
  have h : ENNReal.ofReal ((dyadicScale jQ) ^ σ) * ‖w.toSeq jQ t‖ₑ ≤
      dyadicSourceENorm T σ w.toSeq := by
    rw [dyadicSourceENorm_eq]
    refine le_add_of_le_right (le_iSup_of_le jQ (mul_le_mul_of_nonneg_left ?_ bot_le))
    rw [w.toSeq_of_mem ht]; exact le_iSup (fun s : ↥(Icc (0 : ℝ) T) ↦ ‖w.seq s jQ‖ₑ) ⟨t, ht⟩
  have hr := ENNReal.toReal_mono w.dyadicSourceENorm_lt_top.ne h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (dyadicScale_pos jQ).le _),
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hr

theorem norm_toSeq_le_dyadicScale_neg_mul_norm {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ)
    (jQ : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖w.toSeq jQ t‖ ≤ (dyadicScale jQ) ^ (-σ) * ‖w‖ := by
  have hpos : 0 < (dyadicScale jQ) ^ σ := Real.rpow_pos_of_pos (dyadicScale_pos jQ) σ
  have hle := mul_le_mul_of_nonneg_left (w.dyadicScale_rpow_mul_norm_toSeq_le jQ ht)
    (inv_pos.mpr hpos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul,
    ← Real.rpow_neg (dyadicScale_pos jQ).le] at hle

theorem continuous_toSeq_on {d : ℕ} {T σ : ℝ} (w : DyadicSourceSpace d T σ) (jQ : ℕ) :
    Continuous (fun t : ↥(Icc (0 : ℝ) T) ↦ w.toSeq jQ t.1) := by
  convert (continuous_lp_eval jQ).comp w.seq.continuous using 1
  ext1 t; exact w.toSeq_of_mem t.2

/-- Continuous linear evaluation `w ↦ (t ↦ w_Q(t))` as a map into `C([0, T], L²(ℝ^d))`. -/
def coordCLM {d : ℕ} {T σ : ℝ} (jQ : ℕ) :
    DyadicSourceSpace d T σ →L[ℝ] C(↥(Icc (0 : ℝ) T), L2Freq d) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun t ↦ w.seq t jQ, (continuous_lp_eval jQ).comp w.seq.continuous⟩
      map_add' := fun _ _ ↦ by ext1 t; simp
      map_smul' := fun _ _ ↦ by ext1 t; simp }
    ((dyadicScale jQ) ^ (-σ))
    fun w ↦ (ContinuousMap.norm_le _
      (mul_nonneg (Real.rpow_nonneg (dyadicScale_pos jQ).le _) (norm_nonneg _))).mpr fun t ↦ by
        simpa [w.toSeq_of_mem t.2] using w.norm_toSeq_le_dyadicScale_neg_mul_norm jQ t.2

@[simp]
lemma coordCLM_apply {d : ℕ} {T σ : ℝ} (jQ : ℕ) (w : DyadicSourceSpace d T σ)
    (t : ↥(Icc (0 : ℝ) T)) : coordCLM jQ w t = w.toSeq jQ t.1 := by
  change w.seq t jQ = w.toSeq jQ t.1; rw [w.toSeq_of_mem t.2]

lemma norm_coordCLM_le {d : ℕ} {T σ : ℝ} (jQ : ℕ) (w : DyadicSourceSpace d T σ) :
    ‖coordCLM jQ w‖ ≤ (dyadicScale jQ) ^ (-σ) * ‖w‖ :=
  (ContinuousMap.norm_le _
    (mul_nonneg (Real.rpow_nonneg (dyadicScale_pos jQ).le _) (norm_nonneg _))).mpr fun t ↦ by
      rw [coordCLM_apply]; exact w.norm_toSeq_le_dyadicScale_neg_mul_norm jQ t.2

theorem completeSpace_proof {d : ℕ} {T σ : ℝ} : CompleteSpace (DyadicSourceSpace d T σ) := by
  have : CompleteSpace C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (↥(Icc (0 : ℝ) T)) _).completeSpace
  refine Metric.complete_of_cauchySeq_tendsto fun w hw ↦ ?_
  have hw_seq : CauchySeq (fun n ↦ (w n).seq) := Metric.cauchySeq_iff.mpr fun ε hε ↦
    (Metric.cauchySeq_iff.mp hw ε hε).imp fun N hN m hm n hn ↦ by
      rw [dist_eq_norm, ← seq_sub]
      exact (w m - w n).norm_seq_le.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨s_lim, hs_lim⟩ := cauchySeq_tendsto_of_complete hw_seq
  have h_unif : ∀ {n : ℕ} {ε : ℝ}, (∀ m ≥ n, ‖w n - w m‖ ≤ ε) →
      ∀ jQ (t : ↥(Icc (0 : ℝ) T)), (dyadicScale jQ) ^ σ * ‖(w n).seq t jQ - s_lim t jQ‖ ≤ ε :=
    fun hm jQ t ↦ le_of_tendsto
      (((tendsto_const_nhds.sub (tendsto_eval_lp_of_tendsto hs_lim t jQ)).norm).const_mul _)
      (eventually_atTop.mpr ⟨_, fun m hmn ↦ by
        simpa [toSeq_sub, toSeq_of_mem _ t.2] using
          ((w _ - w m).dyadicScale_rpow_mul_norm_toSeq_le jQ t.2).trans (hm m hmn)⟩)
  have hs_besov : besovENorm T σ s_lim < ⊤ := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw 1 zero_lt_one
    refine lt_of_le_of_lt (iSup_le fun jQ ↦ ?_) (ENNReal.ofReal_lt_top (r := ‖w N‖ + 1))
    rw [ENNReal.mul_iSup]; refine iSup_le fun t ↦ ?_
    have htri := norm_le_norm_add_norm_sub' (s_lim t jQ) ((w N).seq t jQ)
    rw [norm_sub_rev] at htri
    have hr : (dyadicScale jQ) ^ σ * ‖s_lim t jQ‖ ≤ ‖w N‖ + 1 :=
      (mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (dyadicScale_pos jQ).le _)).trans
        ((mul_add _ _ _).le.trans (add_le_add
          (by simpa [toSeq_of_mem _ t.2] using (w N).dyadicScale_rpow_mul_norm_toSeq_le jQ t.2)
          (h_unif (fun m hm ↦ by rw [← dist_eq_norm]; exact (hN N le_rfl m hm).le) jQ t)))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicScale_pos jQ).le _)]
    exact ENNReal.ofReal_le_ofReal hr
  let w_lim : DyadicSourceSpace d T σ := ⟨s_lim, hs_besov⟩
  refine ⟨w_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hw (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hs_lim (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 := le_trans (le_max_left _ _) hn; have hn2 := le_trans (le_max_right _ _) hn
  have h1 : ‖(w n - w_lim).seq‖ₑ ≤ ENNReal.ofReal (ε / 3) := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by
      rw [seq_sub, ← dist_eq_norm]; exact (hN₂ n hn2).le)
  have h2 : besovENorm T σ (w n - w_lim).seq ≤ ENNReal.ofReal (ε / 3) := by
    refine iSup_le fun jQ ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun t ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicScale_pos jQ).le _)]
    exact ENNReal.ofReal_le_ofReal
      (h_unif (fun m hm ↦ by rw [← dist_eq_norm]; exact (hN₁ n hn1 m (hn1.trans hm)).le) jQ t)
  have hnorm := toReal_add_le_of_enorm_le ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    (add_le_add h1 h2)
  rw [ENNReal.toReal_ofReal (by positivity), ← dyadicSourceENorm_eq,
    ← norm_eq_dyadicSourceENorm_toReal] at hnorm
  rw [dist_eq_norm]; linarith

instance instCompleteSpace {d : ℕ} {T σ : ℝ} : CompleteSpace (DyadicSourceSpace d T σ) :=
  completeSpace_proof

end DyadicSourceSpace

/-! ### 3. Banach Target Space `DyadicTargetSpace d T β ζ` (`\mathbb{Y}_T^{\beta,\zeta}`) -/

/-- Target dyadic Sobolev--Besov space
`\mathbb{Y}_T^{\beta,\zeta} = C_T H^\beta \cap L_T^1 B^\zeta_{2,\infty}` (`\eqref{eq:Yspace}`),
parameterized by the `H^\beta`-weighted path `M^\beta u_M(t)`. -/
@[ext]
structure DyadicTargetSpace (d : ℕ) (T β ζ : ℝ) where
  /-- Continuous `H^\beta`-weighted path `t ↦ (2^{jM β} u_M(t))_{M ∈ 𝔻} ∈ ℓ²(ℕ; L²(ℝ^d))`. -/
  weightedSeq : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)
  /-- Finite `L^1((0, T]; B^\zeta_{2,\infty})` Besov integral. -/
  besovFin :
    (∫⁻ t in Ioc (0 : ℝ) T, ⨆ jM : ℕ,
      ENNReal.ofReal ((dyadicScale jM) ^ (ζ - β)) *
        if ht : t ∈ Icc (0 : ℝ) T then ‖weightedSeq ⟨t, ht⟩ jM‖ₑ else 0) < ⊤

namespace DyadicTargetSpace

/-- Sequence coercion `u_M(t) = 2^{-jM β} w_M(t)` on `[0, T]`, extended by `0` outside. -/
def toSeq {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) (jM : ℕ) (t : ℝ) : L2Freq d :=
  if ht : t ∈ Icc (0 : ℝ) T then (dyadicScale jM) ^ (-β) • u.weightedSeq ⟨t, ht⟩ jM else 0

lemma toSeq_def {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) :
    u.toSeq = fun jM t ↦ if ht : t ∈ Icc (0 : ℝ) T then
      (dyadicScale jM) ^ (-β) • u.weightedSeq ⟨t, ht⟩ jM else 0 := by
  unfold toSeq; rfl

@[grind =]
lemma toSeq_apply {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) (jM : ℕ) (t : ℝ) :
    u.toSeq jM t = if ht : t ∈ Icc (0 : ℝ) T then
      (dyadicScale jM) ^ (-β) • u.weightedSeq ⟨t, ht⟩ jM else 0 := by
  unfold toSeq; rfl

@[simp]
lemma toSeq_of_mem {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) {jM : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    u.toSeq jM t = (dyadicScale jM) ^ (-β) • u.weightedSeq ⟨t, ht⟩ jM := by
  unfold toSeq; simp [ht]

@[simp]
lemma toSeq_of_not_mem {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) {jM : ℕ} {t : ℝ}
    (ht : t ∉ Icc (0 : ℝ) T) : u.toSeq jM t = 0 := by unfold toSeq; simp [ht]

/-- Pointwise Besov integrand `sup_M M^{ζ - β} ‖w_M(t)‖_{L²}` extended by `0` outside `[0, T]`. -/
def besovIntegrand {d : ℕ} (T β ζ : ℝ)
    (w : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ jM : ℕ, ENNReal.ofReal ((dyadicScale jM) ^ (ζ - β)) *
    if ht : t ∈ Icc (0 : ℝ) T then ‖w ⟨t, ht⟩ jM‖ₑ else 0

lemma measurable_besovIntegrand {d : ℕ} (T β ζ : ℝ)
    (w : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    Measurable (besovIntegrand T β ζ w) :=
  Measurable.iSup fun jM ↦ measurable_const.mul
    (measurable_iccc_extend (continuous_eNorm.comp ((continuous_lp_eval jM).comp w.continuous)))

/-- Integrated Besov norm component `∫_{(0,T]} besovIntegrand`. -/
def besovENorm {d : ℕ} (T β ζ : ℝ)
    (w : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) T, besovIntegrand T β ζ w t

lemma besovENorm_def {d : ℕ} (T β ζ : ℝ)
    (w : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    besovENorm T β ζ w = ∫⁻ t in Ioc (0 : ℝ) T, ⨆ jM : ℕ,
      ENNReal.ofReal ((dyadicScale jM) ^ (ζ - β)) *
        if ht : t ∈ Icc (0 : ℝ) T then ‖w ⟨t, ht⟩ jM‖ₑ else 0 := by
  unfold besovENorm besovIntegrand; rfl

lemma besovENorm_zero {d : ℕ} (T β ζ : ℝ) : besovENorm (d := d) T β ζ 0 = 0 := by
  simp [besovENorm, besovIntegrand]

lemma besovENorm_neg {d : ℕ} (T β ζ : ℝ)
    (w : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    besovENorm T β ζ (-w) = besovENorm T β ζ w := by
  simp only [besovENorm, besovIntegrand]
  refine lintegral_congr fun t ↦ iSup_congr fun jM ↦ ?_
  by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht]

lemma besovENorm_add_le {d : ℕ} (T β ζ : ℝ)
    (w₁ w₂ : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    besovENorm T β ζ (w₁ + w₂) ≤ besovENorm T β ζ w₁ + besovENorm T β ζ w₂ := by
  have hpt : ∀ t, besovIntegrand T β ζ (w₁ + w₂) t ≤
      besovIntegrand T β ζ w₁ t + besovIntegrand T β ζ w₂ t := fun t ↦ by
    refine iSup_le fun jM ↦ ?_
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · have hle (w : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
          ENNReal.ofReal ((dyadicScale jM) ^ (ζ - β)) * ‖w ⟨t, ht⟩ jM‖ₑ ≤
            besovIntegrand T β ζ w t := by
        simpa [besovIntegrand, ht] using le_iSup (fun j ↦
          ENNReal.ofReal ((dyadicScale j) ^ (ζ - β)) *
            if ht' : t ∈ Icc (0 : ℝ) T then ‖w ⟨t, ht'⟩ j‖ₑ else 0) jM
      simp only [ht, ↓reduceDIte]
      refine (mul_le_mul_of_nonneg_left (eNorm_add_le _ _) bot_le).trans ?_
      rw [mul_add]; exact add_le_add (hle w₁) (hle w₂)
    · simp [ht]
  exact (lintegral_mono hpt).trans (lintegral_add_left (measurable_besovIntegrand T β ζ w₁) _).le

lemma besovENorm_smul {d : ℕ} (T β ζ : ℝ) (c : ℝ)
    (w : C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2)) :
    besovENorm T β ζ (c • w) = ‖c‖ₑ * besovENorm T β ζ w := by
  have hpt : ∀ t, besovIntegrand T β ζ (c • w) t = ‖c‖ₑ * besovIntegrand T β ζ w t := fun t ↦ by
    rw [besovIntegrand, besovIntegrand, ENNReal.mul_iSup]
    refine iSup_congr fun jM ↦ ?_
    by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht, eNorm_smul, mul_left_comm]
  simp only [besovENorm, hpt]; exact lintegral_const_mul _ (measurable_besovIntegrand T β ζ w)

instance instZero {d : ℕ} {T β ζ : ℝ} : Zero (DyadicTargetSpace d T β ζ) :=
  ⟨⟨0, by rw [← besovENorm_def]; exact (besovENorm_zero T β ζ).trans_lt ENNReal.zero_lt_top⟩⟩

instance instAdd {d : ℕ} {T β ζ : ℝ} : Add (DyadicTargetSpace d T β ζ) :=
  ⟨fun u₁ u₂ ↦ ⟨u₁.weightedSeq + u₂.weightedSeq, by
    rw [← besovENorm_def]
    exact (besovENorm_add_le T β ζ _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨u₁.besovFin, u₂.besovFin⟩)⟩⟩

instance instNeg {d : ℕ} {T β ζ : ℝ} : Neg (DyadicTargetSpace d T β ζ) :=
  ⟨fun u ↦ ⟨-u.weightedSeq, by
    rw [← besovENorm_def, besovENorm_neg, besovENorm_def]; exact u.besovFin⟩⟩

instance instSub {d : ℕ} {T β ζ : ℝ} : Sub (DyadicTargetSpace d T β ζ) :=
  ⟨fun u₁ u₂ ↦ ⟨u₁.weightedSeq - u₂.weightedSeq, by
    rw [← besovENorm_def, sub_eq_add_neg]
    refine (besovENorm_add_le T β ζ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨u₁.besovFin, ?_⟩)
    rw [besovENorm_neg, besovENorm_def]; exact u₂.besovFin⟩⟩

instance instSMulReal {d : ℕ} {T β ζ : ℝ} : SMul ℝ (DyadicTargetSpace d T β ζ) :=
  ⟨fun c u ↦ ⟨c • u.weightedSeq, by
    rw [← besovENorm_def, besovENorm_smul, besovENorm_def]
    exact ENNReal.mul_lt_top eNorm_lt_top u.besovFin⟩⟩

@[simp] lemma weightedSeq_zero {d : ℕ} {T β ζ : ℝ} :
    (0 : DyadicTargetSpace d T β ζ).weightedSeq = 0 := rfl
@[simp] lemma weightedSeq_add {d : ℕ} {T β ζ : ℝ} (u₁ u₂ : DyadicTargetSpace d T β ζ) :
    (u₁ + u₂).weightedSeq = u₁.weightedSeq + u₂.weightedSeq := rfl
@[simp] lemma weightedSeq_neg {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) :
    (-u).weightedSeq = -u.weightedSeq := rfl
@[simp] lemma weightedSeq_sub {d : ℕ} {T β ζ : ℝ} (u₁ u₂ : DyadicTargetSpace d T β ζ) :
    (u₁ - u₂).weightedSeq = u₁.weightedSeq - u₂.weightedSeq := rfl
@[simp] lemma weightedSeq_smul {d : ℕ} {T β ζ : ℝ} (c : ℝ) (u : DyadicTargetSpace d T β ζ) :
    (c • u).weightedSeq = c • u.weightedSeq := rfl

/-- Canonical decomposition of `dyadicTargetENorm T β ζ u.toSeq` into `‖u.weightedSeq‖ₑ` and
`besovENorm T β ζ u.weightedSeq`. -/
theorem dyadicTargetENorm_eq {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) :
    dyadicTargetENorm T β ζ u.toSeq = ‖u.weightedSeq‖ₑ + besovENorm T β ζ u.weightedSeq := by
  rw [dyadicTargetENorm_def]; congr 1
  · rw [ContinuousMap.eNorm_eq_iSup_eNorm]
    have hterm : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (jM : ℕ),
        ENNReal.ofReal ((dyadicScale jM) ^ (2 * β)) * ‖u.toSeq jM t‖ₑ ^ (2 : ℝ) =
          ‖u.weightedSeq ⟨t, ht⟩ jM‖ₑ ^ (2 : ℝ) := fun {t} ht jM ↦ by
      have hsc : 0 ≤ (dyadicScale jM) ^ (-β) := Real.rpow_nonneg (dyadicScale_pos jM).le _
      rw [u.toSeq_of_mem ht, eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg hsc,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
        ENNReal.ofReal_rpow_of_nonneg hsc (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicScale_pos jM).le _),
        ← Real.rpow_mul (dyadicScale_pos jM).le, ← Real.rpow_add (dyadicScale_pos jM),
        show 2 * β + -β * 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup_le fun t ↦ le_iSup₂_of_le t.1 t.2 ?_)
    · simp_rw [hterm ht, lp_two_enorm_eq]
      exact le_iSup (fun s : ↥(Icc (0 : ℝ) T) ↦ ‖u.weightedSeq s‖ₑ) ⟨t, ht⟩
    · simp_rw [hterm t.2, lp_two_enorm_eq]; rfl
  · rw [besovENorm_def]; refine lintegral_congr fun t ↦ iSup_congr fun jM ↦ ?_
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · simp only [ht, ↓reduceDIte, u.toSeq_of_mem ht, eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (dyadicScale_pos jM).le _), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicScale_pos jM).le _),
        ← Real.rpow_add (dyadicScale_pos jM), sub_eq_add_neg]
    · simp [ht]

theorem dyadicTargetENorm_lt_top {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) :
    dyadicTargetENorm T β ζ u.toSeq < ⊤ := by
  rw [dyadicTargetENorm_eq]; exact ENNReal.add_lt_top.mpr ⟨eNorm_lt_top, u.besovFin⟩

instance instNormedAddCommGroup {d : ℕ} {T β ζ : ℝ} :
    NormedAddCommGroup (DyadicTargetSpace d T β ζ) where
  add := (· + ·); zero := 0; neg := (-·); sub := (· - ·); nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext1; simp [add_assoc]
  zero_add _ := by ext1; simp
  add_zero _ := by ext1; simp
  neg_add_cancel _ := by ext1; simp
  add_comm _ _ := by ext1; simp [add_comm]
  sub_eq_add_neg _ _ := by ext1; simp [sub_eq_add_neg]
  norm u := (dyadicTargetENorm T β ζ u.toSeq).toReal
  dist x y := (dyadicTargetENorm T β ζ (-x + y).toSeq).toReal
  dist_eq _ _ := rfl
  dist_self x := by
    have h0 : (-x + x).weightedSeq = 0 := by simp [neg_add_cancel]
    simp [dyadicTargetENorm_eq, h0, besovENorm_zero]
  dist_comm x y := by
    have hneg : -x.weightedSeq + y.weightedSeq = -(-y.weightedSeq + x.weightedSeq) := by abel
    simp only [dyadicTargetENorm_eq, weightedSeq_add, weightedSeq_neg, hneg, eNorm_neg,
      besovENorm_neg]
  dist_triangle x y z := by
    have hsum : (-x + z).weightedSeq = (-x + y).weightedSeq + (-y + z).weightedSeq := by
      simp [add_assoc, add_neg_cancel_left]
    have hle : dyadicTargetENorm T β ζ (-x + z).toSeq ≤
        dyadicTargetENorm T β ζ (-x + y).toSeq + dyadicTargetENorm T β ζ (-y + z).toSeq := by
      simp only [dyadicTargetENorm_eq, hsum]
      exact (add_le_add (eNorm_add_le _ _) (besovENorm_add_le T β ζ _ _)).trans_eq
        (add_add_add_comm _ _ _ _)
    exact toReal_add_le_of_enorm_le (-x + y).dyadicTargetENorm_lt_top
      (-y + z).dyadicTargetENorm_lt_top hle
  eq_of_dist_eq_zero {x y} h := by
    have h0 : dyadicTargetENorm T β ζ (-x + y).toSeq = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (-x + y).dyadicTargetENorm_lt_top.ne
    rw [dyadicTargetENorm_eq, add_eq_zero] at h0
    ext1; exact neg_add_eq_zero.mp (eNorm_eq_zero.mp h0.1)

theorem norm_eq_dyadicTargetENorm_toReal {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) :
    ‖u‖ = (dyadicTargetENorm T β ζ u.toSeq).toReal := rfl

theorem norm_smul_le_proof {d : ℕ} {T β ζ : ℝ} (c : ℝ) (u : DyadicTargetSpace d T β ζ) :
    ‖c • u‖ ≤ ‖c‖ * ‖u‖ := by
  have h3 : dyadicTargetENorm T β ζ (c • u).toSeq ≤ ‖c‖ₑ * dyadicTargetENorm T β ζ u.toSeq := by
    rw [dyadicTargetENorm_eq (c • u), dyadicTargetENorm_eq u, mul_add]
    exact add_le_add
      (by rw [weightedSeq_smul]; exact enorm_continuousMap_smul_le c u.weightedSeq)
      (by rw [weightedSeq_smul, besovENorm_smul])
  exact toReal_smul_le_of_enorm_le u.dyadicTargetENorm_lt_top h3

instance instNormedSpace {d : ℕ} {T β ζ : ℝ} :
    NormedSpace ℝ (DyadicTargetSpace d T β ζ) where
  smul := (· • ·)
  one_smul _ := by ext1; simp
  mul_smul _ _ _ := by ext1; simp [mul_smul]
  smul_zero _ := by ext1; simp
  smul_add _ _ _ := by ext1; simp [smul_add]
  add_smul _ _ _ := by ext1; simp [add_smul]
  zero_smul _ := by ext1; simp
  norm_smul_le := norm_smul_le_proof

@[simp] lemma toSeq_zero {d : ℕ} {T β ζ : ℝ} (jM : ℕ) (t : ℝ) :
    (0 : DyadicTargetSpace d T β ζ).toSeq jM t = 0 := by
  by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht]
@[simp] lemma toSeq_add {d : ℕ} {T β ζ : ℝ} (u₁ u₂ : DyadicTargetSpace d T β ζ)
    (jM : ℕ) (t : ℝ) : (u₁ + u₂).toSeq jM t = u₁.toSeq jM t + u₂.toSeq jM t := by
  by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht, smul_add]
@[simp] lemma toSeq_neg {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) (jM : ℕ) (t : ℝ) :
    (-u).toSeq jM t = -u.toSeq jM t := by by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht, smul_neg]
@[simp] lemma toSeq_sub {d : ℕ} {T β ζ : ℝ} (u₁ u₂ : DyadicTargetSpace d T β ζ)
    (jM : ℕ) (t : ℝ) : (u₁ - u₂).toSeq jM t = u₁.toSeq jM t - u₂.toSeq jM t := by
  by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht, smul_sub]
@[simp] lemma toSeq_smul {d : ℕ} {T β ζ : ℝ} (c : ℝ) (u : DyadicTargetSpace d T β ζ)
    (jM : ℕ) (t : ℝ) : (c • u).toSeq jM t = c • u.toSeq jM t := by
  by_cases ht : t ∈ Icc (0 : ℝ) T
  · simp only [toSeq_of_mem _ ht, weightedSeq_smul, ContinuousMap.smul_apply, lp.coeFn_smul,
      Pi.smul_apply]
    exact smul_comm _ _ _
  · simp [ht]

theorem norm_weightedSeq_le {d : ℕ} {T β ζ : ℝ} (u : DyadicTargetSpace d T β ζ) :
    ‖u.weightedSeq‖ ≤ ‖u‖ := by
  rw [norm_eq_dyadicTargetENorm_toReal, ← ENNReal.toReal_ofReal (norm_nonneg u.weightedSeq),
    ofReal_norm]
  exact ENNReal.toReal_mono u.dyadicTargetENorm_lt_top.ne
    (by rw [dyadicTargetENorm_eq]; exact le_self_add)

theorem completeSpace_proof {d : ℕ} {T β ζ : ℝ} : CompleteSpace (DyadicTargetSpace d T β ζ) := by
  have : CompleteSpace C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (↥(Icc (0 : ℝ) T)) _).completeSpace
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_seq : CauchySeq (fun n ↦ (u n).weightedSeq) := Metric.cauchySeq_iff.mpr fun ε hε ↦
    (Metric.cauchySeq_iff.mp hu ε hε).imp fun N hN m hm n hn ↦ by
      rw [dist_eq_norm, ← weightedSeq_sub]
      exact (u m - u n).norm_weightedSeq_le.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨w_lim, hw_lim⟩ := cauchySeq_tendsto_of_complete hu_seq
  have h_besov_liminf : ∀ {n : ℕ} {ε : ℝ}, 0 ≤ ε → (∀ m ≥ n, ‖u n - u m‖ ≤ ε) →
      besovENorm T β ζ ((u n).weightedSeq - w_lim) ≤ ENNReal.ofReal ε := by
    intro n ε _ hm
    have hpt : ∀ t, besovIntegrand T β ζ ((u n).weightedSeq - w_lim) t ≤ atTop.liminf
        (fun m ↦ besovIntegrand T β ζ ((u n).weightedSeq - (u m).weightedSeq) t) := by
      intro t; refine iSup_le fun jM ↦ ?_
      by_cases ht : t ∈ Icc (0 : ℝ) T
      · simp only [ht, ↓reduceDIte]
        have h3 : Tendsto (fun m ↦ ENNReal.ofReal ((dyadicScale jM) ^ (ζ - β)) *
            ‖((u n).weightedSeq - (u m).weightedSeq) ⟨t, ht⟩ jM‖ₑ) atTop
            (𝓝 (ENNReal.ofReal ((dyadicScale jM) ^ (ζ - β)) *
              ‖((u n).weightedSeq - w_lim) ⟨t, ht⟩ jM‖ₑ)) :=
          ENNReal.Tendsto.const_mul (continuous_eNorm.continuousAt.tendsto.comp
            (tendsto_const_nhds.sub (tendsto_eval_lp_of_tendsto hw_lim ⟨t, ht⟩ jM)))
            (Or.inr ENNReal.ofReal_ne_top)
        rw [← h3.liminf_eq]
        refine Filter.liminf_le_liminf (Eventually.of_forall fun m ↦ ?_)
        simpa [besovIntegrand, ht] using le_iSup (fun j ↦
          ENNReal.ofReal ((dyadicScale j) ^ (ζ - β)) * if ht' : t ∈ Icc (0 : ℝ) T then
            ‖((u n).weightedSeq - (u m).weightedSeq) ⟨t, ht'⟩ j‖ₑ else 0) jM
      · simp [ht]
    calc besovENorm T β ζ ((u n).weightedSeq - w_lim)
        ≤ ∫⁻ t in Ioc (0 : ℝ) T, atTop.liminf
            (fun m ↦ besovIntegrand T β ζ ((u n).weightedSeq - (u m).weightedSeq) t) :=
          lintegral_mono hpt
      _ ≤ atTop.liminf (fun m ↦ besovENorm T β ζ ((u n).weightedSeq - (u m).weightedSeq)) :=
          lintegral_liminf_le' fun m ↦ (measurable_besovIntegrand T β ζ _).aemeasurable
      _ ≤ ENNReal.ofReal ε := by
          refine liminf_le_of_frequently_le' (eventually_atTop.mpr ⟨n, fun m hmn ↦ ?_⟩).frequently
          refine (by rw [dyadicTargetENorm_eq]; exact le_add_self :
              besovENorm T β ζ ((u n).weightedSeq - (u m).weightedSeq) ≤
                dyadicTargetENorm T β ζ (u n - u m).toSeq).trans ?_
          rw [← ENNReal.ofReal_toReal (u n - u m).dyadicTargetENorm_lt_top.ne]
          exact ENNReal.ofReal_le_ofReal
            (by rw [← norm_eq_dyadicTargetENorm_toReal]; exact hm m hmn)
  have hw_besov : besovENorm T β ζ w_lim < ⊤ := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    have hdiff := h_besov_liminf zero_le_one fun m hm ↦ by
      rw [← dist_eq_norm]; exact (hN N le_rfl m hm).le
    rw [show w_lim = (u N).weightedSeq + -((u N).weightedSeq - w_lim) by abel]
    refine (besovENorm_add_le T β ζ _ _).trans_lt ?_; rw [besovENorm_neg]
    exact ENNReal.add_lt_top.mpr ⟨(u N).besovFin, hdiff.trans_lt ENNReal.ofReal_lt_top⟩
  let u_lim : DyadicTargetSpace d T β ζ := ⟨w_lim, hw_besov⟩
  refine ⟨u_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hw_lim (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 := le_trans (le_max_left _ _) hn; have hn2 := le_trans (le_max_right _ _) hn
  have h1 : ‖(u n - u_lim).weightedSeq‖ₑ ≤ ENNReal.ofReal (ε / 3) := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal
      (by rw [weightedSeq_sub, ← dist_eq_norm]; exact (hN₂ n hn2).le)
  have h2 : besovENorm T β ζ (u n - u_lim).weightedSeq ≤ ENNReal.ofReal (ε / 3) :=
    h_besov_liminf (by positivity) fun m hm ↦ by
      rw [← dist_eq_norm]; exact (hN₁ n hn1 m (hn1.trans hm)).le
  have hnorm := toReal_add_le_of_enorm_le ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    (add_le_add h1 h2)
  rw [ENNReal.toReal_ofReal (by positivity), ← dyadicTargetENorm_eq,
    ← norm_eq_dyadicTargetENorm_toReal] at hnorm
  rw [dist_eq_norm]; linarith

instance instCompleteSpace {d : ℕ} {T β ζ : ℝ} : CompleteSpace (DyadicTargetSpace d T β ζ) :=
  completeSpace_proof

/-- Weighted finite-support path `t ↦ (1_{jM ∈ s} 2^{jM β} u_{jM}(t))` in `C_T ℓ²`. -/
def weightedFiniteSupportC {d : ℕ} {T : ℝ} (β : ℝ) (s : Finset ℕ)
    (u : ℕ → C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    C(↥(Icc (0 : ℝ) T), lp (fun _ : ℕ ↦ L2Freq d) 2) :=
  ∑ jM ∈ s,
    { toFun := fun t ↦ lp.single 2 jM ((dyadicScale jM) ^ β • u jM t)
      continuous_toFun :=
        (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ L2Freq d) 2 jM).continuous.comp
          ((continuous_const (y := (dyadicScale jM) ^ β)).smul (u jM).continuous) }

lemma weightedFiniteSupportC_apply {d : ℕ} {T : ℝ} (β : ℝ) (s : Finset ℕ)
    (u : ℕ → C(↥(Icc (0 : ℝ) T), L2Freq d)) (t : ↥(Icc (0 : ℝ) T)) (jM : ℕ) :
    weightedFiniteSupportC β s u t jM =
      if jM ∈ s then (dyadicScale jM) ^ β • u jM t else 0 := by
  classical
  have hsum : weightedFiniteSupportC β s u t =
      ∑ c ∈ s, lp.single 2 c ((dyadicScale c) ^ β • u c t) := by
    unfold weightedFiniteSupportC
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Finset.sum_pi_single]

lemma besovENorm_weightedFiniteSupportC_le {d : ℕ} {T β ζ : ℝ} (s : Finset ℕ)
    (u : ℕ → C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    besovENorm T β ζ (weightedFiniteSupportC β s u) ≤
      ∑ jM ∈ s, ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
        ∫⁻ t in Ioc (0 : ℝ) T, if ht : t ∈ Icc (0 : ℝ) T then ‖u jM ⟨t, ht⟩‖ₑ else 0 := by
  have hpt : ∀ t : ℝ, besovIntegrand T β ζ (weightedFiniteSupportC β s u) t ≤
      ∑ jM ∈ s, ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
        if ht : t ∈ Icc (0 : ℝ) T then ‖u jM ⟨t, ht⟩‖ₑ else 0 := fun t ↦ by
    refine iSup_le fun jM ↦ ?_
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · by_cases hjM : jM ∈ s
      · simp only [ht, ↓reduceDIte, weightedFiniteSupportC_apply, hjM, ↓reduceIte, eNorm_smul,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (dyadicScale_pos jM).le _),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadicScale_pos jM).le _),
          ← Real.rpow_add (dyadicScale_pos jM), show ζ - β + β = ζ by ring]
        simpa [ht] using Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal ((dyadicScale j) ^ ζ) *
          if ht' : t ∈ Icc (0 : ℝ) T then ‖u j ⟨t, ht'⟩‖ₑ else 0) (fun _ _ ↦ bot_le) hjM
      · simp [ht, weightedFiniteSupportC_apply, hjM]
    · simp [ht]
  have hmeas : ∀ jM ∈ s, Measurable (fun t : ℝ ↦ ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
      if ht : t ∈ Icc (0 : ℝ) T then ‖u jM ⟨t, ht⟩‖ₑ else 0) := fun jM _ ↦
    measurable_const.mul (measurable_iccc_extend (continuous_eNorm.comp (u jM).continuous))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum s hmeas]
  exact Finset.sum_le_sum fun jM _ ↦
    (lintegral_const_mul _ (measurable_iccc_extend (continuous_eNorm.comp (u jM).continuous))).le

theorem lintegral_enorm_iccc_lt_top {d : ℕ} {T : ℝ}
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    (∫⁻ t in Ioc (0 : ℝ) T, if ht : t ∈ Icc (0 : ℝ) T then ‖f ⟨t, ht⟩‖ₑ else 0) < ⊤ := by
  have hle : ∀ t : ℝ, (if ht : t ∈ Icc (0 : ℝ) T then ‖f ⟨t, ht⟩‖ₑ else 0) ≤ ‖f‖ₑ := fun t ↦ by
    split_ifs with ht
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (f.norm_coe_le_norm ⟨t, ht⟩)
    · exact bot_le
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.mul_lt_top eNorm_lt_top ENNReal.ofReal_lt_top

/-- Construct a `DyadicTargetSpace d T β ζ` element from finitely many continuous shell
components `(u jM)_{jM ∈ s}`. -/
def mkOfFiniteSupport {d : ℕ} {T β ζ : ℝ} (s : Finset ℕ)
    (u : ℕ → C(↥(Icc (0 : ℝ) T), L2Freq d)) : DyadicTargetSpace d T β ζ where
  weightedSeq := weightedFiniteSupportC β s u
  besovFin := (besovENorm_weightedFiniteSupportC_le (ζ := ζ) s u).trans_lt
    (ENNReal.sum_lt_top.mpr fun jM _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_enorm_iccc_lt_top (u jM)))

@[simp]
lemma mkOfFiniteSupport_toSeq {d : ℕ} {T β ζ : ℝ} (s : Finset ℕ)
    (u : ℕ → C(↥(Icc (0 : ℝ) T), L2Freq d)) (jM : ℕ) (t : ℝ) :
    (mkOfFiniteSupport (β := β) (ζ := ζ) s u).toSeq jM t =
      if jM ∈ s then if ht : t ∈ Icc (0 : ℝ) T then u jM ⟨t, ht⟩ else 0 else 0 := by
  unfold mkOfFiniteSupport
  by_cases hjM : jM ∈ s <;> by_cases ht : t ∈ Icc (0 : ℝ) T
  · simp only [hjM, ↓reduceIte, ht, ↓reduceDIte]
    rw [toSeq_of_mem _ ht, weightedFiniteSupportC_apply]
    simp only [hjM, ↓reduceIte]
    rw [smul_smul, ← Real.rpow_add (dyadicScale_pos jM), neg_add_cancel, Real.rpow_zero, one_smul]
  · simp [hjM, ht]
  · simp [hjM, ht, weightedFiniteSupportC_apply]
  · simp [hjM, ht]

lemma mkOfFiniteSupport_add {d : ℕ} {T β ζ : ℝ} (s : Finset ℕ)
    (u₁ u₂ : ℕ → C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    mkOfFiniteSupport (β := β) (ζ := ζ) s (u₁ + u₂) =
      mkOfFiniteSupport s u₁ + mkOfFiniteSupport s u₂ := by
  ext t jM; unfold mkOfFiniteSupport
  simp only [weightedSeq_add, ContinuousMap.add_apply, lp.coeFn_add, Pi.add_apply,
    weightedFiniteSupportC_apply]
  split_ifs <;> simp [smul_add]

lemma mkOfFiniteSupport_smul {d : ℕ} {T β ζ : ℝ} (s : Finset ℕ) (c : ℝ)
    (u : ℕ → C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    mkOfFiniteSupport (β := β) (ζ := ζ) s (c • u) = c • mkOfFiniteSupport s u := by
  ext t jM; unfold mkOfFiniteSupport
  simp only [weightedSeq_smul, ContinuousMap.smul_apply, lp.coeFn_smul, Pi.smul_apply,
    weightedFiniteSupportC_apply]
  split_ifs <;> simp [smul_comm c]

/-- Explicit Sobolev-plus-Besov norm bound for `DyadicTargetSpace.mkOfFiniteSupport`. -/
theorem norm_mkOfFiniteSupport_le {d : ℕ} {T β ζ : ℝ} (s : Finset ℕ)
    (u : ℕ → C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    ‖mkOfFiniteSupport (β := β) (ζ := ζ) s u‖ ≤
      (∑ jM ∈ s, ((dyadicScale jM) ^ β * ‖u jM‖) ^ 2) ^ (1 / 2 : ℝ) +
        ∑ jM ∈ s, (dyadicScale jM) ^ ζ *
          (∫⁻ t in Ioc (0 : ℝ) T,
            if ht : t ∈ Icc (0 : ℝ) T then ‖u jM ⟨t, ht⟩‖ₑ else 0).toReal := by
  have h1 : ‖(mkOfFiniteSupport (β := β) (ζ := ζ) s u).weightedSeq‖ ≤
      (∑ jM ∈ s, ((dyadicScale jM) ^ β * ‖u jM‖) ^ 2) ^ (1 / 2 : ℝ) := by
    have hS : 0 ≤ ∑ jM ∈ s, ((dyadicScale jM) ^ β * ‖u jM‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine (ContinuousMap.norm_le _ (Real.rpow_nonneg hS _)).mpr fun t ↦
      lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (Real.rpow_nonneg hS _) ?_
    rw [show ((∑ jM ∈ s, ((dyadicScale jM) ^ β * ‖u jM‖) ^ 2) ^ (1 / 2 : ℝ)) ^
        (2 : ℝ≥0∞).toReal = ∑ jM ∈ s, ((dyadicScale jM) ^ β * ‖u jM‖) ^ 2 by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← Real.rpow_mul hS]; norm_num,
      tsum_eq_sum (s := s) (fun jM hjM ↦ by
        simp [mkOfFiniteSupport, weightedFiniteSupportC_apply, hjM])]
    refine Finset.sum_le_sum fun jM hjM ↦ ?_
    have hsc : 0 ≤ (dyadicScale jM) ^ β := Real.rpow_nonneg (dyadicScale_pos jM).le _
    simp only [mkOfFiniteSupport, weightedFiniteSupportC_apply, hjM, ↓reduceIte,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, norm_smul, Real.norm_of_nonneg hsc]
    exact pow_le_pow_left₀ (mul_nonneg hsc (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ((u jM).norm_coe_le_norm t) hsc) 2
  have h2 : (besovENorm T β ζ (mkOfFiniteSupport (β := β) (ζ := ζ) s u).weightedSeq).toReal ≤
      ∑ jM ∈ s, (dyadicScale jM) ^ ζ * (∫⁻ t in Ioc (0 : ℝ) T,
        if ht : t ∈ Icc (0 : ℝ) T then ‖u jM ⟨t, ht⟩‖ₑ else 0).toReal := by
    have hfin : ∀ jM ∈ s, ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
        (∫⁻ t in Ioc (0 : ℝ) T,
          if ht : t ∈ Icc (0 : ℝ) T then ‖u jM ⟨t, ht⟩‖ₑ else 0) ≠ ⊤ := fun jM _ ↦
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_enorm_iccc_lt_top (u jM))).ne
    refine (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun jM hj ↦ (hfin jM hj).lt_top).ne
      (besovENorm_weightedFiniteSupportC_le s u)).trans_eq ?_
    rw [ENNReal.toReal_sum hfin]
    exact Finset.sum_congr rfl fun jM _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (dyadicScale_pos jM).le _)]
  rw [norm_eq_dyadicTargetENorm_toReal, dyadicTargetENorm_eq, ENNReal.toReal_add eNorm_lt_top.ne
    (by rw [besovENorm_def]; exact (mkOfFiniteSupport (β := β) (ζ := ζ) s u).besovFin.ne)]
  refine add_le_add ?_ h2
  rwa [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm] at h1

end DyadicTargetSpace

/-! ### 4. Volterra Block Integrals and `finiteShellVolterraCLM` -/

private noncomputable def volterraIntegrand {d : ℕ} {T : ℝ} (_hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) (t : ↥(Icc (0 : ℝ) T)) (s : ℝ) : L2Freq d :=
  if hs : 0 ≤ s ∧ s ≤ t.1 then
    K ⟨(t.1, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, t.2.2⟩⟩ (f ⟨s, ⟨hs.1, hs.2.trans t.2.2⟩⟩)
  else 0

private lemma volterraIntegrand_of_mem {d : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)}
    {f : C(↥(Icc (0 : ℝ) T), L2Freq d)} {t : ↥(Icc (0 : ℝ) T)} {s : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t.1) :
    volterraIntegrand hT K f t s =
      K ⟨(t.1, s), mem_timeSimplex_iff.mpr ⟨hs0, hst, t.2.2⟩⟩
        (f ⟨s, ⟨hs0, hst.trans t.2.2⟩⟩) := by unfold volterraIntegrand; simp [hs0, hst]

private lemma integrableOn_volterraIntegrand {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) (t : ↥(Icc (0 : ℝ) T)) :
    IntegrableOn (volterraIntegrand hT K f t) (Ioc (0 : ℝ) t.1) volume := by
  let p : ℝ → ↥(Icc 0 t.1) := Set.projIcc 0 t.1 t.2.1
  let g : ℝ → L2Freq d := fun s ↦
    K ⟨(t.1, (p s).1), mem_timeSimplex_iff.mpr ⟨(p s).2.1, (p s).2.2, t.2.2⟩⟩
      (f ⟨(p s).1, ⟨(p s).2.1, (p s).2.2.trans t.2.2⟩⟩)
  have hp_cont : Continuous fun s ↦ (p s).1 := continuous_subtype_val.comp continuous_projIcc
  have hg_cont : Continuous g :=
    (K.continuous.comp ((continuous_const.prodMk hp_cont).subtype_mk fun s ↦
      mem_timeSimplex_iff.mpr ⟨(p s).2.1, (p s).2.2, t.2.2⟩)).clm_apply
      (f.continuous.comp (hp_cont.subtype_mk _))
  refine (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun s hs ↦ ?_) measurableSet_Ioc
  have hs' := Set.mem_Ioc.mp hs
  simp only [g, p, Set.projIcc_of_mem t.2.1 ⟨hs'.1.le, hs'.2⟩]
  exact (volterraIntegrand_of_mem hs'.1.le hs'.2).symm

/-- Raw pointwise Volterra integral `(t ↦ ∫ s ∈ (0, t], K(t, s)(f(s)) ds)` on `[0, T]`. -/
def volterraKernelIntegralFun {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) (t : ↥(Icc (0 : ℝ) T)) : L2Freq d :=
  ∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K f t s

private lemma volterraIntegrand_norm_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) (t : ↥(Icc (0 : ℝ) T)) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) t.1) : ‖volterraIntegrand hT K f t s‖ ≤ ‖K‖ * ‖f‖ := by
  have hs' := Set.mem_Ioc.mp hs
  rw [volterraIntegrand_of_mem hs'.1.le hs'.2]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (K.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

private lemma volterraKernelIntegralFun_sub_norm_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) {a b : ↥(Icc (0 : ℝ) T)} (hab : a.1 ≤ b.1)
    {δ η : ℝ} (hη : 0 ≤ η) (hdist : dist b a < δ)
    (hK : ∀ {u v : ↥(TimeSimplex T)}, dist u v < δ → ‖K u - K v‖ < η) :
    ‖volterraKernelIntegralFun hT K f b - volterraKernelIntegralFun hT K f a‖ ≤
      T * (η * ‖f‖) + (b.1 - a.1) * (‖K‖ * ‖f‖) := by
  have hb_int := integrableOn_volterraIntegrand hT K f b
  have hsplit : volterraKernelIntegralFun hT K f b =
      (∫ s in Ioc (0 : ℝ) a.1, volterraIntegrand hT K f b s) +
        ∫ s in Ioc a.1 b.1, volterraIntegrand hT K f b s := by
    change ∫ s in Ioc (0 : ℝ) b.1, volterraIntegrand hT K f b s = _
    rw [(Set.Ioc_union_Ioc_eq_Ioc a.2.1 hab).symm,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hb_int.mono_set (Ioc_subset_Ioc_right hab))
        (hb_int.mono_set (Ioc_subset_Ioc_left a.2.1))]
  rw [hsplit, show volterraKernelIntegralFun hT K f a =
      ∫ s in Ioc (0 : ℝ) a.1, volterraIntegrand hT K f a s from rfl, add_sub_right_comm,
    ← integral_sub (hb_int.mono_set (Ioc_subset_Ioc_right hab))
      (integrableOn_volterraIntegrand hT K f a)]
  have hterm1 : ‖∫ s in Ioc (0 : ℝ) a.1,
      volterraIntegrand hT K f b s - volterraIntegrand hT K f a s‖ ≤ T * (η * ‖f‖) := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) a.1)
      (f := fun s ↦ volterraIntegrand hT K f b s - volterraIntegrand hT K f a s) (C := η * ‖f‖)
      (by simp) fun s hs ↦ by
        have hs' := Set.mem_Ioc.mp hs
        rw [volterraIntegrand_of_mem hs'.1.le (hs'.2.trans hab),
          volterraIntegrand_of_mem hs'.1.le hs'.2, ← sub_apply]
        have hd : dist
            (⟨(b.1, s), mem_timeSimplex_iff.mpr ⟨hs'.1.le, hs'.2.trans hab, b.2.2⟩⟩ :
              ↥(TimeSimplex T))
            ⟨(a.1, s), mem_timeSimplex_iff.mpr ⟨hs'.1.le, hs'.2, a.2.2⟩⟩ < δ := by
          simpa [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq] using hdist
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hK hd).le (f.norm_coe_le_norm _) (norm_nonneg _) hη)
    rw [Real.volume_real_Ioc_of_le a.2.1, sub_zero, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right a.2.2 (by positivity))
  have hterm2 : ‖∫ s in Ioc a.1 b.1, volterraIntegrand hT K f b s‖ ≤
      (b.1 - a.1) * (‖K‖ * ‖f‖) := by
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc a.1 b.1)
      (f := volterraIntegrand hT K f b) (C := ‖K‖ * ‖f‖) (by simp) fun s hs ↦
      have hs' := Set.mem_Ioc.mp hs
      volterraIntegrand_norm_le hT K f b ⟨a.2.1.trans_lt hs'.1, hs'.2⟩
    rwa [Real.volume_real_Ioc_of_le hab, mul_comm] at h2
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Continuity of `volterraKernelIntegralFun hT K f` on `[0, T]`. -/
theorem continuous_volterraKernelIntegralFun {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    Continuous (volterraKernelIntegralFun hT K f) := by
  refine Metric.continuous_iff.mpr fun t₀ ε hε ↦ ?_
  have hη : 0 < ε / (2 * (T + 1) * (‖f‖ + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, hK_unif⟩ := K.uniform_continuity _ hη
  have hK : ∀ {u v : ↥(TimeSimplex T)}, dist u v < δ₁ →
      ‖K u - K v‖ < ε / (2 * (T + 1) * (‖f‖ + 1)) := fun h ↦ by
    rw [← dist_eq_norm]; exact hK_unif h
  refine ⟨min δ₁ (ε / (2 * (‖K‖ * ‖f‖ + 1))), lt_min hδ₁ (by positivity), fun t ht ↦ ?_⟩
  have ht1 : dist t t₀ < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t.1 - t₀.1| < ε / (2 * (‖K‖ * ‖f‖ + 1)) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _)
  have h_head : T * (ε / (2 * (T + 1) * (‖f‖ + 1)) * ‖f‖) < ε / 2 := by
    have h1 : T / (T + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h2 : ‖f‖ / (‖f‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc T * (ε / (2 * (T + 1) * (‖f‖ + 1)) * ‖f‖)
        = (ε / 2) * (T / (T + 1)) * (‖f‖ / (‖f‖ + 1)) := by field_simp
      _ < (ε / 2) * 1 * 1 := by gcongr
      _ = ε / 2 := by ring
  have h_tail : |t.1 - t₀.1| * (‖K‖ * ‖f‖) < ε / 2 := by
    calc |t.1 - t₀.1| * (‖K‖ * ‖f‖)
        ≤ (ε / (2 * (‖K‖ * ‖f‖ + 1))) * (‖K‖ * ‖f‖) := by gcongr
      _ = (ε / 2) * ((‖K‖ * ‖f‖) / (‖K‖ * ‖f‖ + 1)) := by field_simp
      _ < (ε / 2) * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr (by linarith)
      _ = ε / 2 := by ring
  rw [dist_eq_norm]
  rcases le_total t₀.1 t.1 with hle | hle
  · refine (volterraKernelIntegralFun_sub_norm_le hT K f hle hη.le ht1 hK).trans_lt ?_
    rw [← abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  · rw [norm_sub_rev]
    refine (volterraKernelIntegralFun_sub_norm_le hT K f hle hη.le
      (dist_comm t t₀ ▸ ht1) hK).trans_lt ?_
    rw [← abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]; linarith

/-- Continuous Volterra kernel integral `t ↦ ∫ s ∈ (0, t], K(t, s)(f(s)) ds` on `[0, T]`. -/
def volterraKernelIntegral {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) : C(↥(Icc (0 : ℝ) T), L2Freq d) :=
  ⟨volterraKernelIntegralFun hT K f, continuous_volterraKernelIntegralFun hT K f⟩

@[simp]
lemma volterraKernelIntegral_apply {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) (t : ↥(Icc (0 : ℝ) T)) :
    volterraKernelIntegral hT K f t =
      ∫ s in Ioc (0 : ℝ) t.1,
        if hs : 0 ≤ s ∧ s ≤ t.1 then
          K ⟨(t.1, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, t.2.2⟩⟩
            (f ⟨s, ⟨hs.1, hs.2.trans t.2.2⟩⟩)
        else 0 := by
  unfold volterraKernelIntegral volterraKernelIntegralFun volterraIntegrand; rfl

/-- Identification of `volterraKernelIntegral` with an unrestricted interval integral over
`Ioc (0 : ℝ) t`. -/
theorem volterraKernelIntegral_eq_interval {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d))
    (K_raw : ℝ → ℝ → (L2Freq d →L[ℝ] L2Freq d)) (f_raw : ℝ → L2Freq d)
    (hK : ∀ u : ↥(TimeSimplex T), K_raw u.1.1 u.1.2 = K u)
    (hf : ∀ s : ↥(Icc (0 : ℝ) T), f_raw s.1 = f s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    volterraKernelIntegral hT K f ⟨t, ht⟩ = ∫ s in Ioc (0 : ℝ) t, K_raw t s (f_raw s) := by
  rw [volterraKernelIntegral_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs' := Set.mem_Ioc.mp hs
  simp only [hs'.1.le, hs'.2, and_self, ↓reduceDIte]
  rw [hK ⟨(t, s), mem_timeSimplex_iff.mpr ⟨hs'.1.le, hs'.2, ht.2⟩⟩,
    hf ⟨s, ⟨hs'.1.le, hs'.2.trans ht.2⟩⟩]

private lemma volterraKernelIntegral_add_right {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f₁ f₂ : C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    volterraKernelIntegral hT K (f₁ + f₂) =
      volterraKernelIntegral hT K f₁ + volterraKernelIntegral hT K f₂ :=
  ContinuousMap.ext fun t ↦ by
    change ∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K (f₁ + f₂) t s =
      (∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K f₁ t s) +
        ∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K f₂ t s
    rw [← integral_add (integrableOn_volterraIntegrand hT K f₁ t)
      (integrableOn_volterraIntegrand hT K f₂ t)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have h := Set.mem_Ioc.mp hs; simp [volterraIntegrand_of_mem h.1.le h.2]

private lemma volterraKernelIntegral_smul_right {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (c : ℝ) (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    volterraKernelIntegral hT K (c • f) = c • volterraKernelIntegral hT K f :=
  ContinuousMap.ext fun t ↦ by
    change ∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K (c • f) t s =
      c • ∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K f t s
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have h := Set.mem_Ioc.mp hs; simp [volterraIntegrand_of_mem h.1.le h.2]

private lemma volterraKernelIntegral_add_left {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K₁ K₂ : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    volterraKernelIntegral hT (K₁ + K₂) f =
      volterraKernelIntegral hT K₁ f + volterraKernelIntegral hT K₂ f :=
  ContinuousMap.ext fun t ↦ by
    change ∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT (K₁ + K₂) f t s =
      (∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K₁ f t s) +
        ∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K₂ f t s
    rw [← integral_add (integrableOn_volterraIntegrand hT K₁ f t)
      (integrableOn_volterraIntegrand hT K₂ f t)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have h := Set.mem_Ioc.mp hs; simp [volterraIntegrand_of_mem h.1.le h.2]

private lemma volterraKernelIntegral_smul_left {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (c : ℝ) (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    volterraKernelIntegral hT (c • K) f = c • volterraKernelIntegral hT K f :=
  ContinuousMap.ext fun t ↦ by
    change ∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT (c • K) f t s =
      c • ∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K f t s
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have h := Set.mem_Ioc.mp hs; simp [volterraIntegrand_of_mem h.1.le h.2]

/-- Sup-norm bound `‖volterraKernelIntegral hT K f‖ ≤ T * ‖K‖ * ‖f‖` on `[0, T]`. -/
theorem norm_volterraKernelIntegral_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    ‖volterraKernelIntegral hT K f‖ ≤ T * ‖K‖ * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  change ‖volterraKernelIntegralFun hT K f t‖ ≤ T * ‖K‖ * ‖f‖
  have h1 : ‖∫ s in Ioc (0 : ℝ) t.1, volterraIntegrand hT K f t s‖ ≤
      (‖K‖ * ‖f‖) * volume.real (Ioc (0 : ℝ) t.1) :=
    norm_setIntegral_le_of_norm_le_const (by simp)
      fun s hs ↦ volterraIntegrand_norm_le hT K f t hs
  rw [Real.volume_real_Ioc_of_le t.2.1, sub_zero] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left t.2.2 (by positivity)).trans_eq (by ring))

/-- `L^1((0, T])` integral bound
`∫⁻ t in Ioc 0 T, ‖volterraKernelIntegral hT K f t‖ₑ ≤ T² ‖K‖ ‖f‖`. -/
theorem lintegral_enorm_volterraKernelIntegral_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) :
    (∫⁻ t in Ioc (0 : ℝ) T,
        if ht : t ∈ Icc (0 : ℝ) T then ‖volterraKernelIntegral hT K f ⟨t, ht⟩‖ₑ else 0) ≤
      ENNReal.ofReal (T ^ 2 * ‖K‖ * ‖f‖) := by
  have hpt : ∀ t : ℝ,
      (if ht : t ∈ Icc (0 : ℝ) T then ‖volterraKernelIntegral hT K f ⟨t, ht⟩‖ₑ else 0) ≤
        ENNReal.ofReal (T * ‖K‖ * ‖f‖) := fun t ↦ by
    split_ifs with ht
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (((volterraKernelIntegral hT K f).norm_coe_le_norm ⟨t, ht⟩).trans
          (norm_volterraKernelIntegral_le hT K f))
    · exact bot_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- Output shell sum
`∑_{(N, Q, jM) ∈ shell} volterraKernelIntegral hT (B tr) (coordCLM Q w)`. -/
def shellOutputMap {d : ℕ} {T σ : ℝ} (hT : 0 ≤ T) (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (w : DyadicSourceSpace d T σ) (jM : ℕ) : C(↥(Icc (0 : ℝ) T), L2Freq d) :=
  ∑ tr ∈ shell.attach.filter (fun tr ↦ tr.1.2.2 = jM),
    volterraKernelIntegral hT (B tr) (DyadicSourceSpace.coordCLM tr.1.2.1 w)

theorem shellOutput_norm_bound {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (bNorm : ℕ → ℕ → ℕ → ℝ)
    (hb : ∀ (tr : ↥shell), 0 ≤ bNorm tr.1.1 tr.1.2.1 tr.1.2.2 ∧
      ‖B tr‖ ≤ bNorm tr.1.1 tr.1.2.1 tr.1.2.2)
    (w : DyadicSourceSpace d T σ) :
    ‖DyadicTargetSpace.mkOfFiniteSupport (β := β) (ζ := ζ)
        (shell.image (·.2.2)) (shellOutputMap hT shell B w)‖ ≤
      (T * (∑ jM ∈ shell.image (·.2.2),
          ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
            bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) +
        T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ *
          bNorm tr.1 tr.2.1 tr.2.2 * (dyadicScale tr.2.1) ^ (-σ)) * ‖w‖ := by
  classical
  let sM := shell.image (·.2.2)
  have hprod : ∀ (jM : ℕ) (tr : ↥shell), tr.1.2.2 = jM →
      ‖B tr‖ * ‖DyadicSourceSpace.coordCLM tr.1.2.1 w‖ ≤
        bNorm tr.1.1 tr.1.2.1 jM * (dyadicScale tr.1.2.1) ^ (-σ) * ‖w‖ := fun jM tr hjm ↦
    (mul_le_mul (hjm ▸ (hb tr).2) (DyadicSourceSpace.norm_coordCLM_le tr.1.2.1 w)
      (norm_nonneg _) (hjm ▸ (hb tr).1)).trans_eq (by ring)
  have h1 : ∀ jM ∈ sM, ‖shellOutputMap hT shell B w jM‖ ≤
      (T * ∑ tr ∈ shell with tr.2.2 = jM,
        bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) * ‖w‖ := fun jM _ ↦ by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ tr ∈ shell.attach.filter (fun tr ↦ tr.1.2.2 = jM),
            ‖volterraKernelIntegral hT (B tr) (DyadicSourceSpace.coordCLM tr.1.2.1 w)‖
        ≤ ∑ tr ∈ shell.attach.filter (fun tr ↦ tr.1.2.2 = jM),
            (T * (bNorm tr.1.1 tr.1.2.1 jM * (dyadicScale tr.1.2.1) ^ (-σ))) * ‖w‖ :=
          Finset.sum_le_sum fun tr htr ↦ (norm_volterraKernelIntegral_le hT _ _).trans <|
            (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left
              (hprod jM tr (Finset.mem_filter.mp htr).2) hT).trans_eq (by ring))
      _ = _ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, sum_attach_filter shell (·.2.2 = jM)
            (fun tr ↦ bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ))]
  have h2 : ∀ jM ∈ sM,
      (∫⁻ t in Ioc (0 : ℝ) T, if ht : t ∈ Icc (0 : ℝ) T then
          ‖shellOutputMap hT shell B w jM ⟨t, ht⟩‖ₑ else 0).toReal ≤
        (T ^ 2 * ∑ tr ∈ shell with tr.2.2 = jM,
          bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) * ‖w‖ := fun jM _ ↦ by
    let F := shell.attach.filter (fun tr ↦ tr.1.2.2 = jM)
    let fB (tr : ↥shell) : ℝ :=
      (T ^ 2 * (bNorm tr.1.1 tr.1.2.1 jM * (dyadicScale tr.1.2.1) ^ (-σ))) * ‖w‖
    have hpt : ∀ t : ℝ,
        (if ht : t ∈ Icc (0 : ℝ) T then ‖shellOutputMap hT shell B w jM ⟨t, ht⟩‖ₑ else 0) ≤
          ∑ tr ∈ F, if ht : t ∈ Icc (0 : ℝ) T then
            ‖volterraKernelIntegral hT (B tr) (DyadicSourceSpace.coordCLM tr.1.2.1 w)
              ⟨t, ht⟩‖ₑ else 0 := fun t ↦ by
      split_ifs with ht
      · simp only [shellOutputMap, ContinuousMap.coe_sum, Finset.sum_apply]
        exact eNorm_sum_le _ _
      · simp
    have hmeas : ∀ tr ∈ F, Measurable (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) T then
        ‖volterraKernelIntegral hT (B tr) (DyadicSourceSpace.coordCLM tr.1.2.1 w)
          ⟨t, ht⟩‖ₑ else 0) := fun tr _ ↦
      measurable_iccc_extend (continuous_eNorm.comp
        (volterraKernelIntegral hT (B tr) (DyadicSourceSpace.coordCLM tr.1.2.1 w)).continuous)
    have hl : (∫⁻ t in Ioc (0 : ℝ) T, if ht : t ∈ Icc (0 : ℝ) T then
          ‖shellOutputMap hT shell B w jM ⟨t, ht⟩‖ₑ else 0) ≤
        ∑ tr ∈ F, ENNReal.ofReal (fB tr) := by
      refine (lintegral_mono hpt).trans ?_; rw [lintegral_finsetSum F hmeas]
      refine Finset.sum_le_sum fun tr htr ↦
        (lintegral_enorm_volterraKernelIntegral_le hT _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      exact (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left
        (hprod jM tr (Finset.mem_filter.mp htr).2) (sq_nonneg T)).trans_eq (by ring))
    refine (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne
      hl).trans_eq ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
    have htr_eq : (∑ tr ∈ F, (ENNReal.ofReal (fB tr)).toReal) = ∑ tr ∈ F, fB tr :=
      Finset.sum_congr rfl fun tr htr ↦ ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg
        (sq_nonneg T) (mul_nonneg ((Finset.mem_filter.mp htr).2 ▸ (hb tr).1)
          (Real.rpow_nonneg (dyadicScale_pos _).le _))) (norm_nonneg w))
    rw [htr_eq]; simp_rw [fB, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_attach_filter shell (·.2.2 = jM)
      (fun tr ↦ bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ))]
  have hS1 :
      (∑ jM ∈ sM, ((dyadicScale jM) ^ β * ‖shellOutputMap hT shell B w jM‖) ^ 2) ^ (1 / 2 : ℝ) ≤
        (T * (∑ jM ∈ sM, ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
          bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ)) * ‖w‖ := by
    have hsq : ∑ jM ∈ sM, ((dyadicScale jM) ^ β * ‖shellOutputMap hT shell B w jM‖) ^ 2 ≤
        (T * ‖w‖) ^ 2 * ∑ jM ∈ sM, ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
          bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun jM hjM ↦ ?_
      have hsc : 0 ≤ (dyadicScale jM) ^ β := Real.rpow_nonneg (dyadicScale_pos jM).le _
      have hb_le : (dyadicScale jM) ^ β * ‖shellOutputMap hT shell B w jM‖ ≤
          (T * ‖w‖) * ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
            bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) :=
        (mul_le_mul_of_nonneg_left (h1 jM hjM) hsc).trans_eq (by ring)
      exact (pow_le_pow_left₀ (mul_nonneg hsc (norm_nonneg _)) hb_le 2).trans_eq (by ring)
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        hsq (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Real.rpow_natCast (T * ‖w‖) 2, Nat.cast_ofNat,
      ← Real.rpow_mul (mul_nonneg hT (norm_nonneg w))]
    norm_num; ring
  have hS2 :
      (∑ jM ∈ sM, (dyadicScale jM) ^ ζ * (∫⁻ t in Ioc (0 : ℝ) T, if ht : t ∈ Icc (0 : ℝ) T then
          ‖shellOutputMap hT shell B w jM ⟨t, ht⟩‖ₑ else 0).toReal) ≤
        (T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ *
          bNorm tr.1 tr.2.1 tr.2.2 * (dyadicScale tr.2.1) ^ (-σ)) * ‖w‖ := by
    have hfib1 : (∑ jM ∈ sM, ∑ tr ∈ shell with tr.2.2 = jM,
          (dyadicScale jM) ^ ζ * bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) =
        ∑ jM ∈ sM, ∑ tr ∈ shell with tr.2.2 = jM,
          (dyadicScale tr.2.2) ^ ζ * bNorm tr.1 tr.2.1 tr.2.2 * (dyadicScale tr.2.1) ^ (-σ) :=
      Finset.sum_congr rfl fun jM _ ↦ Finset.sum_congr rfl fun tr htr ↦ by
        rw [(Finset.mem_filter.mp htr).2]
    have hfib := hfib1.trans
      (Finset.sum_fiberwise_of_maps_to (fun tr htr ↦ Finset.mem_image_of_mem _ htr) _)
    calc ∑ jM ∈ sM, (dyadicScale jM) ^ ζ * (∫⁻ t in Ioc (0 : ℝ) T, if ht : t ∈ Icc (0 : ℝ) T then
            ‖shellOutputMap hT shell B w jM ⟨t, ht⟩‖ₑ else 0).toReal
        ≤ ∑ jM ∈ sM, (dyadicScale jM) ^ ζ * ((T ^ 2 * ∑ tr ∈ shell with tr.2.2 = jM,
              bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) * ‖w‖) :=
          Finset.sum_le_sum fun jM hjM ↦
            mul_le_mul_of_nonneg_left (h2 jM hjM) (Real.rpow_nonneg (dyadicScale_pos jM).le _)
      _ = (T ^ 2 * ∑ jM ∈ sM, ∑ tr ∈ shell with tr.2.2 = jM,
            (dyadicScale jM) ^ ζ * bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) * ‖w‖ := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun jM _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun tr _ ↦ by ring
      _ = _ := by rw [hfib]
  exact (DyadicTargetSpace.norm_mkOfFiniteSupport_le sM _).trans
    ((add_le_add hS1 hS2).trans_eq (by ring))

/-- Finite-shell Volterra operator
`ℬ^∘_{Λ,ℱ} : \mathbb{X}_T^\sigma \to \mathbb{Y}_T^{\beta,\zeta}` (`\eqref{eq:assembled}`). -/
def finiteShellVolterraCLM {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) :
    DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ DyadicTargetSpace.mkOfFiniteSupport (shell.image (·.2.2))
        (shellOutputMap hT shell B w)
      map_add' := fun w₁ w₂ ↦ by
        have hadd : shellOutputMap hT shell B (w₁ + w₂) =
            shellOutputMap hT shell B w₁ + shellOutputMap hT shell B w₂ := by
          ext jM t
          simp [shellOutputMap, volterraKernelIntegral_add_right, Finset.sum_add_distrib]
        rw [hadd, DyadicTargetSpace.mkOfFiniteSupport_add]
      map_smul' := fun c w ↦ by
        have hsmul : shellOutputMap hT shell B (c • w) = c • shellOutputMap hT shell B w := by
          ext jM t; simp [shellOutputMap, volterraKernelIntegral_smul_right, Finset.smul_sum]
        rw [hsmul, DyadicTargetSpace.mkOfFiniteSupport_smul]; rfl }
    (T * (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
      (⨆ tr' : ↥shell, ‖B tr'‖) * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) +
      T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ *
        (⨆ tr' : ↥shell, ‖B tr'‖) * (dyadicScale tr.2.1) ^ (-σ))
    fun w ↦ shellOutput_norm_bound hT shell B (fun _ _ _ ↦ ⨆ tr' : ↥shell, ‖B tr'‖)
      (fun tr ↦ ⟨Real.iSup_nonneg fun _ ↦ norm_nonneg _,
        le_ciSup (f := fun tr' : ↥shell ↦ ‖B tr'‖)
          (Set.Finite.bddAbove (Set.finite_range _)) tr⟩) w

@[simp]
lemma finiteShellVolterraCLM_apply {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (w : DyadicSourceSpace d T σ) :
    finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell B w =
      DyadicTargetSpace.mkOfFiniteSupport (shell.image (·.2.2))
        (shellOutputMap hT shell B w) :=
  LinearMap.mkContinuous_apply _ _ _ w

theorem finiteShellVolterraCLM_toSeq_eq {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (B_raw : ℕ → ℕ → ℕ → ℝ → ℝ → (L2Freq d →L[ℝ] L2Freq d))
    (hB : ∀ (tr : ↥shell) (u : ↥(TimeSimplex T)),
      B_raw tr.1.1 tr.1.2.1 tr.1.2.2 u.1.1 u.1.2 = B tr u)
    (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell B w).toSeq jM t =
      finiteShellVolterraOp B_raw shell w.toSeq jM t := by
  classical
  rw [finiteShellVolterraCLM_apply, DyadicTargetSpace.mkOfFiniteSupport_toSeq,
    finiteShellVolterraOp_apply]
  by_cases hjM : jM ∈ shell.image (·.2.2)
  · simp only [hjM, ↓reduceIte, ht, ↓reduceDIte, shellOutputMap, ContinuousMap.coe_sum,
      Finset.sum_apply]
    have hcongr : ∀ tr ∈ shell.attach.filter (fun tr ↦ tr.1.2.2 = jM),
        volterraKernelIntegral hT (B tr) (DyadicSourceSpace.coordCLM tr.1.2.1 w) ⟨t, ht⟩ =
          ∫ s in Ioc (0 : ℝ) t, B_raw tr.1.1 tr.1.2.1 jM t s (w.toSeq tr.1.2.1 s) := fun tr htr ↦
      volterraKernelIntegral_eq_interval hT (B tr) (DyadicSourceSpace.coordCLM tr.1.2.1 w)
        (B_raw tr.1.1 tr.1.2.1 jM) (w.toSeq tr.1.2.1)
        (fun u ↦ by simpa [(Finset.mem_filter.mp htr).2] using hB tr u)
        (fun s ↦ by simp) ht
    rw [Finset.sum_congr rfl hcongr]
    exact sum_attach_filter shell (·.2.2 = jM)
      (fun tr ↦ ∫ s in Ioc (0 : ℝ) t, B_raw tr.1 tr.2.1 jM t s (w.toSeq tr.2.1 s))
  · simp only [hjM, ↓reduceIte]
    exact (Finset.sum_eq_zero fun tr htr ↦ False.elim (hjM (Finset.mem_image.mpr
      ⟨tr, (Finset.mem_filter.mp htr).1, (Finset.mem_filter.mp htr).2⟩))).symm

theorem opNorm_finiteShellVolterraCLM_le {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (bNorm : ℕ → ℕ → ℕ → ℝ)
    (hb : ∀ (tr : ↥shell), 0 ≤ bNorm tr.1.1 tr.1.2.1 tr.1.2.2 ∧
      ‖B tr‖ ≤ bNorm tr.1.1 tr.1.2.1 tr.1.2.2) :
    ‖finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell B‖ ≤
      T * (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
        bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) +
      T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ *
        bNorm tr.1 tr.2.1 tr.2.2 * (dyadicScale tr.2.1) ^ (-σ) := by
  have hsum2_nn : 0 ≤ ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ *
      bNorm tr.1 tr.2.1 tr.2.2 * (dyadicScale tr.2.1) ^ (-σ) :=
    Finset.sum_nonneg fun tr htr ↦ mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (dyadicScale_pos _).le _) (hb ⟨tr, htr⟩).1)
      (Real.rpow_nonneg (dyadicScale_pos _).le _)
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (mul_nonneg hT
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))
    (mul_nonneg (sq_nonneg T) hsum2_nn)) fun w ↦ ?_
  rw [finiteShellVolterraCLM_apply]
  exact shellOutput_norm_bound hT shell B bNorm hb w

theorem continuous_finiteShellVolterraCLM {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (shell : Finset (ℕ × ℕ × ℕ)) :
    Continuous (fun B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) ↦
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell B) := by
  let L : ((tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) →ₗ[ℝ]
      (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) :=
    { toFun := finiteShellVolterraCLM hT shell
      map_add' := fun B₁ B₂ ↦ ContinuousLinearMap.ext fun w ↦ by
        simp only [add_apply, finiteShellVolterraCLM_apply,
          ← DyadicTargetSpace.mkOfFiniteSupport_add]
        congr 1; ext1 jM; ext1 t
        simp [shellOutputMap, volterraKernelIntegral_add_left, Finset.sum_add_distrib]
      map_smul' := fun c B ↦ ContinuousLinearMap.ext fun w ↦ by
        simp only [RingHom.id_apply, smul_apply, finiteShellVolterraCLM_apply,
          ← DyadicTargetSpace.mkOfFiniteSupport_smul]
        congr 1; ext1 jM; ext1 t
        simp [shellOutputMap, volterraKernelIntegral_smul_left, Finset.smul_sum] }
  let C : ℝ :=
    T * (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
      (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) +
    T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * (dyadicScale tr.2.1) ^ (-σ)
  refine AddMonoidHomClass.continuous_of_bound L C fun B ↦ ?_
  have hb : ∀ (tr : ↥shell), 0 ≤ ‖B‖ ∧ ‖B tr‖ ≤ ‖B‖ :=
    fun tr ↦ ⟨norm_nonneg _, norm_le_pi_norm B tr⟩
  refine (opNorm_finiteShellVolterraCLM_le hT shell B (fun _ _ _ ↦ ‖B‖) hb).trans_eq ?_
  have hsq :
      ∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
        ‖B‖ * (dyadicScale tr.2.1) ^ (-σ)) ^ 2 =
      (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
        (dyadicScale tr.2.1) ^ (-σ)) ^ 2) * ‖B‖ ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun jM _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_pow]; congr 1; ring
  have h1 :
      (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
          ‖B‖ * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) =
        (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
          (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) * ‖B‖ := by
    rw [hsq, Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg ‖B‖),
      ← Real.rpow_natCast ‖B‖ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg B)]
    norm_num
  have h2 : ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * ‖B‖ * (dyadicScale tr.2.1) ^ (-σ) =
      (∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * (dyadicScale tr.2.1) ^ (-σ)) * ‖B‖ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun tr _ ↦ by ring
  rw [h1, h2]; dsimp [C]; ring

/-! ### 5. `L^p` (`2 ≤ p`) Minkowski Inequality for Finite `ℓ²` Sums -/

private lemma eLpNorm_sq_eq_eLpNorm_rpow_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g P) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun ω ↦ g ω ^ 2) (ENNReal.ofReal (p / 2)) P =
      eLpNorm g (ENNReal.ofReal p) P ^ (2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / 2 := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq0)
      ENNReal.ofReal_ne_top ((continuous_pow 2).comp_aestronglyMeasurable hg),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le,
    ← ENNReal.rpow_mul, show (1 / (p / 2)) = 1 / p * 2 by ring]
  congr 1; refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), ← sq_abs (g ω),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hq0.le,
    ← Real.rpow_natCast |g ω| 2, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _),
    show (2 : ℝ) * (p / 2) = p by ring, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]

/-- `L^p` (`2 ≤ p`) Minkowski bound
`‖(∑ i ∈ s, f_i^2)^{1/2}‖_{L^p} ≤ (∑ i ∈ s, ‖f_i‖_{L^p}^2)^{1/2}`. -/
theorem eLpNorm_sqrt_finset_sum_sq_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) {p : ℝ} (hp : 2 ≤ p)
    (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal p) P) :
    (eLpNorm (fun ω ↦ (∑ i ∈ s, f i ω ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) P).toReal ≤
      (∑ i ∈ s, (eLpNorm (f i) (ENNReal.ofReal p) P).toReal ^ 2) ^ (1 / 2 : ℝ) := by
  have h1_le_q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hsqrt_meas : AEStronglyMeasurable (fun ω ↦ (∑ i ∈ s, f i ω ^ 2) ^ (1 / 2 : ℝ)) P :=
    (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s fun i hi ↦
        (continuous_pow 2).comp_aestronglyMeasurable (hf i hi).aestronglyMeasurable)
  have hsq_id : (fun ω ↦ ((∑ i ∈ s, f i ω ^ 2) ^ (1 / 2 : ℝ)) ^ 2) =
      fun ω ↦ ∑ i ∈ s, f i ω ^ 2 := by
    ext ω; rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; norm_num
  have h_eLp_sq :
      eLpNorm (fun ω ↦ (∑ i ∈ s, f i ω ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) P ^ (2 : ℝ) ≤
        ∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal p) P ^ (2 : ℝ) := by
    rw [← eLpNorm_sq_eq_eLpNorm_rpow_two hsqrt_meas hp, hsq_id,
      show (fun ω ↦ ∑ i ∈ s, f i ω ^ 2) = ∑ i ∈ s, fun ω ↦ f i ω ^ 2 by ext ω; simp]
    exact (eLpNorm_sum_le h1_le_q).trans_eq (Finset.sum_congr rfl fun i hi ↦
      eLpNorm_sq_eq_eLpNorm_rpow_two (hf i hi).aestronglyMeasurable hp)
  have h_toReal_sq :
      (eLpNorm (fun ω ↦ (∑ i ∈ s, f i ω ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) P).toReal ^ 2 ≤
        ∑ i ∈ s, (eLpNorm (f i) (ENNReal.ofReal p) P).toReal ^ 2 := by
    have hr := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i hi ↦
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf i hi).eLpNorm_ne_top).ne h_eLp_sq
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_sum fun i hi ↦
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf i hi).eLpNorm_ne_top).ne] at hr
    simpa [ENNReal.toReal_rpow] using hr
  refine (Real.rpow_le_rpow (sq_nonneg _) h_toReal_sq (by norm_num)).trans_eq' ?_
  rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num

end Papers.arxiv_2606_26065
