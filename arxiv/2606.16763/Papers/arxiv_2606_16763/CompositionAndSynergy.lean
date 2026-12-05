module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziniu Liu, Aiping Li, "Cross-Silo
   De-Anonymization Under Local Differential Privacy: Threat Model, Phase Transition, and
   Coordination Necessity", arXiv:2606.16763 (v1), https://arxiv.org/abs/2606.16763v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Papers.arxiv_2606_16763.Defs

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Cross-Silo Composition, Tightness, and Information Synergy (XOR + RR)

Formalizes Section 4, Section 5, Section 7.1, Appendix A, and Appendix B
of Ziniu Liu and Aiping Li, *Cross-Silo De-Anonymization Under Local Differential Privacy: Threat
Model, Phase Transition, and Coordination Necessity* (`arXiv:2606.16763v1`).

## Main declarations

- `Papers.arxiv_2606_16763.isXSPDP_jointProductMechanism`,
  `Papers.arxiv_2606_16763.isXSPDP_jointProductMechanism_pure`,
  `Papers.arxiv_2606_16763.isXSPDP_jointProductMechanism_const`,
  `Papers.arxiv_2606_16763.groupPrivacy_delta_factor_le`,
  `Papers.arxiv_2606_16763.groupPrivacy_delta_factor_nat_le`:
  Proposition 1 and Section 4 Remark 3.
- `Papers.arxiv_2606_16763.siloLaplaceMechanism`,
  `Papers.arxiv_2606_16763.isSiloPersonDP_siloLaplaceMechanism`,
  `Papers.arxiv_2606_16763.laplaceTightnessEvent`,
  `Papers.arxiv_2606_16763.laplace_jointProductMechanism_tightness`,
  `Papers.arxiv_2606_16763.exists_singleRecord_laplace_xspdp_tightness`:
  Theorem 3 (`\label{thm:tightness}`, Section 7.1) tightness of Proposition 1.
- `Papers.arxiv_2606_16763.bernoulliBoolMeasure`, `Papers.arxiv_2606_16763.XorOmega`,
  `Papers.arxiv_2606_16763.xorSynergyMeasure`, `Papers.arxiv_2606_16763.xorZ`,
  `Papers.arxiv_2606_16763.xorU`, `Papers.arxiv_2606_16763.xorE₁`,
  `Papers.arxiv_2606_16763.xorE₂`, `Papers.arxiv_2606_16763.xorX₁`,
  `Papers.arxiv_2606_16763.xorX₂`, `Papers.arxiv_2606_16763.xorY₁`,
  `Papers.arxiv_2606_16763.xorY₂`, `Papers.arxiv_2606_16763.xorNoiseProb`:
  2-silo XOR + randomized-response probability space.
- `Papers.arxiv_2606_16763.indepFun_xorZ_xorY₁`, `Papers.arxiv_2606_16763.indepFun_xorZ_xorY₂`,
  `Papers.arxiv_2606_16763.mutualInfoRV_xorZ_xorY₁`,
  `Papers.arxiv_2606_16763.mutualInfoRV_xorZ_xorY₂`,
  `Papers.arxiv_2606_16763.toReal_mutualInfoRV_xorZ_pair`,
  `Papers.arxiv_2606_16763.toReal_mutualInfoRV_xorZ_pair_pos`,
  `Papers.arxiv_2606_16763.pid_xor_synergy`,
  `Papers.arxiv_2606_16763.tendsto_synergyGapTwo_xor_div_pow_four_nats`,
  `Papers.arxiv_2606_16763.tendsto_synergyGapTwo_xor_div_pow_four_bits`,
  `Papers.arxiv_2606_16763.tendsto_synergyGapTwo_xor_atTop_nats`,
  `Papers.arxiv_2606_16763.tendsto_synergyGapTwo_xor_atTop_bits`:
  Proposition 2(a)--(c), Section 5 PID Remark, and Appendix B Step-2.

## Source correspondence

From `compositional_privacy_draft.tex` (`arXiv:2606.16763v1`):
- `\label{prop:upper-bound}` (lines 439--476) and `\label{app:prop1}` (lines 1231--1297).
- `\label{thm:tightness}` (lines 770--795).
- `\label{prop:synergy}` (lines 486--536) and `\label{app:prop2}` (lines 1299--1346).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_16763

/-! ### Section 4 and Appendix A: Composition Under XSP-DP -/

section CompositionUnderXSPDP

variable {P R : Type*} [DecidableEq P] [DecidableEq R]

/-- **Proposition 1 (`\label{prop:upper-bound}`, Appendix A `\label{app:prop1}` — XSP-DP upper
bound)**: Under Assumptions 1 and 2 (`SingleRecordTuple` and `jointProductMechanism`), if each silo
mechanism $M_i$ outputs probability measures and satisfies $(\varepsilon_i, \delta_i)$-person-level
DP (`IsSiloPersonDP`), then $\mathcal{M} = (M_1, \ldots, M_k)$ satisfies
$\bigl(\sum_{i=1}^k \varepsilon_i, \sum_{i=1}^k \delta_i\bigr)$-XSP-DP. -/
theorem isXSPDP_jointProductMechanism {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] {owner : R → P}
    {M : ∀ i : Fin k, Finset R → Measure (Y i)} {ε δ : Fin k → ℝ}
    (hProb : ∀ i D, IsProbabilityMeasure (M i D))
    (hDP : ∀ i, IsSiloPersonDP owner (M i) (ε i) (δ i)) :
    IsXSPDP owner (jointProductMechanism M) (∑ i : Fin k, ε i) (∑ i : Fin k, δ i) := by
  have hFinJoint : ∀ D : Fin k → Finset R, IsFiniteMeasure (jointProductMechanism M D) := fun D ↦ by
    have _ : ∀ i, IsProbabilityMeasure (M i (D i)) := fun i ↦ hProb i (D i)
    infer_instance
  rw [isXSPDP_iff_isApproxIndistinguishable hFinJoint]
  intro D D' hD hD' hadj
  rw [jointProductMechanism_apply, jointProductMechanism_apply]
  refine IsApproxIndistinguishable.pi_of_isProbabilityMeasure
    (fun i ↦ hProb i (D i)) (fun i ↦ hProb i (D' i)) (fun i ↦ ?_)
  have hFin_i : ∀ S, IsFiniteMeasure (M i S) := fun S ↦ by have _ := hProb i S; infer_instance
  exact (isSiloPersonDP_iff_isApproxIndistinguishable hFin_i).mp (hDP i)
    (singleRecordTuple_iff.mp hD i) (singleRecordTuple_iff.mp hD' i) (hadj.personSiloAdj i)

/-- **Appendix A.1 (`\label{app:prop1}` — Pure-DP XSP-DP composition, $\delta_i = 0$)**:
If each silo mechanism $M_i$ outputs probability measures and satisfies pure $(\varepsilon_i, 0)$
person-level DP, then the joint product mechanism satisfies $\bigl(\sum_i \varepsilon_i, 0\bigr)$
XSP-DP. -/
theorem isXSPDP_jointProductMechanism_pure {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] {owner : R → P}
    {M : ∀ i : Fin k, Finset R → Measure (Y i)} {ε : Fin k → ℝ}
    (hProb : ∀ i D, IsProbabilityMeasure (M i D))
    (hDP : ∀ i, IsSiloPersonDP owner (M i) (ε i) 0) :
    IsXSPDP owner (jointProductMechanism M) (∑ i : Fin k, ε i) 0 := by
  simpa using isXSPDP_jointProductMechanism (δ := fun _ ↦ 0) hProb hDP

/-- **Uniform-parameter specialization of Proposition 1**:
If each of the $k$ silo mechanisms satisfies $(\varepsilon_0, \delta_0)$ person-level DP, then the
joint product mechanism satisfies $(k \varepsilon_0, k \delta_0)$-XSP-DP. -/
theorem isXSPDP_jointProductMechanism_const {k : ℕ} {Y : Fin k → Type*}
    [∀ i, MeasurableSpace (Y i)] {owner : R → P}
    {M : ∀ i : Fin k, Finset R → Measure (Y i)} {ε₀ δ₀ : ℝ}
    (hProb : ∀ i D, IsProbabilityMeasure (M i D))
    (hDP : ∀ i, IsSiloPersonDP owner (M i) ε₀ δ₀) :
    IsXSPDP owner (jointProductMechanism M) ((k : ℝ) * ε₀) ((k : ℝ) * δ₀) := by
  have h := isXSPDP_jointProductMechanism (ε := fun _ ↦ ε₀) (δ := fun _ ↦ δ₀) hProb hDP
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using h

/-- **Section 4 Remark 3 (lines 471--476 — Group privacy and $\delta$ amplification factor)**:
For any group size $c \ge 1$ and privacy parameter $\varepsilon > 0$,
$\frac{e^{c \varepsilon} - 1}{e^\varepsilon - 1} \le c e^{(c - 1)\varepsilon}$. -/
theorem groupPrivacy_delta_factor_le {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) :
    (Real.exp (c * ε) - 1) / (Real.exp ε - 1) ≤ c * Real.exp ((c - 1) * ε) := by
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  rw [div_le_iff₀ hexp_pos]
  let f : ℝ → ℝ := fun t ↦ (c - 1) * Real.exp (c * t) - c * Real.exp ((c - 1) * t) + 1
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f (c * (c - 1) * (Real.exp (c * t) - Real.exp ((c - 1) * t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun t ↦ c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun t ↦ (c - 1) * t) (c - 1) t := by
      simpa using (hasDerivAt_id t).const_mul (c - 1)
    have he1 := (h1.exp).const_mul (c - 1)
    have he2 := (h2.exp).const_mul c
    convert (he1.sub he2).add (hasDerivAt_const t 1) using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hf_deriv t).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hle : (c - 1) * t ≤ c * t := by nlinarith [(mem_Ioi.mp ht).le]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))
  have hf0 : f 0 = 0 := by simp only [f, mul_zero, Real.exp_zero, mul_one]; ring
  have hfε : 0 ≤ f ε := by
    rw [← hf0]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hε.le) hε.le
  have hprod : c * Real.exp ((c - 1) * ε) * (Real.exp ε - 1) - (Real.exp (c * ε) - 1) = f ε := by
    dsimp only [f]
    have hadd : (c - 1) * ε + ε = c * ε := by ring
    calc
      c * Real.exp ((c - 1) * ε) * (Real.exp ε - 1) - (Real.exp (c * ε) - 1)
          = c * (Real.exp ((c - 1) * ε) * Real.exp ε) - c * Real.exp ((c - 1) * ε) -
              Real.exp (c * ε) + 1 := by ring
      _ = (c - 1) * Real.exp (c * ε) - c * Real.exp ((c - 1) * ε) + 1 := by
        rw [← Real.exp_add, hadd]; ring
  linarith

/-- Natural-number specialization of `groupPrivacy_delta_factor_le` for $c \ge 1$ records. -/
theorem groupPrivacy_delta_factor_nat_le {c : ℕ} (hc : 1 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    (Real.exp ((c : ℝ) * ε) - 1) / (Real.exp ε - 1) ≤ (c : ℝ) * Real.exp (((c : ℝ) - 1) * ε) :=
  groupPrivacy_delta_factor_le (by exact_mod_cast hc) hε

end CompositionUnderXSPDP

/-! ### Section 7.1: Tightness of Proposition 1 via the Laplace Mechanism -/

section LaplaceTightness

variable {P R : Type*}

/-- Single-silo Laplace mechanism $M_i(D_i) = \mathrm{Lap}(f_i(D_i), 1 / \varepsilon_i)$
(`\label{thm:tightness}`, line 783). -/
noncomputable def siloLaplaceMechanism (f : Finset R → ℝ) (ε : ℝ) (D : Finset R) : Measure ℝ :=
  TauCeti.Probability.laplaceMeasure (f D) (1 / ε)

lemma siloLaplaceMechanism_def (f : Finset R → ℝ) (ε : ℝ) (D : Finset R) :
    siloLaplaceMechanism f ε D = TauCeti.Probability.laplaceMeasure (f D) (1 / ε) := by rfl

@[simp, grind =]
lemma siloLaplaceMechanism_apply (f : Finset R → ℝ) (ε : ℝ) (D : Finset R) :
    siloLaplaceMechanism f ε D = TauCeti.Probability.laplaceMeasure (f D) (1 / ε) := by rfl

/-- For $\varepsilon > 0$, `siloLaplaceMechanism f ε D` is a probability measure. -/
theorem isProbabilityMeasure_siloLaplaceMechanism {ε : ℝ} (hε : 0 < ε) (f : Finset R → ℝ)
    (D : Finset R) : IsProbabilityMeasure (siloLaplaceMechanism f ε D) :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr hε) (f D)

/-- If $f : \mathrm{Finset}\,R \to \mathbb{R}$ has person-level sensitivity at most $1$ on
single-record datasets and $\varepsilon > 0$, then `siloLaplaceMechanism f ε` satisfies pure
$(\varepsilon, 0)$ person-level DP (`IsSiloPersonDP`). -/
theorem isSiloPersonDP_siloLaplaceMechanism [DecidableEq P] [DecidableEq R]
    {owner : R → P} {f : Finset R → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ ⦃D D' : Finset R⦄, SingleRecordSilo owner D → SingleRecordSilo owner D' →
      PersonSiloAdj owner D D' → |f D - f D'| ≤ 1) :
    IsSiloPersonDP owner (siloLaplaceMechanism f ε) ε 0 := by
  have hFin : ∀ D, IsFiniteMeasure (siloLaplaceMechanism f ε D) := fun D ↦ by
    have _ := isProbabilityMeasure_siloLaplaceMechanism hε f D; infer_instance
  rw [isSiloPersonDP_iff_isApproxIndistinguishable hFin]
  intro D D' hD hD' hadj
  have hle : |f D - f D'| / (1 / ε) ≤ ε := by
    rw [one_div, div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hf hD hD' hadj) hε.le).trans_eq (one_mul ε)
  exact (isApproxIndistinguishable_laplaceMeasure (one_div_pos.mpr hε) (f D) (f D')).mono hle le_rfl

/-- Product upper-tail event $\mathcal{S} = \bigcap_{i=1}^k \{Y_i > 1\}$ witnessing tightness of
the XSP-DP composition bound (`\label{thm:tightness}`, line 773). -/
def laplaceTightnessEvent (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioi (1 : ℝ)

lemma laplaceTightnessEvent_def (k : ℕ) :
    laplaceTightnessEvent k = Set.univ.pi fun _ ↦ Set.Ioi (1 : ℝ) := by rfl

theorem measurableSet_laplaceTightnessEvent (k : ℕ) :
    MeasurableSet (laplaceTightnessEvent k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

/-- When $f(D) = 1$ and $\varepsilon > 0$, $\Pr[\mathrm{Lap}(f(D), 1/\varepsilon) > 1] = 1/2$
(`\label{thm:tightness}`, lines 787--789). -/
theorem siloLaplaceMechanism_real_Ioi_one_of_eq_one {f : Finset R → ℝ} {ε : ℝ} (hε : 0 < ε)
    {D : Finset R} (hD : f D = 1) :
    (siloLaplaceMechanism f ε D).real (Set.Ioi 1) = 1 / 2 := by
  rw [siloLaplaceMechanism_apply, hD,
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure (one_div_pos.mpr hε) le_rfl]
  simp

/-- When $f(D') = 0$ and $\varepsilon > 0$,
$\Pr[\mathrm{Lap}(f(D'), 1/\varepsilon) > 1] = e^{-\varepsilon} / 2$
(`\label{thm:tightness}`, lines 787--789). -/
theorem siloLaplaceMechanism_real_Ioi_one_of_eq_zero {f : Finset R → ℝ} {ε : ℝ} (hε : 0 < ε)
    {D' : Finset R} (hD' : f D' = 0) :
    (siloLaplaceMechanism f ε D').real (Set.Ioi 1) = Real.exp (-ε) / 2 := by
  rw [siloLaplaceMechanism_apply, hD',
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure (one_div_pos.mpr hε) zero_le_one]
  simp

/-- **Theorem 3 (`\label{thm:tightness}` — Tightness of Proposition 1)**:
For the $k$-silo product Laplace mechanism ($\varepsilon_i > 0$) and dataset tuples
$\mathbf{D}, \mathbf{D}'$ with $f_i(D_i) = 1$ and $f_i(D_i') = 0$, the product event
$\mathcal{S} = \bigcap_{i=1}^k \{Y_i > 1\}$ satisfies
$\Pr[\mathcal{M}(\mathbf{D}) \in \mathcal{S}] = (1/2)^k$,
$\Pr[\mathcal{M}(\mathbf{D}') \in \mathcal{S}] = (1/2)^k e^{-\sum_i \varepsilon_i} > 0$, and
$\Pr[\mathcal{M}(\mathbf{D}) \in \mathcal{S}] = e^{\sum_i \varepsilon_i}
\Pr[\mathcal{M}(\mathbf{D}') \in \mathcal{S}]$. -/
theorem laplace_jointProductMechanism_tightness {k : ℕ} {f : Fin k → Finset R → ℝ}
    {ε : Fin k → ℝ} (hε : ∀ i, 0 < ε i) {D D' : Fin k → Finset R}
    (hD : ∀ i, f i (D i) = 1) (hD' : ∀ i, f i (D' i) = 0) :
    (jointProductMechanism (fun i ↦ siloLaplaceMechanism (f i) (ε i)) D).real
        (laplaceTightnessEvent k) = (1 / 2 : ℝ) ^ k ∧
      (jointProductMechanism (fun i ↦ siloLaplaceMechanism (f i) (ε i)) D').real
        (laplaceTightnessEvent k) = (1 / 2 : ℝ) ^ k * Real.exp (-∑ i : Fin k, ε i) ∧
      0 < (jointProductMechanism (fun i ↦ siloLaplaceMechanism (f i) (ε i)) D').real
        (laplaceTightnessEvent k) ∧
      (jointProductMechanism (fun i ↦ siloLaplaceMechanism (f i) (ε i)) D).real
        (laplaceTightnessEvent k) =
        Real.exp (∑ i : Fin k, ε i) *
          (jointProductMechanism (fun i ↦ siloLaplaceMechanism (f i) (ε i)) D').real
            (laplaceTightnessEvent k) := by
  have _ : ∀ i, IsProbabilityMeasure (siloLaplaceMechanism (f i) (ε i) (D i)) :=
    fun i ↦ isProbabilityMeasure_siloLaplaceMechanism (hε i) (f i) (D i)
  have _ : ∀ i, IsProbabilityMeasure (siloLaplaceMechanism (f i) (ε i) (D' i)) :=
    fun i ↦ isProbabilityMeasure_siloLaplaceMechanism (hε i) (f i) (D' i)
  have hMD :
      (jointProductMechanism (fun i ↦ siloLaplaceMechanism (f i) (ε i)) D).real
        (laplaceTightnessEvent k) = (1 / 2 : ℝ) ^ k := by
    rw [jointProductMechanism_apply, laplaceTightnessEvent_def, measureReal_def, Measure.pi_pi,
      ENNReal.toReal_prod]
    have hprod : (∏ i : Fin k, ((siloLaplaceMechanism (f i) (ε i) (D i)) (Ioi 1)).toReal) =
        ∏ _i : Fin k, (1 / 2 : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [← measureReal_def, siloLaplaceMechanism_real_Ioi_one_of_eq_one (hε i) (hD i)]
    rw [hprod, Finset.prod_const, Finset.card_fin]
  have hMD' :
      (jointProductMechanism (fun i ↦ siloLaplaceMechanism (f i) (ε i)) D').real
        (laplaceTightnessEvent k) = (1 / 2 : ℝ) ^ k * Real.exp (-∑ i : Fin k, ε i) := by
    rw [jointProductMechanism_apply, laplaceTightnessEvent_def, measureReal_def, Measure.pi_pi,
      ENNReal.toReal_prod]
    have hprod : (∏ i : Fin k, ((siloLaplaceMechanism (f i) (ε i) (D' i)) (Ioi 1)).toReal) =
        ∏ i : Fin k, ((1 / 2 : ℝ) * Real.exp (-ε i)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [← measureReal_def, siloLaplaceMechanism_real_Ioi_one_of_eq_zero (hε i) (hD' i)]; ring
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
      Finset.sum_neg_distrib]
  refine ⟨hMD, hMD', by rw [hMD']; positivity, ?_⟩
  rw [hMD, hMD']
  calc
    (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (Real.exp (∑ i : Fin k, ε i) *
        Real.exp (-∑ i : Fin k, ε i)) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (∑ i : Fin k, ε i) *
        ((1 / 2 : ℝ) ^ k * Real.exp (-∑ i : Fin k, ε i)) := by ring

private lemma abs_card_sub_card_le_one_of_personSiloAdj [DecidableEq P] [DecidableEq R]
    {owner : R → P} {D D' : Finset R}
    (hD : SingleRecordSilo owner D) (hD' : SingleRecordSilo owner D')
    (hadj : PersonSiloAdj owner D D') :
    |(D.card : ℝ) - (D'.card : ℝ)| ≤ 1 := by
  rcases personSiloAdj_iff.mp hadj with ⟨p, hp⟩
  have hother : D.filter (fun r ↦ ¬owner r = p) = D'.filter (fun r ↦ ¬owner r = p) := by
    ext r; simp only [Finset.mem_filter]
    exact and_congr_left fun hr ↦ personSiloAdjAt_iff_other_records_eq.mp hp r hr
  have hsplitD : D.card =
      (personRecords owner D p).card + (D.filter (fun r ↦ ¬owner r = p)).card := by
    rw [personRecords_def, ← Finset.card_filter_add_card_filter_not (fun r ↦ owner r = p)]
  have hsplitD' : D'.card =
      (personRecords owner D' p).card + (D'.filter (fun r ↦ ¬owner r = p)).card := by
    rw [personRecords_def, ← Finset.card_filter_add_card_filter_not (fun r ↦ owner r = p)]
  have hdiff : (D.card : ℝ) - (D'.card : ℝ) =
      ((personRecords owner D p).card : ℝ) - ((personRecords owner D' p).card : ℝ) := by
    rw [hsplitD, hsplitD', hother]; push_cast; ring
  rw [hdiff, abs_le]
  have h0D : (0 : ℝ) ≤ ((personRecords owner D p).card : ℝ) := Nat.cast_nonneg _
  have h0D' : (0 : ℝ) ≤ ((personRecords owner D' p).card : ℝ) := Nat.cast_nonneg _
  have h1D : ((personRecords owner D p).card : ℝ) ≤ 1 :=
    by exact_mod_cast singleRecordSilo_iff.mp hD p
  have h1D' : ((personRecords owner D' p).card : ℝ) ≤ 1 :=
    by exact_mod_cast singleRecordSilo_iff.mp hD' p
  constructor <;> linarith

/-- **Concrete witness for Theorem 3**:
For any `owner : R → P`, `r₀ : R`, and $\varepsilon_i > 0$, the single-record cross-silo adjacent
datasets $D_i = \{r_0\}$ and $D_i' = \emptyset$ and record-count Laplace mechanisms
$M_i(S) = \mathrm{Lap}(|S|, 1 / \varepsilon_i)$ satisfy `SingleRecordTuple`, `PersonCrossSiloAdj`,
`IsSiloPersonDP`, `IsXSPDP`, and exact tightness equality on `laplaceTightnessEvent k`. -/
theorem exists_singleRecord_laplace_xspdp_tightness [DecidableEq P] [DecidableEq R]
    {k : ℕ} (owner : R → P) (r₀ : R) {ε : Fin k → ℝ} (hε : ∀ i, 0 < ε i) :
    ∃ (D D' : Fin k → Finset R) (M : Fin k → Finset R → Measure ℝ),
      SingleRecordTuple owner D ∧
      SingleRecordTuple owner D' ∧
      PersonCrossSiloAdj owner D D' ∧
      (∀ i, IsSiloPersonDP owner (M i) (ε i) 0) ∧
      IsXSPDP owner (jointProductMechanism M) (∑ i : Fin k, ε i) 0 ∧
      0 < (jointProductMechanism M D').real (laplaceTightnessEvent k) ∧
      (jointProductMechanism M D).real (laplaceTightnessEvent k) =
        Real.exp (∑ i : Fin k, ε i) *
          (jointProductMechanism M D').real (laplaceTightnessEvent k) := by
  let D : Fin k → Finset R := fun _ ↦ {r₀}
  let D' : Fin k → Finset R := fun _ ↦ ∅
  let f : Finset R → ℝ := fun S ↦ (S.card : ℝ)
  let M : Fin k → Finset R → Measure ℝ := fun i ↦ siloLaplaceMechanism f (ε i)
  have hSR_D : SingleRecordTuple owner D := by
    rw [singleRecordTuple_iff]; intro _; rw [singleRecordSilo_iff]; intro p; rw [personRecords_def]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_singleton r₀)
  have hSR_D' : SingleRecordTuple owner D' :=
    singleRecordTuple_iff.mpr fun _ ↦ singleRecordSilo_empty owner
  have hadj : PersonCrossSiloAdj owner D D' := by
    rw [personCrossSiloAdj_iff_exists_personSiloAdjAt]
    refine ⟨owner r₀, fun _ ↦ personSiloAdjAt_iff_other_records_eq.mpr fun r hr ↦ ?_⟩
    simp only [D, D', Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro rfl; exact hr rfl
  have hDP_i : ∀ i : Fin k, IsSiloPersonDP owner (M i) (ε i) 0 := fun i ↦
    isSiloPersonDP_siloLaplaceMechanism (hε i) fun _ _ h1 h2 ha ↦
      abs_card_sub_card_le_one_of_personSiloAdj h1 h2 ha
  have hXSP : IsXSPDP owner (jointProductMechanism M) (∑ i : Fin k, ε i) 0 :=
    isXSPDP_jointProductMechanism_pure
      (fun i S ↦ isProbabilityMeasure_siloLaplaceMechanism (hε i) f S) hDP_i
  have htight := laplace_jointProductMechanism_tightness (f := fun _ ↦ f) hε
    (D := D) (D' := D') (fun _ ↦ by simp [D, f]) (fun _ ↦ by simp [D', f])
  exact ⟨D, D', M, hSR_D, hSR_D', hadj, hDP_i, hXSP, htight.2.2.1, htight.2.2.2⟩

end LaplaceTightness

/-! ### Section 5 and Appendix B: Information Synergy — The XOR Construction -/

section XorSynergy

/-- Bernoulli measure $\mathrm{Bern}(q)$ on `Bool` placing mass $q$ on `true` ($1$) and mass
$1 - q$ on `false` ($0$) for $q \in [0, 1]$. -/
noncomputable def bernoulliBoolMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - q) • Measure.dirac false + ENNReal.ofReal q • Measure.dirac true

lemma bernoulliBoolMeasure_def (q : ℝ) :
    bernoulliBoolMeasure q =
      ENNReal.ofReal (1 - q) • Measure.dirac false + ENNReal.ofReal q • Measure.dirac true := by
  rfl

theorem isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q) := by
  refine ⟨?_⟩
  rw [bernoulliBoolMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one]

instance instIsProbabilityMeasureBernoulliRrFlipProb (ε : ℝ) :
    IsProbabilityMeasure (bernoulliBoolMeasure (rrFlipProb ε)) :=
  isProbabilityMeasure_bernoulliBoolMeasure (rrFlipProb_nonneg ε) (rrFlipProb_le_one ε)

@[simp]
lemma bernoulliBoolMeasure_real_singleton {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    (bernoulliBoolMeasure q).real {b} = if b then q else 1 - q := by
  rw [measureReal_def, bernoulliBoolMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b), smul_eq_mul, smul_eq_mul]
  cases b <;> simp [hq0, sub_nonneg.mpr hq1]

@[simp]
lemma uniformBoolMeasure_real_singleton (b : Bool) :
    uniformBoolMeasure.real {b} = 1 / 2 := by
  rw [measureReal_def, uniformBoolMeasure_singleton]; norm_num

/-- Sample space $\Omega_{\mathrm{xor}} = \mathrm{Bool}^4$ for the 2-silo XOR + randomized-response
construction, with coordinates $(Z, U, E_1, E_2)$. -/
abbrev XorOmega : Type := Bool × Bool × Bool × Bool

/-- Joint product distribution of $(Z, U, E_1, E_2)$ on `XorOmega`, where
$Z, U \sim \mathrm{Bern}(1/2)$ i.i.d. and $E_1, E_2 \sim \mathrm{Bern}(q(\varepsilon))$ i.i.d.
(`\label{prop:synergy}`, lines 487--492; `\label{app:prop2}`, lines 1301--1303). -/
noncomputable def xorSynergyMeasure (ε : ℝ) : Measure XorOmega :=
  uniformBoolMeasure.prod
    (uniformBoolMeasure.prod
      ((bernoulliBoolMeasure (rrFlipProb ε)).prod (bernoulliBoolMeasure (rrFlipProb ε))))

lemma xorSynergyMeasure_def (ε : ℝ) :
    xorSynergyMeasure ε =
      uniformBoolMeasure.prod
        (uniformBoolMeasure.prod
          ((bernoulliBoolMeasure (rrFlipProb ε)).prod (bernoulliBoolMeasure (rrFlipProb ε)))) := by
  rfl

instance instIsProbabilityMeasureXorSynergyMeasure (ε : ℝ) :
    IsProbabilityMeasure (xorSynergyMeasure ε) := by
  rw [xorSynergyMeasure_def]; infer_instance

/-- Target sensitive attribute $Z(\omega) = \omega.1$. -/
def xorZ (ω : XorOmega) : Bool := ω.1

/-- Shared secret mask bit $U(\omega) = \omega.2.1$. -/
def xorU (ω : XorOmega) : Bool := ω.2.1

/-- First silo's randomized-response noise bit $E_1(\omega) = \omega.2.2.1$. -/
def xorE₁ (ω : XorOmega) : Bool := ω.2.2.1

/-- Second silo's randomized-response noise bit $E_2(\omega) = \omega.2.2.2$. -/
def xorE₂ (ω : XorOmega) : Bool := ω.2.2.2

/-- First silo's local attribute $X_1 = U$ (`\label{prop:synergy}`, line 489). -/
def xorX₁ (ω : XorOmega) : Bool := xorU ω

/-- Second silo's local attribute $X_2 = Z \oplus U$ (`\label{prop:synergy}`, line 489). -/
def xorX₂ (ω : XorOmega) : Bool := bne (xorZ ω) (xorU ω)

/-- First silo's published output $Y_1 = X_1 \oplus E_1 = U \oplus E_1$
(`\label{prop:synergy}`, line 491). -/
def xorY₁ (ω : XorOmega) : Bool := bne (xorX₁ ω) (xorE₁ ω)

/-- Second silo's published output $Y_2 = X_2 \oplus E_2 = (Z \oplus U) \oplus E_2$
(`\label{prop:synergy}`, line 491). -/
def xorY₂ (ω : XorOmega) : Bool := bne (xorX₂ ω) (xorE₂ ω)

/-- Effective binary-symmetric crossover probability $2 p(\varepsilon) q(\varepsilon)$ of the
combined XOR noise $E_1 \oplus E_2$ (`\label{prop:synergy}`, line 496; `\label{app:prop2}`). -/
noncomputable def xorNoiseProb (ε : ℝ) : ℝ :=
  2 * rrKeepProb ε * rrFlipProb ε

lemma xorNoiseProb_def (ε : ℝ) :
    xorNoiseProb ε = 2 * rrKeepProb ε * rrFlipProb ε := by rfl

@[simp]
lemma xorNoiseProb_zero : xorNoiseProb 0 = 1 / 2 := by
  rw [xorNoiseProb_def, rrKeepProb_zero, rrFlipProb_zero]; norm_num

theorem xorNoiseProb_pos (ε : ℝ) : 0 < xorNoiseProb ε := by
  rw [xorNoiseProb_def]
  have h1 := rrKeepProb_pos ε; have h2 := rrFlipProb_pos ε; positivity

theorem one_sub_two_mul_xorNoiseProb (ε : ℝ) :
    1 - 2 * xorNoiseProb ε = (1 - 2 * rrFlipProb ε) ^ 2 := by
  rw [xorNoiseProb_def, rrKeepProb_def]; ring

theorem xorNoiseProb_le_half (ε : ℝ) : xorNoiseProb ε ≤ 1 / 2 := by
  have hsq : 0 ≤ (1 - 2 * rrFlipProb ε) ^ 2 := sq_nonneg _
  linarith [one_sub_two_mul_xorNoiseProb ε]

theorem xorNoiseProb_lt_half {ε : ℝ} (hε : 0 < ε) : xorNoiseProb ε < 1 / 2 := by
  have hq : rrFlipProb ε < 1 / 2 := rrFlipProb_lt_half hε
  have hsq : 0 < (1 - 2 * rrFlipProb ε) ^ 2 := sq_pos_of_ne_zero (by linarith)
  linarith [one_sub_two_mul_xorNoiseProb ε]

theorem xorNoiseProb_lt_half_of_ne_zero {ε : ℝ} (hε : ε ≠ 0) : xorNoiseProb ε < 1 / 2 := by
  have hne : 1 - 2 * rrFlipProb ε ≠ 0 := by
    rw [rrFlipProb_def]
    have hpos : (0 : ℝ) < 1 + Real.exp ε := by positivity
    have hexp : Real.exp ε ≠ 1 := mt (Real.exp_eq_one_iff ε).mp hε
    intro h0
    apply hexp
    have h1 := congr_arg (· * (1 + Real.exp ε)) h0
    rw [sub_mul, one_mul, mul_assoc, one_div_mul_cancel hpos.ne', mul_one, zero_mul] at h1
    linarith
  have hsq : 0 < (1 - 2 * rrFlipProb ε) ^ 2 := sq_pos_of_ne_zero hne
  linarith [one_sub_two_mul_xorNoiseProb ε]

private lemma xorSynergyMeasure_real_singleton (ε : ℝ) (z u e₁ e₂ : Bool) :
    (xorSynergyMeasure ε).real {(z, u, e₁, e₂)} =
      (1 / 4 : ℝ) * (if e₁ then rrFlipProb ε else rrKeepProb ε) *
        (if e₂ then rrFlipProb ε else rrKeepProb ε) := by
  have hsing : ({(z, u, e₁, e₂)} : Set XorOmega) = {z} ×ˢ ({u} ×ˢ ({e₁} ×ˢ {e₂})) := by
    ext ⟨a, b, c, d⟩; simp [Prod.ext_iff]
  rw [xorSynergyMeasure_def, hsing, measureReal_prod_prod, measureReal_prod_prod,
    measureReal_prod_prod, uniformBoolMeasure_real_singleton, uniformBoolMeasure_real_singleton,
    bernoulliBoolMeasure_real_singleton (rrFlipProb_nonneg ε) (rrFlipProb_le_one ε),
    bernoulliBoolMeasure_real_singleton (rrFlipProb_nonneg ε) (rrFlipProb_le_one ε),
    ← rrKeepProb_def]
  ring

private lemma map_xorSynergyMeasure_real_singleton {α : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ε : ℝ) (f : XorOmega → α) (a : α) :
    ((xorSynergyMeasure ε).map f).real {a} =
      ∑ z : Bool, ∑ u : Bool, ∑ e₁ : Bool, ∑ e₂ : Bool,
        if f (z, u, e₁, e₂) = a then
          (1 / 4 : ℝ) * (if e₁ then rrFlipProb ε else rrKeepProb ε) *
            (if e₂ then rrFlipProb ε else rrKeepProb ε)
        else 0 := by
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton a)]
  have hset : (f ⁻¹' {a}) = ↑(Finset.univ.filter (fun ω : XorOmega ↦ f ω = a)) := by ext ω; simp
  rw [hset, ← sum_measureReal_singleton, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  rw [xorSynergyMeasure_real_singleton]

private lemma rrFlipProb_add_rrKeepProb (ε : ℝ) : rrFlipProb ε + rrKeepProb ε = 1 := by
  rw [rrKeepProb_def]; ring

private lemma map_xorZ_real_singleton (ε : ℝ) (z : Bool) :
    ((xorSynergyMeasure ε).map xorZ).real {z} = 1 / 2 := by
  rw [map_xorSynergyMeasure_real_singleton]
  have h := rrFlipProb_add_rrKeepProb ε
  cases z <;> simp [xorZ] <;> nlinarith

private lemma map_xorY₁_real_singleton (ε : ℝ) (y : Bool) :
    ((xorSynergyMeasure ε).map xorY₁).real {y} = 1 / 2 := by
  rw [map_xorSynergyMeasure_real_singleton]
  have h := rrFlipProb_add_rrKeepProb ε
  cases y <;> simp [xorY₁, xorX₁, xorU, xorE₁] <;> nlinarith

private lemma map_xorY₂_real_singleton (ε : ℝ) (y : Bool) :
    ((xorSynergyMeasure ε).map xorY₂).real {y} = 1 / 2 := by
  rw [map_xorSynergyMeasure_real_singleton]
  have h := rrFlipProb_add_rrKeepProb ε
  cases y <;> simp [xorY₂, xorX₂, xorZ, xorU, xorE₂] <;> nlinarith

private lemma map_xorZ_xorY₁_real_singleton (ε : ℝ) (z y : Bool) :
    ((xorSynergyMeasure ε).map (fun ω ↦ (xorZ ω, xorY₁ ω))).real {(z, y)} = 1 / 4 := by
  rw [map_xorSynergyMeasure_real_singleton]
  have h := rrFlipProb_add_rrKeepProb ε
  cases z <;> cases y <;> simp [xorZ, xorY₁, xorX₁, xorU, xorE₁] <;> nlinarith

private lemma map_xorZ_xorY₂_real_singleton (ε : ℝ) (z y : Bool) :
    ((xorSynergyMeasure ε).map (fun ω ↦ (xorZ ω, xorY₂ ω))).real {(z, y)} = 1 / 4 := by
  rw [map_xorSynergyMeasure_real_singleton]
  have h := rrFlipProb_add_rrKeepProb ε
  cases z <;> cases y <;> simp [xorZ, xorY₂, xorX₂, xorU, xorE₂] <;> nlinarith

private lemma measure_eq_of_real_singleton_eq {α : Type*} [Countable α] [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : α, μ.real {a} = ν.real {a}) : μ = ν :=
  Measure.ext_of_singleton fun a ↦ by
    rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν), h a]

/-- **Proposition 2(a) (`\label{prop:synergy}`, line 495; `\label{app:prop2}`, line 1308)**:
In the XOR+RR construction, $I(Z; Y_1) = 0$. -/
theorem mutualInfoRV_xorZ_xorY₁ (ε : ℝ) :
    mutualInfoRV xorZ xorY₁ (xorSynergyMeasure ε) = 0 := by
  let ρ := (xorSynergyMeasure ε).map fun ω ↦ (xorZ ω, xorY₁ ω)
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  rw [mutualInfoRV_def, mutualInfo_eq_zero_iff]
  refine measure_eq_of_real_singleton_eq fun ⟨z, y⟩ ↦ ?_
  have hfst : ρ.fst = (xorSynergyMeasure ε).map xorZ := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_finite _)]; rfl
  have hsnd : ρ.snd = (xorSynergyMeasure ε).map xorY₁ := by
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_finite _)]; rfl
  have hprod : ({(z, y)} : Set (Bool × Bool)) = {z} ×ˢ {y} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [hprod, measureReal_prod_prod, hfst, hsnd, ← hprod,
    map_xorZ_xorY₁_real_singleton, map_xorZ_real_singleton, map_xorY₁_real_singleton]
  norm_num

/-- **Proposition 2(a) (`\label{prop:synergy}`, line 495; `\label{app:prop2}`, line 1312)**:
In the XOR+RR construction, $I(Z; Y_2) = 0$. -/
theorem mutualInfoRV_xorZ_xorY₂ (ε : ℝ) :
    mutualInfoRV xorZ xorY₂ (xorSynergyMeasure ε) = 0 := by
  let ρ := (xorSynergyMeasure ε).map fun ω ↦ (xorZ ω, xorY₂ ω)
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  rw [mutualInfoRV_def, mutualInfo_eq_zero_iff]
  refine measure_eq_of_real_singleton_eq fun ⟨z, y⟩ ↦ ?_
  have hfst : ρ.fst = (xorSynergyMeasure ε).map xorZ := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_finite _)]; rfl
  have hsnd : ρ.snd = (xorSynergyMeasure ε).map xorY₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_finite _)]; rfl
  have hprod : ({(z, y)} : Set (Bool × Bool)) = {z} ×ˢ {y} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [hprod, measureReal_prod_prod, hfst, hsnd, ← hprod,
    map_xorZ_xorY₂_real_singleton, map_xorZ_real_singleton, map_xorY₂_real_singleton]
  norm_num

/-- **Proposition 2(a) independence (`\label{app:prop2}`, line 1308)**:
$Z$ and $Y_1$ are statistically independent under `xorSynergyMeasure ε`. -/
theorem indepFun_xorZ_xorY₁ (ε : ℝ) :
    xorZ ⟂ᵢ[xorSynergyMeasure ε] xorY₁ :=
  (mutualInfoRV_eq_zero_iff_indepFun (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable).mp (mutualInfoRV_xorZ_xorY₁ ε)

/-- **Proposition 2(a) independence (`\label{app:prop2}`, line 1312)**:
$Z$ and $Y_2$ are statistically independent under `xorSynergyMeasure ε`. -/
theorem indepFun_xorZ_xorY₂ (ε : ℝ) :
    xorZ ⟂ᵢ[xorSynergyMeasure ε] xorY₂ :=
  (mutualInfoRV_eq_zero_iff_indepFun (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable).mp (mutualInfoRV_xorZ_xorY₂ ε)

/-- Pointwise XOR cancellation identity:
$Y_1 \oplus Y_2 = (U \oplus E_1) \oplus (Z \oplus U \oplus E_2) = Z \oplus (E_1 \oplus E_2)$
(`\label{prop:synergy}`, line 515; `\label{app:prop2}`, line 1315). -/
theorem bne_xorY₁_xorY₂_eq (ω : XorOmega) :
    bne (xorY₁ ω) (xorY₂ ω) = bne (xorZ ω) (bne (xorE₁ ω) (xorE₂ ω)) := by
  rcases ω with ⟨z, u, e₁, e₂⟩; revert z u e₁ e₂; decide

private lemma rrKeepProb_sq_add_rrFlipProb_sq (ε : ℝ) :
    rrKeepProb ε ^ 2 + rrFlipProb ε ^ 2 = 1 - xorNoiseProb ε := by
  have h := rrFlipProb_add_rrKeepProb ε; rw [xorNoiseProb_def]; nlinarith

private lemma map_bne_xorY₁_xorY₂_real_singleton (ε : ℝ) (w : Bool) :
    ((xorSynergyMeasure ε).map (fun ω ↦ bne (xorY₁ ω) (xorY₂ ω))).real {w} = 1 / 2 := by
  rw [map_xorSynergyMeasure_real_singleton]
  have h := rrFlipProb_add_rrKeepProb ε
  cases w <;> simp [xorY₁, xorY₂, xorX₁, xorX₂, xorZ, xorU, xorE₁, xorE₂] <;> nlinarith

private lemma map_xorZ_bne_real_singleton (ε : ℝ) (z w : Bool) :
    ((xorSynergyMeasure ε).map (fun ω ↦ (xorZ ω, bne (xorY₁ ω) (xorY₂ ω)))).real {(z, w)} =
      if z = w then (1 - xorNoiseProb ε) / 2 else xorNoiseProb ε / 2 := by
  rw [map_xorSynergyMeasure_real_singleton]
  have hsq := rrKeepProb_sq_add_rrFlipProb_sq ε
  have hxor := xorNoiseProb_def ε
  cases z <;> cases w <;> simp [xorZ, xorY₁, xorY₂, xorX₁, xorX₂, xorU, xorE₁, xorE₂] <;> linarith

private lemma map_xorY₁_xorY₂_real_singleton (ε : ℝ) (y₁ y₂ : Bool) :
    ((xorSynergyMeasure ε).map (fun ω ↦ (xorY₁ ω, xorY₂ ω))).real {(y₁, y₂)} = 1 / 4 := by
  rw [map_xorSynergyMeasure_real_singleton]
  have h := rrFlipProb_add_rrKeepProb ε
  cases y₁ <;> cases y₂ <;>
    simp [xorY₁, xorY₂, xorX₁, xorX₂, xorZ, xorU, xorE₁, xorE₂] <;> nlinarith

private lemma map_xorZ_pair_real_singleton (ε : ℝ) (z y₁ y₂ : Bool) :
    ((xorSynergyMeasure ε).map (fun ω ↦ (xorZ ω, (xorY₁ ω, xorY₂ ω)))).real {(z, (y₁, y₂))} =
      if bne y₁ y₂ = z then (1 - xorNoiseProb ε) / 4 else xorNoiseProb ε / 4 := by
  rw [map_xorSynergyMeasure_real_singleton]
  have hsq := rrKeepProb_sq_add_rrFlipProb_sq ε
  have hxor := xorNoiseProb_def ε
  cases z <;> cases y₁ <;> cases y₂ <;>
    simp [xorZ, xorY₁, xorY₂, xorX₁, xorX₂, xorU, xorE₁, xorE₂] <;> linarith

private lemma negMulLog_half : Real.negMulLog (1 / 2 : ℝ) = Real.log 2 / 2 := by
  rw [Real.negMulLog, one_div, Real.log_inv]; ring

private lemma negMulLog_quarter : Real.negMulLog (1 / 4 : ℝ) = Real.log 2 / 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [Real.negMulLog, one_div, Real.log_inv, h4, Real.log_pow]; push_cast; ring

private lemma two_mul_negMulLog_div_two_add (r : ℝ) :
    2 * Real.negMulLog ((1 - r) / 2) + 2 * Real.negMulLog (r / 2) =
      Real.binEntropy r + Real.log 2 := by
  have h1 : (1 - r) / 2 = (1 - r) * (1 / 2) := by ring
  have h2 : r / 2 = r * (1 / 2) := by ring
  rw [h1, h2, Real.negMulLog_mul, Real.negMulLog_mul, negMulLog_half,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

private lemma four_mul_negMulLog_div_four_add (r : ℝ) :
    4 * Real.negMulLog ((1 - r) / 4) + 4 * Real.negMulLog (r / 4) =
      Real.binEntropy r + 2 * Real.log 2 := by
  have h1 : (1 - r) / 4 = (1 - r) * (1 / 4) := by ring
  have h2 : r / 4 = r * (1 / 4) := by ring
  rw [h1, h2, Real.negMulLog_mul, Real.negMulLog_mul, negMulLog_quarter,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- The Shannon entropy of $Z$ under `xorSynergyMeasure ε` is $\ln 2$ nats. -/
theorem shannonEntropyRVReal_xorZ (ε : ℝ) :
    shannonEntropyRVReal xorZ (xorSynergyMeasure ε) = Real.log 2 := by
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool,
    map_xorZ_real_singleton, map_xorZ_real_singleton, negMulLog_half]
  ring

/-- **Proposition 2(b) (`\label{prop:synergy}`, line 496; `\label{app:prop2}`, lines 1320--1325)**:
In nats, $I(Z; Y_1 \oplus Y_2) = \ln 2 - H_{\mathrm{b,nats}}(2 p(\varepsilon) q(\varepsilon))$. -/
theorem toReal_mutualInfoRV_xorZ_bne (ε : ℝ) :
    (mutualInfoRV xorZ (fun ω ↦ bne (xorY₁ ω) (xorY₂ ω)) (xorSynergyMeasure ε)).toReal =
      Real.log 2 - Real.binEntropy (xorNoiseProb ε) := by
  rw [toReal_mutualInfoRV_eq_add_sub_joint (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable, shannonEntropyRVReal_xorZ]
  have hW : shannonEntropyRVReal (fun ω ↦ bne (xorY₁ ω) (xorY₂ ω)) (xorSynergyMeasure ε) =
      Real.log 2 := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool,
      map_bne_xorY₁_xorY₂_real_singleton, map_bne_xorY₁_xorY₂_real_singleton, negMulLog_half]
    ring
  have hZW :
      shannonEntropyRVReal (fun ω ↦ (xorZ ω, bne (xorY₁ ω) (xorY₂ ω))) (xorSynergyMeasure ε) =
        Real.binEntropy (xorNoiseProb ε) + Real.log 2 := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, map_xorZ_bne_real_singleton, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
    linarith [two_mul_negMulLog_div_two_add (xorNoiseProb ε)]
  rw [hW, hZW]; ring

/-- **Proposition 2(b) (`\label{prop:synergy}`, line 496; `\label{app:prop2}`, lines 1320--1325)**:
In nats, $I(Z; Y_1, Y_2) = \ln 2 - H_{\mathrm{b,nats}}(2 p(\varepsilon) q(\varepsilon)) =
I(Z; Y_1 \oplus Y_2)$. -/
theorem toReal_mutualInfoRV_xorZ_pair (ε : ℝ) :
    (mutualInfoRV xorZ (fun ω ↦ (xorY₁ ω, xorY₂ ω)) (xorSynergyMeasure ε)).toReal =
      Real.log 2 - Real.binEntropy (xorNoiseProb ε) ∧
    (mutualInfoRV xorZ (fun ω ↦ (xorY₁ ω, xorY₂ ω)) (xorSynergyMeasure ε)).toReal =
      (mutualInfoRV xorZ (fun ω ↦ bne (xorY₁ ω) (xorY₂ ω)) (xorSynergyMeasure ε)).toReal := by
  have hpair :
      (mutualInfoRV xorZ (fun ω ↦ (xorY₁ ω, xorY₂ ω)) (xorSynergyMeasure ε)).toReal =
        Real.log 2 - Real.binEntropy (xorNoiseProb ε) := by
    rw [toReal_mutualInfoRV_eq_add_sub_joint (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable, shannonEntropyRVReal_xorZ]
    have hY : shannonEntropyRVReal (fun ω ↦ (xorY₁ ω, xorY₂ ω)) (xorSynergyMeasure ε) =
        2 * Real.log 2 := by
      rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, map_xorY₁_xorY₂_real_singleton, negMulLog_quarter]
      ring
    have hZY :
        shannonEntropyRVReal (fun ω ↦ (xorZ ω, (xorY₁ ω, xorY₂ ω))) (xorSynergyMeasure ε) =
          Real.binEntropy (xorNoiseProb ε) + 2 * Real.log 2 := by
      rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, map_xorZ_pair_real_singleton,
        Bool.bne_true, Bool.bne_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      linarith [four_mul_negMulLog_div_four_add (xorNoiseProb ε)]
    rw [hY, hZY]; ring
  exact ⟨hpair, hpair.trans (toReal_mutualInfoRV_xorZ_bne ε).symm⟩

/-- **Proposition 2(b) strict positivity (`\label{prop:synergy}`, line 496)**:
For every $\varepsilon > 0$, $I(Z; Y_1, Y_2) > 0$. -/
theorem toReal_mutualInfoRV_xorZ_pair_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (mutualInfoRV xorZ (fun ω ↦ (xorY₁ ω, xorY₂ ω)) (xorSynergyMeasure ε)).toReal := by
  rw [(toReal_mutualInfoRV_xorZ_pair ε).1, sub_pos, Real.binEntropy_lt_log_two]
  linarith [xorNoiseProb_lt_half hε]

/-- **Section 5 PID Remark (lines 531--536) & Proposition 2(b) in nats and bits**:
In the XOR+RR construction, redundancy vanishes ($\mathrm{Red} = 0$), pure synergy equals the
synergy gap $\mathrm{Syn} = \Delta_{\mathrm{syn}} = \ln 2 - H_{\mathrm{b,nats}}(2pq)$, and in bits
$\Delta_{\mathrm{syn}} / \ln 2 = 1 - H_{\mathrm{b,nats}}(2pq) / \ln 2$. -/
theorem pid_xor_synergy (ε : ℝ) :
    pidRedundancy xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) = 0 ∧
      pidSynergy xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) =
        Real.log 2 - Real.binEntropy (xorNoiseProb ε) ∧
      synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) =
        Real.log 2 - Real.binEntropy (xorNoiseProb ε) ∧
      synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) / Real.log 2 =
        1 - Real.binEntropy (xorNoiseProb ε) / Real.log 2 := by
  have h1 : (mutualInfoRV xorZ xorY₁ (xorSynergyMeasure ε)).toReal = 0 := by
    simp [mutualInfoRV_xorZ_xorY₁]
  have h2 : (mutualInfoRV xorZ xorY₂ (xorSynergyMeasure ε)).toReal = 0 := by
    simp [mutualInfoRV_xorZ_xorY₂]
  obtain ⟨hred, hsyn, hgap⟩ := pidSynergy_eq_mutualInfo_of_zero h1 h2
  rw [(toReal_mutualInfoRV_xorZ_pair ε).1] at hsyn hgap
  refine ⟨hred, hsyn, hgap, ?_⟩
  rw [hgap, sub_div, div_self (Real.log_pos (by norm_num)).ne']

/-- For every $\varepsilon > 0$, the XOR+RR synergy gap $\Delta_{\mathrm{syn}}$ is strictly
positive (both in nats and in bits). -/
theorem synergyGapTwo_xor_pos {ε : ℝ} (hε : 0 < ε) :
    0 < synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) ∧
      0 < synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) / Real.log 2 := by
  have hpos : 0 < synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) := by
    rw [(pid_xor_synergy ε).2.2.1, ← (toReal_mutualInfoRV_xorZ_pair ε).1]
    exact toReal_mutualInfoRV_xorZ_pair_pos hε
  exact ⟨hpos, div_pos hpos (Real.log_pos (by norm_num))⟩

/-! ### Proposition 2(c) and Appendix B Step-2: Small- and Large-$\varepsilon$ Limits -/

private lemma tendsto_log_two_sub_binEntropy_div_sq :
    Tendsto (fun t : ℝ ↦ (Real.log 2 - Real.binEntropy (2⁻¹ - t)) / t ^ 2) (𝓝[≠] 0) (𝓝 2) := by
  let f : ℝ → ℝ := fun t ↦ Real.log 2 - Real.binEntropy (2⁻¹ - t)
  let f' : ℝ → ℝ := fun t ↦ Real.log (2⁻¹ + t) - Real.log (2⁻¹ - t)
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  let g' : ℝ → ℝ := fun t ↦ 2 * t
  have hff' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasDerivAt f (f' t) t := by
    have hIoo : Ioo (-2⁻¹ : ℝ) 2⁻¹ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hIoo] with t ht
    have hp0 : (2⁻¹ : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hp1 : (2⁻¹ : ℝ) - t ≠ 1 := by linarith [ht.1]
    have hbin := (Real.hasDerivAt_binEntropy hp0 hp1).comp t
      ((hasDerivAt_const t (2⁻¹ : ℝ)).sub (hasDerivAt_id t))
    have h1 : (1 : ℝ) - (2⁻¹ - t) = 2⁻¹ + t := by ring
    convert hbin.const_sub (Real.log 2) using 1
    · rfl
    · dsimp only [f']; rw [h1]; ring
  have hgg' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasDerivAt g (g' t) t := by
    filter_upwards with t; simpa [g, g'] using hasDerivAt_pow 2 t
  have hg' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g' t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    exact mul_ne_zero two_ne_zero ht
  have hf0 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous f := by dsimp only [f]; fun_prop
    have hval : f 0 = 0 := by simp [f]
    simpa [hval] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hg0 : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous g := by fun_prop
    have hval : g 0 = 0 := by simp [g]
    simpa [hval] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hderiv_f' : HasDerivAt f' 4 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (2⁻¹ + t)) ((0 + 1) / (2⁻¹ + (0 : ℝ))) 0 :=
      ((hasDerivAt_const (0 : ℝ) (2⁻¹ : ℝ)).add (hasDerivAt_id 0)).log (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (2⁻¹ - t)) ((0 - 1) / (2⁻¹ - (0 : ℝ))) 0 :=
      ((hasDerivAt_const (0 : ℝ) (2⁻¹ : ℝ)).sub (hasDerivAt_id 0)).log (by norm_num)
    convert h1.sub h2 using 1; norm_num
  have hslope : Tendsto (fun t : ℝ ↦ f' t / t) (𝓝[≠] 0) (𝓝 4) := by
    have hs := hderiv_f'.tendsto_slope_zero
    have hf'0 : f' 0 = 0 := by simp [f']
    simpa [smul_eq_mul, inv_mul_eq_div, hf'0] using hs
  have hdiv : Tendsto (fun t : ℝ ↦ f' t / g' t) (𝓝[≠] 0) (𝓝 2) := by
    have hEq : (fun t : ℝ ↦ f' t / g' t) = fun t : ℝ ↦ (f' t / t) / 2 := by
      ext t; dsimp only [g']; ring
    rw [hEq]; convert hslope.div_const 2 using 2; norm_num
  exact HasDerivAt.lhopital_zero_nhdsNE hff' hgg' hg' hf0 hg0 hdiv

private lemma tendsto_one_sub_two_rrFlipProb_div :
    Tendsto (fun ε : ℝ ↦ (1 - 2 * rrFlipProb ε) / ε) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hexp : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hslope : Tendsto (fun ε : ℝ ↦ (Real.exp ε - 1) / ε) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hexp.tendsto_slope_zero
  have hden : Tendsto (fun ε : ℝ ↦ 1 / (1 + Real.exp ε)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have hcont : Continuous (fun ε : ℝ ↦ 1 / (1 + Real.exp ε)) :=
      continuous_const.div (continuous_const.add Real.continuous_exp) fun x ↦ by positivity
    have h0 : (1 : ℝ) / (1 + Real.exp 0) = 1 / 2 := by norm_num
    rw [← h0]; exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hEq : (fun ε : ℝ ↦ (1 - 2 * rrFlipProb ε) / ε) =
      fun ε : ℝ ↦ ((Real.exp ε - 1) / ε) * (1 / (1 + Real.exp ε)) := by
    ext ε; rw [rrFlipProb_def]
    have hpos : (0 : ℝ) < 1 + Real.exp ε := by positivity
    field_simp [hpos.ne']; ring
  rw [hEq]; simpa using hslope.mul hden

/-- **Proposition 2(c) in nats (`\label{prop:synergy}`, lines 497--501; `\label{app:prop2}`,
lines 1328--1340)**:
As $\varepsilon \to 0$, $\lim_{\varepsilon \to 0} \Delta_{\mathrm{syn}}(\varepsilon) /
\varepsilon^4 = 1 / 32$. -/
theorem tendsto_synergyGapTwo_xor_div_pow_four_nats :
    Tendsto (fun ε : ℝ ↦ synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) / ε ^ 4)
      (𝓝[≠] 0) (𝓝 (1 / 32)) := by
  let t : ℝ → ℝ := fun ε ↦ 2⁻¹ - xorNoiseProb ε
  have ht_eq : ∀ ε : ℝ, t ε = (1 - 2 * rrFlipProb ε) ^ 2 / 2 := fun ε ↦ by
    dsimp only [t]; linarith [one_sub_two_mul_xorNoiseProb ε]
  have ht_tendsto : Tendsto t (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous t := by
        have hEq : t = fun ε ↦ (1 - 2 * (1 / (1 + Real.exp ε))) ^ 2 / 2 := by
          ext ε; rw [ht_eq, rrFlipProb_def]
        rw [hEq]
        have hdiv : Continuous (fun ε : ℝ ↦ 1 / (1 + Real.exp ε)) :=
          continuous_const.div (continuous_const.add Real.continuous_exp) fun x ↦ by positivity
        exact ((continuous_const.sub (continuous_const.mul hdiv)).pow 2).div_const 2
      have ht0 : t 0 = 0 := by simp [t]
      simpa [ht0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
      rw [mem_compl_singleton_iff]
      have hlt := xorNoiseProb_lt_half_of_ne_zero hε; dsimp only [t]; linarith
  have hcomp :
      Tendsto (fun ε : ℝ ↦ (Real.log 2 - Real.binEntropy (2⁻¹ - t ε)) / (t ε) ^ 2)
        (𝓝[≠] 0) (𝓝 2) :=
    tendsto_log_two_sub_binEntropy_div_sq.comp ht_tendsto
  have ht_div : Tendsto (fun ε : ℝ ↦ t ε / ε ^ 2) (𝓝[≠] 0) (𝓝 (1 / 8)) := by
    have hEq : (fun ε : ℝ ↦ t ε / ε ^ 2) =
        fun ε : ℝ ↦ ((1 - 2 * rrFlipProb ε) / ε) ^ 2 / 2 := by ext ε; rw [ht_eq]; ring
    rw [hEq]; convert (tendsto_one_sub_two_rrFlipProb_div.pow 2).div_const 2 using 2; norm_num
  have hprod :
      Tendsto (fun ε : ℝ ↦
        ((Real.log 2 - Real.binEntropy (2⁻¹ - t ε)) / (t ε) ^ 2) * (t ε / ε ^ 2) ^ 2)
        (𝓝[≠] 0) (𝓝 (2 * (1 / 8 : ℝ) ^ 2)) :=
    hcomp.mul (ht_div.pow 2)
  rw [show (1 / 32 : ℝ) = 2 * (1 / 8 : ℝ) ^ 2 by norm_num]
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  have ht_ne : t ε ≠ 0 := by
    have hlt := xorNoiseProb_lt_half_of_ne_zero hε; dsimp only [t]; linarith
  have hsub : 2⁻¹ - t ε = xorNoiseProb ε := by dsimp only [t]; ring
  rw [(pid_xor_synergy ε).2.2.1, hsub]
  field_simp [ht_ne, hε]

/-- **Proposition 2(c) in bits (`\label{prop:synergy}`, lines 497--501; `\label{app:prop2}`,
lines 1328--1340)**:
As $\varepsilon \to 0$, $\lim_{\varepsilon \to 0} \frac{\Delta_{\mathrm{syn}}(\varepsilon) /
\ln 2}{\varepsilon^4} = \frac{1}{32 \ln 2}$. -/
theorem tendsto_synergyGapTwo_xor_div_pow_four_bits :
    Tendsto
      (fun ε : ℝ ↦ (synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) / Real.log 2) / ε ^ 4)
      (𝓝[≠] 0) (𝓝 (1 / (32 * Real.log 2))) := by
  have hEq :
      (fun ε : ℝ ↦ (synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) / Real.log 2) / ε ^ 4) =
        fun ε : ℝ ↦
          (synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) / ε ^ 4) / Real.log 2 := by
    ext ε; ring
  rw [hEq, show (1 / (32 * Real.log 2) : ℝ) = (1 / 32) / Real.log 2 by ring]
  exact tendsto_synergyGapTwo_xor_div_pow_four_nats.div_const (Real.log 2)

/-- **Appendix B Step-2 in nats (`\label{app:prop2}`, lines 1342--1345)**:
As $\varepsilon \to \infty$, the XOR+RR synergy gap in nats converges to $H(Z) = \ln 2$. -/
theorem tendsto_synergyGapTwo_xor_atTop_nats :
    Tendsto (fun ε : ℝ ↦ synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε))
      atTop (𝓝 (Real.log 2)) := by
  have hq : Tendsto rrFlipProb atTop (𝓝 0) := by
    have hEq : rrFlipProb = fun ε : ℝ ↦ (1 + Real.exp ε)⁻¹ := by ext ε; rw [rrFlipProb_def, one_div]
    rw [hEq]
    exact (tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop).inv_tendsto_atTop
  have hp : Tendsto rrKeepProb atTop (𝓝 1) := by
    have hEq : rrKeepProb = fun ε : ℝ ↦ 1 - rrFlipProb ε := by ext ε; exact rrKeepProb_def ε
    rw [hEq]; simpa using tendsto_const_nhds.sub hq
  have hnoise : Tendsto xorNoiseProb atTop (𝓝 0) := by
    have hEq : xorNoiseProb = fun ε : ℝ ↦ 2 * rrKeepProb ε * rrFlipProb ε := by
      ext ε; exact xorNoiseProb_def ε
    rw [hEq]; simpa using (tendsto_const_nhds.mul hp).mul hq
  have hbin : Tendsto (fun ε : ℝ ↦ Real.binEntropy (xorNoiseProb ε)) atTop (𝓝 0) := by
    rw [← Real.binEntropy_zero]
    exact (Real.binEntropy_continuous.tendsto 0).comp hnoise
  have hEq : (fun ε : ℝ ↦ synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε)) =
      fun ε : ℝ ↦ Real.log 2 - Real.binEntropy (xorNoiseProb ε) := by
    ext ε; exact (pid_xor_synergy ε).2.2.1
  rw [hEq]; simpa using tendsto_const_nhds.sub hbin

/-- **Appendix B Step-2 in bits (`\label{app:prop2}`, lines 1342--1345)**:
As $\varepsilon \to \infty$, the XOR+RR synergy gap in bits converges to $H_{\mathrm{bits}}(Z) = 1$.
-/
theorem tendsto_synergyGapTwo_xor_atTop_bits :
    Tendsto (fun ε : ℝ ↦ synergyGapTwo xorZ xorY₁ xorY₂ (xorSynergyMeasure ε) / Real.log 2)
      atTop (𝓝 1) := by
  rw [show (1 : ℝ) = Real.log 2 / Real.log 2 by rw [div_self (Real.log_pos (by norm_num)).ne']]
  exact tendsto_synergyGapTwo_xor_atTop_nats.div_const (Real.log 2)

end XorSynergy

end Papers.arxiv_2606_16763
