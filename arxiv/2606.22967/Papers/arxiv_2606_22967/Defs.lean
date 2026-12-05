module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Elena Magnanini, "Spatial
   Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation",
   arXiv:2606.22967v1, https://arxiv.org/abs/2606.22967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Coagulation.BorelTanner
public import PaperLib.Analysis.Coagulation.MaximalExistence

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Spatial Smoluchowski Equation, Moment-Control Conditions, and Pre-Gelation Setup

This module formalizes Section 2 of Ivan Kryven and Elena Magnanini,
*Spatial Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation*
(`arXiv:2606.22967v1`, `main.tex` lines 280--394), on the canonical shared carriers in
`PaperLib.Analysis.Coagulation.*`:

1. **Spatial Smoluchowski equation and monodisperse initial data**:
   - general spatial placement Smoluchowski gain/loss/RHS and the size-space
     product kernel $K((i, x), (j, y)) = i j G(x, y)$,
     connected directly to `Coagulation.IsSpatialCoagSol`;
   - normalized monodisperse initial condition $\sum_{i \ge 1} i \lambda_0(i, x) = \lambda_0(1, x)$
     with $\sum_{x \in \mathcal{S}} \lambda_0(1, x) = 1$ (`\label{IC}` /
     `Coagulation.IsMonodisperseIC`);
   - local and global size moments $m_k(x, t)$ and $M_k(t)$ and the gelation
     time $t_{\mathrm{gel}} = \sup \{t > 0 : M_2(t) < \infty\}$.
2. **Pre-gelation maximal existence and blow-up**:
   - `PreGelationSystem`: bundled classical pre-gelation trajectory up to $t_{\mathrm{gel}}$ with
     moment-control regularity on every $[0, T_1) \subset [0, t_{\mathrm{gel}})$ and blow-up
     $\lim_{t \to t_{\mathrm{gel}}^-} M_2(t) = +\infty$ when $t_{\mathrm{gel}} < \infty$;
   - `exists_unique_preGelationSystem` (proving the Norris-type pre-gelation existence, uniqueness,
     and blow-up invoked in `main.tex` lines 338--343 from
     `Coagulation.spatialCoag_maximal_existence` without external axioms), together with
     unconditional local existence on $[0, (e B)^{-1})$ and explicit Borel--Tanner solutions
     (`Coagulation.borelTannerSol`).
3. **Moment-control Assumption and Section 2 Remark**:
   - `HasMomentJustification`, `HasConditionA1`, `HasConditionA2`, plus the sufficient conditions
     from the Section 2 Remark (`main.tex` lines 377--389): automatic satisfaction of `(A1)` on
     finite site sets $\mathcal{S}$ when $m_2(x, \cdot)$ is locally bounded, and under summable
     rows $\sum_y G(x, y) < \infty$ with sitewise bounded $m_2(x, \cdot)$ whenever $M_1(0) < \infty$
     (in particular under `\label{IC}` via $m_1(y, t) \le m_1(y, 0) \le 1$), as well as the
     single-site reduction (`main.tex` lines 391--393).
4. **Joint non-vacuity**: `samplePreGelationSystemFinTwo` constructs an explicit classical spatial
   Smoluchowski solution on `Fin 2` with finite gelation time $t_{\mathrm{gel}} \in (0, \infty)$
   satisfying all hypotheses simultaneously.

## Main declarations

* `Papers.arxiv_2606_22967.generalCoagRHS`: right-hand side of the general mass-weighted spatial
  Smoluchowski equation.
* `Papers.arxiv_2606_22967.multKernel`: multiplicative size-space kernel
  $K((i, x), (j, y)) = i j G(x, y)$.
* `Papers.arxiv_2606_22967.generalCoagRHS_multKernel_eq`: reduction of `\label{SE1}` to
  `\label{SE_prod}` (`Coagulation.spatialCoagRHS`).
* `Papers.arxiv_2606_22967.HasConditionA1`, `Papers.arxiv_2606_22967.HasConditionA2`,
  `Papers.arxiv_2606_22967.HasMomentJustification`: moment-control conditions `(A1)` and `(A2)`.
* `Papers.arxiv_2606_22967.hasConditionA1_of_rowSum_bdd`,
  `Papers.arxiv_2606_22967.hasConditionA1_of_rowSum_bdd_of_M1_fin`,
  `Papers.arxiv_2606_22967.hasConditionA1_of_rowSum_bdd_of_monodisperse`,
  `Papers.arxiv_2606_22967.hasConditionA1_of_finite`,
  `Papers.arxiv_2606_22967.hasConditionA1_subsingleton_iff`: Section 2 Remark and single-site
  reduction.
* `Papers.arxiv_2606_22967.PreGelationSystem`,
  `Papers.arxiv_2606_22967.exists_unique_preGelationSystem`: maximal classical solution up to
  $t_{\mathrm{gel}}$ with second-moment blow-up.
* `Papers.arxiv_2606_22967.samplePreGelationSystemFinTwo`: concrete non-vacuous `Fin 2` witness
  with exact finite gelation time.

## Source correspondence

* `\label{SE1}` (`main.tex:284-297`): `generalCoagGain`, `generalCoagLoss`, `generalCoagRHS`.
* `\label{IC}` (`main.tex:299-303`): `Coagulation.IsMonodisperseIC`,
  `monodisperse_initial_moments`.
* `\label{moments}` (`main.tex:310-315`): `Coagulation.localMoment`, `Coagulation.globalMoment`.
* `\label{def:tg}`, `\label{eq:def:tg}` (`main.tex:319-324`): `Coagulation.gelationTime`,
  `gelationTime_eq_sSup`.
* `\label{kernel}`, `\label{SE_prod}` (`main.tex:326-343`): `multKernel`,
  `generalCoagRHS_multKernel_eq`, `PreGelationSystem`, `exists_unique_preGelationSystem`.
* `\label{ass:moment-justification}` (`main.tex:349-375`): `HasConditionA1`, `HasConditionA2`,
  `HasMomentJustification`.
* Section 2 Remark & non-spatial reduction (`main.tex:377-393`): `hasConditionA1_of_rowSum_bdd`,
  `hasConditionA1_of_rowSum_bdd_of_M1_fin`, `hasConditionA1_of_rowSum_bdd_of_monodisperse`,
  `hasConditionA1_of_finite`, `hasConditionA1_subsingleton_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2606_22967

open Coagulation Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 2.1: General Placement Equation and Multiplicative Reduction -/

section EquationsAndMoments

variable {S : Type*}

/-- Gain term of the general spatial Smoluchowski equation with mass-weighted
site-placement probability $j / i$:
$\sum_{y \in \mathcal{S}} \sum_{j = 1}^{i - 1} \frac{j}{i} K((j, x), (i - j, y))
\lambda_t(j, x) \lambda_t(i - j, y)$. -/
noncomputable def generalCoagGain (K : ℕ+ × S → ℕ+ × S → ℝ)
    (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (i : ℕ+) (x : S) : ℝ :=
  ∑' y : S, ∑ j ∈ Finset.Ico (1 : ℕ+) i,
    (((j : ℕ) : ℝ) / ((i : ℕ) : ℝ)) * K (j, x) (i - j, y) * lam t j x * lam t (i - j) y

/-- Loss term of the general spatial Smoluchowski equation:
$\lambda_t(i, x) \sum_{y \in \mathcal{S}} \sum_{j \ge 1} K((i, x), (j, y)) \lambda_t(j, y)$. -/
noncomputable def generalCoagLoss (K : ℕ+ × S → ℕ+ × S → ℝ)
    (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (i : ℕ+) (x : S) : ℝ :=
  lam t i x * ∑' y : S, ∑' j : ℕ+, K (i, x) (j, y) * lam t j y

/-- Right-hand side of the general spatial Smoluchowski equation. -/
noncomputable def generalCoagRHS (K : ℕ+ × S → ℕ+ × S → ℝ)
    (lam : ℝ → ℕ+ → S → ℝ) (t : ℝ) (i : ℕ+) (x : S) : ℝ :=
  generalCoagGain K lam t i x - generalCoagLoss K lam t i x

/-- Multiplicative size-space coagulation kernel $K((i, x), (j, y)) = i j G(x, y)$. -/
def multKernel (G : S → S → ℝ) (p q : ℕ+ × S) : ℝ :=
  ((p.1 : ℕ) : ℝ) * ((q.1 : ℕ) : ℝ) * G p.2 q.2

@[simp]
theorem multKernel_apply (G : S → S → ℝ) (i j : ℕ+) (x y : S) :
    multKernel G (i, x) (j, y) = ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ) * G x y :=
  rfl

/-- Under the multiplicative size-space kernel $K((i, x), (j, y)) = i j G(x, y)$, the general
spatial Smoluchowski right-hand side coincides identically with the multiplicative
spatial Smoluchowski right-hand side (`\label{SE_prod}` / `Coagulation.spatialCoagRHS`). -/
theorem generalCoagRHS_multKernel_eq (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ)
    (t : ℝ) (i : ℕ+) (x : S) :
    generalCoagRHS (multKernel G) lam t i x = spatialCoagRHS G lam t i x := by
  have hgain : generalCoagGain (multKernel G) lam t i x = spatialCoagGain G lam t i x := by
    rw [generalCoagGain, spatialCoagGain_def]
    refine tsum_congr fun y ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [multKernel_apply]
    ring
  have hloss : generalCoagLoss (multKernel G) lam t i x = spatialCoagLoss G lam t i x := by
    rw [generalCoagLoss, spatialCoagLoss_def]
    have hfactor :
        (∑' y : S, ∑' j : ℕ+, (((i : ℕ) : ℝ) * ((j : ℕ) : ℝ) * G x y) * lam t j y) =
          ((i : ℕ) : ℝ) * ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y := by
      calc
        (∑' y : S, ∑' j : ℕ+, (((i : ℕ) : ℝ) * ((j : ℕ) : ℝ) * G x y) * lam t j y)
            = ∑' y : S, ∑' j : ℕ+, ((i : ℕ) : ℝ) * (((j : ℕ) : ℝ) * G x y * lam t j y) := by
              refine tsum_congr fun y ↦ tsum_congr fun j ↦ ?_
              ring
        _ = ∑' y : S, ((i : ℕ) : ℝ) * ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y := by
              refine tsum_congr fun y ↦ tsum_mul_left
        _ = ((i : ℕ) : ℝ) * ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y :=
              tsum_mul_left
    calc
      lam t i x * ∑' y : S, ∑' j : ℕ+, multKernel G (i, x) (j, y) * lam t j y
          = lam t i x * (((i : ℕ) : ℝ) *
              ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y) := by
            rw [← hfactor]
            rfl
      _ = ((i : ℕ) : ℝ) * lam t i x *
            ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y := by
            ring
  rw [generalCoagRHS, spatialCoagRHS_def, hgain, hloss]

/-- For a normalized monodisperse initial condition (`\label{IC}` /
`Coagulation.IsMonodisperseIC`), every initial local moment $m_k(x, 0)$ equals $\lambda_0(1, x)$,
every initial global moment $M_k(0)$ equals $1$, and $\lambda_0(i, x) = 0$ for all $i \ge 2$. -/
theorem monodisperse_initial_moments {lam : ℝ → ℕ+ → S → ℝ} (hIC : IsMonodisperseIC (lam 0)) :
    (∀ (i : ℕ+) (x : S), 2 ≤ i → lam 0 i x = 0) ∧
      (∀ (k : ℕ) (x : S), localMoment lam k x 0 = lam 0 1 x) ∧
      (∀ k : ℕ, globalMoment lam k 0 = 1) ∧
      (∀ k : ℕ, globalMomentENN lam k 0 = 1) :=
  ⟨fun _ x hi ↦ hIC.eq_zero_of_two_le hi x, hIC.localMoment_eq,
    hIC.globalMoment_eq_one, hIC.globalMomentENN_eq_one⟩

/-- Definition 2.1: the gelation time
$t_{\mathrm{gel}} = \sup \{ t > 0 : M_2(t) < \infty \}$ in `[0, ∞]`. -/
theorem gelationTime_eq_sSup (lam : ℝ → ℕ+ → S → ℝ) :
    gelationTime lam =
      sSup {τ : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ globalMomentENN lam 2 t < ⊤ ∧ τ = ENNReal.ofReal t} :=
  gelationTime_def lam

end EquationsAndMoments

/-! ### Section 2.2: Moment-Control Conditions (A1)/(A2) and Section 2 Remark -/

section MomentJustification

variable {S : Type*}

/-- Moment-control condition `(A1)` (`\label{ass:moment-justification}`, `ass:A1`) on $[0, T_1)$:
local first and second moments are finite, local second moments are bounded on compact subintervals
of $[0, T_1)$, and $\sum_{y \in \mathcal{S}} G(x, y) m_2(x, t) m_1(y, t)$ converges uniformly on
$[0, T_1)$ for every $x \in \mathcal{S}$. -/
abbrev HasConditionA1 (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) : Prop :=
  HasUniformFirstMomentControl G lam T₁

/-- Moment-control condition `(A2)` (`\label{ass:moment-justification}`, `ass:A2`) on $[0, T_1)$,
bundled with uniform cluster-size tail control (`Coagulation.HasSizeSeriesUniformControl`) required
to differentiate $m_2(x, t) = \sum_{i \ge 1} i^2 \lambda_t(i, x)$ and $M_2(t)$ term-by-term. -/
def HasConditionA2 (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) : Prop :=
  HasUniformSecondMomentControl G lam T₁ ∧ HasSizeSeriesUniformControl G lam T₁

theorem hasConditionA2_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) :
    HasConditionA2 G lam T₁ ↔
      HasUniformSecondMomentControl G lam T₁ ∧ HasSizeSeriesUniformControl G lam T₁ :=
  Iff.rfl

/-- Combined Assumption 2.2 on $[0, T_1)$ ($T_1 > 0$):
both `(A1)` and `(A2)` hold on $[0, T_1)$. -/
def HasMomentJustification (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) : Prop :=
  0 < T₁ ∧ HasConditionA1 G lam T₁ ∧ HasConditionA2 G lam T₁

theorem hasMomentJustification_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) :
    HasMomentJustification G lam T₁ ↔
      0 < T₁ ∧ HasConditionA1 G lam T₁ ∧ HasConditionA2 G lam T₁ :=
  Iff.rfl

/-- Section 2 Remark (`main.tex` lines 377--387): if $\sum_{y \in \mathcal{S}} G(x, y) < \infty$
for every $x \in \mathcal{S}$, $\sup_{t \in [0, T_1)} m_2(x, t) < \infty$ for every
$x \in \mathcal{S}$, and the initial site masses $\lambda_0(1, y)$ (or $m_1(y, 0)$) are uniformly
bounded by $M$ on $\mathcal{S}$ (for instance $M = 1$ under normalized monodisperse initial data),
then any classical solution $\lambda$ on $[0, T_1)$ satisfies `(A1)` automatically. -/
theorem hasConditionA1_of_rowSum_bdd {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ M : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG_nn : ∀ x y, 0 ≤ G x y)
    (hG_row : ∀ x : S, Summable (fun y : S ↦ G x y))
    (hm1_0_fin : ∀ y : S, localMomentENN lam 1 y 0 < ⊤)
    (hm1_0_bdd : ∀ y : S, localMoment lam 1 y 0 ≤ M)
    (hm2_fin : ∀ t ∈ Ico 0 T₁, ∀ x : S, localMomentENN lam 2 x t < ⊤)
    (hm2_bdd : ∀ x : S, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T₁, localMoment lam 2 x t ≤ C) :
    HasConditionA1 G lam T₁ := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x
    exact ⟨(localMoment_one_le_init hsol hG_nn hm1_0_fin ht x).1, hm2_fin t ht x⟩
  · intro x T hT
    obtain ⟨C, _, hC⟩ := hm2_bdd x
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hC t ⟨ht.1, ht.2.trans_lt hT.2⟩
  · intro x
    obtain ⟨C, hC0, hC⟩ := hm2_bdd x
    have hmaj : Summable (fun y : S ↦ C * M * G x y) := (hG_row x).mul_left (C * M)
    refine HasSumUniformlyOn.of_norm_le_summable hmaj fun y t ht ↦ ?_
    have hnn_t : ∀ i z, 0 ≤ lam t i z := hsol.1 t ht
    have hm2_nn : 0 ≤ localMoment lam 2 x t := localMoment_nonneg (fun i ↦ hnn_t i x)
    have hm1_nn : 0 ≤ localMoment lam 1 y t := localMoment_nonneg (fun i ↦ hnn_t i y)
    have hm1_le : localMoment lam 1 y t ≤ M :=
      ((localMoment_one_le_init hsol hG_nn hm1_0_fin ht y).2).trans (hm1_0_bdd y)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hG_nn x y) hm2_nn) hm1_nn)]
    calc
      G x y * localMoment lam 2 x t * localMoment lam 1 y t
          = localMoment lam 2 x t * localMoment lam 1 y t * G x y := by ring
      _ ≤ (C * M) * G x y := by
          refine mul_le_mul_of_nonneg_right ?_ (hG_nn x y)
          exact mul_le_mul (hC t ht) hm1_le hm1_nn hC0

/-- Section 2 Remark (`main.tex` lines 377--387) with finite initial global mass $M_1(0) < \infty$:
row summability $\sum_{y \in \mathcal{S}} G(x, y) < \infty$ and sitewise boundedness of
$m_2(x, \cdot)$ automatically force `(A1)` along any classical solution, because
$m_1(y, t) \le m_1(y, 0) \le M_1(0)$ uniformly in $(y, t)$. -/
theorem hasConditionA1_of_rowSum_bdd_of_M1_fin {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG_nn : ∀ x y, 0 ≤ G x y)
    (hG_row : ∀ x : S, Summable (fun y : S ↦ G x y))
    (hM1_0 : globalMomentENN lam 1 0 < ⊤)
    (hm2_fin : ∀ t ∈ Ico 0 T₁, ∀ x : S, localMomentENN lam 2 x t < ⊤)
    (hm2_bdd : ∀ x : S, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T₁, localMoment lam 2 x t ≤ C) :
    HasConditionA1 G lam T₁ := by
  by_cases hT₁ : 0 < T₁
  · have hm1_0_fin : ∀ y : S, localMomentENN lam 1 y 0 < ⊤ :=
      fun y ↦ ENNReal.lt_top_of_tsum_ne_top hM1_0.ne y
    have hm1_sum : Summable (fun y : S ↦ localMoment lam 1 y 0) :=
      ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 0 (left_mem_Ico.2 hT₁) i y)).1 hM1_0).2
    have hm1_0_bdd : ∀ y : S, localMoment lam 1 y 0 ≤ globalMoment lam 1 0 := fun y ↦ by
      rw [globalMoment_def]
      exact hm1_sum.le_tsum y fun z _ ↦
        localMoment_nonneg fun i ↦ hsol.1 0 (left_mem_Ico.2 hT₁) i z
    exact hasConditionA1_of_rowSum_bdd hsol hG_nn hG_row hm1_0_fin hm1_0_bdd hm2_fin hm2_bdd
  · refine ⟨fun t ht ↦ absurd (ht.1.trans_lt ht.2) hT₁,
      fun x T hT ↦ absurd (hT.1.trans_lt hT.2) hT₁, fun x ↦ ?_⟩
    rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff]
    exact fun _ _ ↦ Filter.Eventually.of_forall fun _ t ht ↦ absurd (ht.1.trans_lt ht.2) hT₁

/-- Section 2 Remark (`main.tex` lines 377--387) under the normalized monodisperse initial
condition: row summability of $G$ and sitewise boundedness of $m_2(x, \cdot)$
imply `(A1)` automatically. -/
theorem hasConditionA1_of_rowSum_bdd_of_monodisperse {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ}
    {T₁ : ℝ} (hsol : IsSpatialCoagSol G lam T₁) (hG_nn : ∀ x y, 0 ≤ G x y)
    (hG_row : ∀ x : S, Summable (fun y : S ↦ G x y))
    (hIC : IsMonodisperseIC (lam 0))
    (hm2_fin : ∀ t ∈ Ico 0 T₁, ∀ x : S, localMomentENN lam 2 x t < ⊤)
    (hm2_bdd : ∀ x : S, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T₁, localMoment lam 2 x t ≤ C) :
    HasConditionA1 G lam T₁ :=
  hasConditionA1_of_rowSum_bdd_of_M1_fin hsol hG_nn hG_row
    ((hIC.globalMomentENN_eq_one 1).trans_lt ENNReal.one_lt_top) hm2_fin hm2_bdd

/-- Section 2 Remark (`main.tex` lines 387--389): when the site space $\mathcal{S}$ is finite,
condition `(A1)` holds automatically for any solution with finite local moments whose local second
moments are bounded on compact subintervals $[0, T] \subset [0, T_1)$. -/
theorem hasConditionA1_of_finite [Finite S] {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hfin : ∀ t ∈ Ico 0 T₁, ∀ x : S, localMomentENN lam 1 x t < ⊤ ∧ localMomentENN lam 2 x t < ⊤)
    (hbdd : ∀ x : S, ∀ T ∈ Ico 0 T₁, BddAbove (localMoment lam 2 x '' Icc 0 T)) :
    HasConditionA1 G lam T₁ := by
  refine ⟨hfin, hbdd, fun x ↦ ?_⟩
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff]
  intro ε hε
  cases nonempty_fintype S
  refine Filter.eventually_atTop.2 ⟨Finset.univ, fun F hF t _ ↦ ?_⟩
  have hF_eq : F = Finset.univ := Finset.eq_univ_of_forall fun y ↦ hF (Finset.mem_univ y)
  simpa [hF_eq, tsum_fintype] using hε

/-- Non-spatial single-site reduction (`main.tex` lines 391--393): when $\mathcal{S}$ consists of a
single site (`Unique S`), condition `(A1)` for a nonnegative configuration with finite initial first
moment is equivalent to finiteness of $M_2(t)$ on $[0, T_1)$ and boundedness of $M_2$ on every
compact subinterval $[0, T] \subset [0, T_1)$. -/
theorem hasConditionA1_subsingleton_iff [Unique S] {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hnn : ∀ t ∈ Ico 0 T₁, ∀ i x, 0 ≤ lam t i x) :
    HasConditionA1 G lam T₁ ↔
      (∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤) ∧
        ∀ T ∈ Ico 0 T₁, BddAbove (globalMoment lam 2 '' Icc 0 T) := by
  let x₀ : S := default
  have hglob_enn (k : ℕ) (t : ℝ) : globalMomentENN lam k t = localMomentENN lam k x₀ t := by
    rw [globalMomentENN_def, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have hglob_real (k : ℕ) (t : ℝ) : globalMoment lam k t = localMoment lam k x₀ t := by
    rw [globalMoment_def, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  constructor
  · intro hA1
    refine ⟨fun t ht ↦ ?_, fun T hT ↦ ?_⟩
    · rw [hglob_enn]
      exact (hA1.1 t ht x₀).2
    · simpa only [hglob_real] using hA1.2.1 x₀ T hT
  · rintro ⟨hfin, hbdd⟩
    refine hasConditionA1_of_finite (fun t ht x ↦ ?_) (fun x T hT ↦ ?_)
    · rw [Subsingleton.elim x x₀]
      have h2 : localMomentENN lam 2 x₀ t < ⊤ := hglob_enn 2 t ▸ hfin t ht
      have h1 : localMomentENN lam 1 x₀ t < ⊤ :=
        (localMomentENN_mono_degree (by omega : 1 ≤ 2) (fun i ↦ hnn t ht i x₀)).trans_lt h2
      exact ⟨h1, h2⟩
    · rw [Subsingleton.elim x x₀]
      simpa only [hglob_real] using hbdd T hT

end MomentJustification

/-! ### Section 2.3: Maximal Pre-Gelation Trajectory Bundle and Existence -/

section PreGelationSystem

/-- A classical pre-gelation trajectory of the multiplicative spatial Smoluchowski equation on a
site space $S$: bundles a bounded nonnegative spatial kernel
$0 \le G(x, y) \le B$, a cluster density family $\lambda_t(i, x)$ with $0 < M_2(0) < \infty$ and
$M_1(0) < \infty$, classical ODE satisfaction and moment-control conditions `(A1)` and `(A2)` on
every compactly contained interval $[0, T_1) \subset [0, t_{\mathrm{gel}})$, and blow-up
$\lim_{t \to t_{\mathrm{gel}}^-} M_2(t) = +\infty$ whenever $t_{\mathrm{gel}} < \infty$. -/
structure PreGelationSystem (S : Type*) where
  /-- Spatial interaction kernel $G : S \to S \to \mathbb{R}$. -/
  G : S → S → ℝ
  /-- Uniform upper bound $B \ge 0$ on $G$. -/
  B : ℝ
  /-- Time-indexed cluster density $\lambda_t(i, x)$. -/
  lam : ℝ → ℕ+ → S → ℝ
  /-- Nonnegativity and uniform upper bound $0 \le G(x, y) \le B$. -/
  hG : IsBoundedNonnegKernel G B
  /-- Initial nonnegativity $\lambda_0(i, x) \ge 0$. -/
  hlam0_nonneg : ∀ i x, 0 ≤ lam 0 i x
  /-- Finite initial global mass $M_1(0) < \infty$. -/
  hM1_init_fin : globalMomentENN lam 1 0 < ⊤
  /-- Finite initial global second moment $M_2(0) < \infty$. -/
  hM2_init_fin : globalMomentENN lam 2 0 < ⊤
  /-- Strictly positive initial global second moment $M_2(0) > 0$. -/
  hM2_init_pos : 0 < globalMoment lam 2 0
  /-- Strictly positive gelation time $t_{\mathrm{gel}} > 0$. -/
  hgel_pos : 0 < gelationTime lam
  /-- Classical solution status on every $[0, T_1) \subset [0, t_{\mathrm{gel}})$. -/
  hsol : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam → IsSpatialCoagSol G lam T₁
  /-- Moment-control condition `(A1)` on every $[0, T_1) \subset [0, t_{\mathrm{gel}})$. -/
  hA1 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam → HasConditionA1 G lam T₁
  /-- Moment-control condition `(A2)` on every $[0, T_1) \subset [0, t_{\mathrm{gel}})$. -/
  hA2 : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam → HasConditionA2 G lam T₁
  /-- Second-moment divergence as $t \uparrow t_{\mathrm{gel}}$ when $t_{\mathrm{gel}} < \infty$. -/
  hblowup : gelationTime lam ≠ ⊤ →
    Tendsto (fun t ↦ globalMoment lam 2 t) (𝓝[<] (gelationTime lam).toReal) atTop

/-- Every `PreGelationSystem` satisfies `HasMomentJustification` on every $[0, T_1)$ with
$0 < T_1$ and $T_1 < t_{\mathrm{gel}}$. -/
theorem PreGelationSystem.hasMomentJustification {S : Type*} (sys : PreGelationSystem S)
    {T₁ : ℝ} (hT₁_pos : 0 < T₁) (hT₁_lt : ENNReal.ofReal T₁ < gelationTime sys.lam) :
    HasMomentJustification sys.G sys.lam T₁ :=
  ⟨hT₁_pos, sys.hA1 T₁ hT₁_pos hT₁_lt, sys.hA2 T₁ hT₁_pos hT₁_lt⟩

/-- Every `PreGelationSystem` lives on a nonempty site space $\mathcal{S}$ since $M_2(0) > 0$. -/
theorem PreGelationSystem.nonempty {S : Type*} (sys : PreGelationSystem S) : Nonempty S := by
  by_contra hemp
  have : IsEmpty S := not_nonempty_iff.mp hemp
  exact sys.hM2_init_pos.ne' (by simp [globalMoment_def])

/-- Pre-gelation existence, uniqueness, and blow-up (`main.tex` lines 338--343, proved from first
principles via finite-mass-cutoff systems in `Coagulation.spatialCoag_maximal_existence`): for any
countable nonempty site space $\mathcal{S}$, bounded nonnegative kernel $0 \le G \le B$,
and initial datum $\lambda_0 \ge 0$ with $0 < M_2(0)$ and $M_4(0) < \infty$ (in particular, any
normalized monodisperse initial datum `\label{IC}`), there exists a unique maximal classical
pre-gelation trajectory `PreGelationSystem S` starting at $\lambda_0$ with
$t_{\mathrm{gel}} \ge (B M_2(0))^{-1}$. -/
theorem exists_unique_preGelationSystem {S : Type*} [Countable S] [Nonempty S]
    {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_pos : 0 < globalMoment (fun _ ↦ lam0) 2 0)
    (hM4_fin : globalMomentENN (fun _ ↦ lam0) 4 0 < ⊤) :
    ∃ sys : PreGelationSystem S,
      sys.G = G ∧ sys.B = B ∧ sys.lam 0 = lam0 ∧
      preGelThreshold B (globalMoment (fun _ ↦ lam0) 2 0) ≤ gelationTime sys.lam ∧
      ∀ (T₁ : ℝ) (μ : ℝ → ℕ+ → S → ℝ),
        0 < T₁ → μ 0 = lam0 → IsSpatialCoagSol G μ T₁ → HasConditionA1 G μ T₁ →
        ∀ t ∈ Ico 0 T₁, ENNReal.ofReal t < gelationTime sys.lam →
          ∀ i x, μ t i x = sys.lam t i x := by
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hM1_init : globalMomentENN (fun _ ↦ lam0) 1 0 < ⊤ :=
    (globalMomentENN_mono_degree (by omega : 1 ≤ 4) h0).trans_lt hM4_fin
  have hM2_init : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤ :=
    (globalMomentENN_mono_degree (by omega : 2 ≤ 4) h0).trans_lt hM4_fin
  obtain ⟨lam, hlam0, hthresh, hreg, huniq, _, hblow⟩ :=
    spatialCoag_maximal_existence hG h0 hM2_pos hM4_fin
  have hgel_pos : 0 < gelationTime lam :=
    (preGelThreshold_pos hB0 hM2_pos).trans_le hthresh
  have hM1_lam : globalMomentENN lam 1 0 < ⊤ := by
    simpa only [globalMomentENN_def, localMomentENN_def, hlam0] using hM1_init
  have hM2_lam : globalMomentENN lam 2 0 < ⊤ := by
    simpa only [globalMomentENN_def, localMomentENN_def, hlam0] using hM2_init
  have hM2_pos_lam : 0 < globalMoment lam 2 0 := by
    simpa only [globalMoment_def, localMoment_def, hlam0] using hM2_pos
  refine ⟨{
    G := G
    B := B
    lam := lam
    hG := hG
    hlam0_nonneg := fun i x ↦ hlam0 ▸ h0 i x
    hM1_init_fin := hM1_lam
    hM2_init_fin := hM2_lam
    hM2_init_pos := hM2_pos_lam
    hgel_pos := hgel_pos
    hsol := fun T₁ hT₁ hlt ↦ (hreg T₁ hT₁ hlt).1
    hA1 := fun T₁ hT₁ hlt ↦ (hreg T₁ hT₁ hlt).2.1
    hA2 := fun T₁ hT₁ hlt ↦ ⟨(hreg T₁ hT₁ hlt).2.2.1, (hreg T₁ hT₁ hlt).2.2.2.1⟩
    hblowup := hblow
  }, rfl, rfl, hlam0, hthresh, huniq⟩

/-- Specialization of `exists_unique_preGelationSystem` to normalized monodisperse initial data
(`\label{IC}` / `Coagulation.IsMonodisperseIC`), for which $M_k(0) = 1$ for every $k \in \mathbb{N}$
automatically. -/
theorem exists_unique_preGelationSystem_of_monodisperse {S : Type*} [Countable S]
    {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} (hIC : IsMonodisperseIC lam0) :
    ∃ sys : PreGelationSystem S,
      sys.G = G ∧ sys.B = B ∧ sys.lam 0 = lam0 ∧
      IsMonodisperseIC (sys.lam 0) ∧
      preGelThreshold B 1 ≤ gelationTime sys.lam ∧
      ∀ (T₁ : ℝ) (μ : ℝ → ℕ+ → S → ℝ),
        0 < T₁ → μ 0 = lam0 → IsSpatialCoagSol G μ T₁ → HasConditionA1 G μ T₁ →
        ∀ t ∈ Ico 0 T₁, ENNReal.ofReal t < gelationTime sys.lam →
          ∀ i x, μ t i x = sys.lam t i x := by
  have : Nonempty S := hIC.nonempty
  have hM2_eq : globalMoment (fun _ ↦ lam0) 2 0 = 1 :=
    IsMonodisperseIC.globalMoment_eq_one (lam := fun _ ↦ lam0) hIC 2
  have hM4_eq : globalMomentENN (fun _ ↦ lam0) 4 0 = 1 :=
    IsMonodisperseIC.globalMomentENN_eq_one (lam := fun _ ↦ lam0) hIC 4
  obtain ⟨sys, rfl, rfl, hlam0, hthresh, huniq⟩ :=
    exists_unique_preGelationSystem hG hIC.nonneg
      (hM2_eq.symm ▸ zero_lt_one) (hM4_eq.symm ▸ ENNReal.one_lt_top)
  rw [hM2_eq] at hthresh
  exact ⟨sys, rfl, rfl, hlam0, hlam0.symm ▸ hIC, hthresh, huniq⟩

/-- Concrete non-vacuous `PreGelationSystem (Fin 2)` witness with strictly positive spatial kernel
$G(x, y) \equiv 2$ and asymmetric normalized monodisperse initial profile
$\lambda_0(1, \cdot) = (1/3, 2/3)$, exhibiting finite gelation time
$0 < t_{\mathrm{gel}} \le 1/2 < \infty$ and second-moment blow-up. -/
theorem samplePreGelationSystemFinTwo :
    let G : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let lam0 : ℕ+ → Fin 2 → ℝ := fun i x ↦
      if i = 1 then (![1 / 3, 2 / 3] : Fin 2 → ℝ) x else 0
    ∃ sys : PreGelationSystem (Fin 2),
      sys.G = G ∧ sys.B = 2 ∧ sys.lam 0 = lam0 ∧
      IsMonodisperseIC (sys.lam 0) ∧
      IsBoundedPosKernel sys.G 2 ∧
      ENNReal.ofReal (1 / 2) ≤ gelationTime sys.lam ∧
      gelationTime sys.lam ≠ ⊤ := by
  intro G lam0
  have hG_pos : IsBoundedPosKernel G 2 := ⟨fun _ _ ↦ by norm_num [G], fun _ _ ↦ by norm_num [G]⟩
  have hG : IsBoundedNonnegKernel G 2 := hG_pos.isBoundedNonnegKernel
  have hIC : IsMonodisperseIC lam0 := by
    rw [isMonodisperseIC_iff_eq_zero]
    refine ⟨fun i x ↦ ?_, fun i x hi ↦ ?_, ?_⟩
    · dsimp [lam0]
      split_ifs
      · fin_cases x <;> norm_num
      · norm_num
    · have hne : i ≠ 1 := by
        intro heq
        rw [heq] at hi
        change 2 ≤ (1 : ℕ) at hi
        omega
      simp [lam0, hne]
    · have hs : ∑ x : Fin 2, lam0 1 x = 1 := by
        rw [Fin.sum_univ_two]
        norm_num [lam0]
      exact hs ▸ hasSum_fintype (lam0 1)
  obtain ⟨sys, hsysG, hsysB, hsys0, hsysIC, hthresh, _⟩ :=
    exists_unique_preGelationSystem_of_monodisperse hG hIC
  have hthresh_half : ENNReal.ofReal (1 / 2) ≤ gelationTime sys.lam := by
    simpa [preGelThreshold_def] using hthresh
  have hinf_eq : kernelInf sys.G = 2 := by
    rw [hsysG]
    exact le_antisymm (kernelInf_le hG 0 0) (le_kernelInf fun _ _ ↦ le_rfl)
  have hM2_0 : globalMoment sys.lam 2 0 = 1 := hsysIC.globalMoment_eq_one 2
  have hupper :
      gelationTime sys.lam ≤ (ENNReal.ofReal (kernelInf sys.G * globalMoment sys.lam 2 0))⁻¹ :=
    gelationTime_le_inv_kernelInf sys.hsol sys.hG sys.hM1_init_fin sys.hA1
      (fun T₁ hT₁ hlt ↦ (sys.hA2 T₁ hT₁ hlt).1)
      (fun T₁ hT₁ hlt ↦ (sys.hA2 T₁ hT₁ hlt).2)
      sys.hM2_init_pos
  have hgel_le : gelationTime sys.lam ≤ ENNReal.ofReal (1 / 2) := by
    rw [hinf_eq, hM2_0, mul_one,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)] at hupper
    simpa [one_div] using hupper
  have hgel_ne_top : gelationTime sys.lam ≠ ⊤ :=
    (hgel_le.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨sys, hsysG, hsysB, hsys0, hsysIC, hsysG ▸ hG_pos, hthresh_half, hgel_ne_top⟩

end PreGelationSystem

end Papers.arxiv_2606_22967
