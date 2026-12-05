module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14008.PolyaTree

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Dyadic Blocks and Borel–Cantelli Estimates for the Generative Genealogy

This module formalizes the dyadic block decomposition and Borel–Cantelli finiteness estimates from
Section 3.6 (lines 282–296) of T. Hilbert, *Predictive Inference via Kernel Density Estimates*
(`arXiv:2605.14008v1`), re-exporting the parent-pointer genealogy tree and Pólya urn tail bounds
from `Papers.arxiv_2605_14008.PolyaTree`. All results are proved under standard Lean axioms.

## Main definitions and results

- **Dyadic blocks and high-descendant / high-increment events (Section 3.6, lines 282–296)**:
  - `Papers.arxiv_2605_14008.dyadicBlock` ($J_m = \{2^m + 1, \ldots, 2^{m+1}\}$),
    `Papers.arxiv_2605_14008.dyadicStepBlock` ($\{2^m, \ldots, 2^{m+1} - 1\}$),
    `Papers.arxiv_2605_14008.dyadicMaxNorm`, `Papers.arxiv_2605_14008.dyadicStepMaxNorm`,
    `Papers.arxiv_2605_14008.eventA` ($A_m = \{L_{2^m} \ge 10 m\}$),
    `Papers.arxiv_2605_14008.eventB` ($B_m = \{\max_{j \in J_m} \|Y_j\| \ge 2^{r m}\}$), and
    `Papers.arxiv_2605_14008.eventBStep`.
  - `Papers.arxiv_2605_14008.measureReal_eventA_le` (equation 288),
    `Papers.arxiv_2605_14008.tsum_measure_eventA_ne_top` (line 290),
    `Papers.arxiv_2605_14008.ae_eventually_notMem_eventA`,
    `Papers.arxiv_2605_14008.integral_dyadicMaxNorm_le` (equation 292),
    `Papers.arxiv_2605_14008.measureReal_eventB_le` (equation 293),
    `Papers.arxiv_2605_14008.tsum_measure_eventB_ne_top` (line 295),
    `Papers.arxiv_2605_14008.ae_eventually_notMem_eventB`, and
    `Papers.arxiv_2605_14008.ae_eventually_notMem_eventBStep`.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 3.6 (lines 282–296):
    `dyadicBlock`, `dyadicStepBlock`, `dyadicMaxNorm`, `dyadicStepMaxNorm`,
    `eventA`, `eventB`, `eventBStep`, `measureReal_eventA_le`, `tsum_measure_eventA_ne_top`,
    `integral_dyadicMaxNorm_le`, `measureReal_eventB_le`, `tsum_measure_eventB_ne_top`,
    `ae_eventually_notMem_eventA`, `ae_eventually_notMem_eventB`, `ae_eventually_notMem_eventBStep`.

## Formalization Notes

See `Papers/arxiv_2605_14008/README.md` (`## Formalization Notes`, item 2) for the concavity
restriction $0 < c \le 1$ in the Jensen step at `main.tex:292`, sharply repaired here in
`integral_dyadicMaxNorm_le` and bypassed for arbitrary $0 < c < \delta$ via direct Markov bounds
in `measureReal_eventB_le` and `tsum_measure_eventB_ne_top`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2605_14008

variable {Ω E : Type*}

/-! ## Section 3: Dyadic Blocks $J_m$, Events $A_m$ and $B_m$, and Borel–Cantelli Finiteness -/

section DyadicBlocks

/-- The vertex-index dyadic block $J_m = \{j \in \mathbb{N} : 2^m + 1 \le j \le 2^{m+1}\}$
of cardinality $2^m$ (Section 3.6, line 282). -/
@[expose]
def dyadicBlock (m : ℕ) : Finset ℕ :=
  Icc (2 ^ m + 1) (2 ^ (m + 1))

/-- The step-index dyadic block $J^{\mathrm{step}}_m = \{k \in \mathbb{N} : 2^m \le k < 2^{m+1}\}$
of cardinality $2^m$ indexing the increments $h_k Y_k$ that create $X_{k+1}$ for
$k + 1 \in J_m$. -/
def dyadicStepBlock (m : ℕ) : Finset ℕ :=
  Ico (2 ^ m) (2 ^ (m + 1))

theorem dyadicStepBlock_def (m : ℕ) :
    dyadicStepBlock m = Ico (2 ^ m) (2 ^ (m + 1)) := by
  rfl

theorem card_dyadicBlock (m : ℕ) : (dyadicBlock m).card = 2 ^ m := by
  dsimp [dyadicBlock]
  rw [Nat.card_Icc, pow_succ]
  omega

theorem card_dyadicStepBlock (m : ℕ) : (dyadicStepBlock m).card = 2 ^ m := by
  dsimp [dyadicStepBlock]
  rw [Nat.card_Ico, pow_succ]
  omega

theorem dyadicBlock_nonempty (m : ℕ) : (dyadicBlock m).Nonempty := by
  rw [← Finset.card_pos, card_dyadicBlock]
  exact Nat.pos_of_ne_zero (by positivity)

theorem dyadicStepBlock_nonempty (m : ℕ) : (dyadicStepBlock m).Nonempty := by
  rw [← Finset.card_pos, card_dyadicStepBlock]
  exact Nat.pos_of_ne_zero (by positivity)

/-- Maximum norm $\max_{j \in J_m} \|Y_j(\omega)\|$ over the dyadic block $J_m$
(Section 3.6, line 284). -/
@[expose]
def dyadicMaxNorm [Norm E] (Y : ℕ → Ω → E) (m : ℕ) (ω : Ω) : ℝ :=
  (dyadicBlock m).sup' (dyadicBlock_nonempty m) (fun j ↦ ‖Y j ω‖)

/-- Maximum norm $\max_{k \in J^{\mathrm{step}}_m} \|Y_k(\omega)\|$ over the step-index dyadic
block $J^{\mathrm{step}}_m = [2^m, 2^{m+1})$. -/
def dyadicStepMaxNorm [Norm E] (Y : ℕ → Ω → E) (m : ℕ) (ω : Ω) : ℝ :=
  (dyadicStepBlock m).sup' (dyadicStepBlock_nonempty m) (fun k ↦ ‖Y k ω‖)

theorem norm_le_dyadicMaxNorm [Norm E] (Y : ℕ → Ω → E) {m j : ℕ}
    (hj : j ∈ dyadicBlock m) (ω : Ω) :
    ‖Y j ω‖ ≤ dyadicMaxNorm Y m ω := by
  exact Finset.le_sup' (f := fun i ↦ ‖Y i ω‖) hj

theorem norm_le_dyadicStepMaxNorm [Norm E] (Y : ℕ → Ω → E) {m k : ℕ}
    (hk : k ∈ dyadicStepBlock m) (ω : Ω) :
    ‖Y k ω‖ ≤ dyadicStepMaxNorm Y m ω := by
  exact Finset.le_sup' (f := fun i ↦ ‖Y i ω‖) hk

theorem dyadicMaxNorm_nonneg [SeminormedAddCommGroup E] (Y : ℕ → Ω → E) (m : ℕ) (ω : Ω) :
    0 ≤ dyadicMaxNorm Y m ω := by
  obtain ⟨j, hj⟩ := dyadicBlock_nonempty m
  exact (norm_nonneg (Y j ω)).trans (norm_le_dyadicMaxNorm Y hj ω)

theorem dyadicStepMaxNorm_nonneg [SeminormedAddCommGroup E] (Y : ℕ → Ω → E) (m : ℕ) (ω : Ω) :
    0 ≤ dyadicStepMaxNorm Y m ω := by
  obtain ⟨k, hk⟩ := dyadicStepBlock_nonempty m
  exact (norm_nonneg (Y k ω)).trans (norm_le_dyadicStepMaxNorm Y hk ω)

/-- The high-descendant event $A_m = \{L_{2^m} \ge 10 m\}$ from Section 3.6 (line 284). -/
def eventA (M : ℕ → Ω → ℕ) (m : ℕ) : Set Ω :=
  {ω : Ω | 10 * m ≤ maxDescendantCount M (2 ^ m) ω}

theorem eventA_def (M : ℕ → Ω → ℕ) (m : ℕ) :
    eventA M m = {ω : Ω | 10 * m ≤ maxDescendantCount M (2 ^ m) ω} := by
  rfl

/-- The high-increment event $B_m = \{\max_{j \in J_m} \|Y_j\| \ge 2^{r m}\}$ from Section 3.6
(line 284). -/
def eventB [Norm E] (Y : ℕ → Ω → E) (r : ℝ) (m : ℕ) : Set Ω :=
  {ω : Ω | (2 : ℝ) ^ (r * (m : ℝ)) ≤ dyadicMaxNorm Y m ω}

/-- The step-indexed high-increment event
$B^{\mathrm{step}}_m = \{\max_{k \in J^{\mathrm{step}}_m} \|Y_k\| \ge 2^{r m}\}$. -/
def eventBStep [Norm E] (Y : ℕ → Ω → E) (r : ℝ) (m : ℕ) : Set Ω :=
  {ω : Ω | (2 : ℝ) ^ (r * (m : ℝ)) ≤ dyadicStepMaxNorm Y m ω}

theorem eventBStep_def [Norm E] (Y : ℕ → Ω → E) (r : ℝ) (m : ℕ) :
    eventBStep Y r m = {ω : Ω | (2 : ℝ) ^ (r * (m : ℝ)) ≤ dyadicStepMaxNorm Y m ω} := by
  rfl

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- General Borel–Cantelli helper: if $P.\mathrm{real}(s_m) \le g_m$ for all $m \in \mathbb{N}$
and $\sum_{m=0}^\infty g_m < \infty$, then $\sum_{m=0}^\infty P(s_m) \ne \infty$. -/
theorem tsum_measure_ne_top_of_measureReal_le
    {s : ℕ → Set Ω} {g : ℕ → ℝ} (hg_sum : Summable g)
    (hle : ∀ m : ℕ, P.real (s m) ≤ g m) :
    (∑' m : ℕ, P (s m)) ≠ ∞ := by
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦ measureReal_nonneg.trans (hle m)
  have hcomp : ∀ m : ℕ, P (s m) ≤ ENNReal.ofReal (g m) := fun m ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (s m)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hle m)
  have htsum_le : (∑' m : ℕ, P (s m)) ≤ ∑' m : ℕ, ENNReal.ofReal (g m) :=
    tsum_le_tsum hcomp
  rw [← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum] at htsum_le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le

/-- Probability bound on $A_m$ (Section 3.6, equation 288):
for all $m \ge 1$,
$\mathbb{P}(A_m) \le 3 \cdot 2^m (2^m - 1) (2/3)^{10 m}
\le 3 \exp(-m (10 \log(3/2) - \log 4))$. -/
theorem measureReal_eventA_le
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {m : ℕ} (hm : 1 ≤ m) :
    P.real (eventA M m) ≤
      3 * ((2 ^ m : ℕ) : ℝ) * ((2 ^ m - 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (10 * m) ∧
    3 * ((2 ^ m : ℕ) : ℝ) * ((2 ^ m - 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (10 * m) ≤
      3 * Real.exp (- (m : ℝ) * (10 * Real.log (3 / 2) - Real.log 4)) := by
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hfirst :
      P.real (eventA M m) ≤
        3 * ((2 ^ m : ℕ) : ℝ) * ((2 ^ m - 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (10 * m) :=
    measureReal_le_maxDescendantCount hM_meas hM_indep hM_law h2m (10 * m)
  refine ⟨hfirst, ?_⟩
  have h2m_sub : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
    exact_mod_cast hnat
  have h2m_cast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := Nat.cast_pow 2 m
  have hprod_le :
      3 * ((2 ^ m : ℕ) : ℝ) * ((2 ^ m - 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (10 * m) ≤
      3 * (4 * (2 / 3 : ℝ) ^ 10) ^ m := by
    rw [h2m_cast]
    calc 3 * (2 : ℝ) ^ m * ((2 ^ m - 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (10 * m)
        ≤ 3 * (2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 / 3 : ℝ) ^ (10 * m) := by
          gcongr
      _ = 3 * (4 * (2 / 3 : ℝ) ^ 10) ^ m := by
          rw [pow_mul]
          have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
            rw [← mul_pow]; norm_num
          rw [mul_assoc 3 ((2 : ℝ) ^ m) ((2 : ℝ) ^ m), h4, mul_assoc, ← mul_pow]
  refine hprod_le.trans (le_of_eq ?_)
  congr 1
  have hbase_pos : (0 : ℝ) < 4 * (2 / 3 : ℝ) ^ 10 := by positivity
  rw [← Real.rpow_natCast (4 * (2 / 3 : ℝ) ^ 10) m,
    Real.rpow_def_of_pos hbase_pos]
  congr 1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hlog : Real.log (2 / 3 : ℝ) = - Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [hlog]
  push_cast
  ring

/-- Uniform geometric bound $\mathbb{P}(A_m) \le 3 (4 \cdot (2/3)^{10})^m$ valid for all
$m \in \mathbb{N}$ (including $m = 0$). -/
theorem measureReal_eventA_le_geom
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) (m : ℕ) :
    P.real (eventA M m) ≤ 3 * (4 * (2 / 3 : ℝ) ^ 10) ^ m := by
  rcases m with _ | m
  · simp only [pow_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hfirst := (measureReal_eventA_le hM_meas hM_indep hM_law hm).1
    have h2m_sub : ((2 ^ (m + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.sub_le (2 ^ (m + 1)) 1
    have h2m_cast : ((2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := Nat.cast_pow 2 (m + 1)
    calc P.real (eventA M (m + 1))
        ≤ 3 * ((2 ^ (m + 1) : ℕ) : ℝ) * ((2 ^ (m + 1) - 1 : ℕ) : ℝ) *
            (2 / 3 : ℝ) ^ (10 * (m + 1)) := hfirst
      _ ≤ 3 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) * (2 / 3 : ℝ) ^ (10 * (m + 1)) := by
          rw [h2m_cast]; gcongr
      _ = 3 * (4 * (2 / 3 : ℝ) ^ 10) ^ (m + 1) := by
          rw [pow_mul]
          have h4 : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) = (4 : ℝ) ^ (m + 1) := by
            rw [← mul_pow]; norm_num
          rw [mul_assoc 3 ((2 : ℝ) ^ (m + 1)) ((2 : ℝ) ^ (m + 1)), h4, mul_assoc, ← mul_pow]

/-- Summability $\sum_{m=0}^\infty \mathbb{P}(A_m) < \infty$ (Section 3.6, line 290). -/
theorem tsum_measure_eventA_ne_top
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    (∑' m : ℕ, P (eventA M m)) ≠ ∞ := by
  have hgeom : Summable (fun m : ℕ ↦ 3 * (4 * (2 / 3 : ℝ) ^ 10) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 3
  exact tsum_measure_ne_top_of_measureReal_le hgeom
    (measureReal_eventA_le_geom hM_meas hM_indep hM_law)

/-- By the first Borel–Cantelli lemma, $A_m$ occurs only finitely many times almost surely
(Section 3.6, lines 290 and 296). -/
theorem ae_eventually_notMem_eventA
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ eventA M m :=
  MeasureTheory.ae_eventually_notMem (tsum_measure_eventA_ne_top hM_meas hM_indep hM_law)

variable [NormedAddCommGroup E] [MeasurableSpace E]

/-- Concave power Jensen inequality on a probability space: for any non-negative integrable random
variable $f : \Omega \to \mathbb{R}$ and exponent $0 < c \le 1$,
$\mathbb{E}[f^c] \le (\mathbb{E}[f])^c$ (used in Section 3.6, equation 292). -/
theorem integral_rpow_le_rpow_integral
    {f : Ω → ℝ} {c : ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    (hfc_int : Integrable (fun ω ↦ (f ω) ^ c) P) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∫ ω, (f ω) ^ c ∂P ≤ (∫ ω, f ω ∂P) ^ c := by
  set μ : ℝ := ∫ ω, f ω ∂P
  have hμ_nonneg : 0 ≤ μ := integral_nonneg hf_nonneg
  rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμ_pos
  · have hf_ae_zero : f =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg hf_nonneg hf_int).mp hμ0.symm
    have hfc_ae_zero : (fun ω ↦ (f ω) ^ c) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hf_ae_zero] with ω hω
      simp only [Pi.zero_apply] at hω ⊢
      rw [hω, Real.zero_rpow hc0.ne']
    rw [integral_congr_ae hfc_ae_zero, integral_const, smul_zero, ← hμ0,
      Real.zero_rpow hc0.ne']
  · have hμ1c_pos : 0 < μ ^ (1 - c) := Real.rpow_pos_of_pos hμ_pos (1 - c)
    have hpoint : ∀ ω, (f ω) ^ c * μ ^ (1 - c) ≤ c * f ω + (1 - c) * μ := fun ω ↦
      Real.geom_mean_le_arith_mean2_weighted hc0.le (sub_nonneg.mpr hc1)
        (hf_nonneg ω) hμ_nonneg (add_sub_cancel c 1)
    have hint_left : Integrable (fun ω ↦ (f ω) ^ c * μ ^ (1 - c)) P :=
      hfc_int.mul_const (μ ^ (1 - c))
    have hint_right : Integrable (fun ω ↦ c * f ω + (1 - c) * μ) P :=
      (hf_int.const_mul c).add (integrable_const ((1 - c) * μ))
    have hint_le :
        ∫ ω, ((f ω) ^ c * μ ^ (1 - c)) ∂P ≤ ∫ ω, (c * f ω + (1 - c) * μ) ∂P :=
      integral_mono hint_left hint_right hpoint
    rw [integral_mul_const, integral_add (hf_int.const_mul c) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hint_le
    have hrhs : c * μ + (1 - c) * μ = μ ^ c * μ ^ (1 - c) := by
      calc c * μ + (1 - c) * μ = μ ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
        _ = μ ^ (c + (1 - c)) := by congr 1; ring
        _ = μ ^ c * μ ^ (1 - c) := Real.rpow_add hμ_pos c (1 - c)
    rw [hrhs] at hint_le
    exact le_of_mul_le_mul_right hint_le hμ1c_pos

omit [IsProbabilityMeasure P] in
/-- For any nonempty finite index set $S \subseteq \mathbb{N} \setminus \{0\}$, if $Y_j \sim K$
for all $j \ge 1$ and $\int \|y\|^{1/c} \, dK(y) < \infty$ with $c > 0$, then
$\sup'_{j \in S} \|Y_j(\omega)\| \le \left(\sum_{j \in S} \|Y_j(\omega)\|^{1/c}\right)^c$
and $\mathbb{E}\left[\sum_{j \in S} \|Y_j\|^{1/c}\right] = (\# S) \int \|y\|^{1/c} \, dK(y)$. -/
theorem sup_norm_le_rpow_sum_and_integral_sum
    {Y : ℕ → Ω → E} {K : Measure E}
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    {c : ℝ} (hc : 0 < c)
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K)
    {S : Finset ℕ} (hS_ne : S.Nonempty) (hS_one : ∀ j ∈ S, 1 ≤ j) :
    (∀ ω, S.sup' hS_ne (fun j ↦ ‖Y j ω‖) ≤
      (∑ j ∈ S, ‖Y j ω‖ ^ (1 / c)) ^ c) ∧
    Integrable (fun ω ↦ ∑ j ∈ S, ‖Y j ω‖ ^ (1 / c)) P ∧
    ∫ ω, (∑ j ∈ S, ‖Y j ω‖ ^ (1 / c)) ∂P =
      (S.card : ℝ) * ∫ y, ‖y‖ ^ (1 / c) ∂K := by
  have hpoint : ∀ ω, S.sup' hS_ne (fun j ↦ ‖Y j ω‖) ≤
      (∑ j ∈ S, ‖Y j ω‖ ^ (1 / c)) ^ c := by
    intro ω
    refine Finset.sup'_le hS_ne _ fun j hj ↦ ?_
    have hnorm : ‖Y j ω‖ = (‖Y j ω‖ ^ (1 / c)) ^ c := by
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hc.ne', Real.rpow_one]
    rw [hnorm]
    refine Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) ?_ hc.le
    exact Finset.single_le_sum (f := fun i ↦ ‖Y i ω‖ ^ (1 / c))
      (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hj
  have hint_each : ∀ j ∈ S, Integrable (fun ω ↦ ‖Y j ω‖ ^ (1 / c)) P := fun j hj ↦
    (hY_law j (hS_one j hj)).integrable_comp hK_moment
  have hint_sum : Integrable (fun ω ↦ ∑ j ∈ S, ‖Y j ω‖ ^ (1 / c)) P :=
    integrable_finsetSum S hint_each
  have hint_eq : ∫ ω, (∑ j ∈ S, ‖Y j ω‖ ^ (1 / c)) ∂P =
      (S.card : ℝ) * ∫ y, ‖y‖ ^ (1 / c) ∂K := by
    rw [integral_finsetSum S hint_each]
    have hterm : ∀ j ∈ S, ∫ ω, ‖Y j ω‖ ^ (1 / c) ∂P = ∫ y, ‖y‖ ^ (1 / c) ∂K := fun j hj ↦
      (hY_law j (hS_one j hj)).integral_comp hK_moment.aestronglyMeasurable
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  exact ⟨hpoint, hint_sum, hint_eq⟩

omit [IsProbabilityMeasure P] in
private theorem measurable_finset_sup'_norm [BorelSpace E]
    {Y : ℕ → Ω → E} (hY_meas : ∀ k, Measurable (Y k))
    (s : Finset ℕ) (hs : s.Nonempty) :
    Measurable (fun ω ↦ s.sup' hs (fun j ↦ ‖Y j ω‖)) := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hfun : (fun ω ↦ (cons a s ha).sup' hs (fun j ↦ ‖Y j ω‖)) =
          fun ω ↦ ‖Y a ω‖ ⊔ s.sup' hs' (fun j ↦ ‖Y j ω‖) := by
        ext ω
        exact Finset.sup'_cons hs' (f := fun j ↦ ‖Y j ω‖)
      rw [hfun]
      exact (measurable_norm.comp (hY_meas a)).sup (ih hs')
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hs_empty
      have hfun : (fun ω ↦ (cons a ∅ ha).sup' hs (fun j ↦ ‖Y j ω‖)) =
          fun ω ↦ ‖Y a ω‖ := by
        ext ω; simp
      rw [hfun]
      exact measurable_norm.comp (hY_meas a)

/-- Moment bound for the dyadic block maximum (Section 3.6, equation 292):
when $0 < c \le 1$ and $\mathbb{E}[\|Y_1\|^{1/c}] < \infty$,
$\mathbb{E}[\max_{j \in J_m} \|Y_j\|] \le (\mathbb{E}[\sum_{j \in J_m} \|Y_j\|^{1/c}])^c
= 2^{c m} (\mathbb{E}[\|Y_1\|^{1/c}])^c$. -/
theorem integral_dyadicMaxNorm_le [BorelSpace E]
    {Y : ℕ → Ω → E} {K : Measure E}
    (hY_meas : ∀ k, Measurable (Y k))
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K) (m : ℕ) :
    ∫ ω, dyadicMaxNorm Y m ω ∂P ≤
      (∫ ω, (∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) ∂P) ^ c ∧
    (∫ ω, (∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) ∂P) ^ c =
      (2 : ℝ) ^ (c * (m : ℝ)) * (∫ y, ‖y‖ ^ (1 / c) ∂K) ^ c := by
  have hS_one : ∀ j ∈ dyadicBlock m, 1 ≤ j := fun _ hj ↦
    Nat.le_of_add_left_le (mem_Icc.mp hj).1
  obtain ⟨hpoint, hint_sum, hint_eq⟩ :=
    sup_norm_le_rpow_sum_and_integral_sum hY_law hc0 hK_moment (dyadicBlock_nonempty m) hS_one
  have hsum_nonneg : ∀ ω, 0 ≤ ∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c) := fun ω ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hint_each_norm : ∀ j ∈ dyadicBlock m, Integrable (fun ω ↦ ‖Y j ω‖) P := by
    intro j hj
    have hbound : ∀ ω, ‖Y j ω‖ ≤ 1 + ‖Y j ω‖ ^ (1 / c) := fun ω ↦ by
      by_cases h1 : ‖Y j ω‖ ≤ 1
      · linarith [Real.rpow_nonneg (norm_nonneg (Y j ω)) (1 / c)]
      · have hle : ‖Y j ω‖ ≤ ‖Y j ω‖ ^ (1 / c) :=
          Real.self_le_rpow_of_one_le (le_of_not_ge h1) (one_le_one_div hc0 hc1)
        linarith
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add
      ((hY_law j (hS_one j hj)).integrable_comp hK_moment))
      (measurable_norm.comp (hY_meas j)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound ω
  have hint_sum_norm : Integrable (fun ω ↦ ∑ j ∈ dyadicBlock m, ‖Y j ω‖) P :=
    integrable_finsetSum (dyadicBlock m) hint_each_norm
  have hmax_meas : AEStronglyMeasurable (dyadicMaxNorm Y m) P :=
    (measurable_finset_sup'_norm hY_meas (dyadicBlock m)
      (dyadicBlock_nonempty m)).aestronglyMeasurable
  have hint_max : Integrable (dyadicMaxNorm Y m) P := by
    refine Integrable.mono' hint_sum_norm hmax_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (dyadicMaxNorm_nonneg Y m ω)]
    exact Finset.sup'_le (dyadicBlock_nonempty m) _ fun j hj ↦
      Finset.single_le_sum (f := fun i ↦ ‖Y i ω‖) (fun i _ ↦ norm_nonneg (Y i ω)) hj
  have hsum_meas : Measurable (fun ω ↦ ∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) :=
    Finset.measurable_sum (dyadicBlock m) fun j _ ↦
      (measurable_norm.comp (hY_meas j)).pow_const (1 / c)
  have hrpow_int : Integrable (fun ω ↦ (∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) ^ c) P := by
    have hbound : ∀ ω, (∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) ^ c ≤
        1 + ∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c) := fun ω ↦ by
      by_cases h1 : ∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c) ≤ 1
      · have hle : (∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) ^ c ≤ 1 :=
          Real.rpow_le_one (hsum_nonneg ω) h1 hc0.le
        linarith [hsum_nonneg ω]
      · have hle : (∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) ^ c ≤
            ∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c) :=
          Real.rpow_le_self_of_one_le (le_of_not_ge h1) hc1
        linarith
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint_sum)
      (hsum_meas.pow_const c).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hsum_nonneg ω) c)]
    exact hbound ω
  have h1 : ∫ ω, dyadicMaxNorm Y m ω ∂P ≤
      (∫ ω, (∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) ∂P) ^ c := by
    calc ∫ ω, dyadicMaxNorm Y m ω ∂P
        ≤ ∫ ω, (∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) ^ c ∂P :=
          integral_mono hint_max hrpow_int hpoint
      _ ≤ (∫ ω, (∑ j ∈ dyadicBlock m, ‖Y j ω‖ ^ (1 / c)) ∂P) ^ c :=
          integral_rpow_le_rpow_integral hsum_nonneg hint_sum hrpow_int hc0 hc1
  refine ⟨h1, ?_⟩
  rw [hint_eq, card_dyadicBlock, Nat.cast_pow, Nat.cast_ofNat,
    Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) c]

/-- Markov tail bound for the dyadic maximum norm over any block $S$ of size $2^m$ in
$\mathbb{N} \setminus \{0\}$ (Section 3.6, equation 293):
for any $c > 0$, $r \in \mathbb{R}$, and $m \in \mathbb{N}$,
$\mathbb{P}(\max_{j \in S} \|Y_j\| \ge 2^{r m}) \le
\mathbb{E}[\|Y_1\|^{1/c}] \cdot 2^{-m (r - c) / c}$. -/
theorem measureReal_sup_norm_ge_le
    {Y : ℕ → Ω → E} {K : Measure E}
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    {c : ℝ} (hc : 0 < c) (r : ℝ) {m : ℕ}
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K)
    {S : Finset ℕ} (hS_ne : S.Nonempty) (hS_one : ∀ j ∈ S, 1 ≤ j)
    (hS_card : S.card = 2 ^ m) :
    P.real {ω : Ω | (2 : ℝ) ^ (r * (m : ℝ)) ≤ S.sup' hS_ne (fun j ↦ ‖Y j ω‖)} ≤
      (∫ y, ‖y‖ ^ (1 / c) ∂K) * (2 : ℝ) ^ (- (m : ℝ) * (r - c) / c) := by
  obtain ⟨hpoint, hint_sum, hint_eq⟩ :=
    sup_norm_le_rpow_sum_and_integral_sum hY_law hc hK_moment hS_ne hS_one
  have h1c_pos : 0 < 1 / c := one_div_pos.mpr hc
  have hsub :
      {ω : Ω | (2 : ℝ) ^ (r * (m : ℝ)) ≤ S.sup' hS_ne (fun j ↦ ‖Y j ω‖)} ⊆
      {ω : Ω | (2 : ℝ) ^ (r * (m : ℝ) / c) ≤ ∑ j ∈ S, ‖Y j ω‖ ^ (1 / c)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hle := hω.trans (hpoint ω)
    have hpow := Real.rpow_le_rpow (by positivity) hle h1c_pos.le
    rw [← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      mul_one_div_cancel hc.ne', Real.rpow_one, mul_one_div] at hpow
    exact hpow
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r * (m : ℝ) / c) := by positivity
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hint_sum ((2 : ℝ) ^ (r * (m : ℝ) / c))
  rw [hint_eq, hS_card, Nat.cast_pow, Nat.cast_ofNat] at hmarkov
  calc P.real {ω : Ω | (2 : ℝ) ^ (r * (m : ℝ)) ≤ S.sup' hS_ne (fun j ↦ ‖Y j ω‖)}
      ≤ P.real {ω : Ω | (2 : ℝ) ^ (r * (m : ℝ) / c) ≤ ∑ j ∈ S, ‖Y j ω‖ ^ (1 / c)} :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ((2 : ℝ) ^ m * ∫ y, ‖y‖ ^ (1 / c) ∂K) / (2 : ℝ) ^ (r * (m : ℝ) / c) :=
        (le_div_iff₀' h2pos).mpr hmarkov
    _ = (∫ y, ‖y‖ ^ (1 / c) ∂K) * (2 : ℝ) ^ (- (m : ℝ) * (r - c) / c) := by
        rw [mul_comm ((2 : ℝ) ^ m), mul_div_assoc]
        congr 1
        rw [← Real.rpow_natCast 2 m, ← Real.rpow_sub (by norm_num)]
        congr 1
        field_simp [hc.ne']
        ring

/-- Tail probability bound for $B_m = \{\max_{j \in J_m} \|Y_j\| \ge 2^{r m}\}$
(Section 3.6, equation 293). -/
theorem measureReal_eventB_le
    {Y : ℕ → Ω → E} {K : Measure E}
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    {c : ℝ} (hc : 0 < c) (r : ℝ)
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K) (m : ℕ) :
    P.real (eventB Y r m) ≤
      (∫ y, ‖y‖ ^ (1 / c) ∂K) * (2 : ℝ) ^ (- (m : ℝ) * (r - c) / c) := by
  exact measureReal_sup_norm_ge_le hY_law hc r hK_moment (dyadicBlock_nonempty m)
    (fun _ hj ↦ Nat.le_of_add_left_le (mem_Icc.mp hj).1) (card_dyadicBlock m)

/-- Tail probability bound for $B^{\mathrm{step}}_m =
\{\max_{k \in J^{\mathrm{step}}_m} \|Y_k\| \ge 2^{r m}\}$. -/
theorem measureReal_eventBStep_le
    {Y : ℕ → Ω → E} {K : Measure E}
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    {c : ℝ} (hc : 0 < c) (r : ℝ)
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K) (m : ℕ) :
    P.real (eventBStep Y r m) ≤
      (∫ y, ‖y‖ ^ (1 / c) ∂K) * (2 : ℝ) ^ (- (m : ℝ) * (r - c) / c) := by
  exact measureReal_sup_norm_ge_le hY_law hc r hK_moment (dyadicStepBlock_nonempty m)
    (fun k hk ↦ by
      have h1 := (mem_Ico.mp hk).1
      exact (Nat.one_le_two_pow).trans h1)
    (card_dyadicStepBlock m)

/-- Summability $\sum_{m=0}^\infty \mathbb{P}(B_m) < \infty$ for $0 < c < r$
(Section 3.6, line 295). -/
theorem tsum_measure_eventB_ne_top
    {Y : ℕ → Ω → E} {K : Measure E}
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    {c r : ℝ} (hc : 0 < c) (hcr : c < r)
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K) :
    (∑' m : ℕ, P (eventB Y r m)) ≠ ∞ := by
  have hbase_lt : (2 : ℝ) ^ (- (r - c) / c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by linarith) hc)
  have hgeom :
      Summable (fun m : ℕ ↦ (∫ y, ‖y‖ ^ (1 / c) ∂K) * ((2 : ℝ) ^ (- (r - c) / c)) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hbase_lt).mul_left _
  refine tsum_measure_ne_top_of_measureReal_le hgeom fun m ↦ ?_
  refine (measureReal_eventB_le hY_law hc r hK_moment m).trans (le_of_eq ?_)
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- Summability $\sum_{m=0}^\infty \mathbb{P}(B^{\mathrm{step}}_m) < \infty$ for $0 < c < r$. -/
theorem tsum_measure_eventBStep_ne_top
    {Y : ℕ → Ω → E} {K : Measure E}
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    {c r : ℝ} (hc : 0 < c) (hcr : c < r)
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K) :
    (∑' m : ℕ, P (eventBStep Y r m)) ≠ ∞ := by
  have hbase_lt : (2 : ℝ) ^ (- (r - c) / c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by linarith) hc)
  have hgeom :
      Summable (fun m : ℕ ↦ (∫ y, ‖y‖ ^ (1 / c) ∂K) * ((2 : ℝ) ^ (- (r - c) / c)) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hbase_lt).mul_left _
  refine tsum_measure_ne_top_of_measureReal_le hgeom fun m ↦ ?_
  refine (measureReal_eventBStep_le hY_law hc r hK_moment m).trans (le_of_eq ?_)
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- By the first Borel–Cantelli lemma, $B_m$ occurs only finitely many times almost surely
(Section 3.6, lines 295–296). -/
theorem ae_eventually_notMem_eventB
    {Y : ℕ → Ω → E} {K : Measure E}
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    {c r : ℝ} (hc : 0 < c) (hcr : c < r)
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ eventB Y r m :=
  MeasureTheory.ae_eventually_notMem (tsum_measure_eventB_ne_top hY_law hc hcr hK_moment)

/-- By the first Borel–Cantelli lemma, $B^{\mathrm{step}}_m$ occurs only finitely many times
almost surely. -/
theorem ae_eventually_notMem_eventBStep
    {Y : ℕ → Ω → E} {K : Measure E}
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    {c r : ℝ} (hc : 0 < c) (hcr : c < r)
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ eventBStep Y r m :=
  MeasureTheory.ae_eventually_notMem (tsum_measure_eventBStep_ne_top hY_law hc hcr hK_moment)

end DyadicBlocks

end Papers.arxiv_2605_14008
