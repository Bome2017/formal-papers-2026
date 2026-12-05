module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sisi Miao, Laurent Schmalen,
   "Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes",
   arXiv:2607.13719 (v1), https://arxiv.org/abs/2607.13719v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.MinMax
public import Papers.arxiv_2607_13719.ErrorErasureDecoding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Refined Dynamic Reliability Score Decoder (rDRSD)

This module formalizes the Refined Dynamic Reliability Score Decoder (rDRSD) — including $q$-bit
Dynamic Reliability Score (DRS) quantization and updates, Gaussian threshold initialization and
unique equiprobable threshold existence, check-node DRS and effective bit-DRS routing, DRS-based
miscorrection detection, component-code Error-and-Erasure Decoding (EaED) with conflict tracking,
iterative block and windowed rDRSD on Generalized Product Codes (GPCs), and memory/internal
data-flow bounds — from Section V (plus Algorithm 3) of Sisi Miao and Laurent Schmalen,
*Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes*
(`arXiv:2607.13719v1`), under standard Lean axioms:

1. **$q$-bit DRS quantization and updates** (Section V-A, V-A3, lines 340–343, 400–404): `drsMax`
   ($2^q - 1$), `drsClip`, `drsInc`, and `drsDec`, with idempotence and monotonicity.
2. **DRS initialization, BI-AWGN threshold laws, and IVT uniqueness** (Section V-A1, lines
345–367; Algorithm 4, lines 9–16): `numDrsClasses`,
   `drsUpperTailProb`, `drsIntervalProb`, `Measure.real` bridges on `gaussianReal 0 (awgnStdVar σ)`,
   IVT existence/uniqueness (`existsUnique_drsUpperTailProb_eq` and
   `existsUnique_equiprobable_drsThresholds`), and `initBitDrs` with exact Gaussian class laws.
3. **Check-node DRS, effective bit DRS, and miscorrection detection** (Section V-A1, V-A2, Eq.
(2) `\label{eq:miscorrectionCheck}`,
   lines 368–394, 412): `erasureZeroFill`, `gpcCNIsCodeword`, `forall_gpcCNIsCodeword_iff`,
   `effectiveBitDrs`, `gpcEffectiveBitDrs`, `anchorConflictPositions`, `flippedDrsSum`,
   `isDrsMiscorrectionDetected`, and `fiveIterThresholdSchedule`.
4. **Component-code EaED with miscorrection detection** (Algorithm 3,
   `algorithms/EaED.tex` lines 7–44; Section IV-A line 217; Section V-C3 line 477):
   `expandPatternPairs`, `eaedPatternsFromPairs`, `eaedStep`, reduction to `bdd`, flip bound
   $\le t$, conflict bound $|\mathcal{F}| \le 2\mathcal{J}t$ (`card_eaedStep_conflict_le`), and
   recovery `eaedStep_eq_some_of_two_mul_add_erasureCount_le`.
5. **Block and windowed rDRSD and memory** (Section V-B, V-C, Algorithms 4 & 5,
`algorithms/DRSD.tex` lines 1–68, `content.tex` lines 406–478):
   `RdrsdRegisters`, `gpcRdrsdInit`, `gpcRdrsdCNStep`, `gpcRdrsdSweep`, `gpcRdrsdLoop`,
   `gpcRdrsdDecode`, $q$-bit range invariants, codeword preservation and CN-DRS reinforcement,
   `windowedEffectiveCNCount`, and `rdrsdMemory`.

## Main declarations

- `Papers.arxiv_2607_13719.drsMax`, `Papers.arxiv_2607_13719.drsClip`,
  `Papers.arxiv_2607_13719.drsInc`, `Papers.arxiv_2607_13719.drsDec`.
- `Papers.arxiv_2607_13719.numDrsClasses`, `Papers.arxiv_2607_13719.drsUpperTailProb`,
  `Papers.arxiv_2607_13719.drsIntervalProb`,
  `Papers.arxiv_2607_13719.existsUnique_drsUpperTailProb_eq`,
  `Papers.arxiv_2607_13719.existsUnique_equiprobable_drsThresholds`,
  `Papers.arxiv_2607_13719.initBitDrs`.
- `Papers.arxiv_2607_13719.erasureZeroFill`, `Papers.arxiv_2607_13719.gpcCNIsCodeword`,
  `Papers.arxiv_2607_13719.forall_gpcCNIsCodeword_iff`,
  `Papers.arxiv_2607_13719.effectiveBitDrs`, `Papers.arxiv_2607_13719.gpcEffectiveBitDrs`,
  `Papers.arxiv_2607_13719.anchorConflictPositions`, `Papers.arxiv_2607_13719.flippedDrsSum`,
  `Papers.arxiv_2607_13719.isDrsMiscorrectionDetected`,
  `Papers.arxiv_2607_13719.fiveIterThresholdSchedule`.
- `Papers.arxiv_2607_13719.expandPatternPairs`, `Papers.arxiv_2607_13719.eaedStep`,
  `Papers.arxiv_2607_13719.eaedStep_eq_bdd_of_erasureFree`,
  `Papers.arxiv_2607_13719.nonErasedDist_bdd_fillErasures_le`,
  `Papers.arxiv_2607_13719.card_eaedStep_conflict_le`,
  `Papers.arxiv_2607_13719.eaedStep_eq_some_of_two_mul_add_erasureCount_le`.
- `Papers.arxiv_2607_13719.RdrsdRegisters`, `Papers.arxiv_2607_13719.gpcRdrsdInit`,
  `Papers.arxiv_2607_13719.gpcRdrsdCNStep`, `Papers.arxiv_2607_13719.gpcRdrsdSweep`,
  `Papers.arxiv_2607_13719.gpcRdrsdLoop`, `Papers.arxiv_2607_13719.gpcRdrsdDecode`,
  `Papers.arxiv_2607_13719.windowedEffectiveCNCount`, `Papers.arxiv_2607_13719.rdrsdMemory`.

## Source correspondence

- `content.tex`: Section V (`\label{sec:DRSD}`, lines 335–479).
- `algorithms/EaED.tex` (`\label{alg:eaed}`, lines 1–44).
- `algorithms/DRSD.tex` (`\label{alg:DRSD}`, lines 1–68).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13719

open Finset Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped Topology

/-! ### Section V-A & V-A3: $q$-Bit DRS Quantization, Clipping, and Updates
Source: `content.tex` lines 340–343 and 399–404; `algorithms/DRSD.tex` lines 28 and 40. -/

section DrsQuantization

/-- Maximum $q$-bit Dynamic Reliability Score value $2^q - 1$. -/
def drsMax (q : ℕ) : ℕ := 2 ^ q - 1

theorem drsMax_def (q : ℕ) : drsMax q = 2 ^ q - 1 := rfl

/-- Clipping a reliability score $d$ into $\{0, 1, \ldots, 2^q - 1\}$. -/
def drsClip (q d : ℕ) : ℕ := min d (2 ^ q - 1)

theorem drsClip_def (q d : ℕ) : drsClip q d = min d (2 ^ q - 1) := rfl

/-- Every clipped reliability score is bounded above by `drsMax q`. -/
theorem drsClip_le_drsMax (q d : ℕ) : drsClip q d ≤ drsMax q := min_le_right _ _

/-- Reliability scores within $\{0, \ldots, 2^q - 1\}$ are fixed by `drsClip q`. -/
@[simp, grind =]
theorem drsClip_eq_self_of_le {q d : ℕ} (hd : d ≤ drsMax q) : drsClip q d = d := min_eq_left hd

/-- Clipping to $q$ bits is idempotent. -/
@[simp, grind =]
theorem drsClip_drsClip (q d : ℕ) : drsClip q (drsClip q d) = drsClip q d :=
  drsClip_eq_self_of_le (drsClip_le_drsMax q d)

/-- The $q$-bit clipping operator `drsClip q` is monotone. -/
theorem monotone_drsClip (q : ℕ) : Monotone (drsClip q) := fun _ _ h ↦ min_le_min_right _ h

/-- Clipped check-node DRS increment $d \mapsto \min(d + 1, 2^q - 1)$. -/
def drsInc (q d : ℕ) : ℕ := drsClip q (d + 1)

theorem drsInc_def (q d : ℕ) : drsInc q d = drsClip q (d + 1) := rfl

/-- Every incremented check-node reliability score remains at most `drsMax q`. -/
theorem drsInc_le_drsMax (q d : ℕ) : drsInc q d ≤ drsMax q := drsClip_le_drsMax q (d + 1)

/-- The clipped increment `drsInc q` is monotone. -/
theorem monotone_drsInc (q : ℕ) : Monotone (drsInc q) :=
  fun _ _ h ↦ monotone_drsClip q (Nat.add_le_add_right h 1)

/-- Clipped variable-node DRS decrement $d \mapsto \min(d - 1, 2^q - 1)$. -/
def drsDec (q d : ℕ) : ℕ := drsClip q (d - 1)

theorem drsDec_def (q d : ℕ) : drsDec q d = drsClip q (d - 1) := rfl

/-- Every decremented variable-node reliability score remains at most `drsMax q`. -/
theorem drsDec_le_drsMax (q d : ℕ) : drsDec q d ≤ drsMax q := drsClip_le_drsMax q (d - 1)

/-- The clipped decrement `drsDec q` is monotone. -/
theorem monotone_drsDec (q : ℕ) : Monotone (drsDec q) :=
  fun _ _ h ↦ monotone_drsClip q (Nat.sub_le_sub_right h 1)

end DrsQuantization

/-! ### Section V-A1: DRS Initialization, BI-AWGN Threshold Laws, and IVT Uniqueness
Source: `content.tex` lines 345–367 and `algorithms/DRSD.tex` lines 9–16. -/

section DrsInitialization

/-- Number of initial reliability classes $\lambda = D_{\max} - D_{\min} + 1$. -/
def numDrsClasses (dMin dMax : ℕ) : ℕ := dMax - dMin + 1

theorem numDrsClasses_def (dMin dMax : ℕ) : numDrsClasses dMin dMax = dMax - dMin + 1 := rfl

/-- The number of initial reliability classes is always positive. -/
theorem numDrsClasses_pos (dMin dMax : ℕ) : 0 < numDrsClasses dMin dMax := by
  rw [numDrsClasses_def]; omega

/-- BI-AWGN output-magnitude upper-tail probability
$Q\bigl(\frac{r - 1}{\sigma}\bigr) + Q\bigl(\frac{r + 1}{\sigma}\bigr)$. -/
noncomputable def drsUpperTailProb (σ r : ℝ) : ℝ :=
  gaussianQ ((r - 1) / σ) + gaussianQ ((r + 1) / σ)

theorem drsUpperTailProb_def (σ r : ℝ) :
    drsUpperTailProb σ r = gaussianQ ((r - 1) / σ) + gaussianQ ((r + 1) / σ) := rfl

/-- BI-AWGN threshold interval probability
$Q\bigl(\frac{T_d - 1}{\sigma}\bigr) - Q\bigl(\frac{T_{d+1} - 1}{\sigma}\bigr) +
Q\bigl(\frac{T_d + 1}{\sigma}\bigr) - Q\bigl(\frac{T_{d+1} + 1}{\sigma}\bigr)$. -/
noncomputable def drsIntervalProb (σ Td Td1 : ℝ) : ℝ :=
  gaussianQ ((Td - 1) / σ) - gaussianQ ((Td1 - 1) / σ) +
    gaussianQ ((Td + 1) / σ) - gaussianQ ((Td1 + 1) / σ)

theorem drsIntervalProb_def (σ Td Td1 : ℝ) :
    drsIntervalProb σ Td Td1 =
      gaussianQ ((Td - 1) / σ) - gaussianQ ((Td1 - 1) / σ) +
        gaussianQ ((Td + 1) / σ) - gaussianQ ((Td1 + 1) / σ) := rfl

/-- `drsIntervalProb σ Td Td1` equals `drsUpperTailProb σ Td - drsUpperTailProb σ Td1`. -/
theorem drsIntervalProb_eq_drsUpperTailProb_sub (σ Td Td1 : ℝ) :
    drsIntervalProb σ Td Td1 = drsUpperTailProb σ Td - drsUpperTailProb σ Td1 := by
  rw [drsIntervalProb_def, drsUpperTailProb_def, drsUpperTailProb_def]; ring

/-- At $r = 0$, Gaussian reflection gives `drsUpperTailProb σ 0 = 1`. -/
@[simp, grind =]
theorem drsUpperTailProb_zero (σ : ℝ) : drsUpperTailProb σ 0 = 1 := by
  have hneg : (0 - 1) / σ = -((0 + 1) / σ) := by ring
  rw [drsUpperTailProb_def, hneg, gaussianQ_neg]; ring

/-- `drsUpperTailProb σ` is continuous on $\mathbb{R}$. -/
theorem continuous_drsUpperTailProb (σ : ℝ) : Continuous (drsUpperTailProb σ) := by
  rw [funext (drsUpperTailProb_def σ)]; fun_prop

/-- For $\sigma > 0$, `drsUpperTailProb σ` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_drsUpperTailProb {σ : ℝ} (hσ : 0 < σ) : StrictAnti (drsUpperTailProb σ) := by
  intro r₁ r₂ hlt; rw [drsUpperTailProb_def, drsUpperTailProb_def]
  linarith [strictAnti_gaussianQ (div_lt_div_of_pos_right (by linarith : r₁ - 1 < r₂ - 1) hσ),
    strictAnti_gaussianQ (div_lt_div_of_pos_right (by linarith : r₁ + 1 < r₂ + 1) hσ)]

/-- For $\sigma > 0$, `drsUpperTailProb σ r` tends to $0$ as $r \to +\infty$. -/
theorem tendsto_drsUpperTailProb_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (drsUpperTailProb σ) atTop (𝓝 0) := by
  have h1 := (tendsto_atTop_add_const_right atTop (-1) tendsto_id).atTop_div_const hσ
  have h2 := (tendsto_atTop_add_const_right atTop 1 tendsto_id).atTop_div_const hσ
  have hsum := (tendsto_gaussianQ_atTop.comp h1).add (tendsto_gaussianQ_atTop.comp h2)
  rw [add_zero] at hsum; exact hsum.congr fun r ↦ (drsUpperTailProb_def σ r).symm

/-- For $\sigma > 0$ and $T_d \le T_{d+1}$, `drsIntervalProb σ Td Td1` is nonnegative. -/
theorem drsIntervalProb_nonneg {σ Td Td1 : ℝ} (hσ : 0 < σ) (hT : Td ≤ Td1) :
    0 ≤ drsIntervalProb σ Td Td1 := by
  rw [drsIntervalProb_eq_drsUpperTailProb_sub, sub_nonneg]
  exact (strictAnti_drsUpperTailProb hσ).antitone hT

/-- For $\sigma > 0$ and $T_d < T_{d+1}$, `drsIntervalProb σ Td Td1` is strictly positive. -/
theorem drsIntervalProb_pos {σ Td Td1 : ℝ} (hσ : 0 < σ) (hT : Td < Td1) :
    0 < drsIntervalProb σ Td Td1 := by
  rw [drsIntervalProb_eq_drsUpperTailProb_sub, sub_pos]
  exact strictAnti_drsUpperTailProb hσ hT

/-- **Telescoping identity for BI-AWGN DRS threshold probabilities**: summing
`drsIntervalProb σ (T d) (T (d + 1))` over $d < m$ with $T_0 = 0$ gives
$1 - \mathrm{drsUpperTailProb}(\sigma, T_m)$. -/
theorem sum_drsIntervalProb_eq (σ : ℝ) (T : ℕ → ℝ) (hT0 : T 0 = 0) (m : ℕ) :
    (∑ d ∈ Finset.range m, drsIntervalProb σ (T d) (T (d + 1))) =
      1 - drsUpperTailProb σ (T m) := by
  induction m with
  | zero => rw [Finset.range_zero, Finset.sum_empty, hT0, drsUpperTailProb_zero, sub_self]
  | succ k ih => rw [Finset.sum_range_succ, ih, drsIntervalProb_eq_drsUpperTailProb_sub]; ring

/-- If each of `numClasses > 0` threshold intervals has probability `1 / numClasses`, their sum
equals $1$. -/
theorem sum_drsIntervalProb_of_equiprobable {σ : ℝ} {T : ℕ → ℝ} {numClasses : ℕ}
    (hpos : 0 < numClasses)
    (heq : ∀ d ∈ Finset.range numClasses,
      drsIntervalProb σ (T d) (T (d + 1)) = 1 / (numClasses : ℝ)) :
    (∑ d ∈ Finset.range numClasses, drsIntervalProb σ (T d) (T (d + 1))) = 1 := by
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hpos.ne')

/-- **Gaussian `Measure.real` bridge for finite BI-AWGN DRS intervals**: for every $x \in
\mathbb{F}_2$, $\sigma > 0$, and $0 \le T_d \le T_{d+1}$, $|\mu(x) + n| \in [T_d, T_{d+1})$ has
Gaussian probability `drsIntervalProb σ Td Td1`, independent of $x$. -/
theorem measureReal_abs_bpskMod_add_mem_Ico_eq_drsIntervalProb
    {σ Td Td1 : ℝ} (x : ZMod 2) (hσ : 0 < σ) (hTd0 : 0 ≤ Td) (hTd : Td ≤ Td1) :
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | Td ≤ |bpskMod x + n| ∧ |bpskMod x + n| < Td1} = drsIntervalProb σ Td Td1 := by
  rw [measureReal_abs_bpskMod_add_mem_Ico x hσ hTd0 hTd, drsIntervalProb_def]

/-- **Channel symmetry of BI-AWGN output-magnitude intervals**: $|\mu(x) + n| \in [T_d, T_{d+1})$
has identical Gaussian probability for any transmitted bits $x_1, x_2 \in \mathbb{F}_2$. -/
theorem measureReal_abs_bpskMod_add_mem_Ico_eq_of_zmod2
    {σ Td Td1 : ℝ} (x₁ x₂ : ZMod 2) (hσ : 0 < σ) (hTd0 : 0 ≤ Td) (hTd : Td ≤ Td1) :
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | Td ≤ |bpskMod x₁ + n| ∧ |bpskMod x₁ + n| < Td1} =
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | Td ≤ |bpskMod x₂ + n| ∧ |bpskMod x₂ + n| < Td1} := by
  rw [measureReal_abs_bpskMod_add_mem_Ico_eq_drsIntervalProb x₁ hσ hTd0 hTd,
    measureReal_abs_bpskMod_add_mem_Ico_eq_drsIntervalProb x₂ hσ hTd0 hTd]

/-- **Gaussian `Measure.real` bridge for the top unbounded DRS class**: for $x \in \mathbb{F}_2$,
$\sigma > 0$, and $T_d \ge 0$, $|\mu(x) + n| \ge T_d$ has probability `drsUpperTailProb σ Td`. -/
theorem measureReal_le_abs_bpskMod_add_eq_drsUpperTailProb
    {σ Td : ℝ} (x : ZMod 2) (hσ : 0 < σ) (hTd0 : 0 ≤ Td) :
    (gaussianReal 0 (awgnStdVar σ)).real {n : ℝ | Td ≤ |bpskMod x + n|} =
      drsUpperTailProb σ Td := by
  rw [measureReal_le_abs_bpskMod_add x hσ hTd0, drsUpperTailProb_def]

/-- **Existence and uniqueness of BI-AWGN upper-tail DRS thresholds**: for $\sigma > 0$ and
$p \in (0, 1]$, there exists a unique $r \ge 0$ with `drsUpperTailProb σ r = p`. -/
theorem existsUnique_drsUpperTailProb_eq {σ p : ℝ} (hσ : 0 < σ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃! r : ℝ, 0 ≤ r ∧ drsUpperTailProb σ r = p := by
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_drsUpperTailProb_atTop hσ).eventually (Iio_mem_nhds hp0))
  let R : ℝ := max 0 R₀
  have hmem : p ∈ Set.Icc (drsUpperTailProb σ R) (drsUpperTailProb σ 0) :=
    ⟨(hR₀ R (le_max_right 0 R₀)).le, by rwa [drsUpperTailProb_zero]⟩
  obtain ⟨r, hrIcc, hrp⟩ :=
    intermediate_value_Icc' (le_max_left 0 R₀) (continuous_drsUpperTailProb σ).continuousOn hmem
  exact ⟨r, ⟨hrIcc.1, hrp⟩, fun r' ⟨_, hr'p⟩ ↦
    (strictAnti_drsUpperTailProb hσ).injective (hr'p.trans hrp.symm)⟩

/-- **Existence and uniqueness of equiprobable BI-AWGN DRS initialization thresholds**: for
$\sigma > 0$ and `numClasses > 0`, there exists a unique `T : Fin numClasses → ℝ` with $T_0 = 0$,
`StrictMono T`, interval probability `1 / numClasses` on all finite classes, and upper-tail
probability `1 / numClasses` on the top unbounded class. -/
theorem existsUnique_equiprobable_drsThresholds {σ : ℝ} {numClasses : ℕ}
    (hσ : 0 < σ) (hpos : 0 < numClasses) :
    ∃! T : Fin numClasses → ℝ,
      T ⟨0, hpos⟩ = 0 ∧ StrictMono T ∧
      (∀ (d : Fin numClasses) (hd : d.1 + 1 < numClasses),
        drsIntervalProb σ (T d) (T ⟨d.1 + 1, hd⟩) = 1 / (numClasses : ℝ)) ∧
      drsUpperTailProb σ (T ⟨numClasses - 1, Nat.sub_lt hpos zero_lt_one⟩) =
        1 / (numClasses : ℝ) := by
  have hnc_pos : (0 : ℝ) < (numClasses : ℝ) := Nat.cast_pos.mpr hpos
  have hp_bounds (d : Fin numClasses) :
      0 < 1 - (d.1 : ℝ) / (numClasses : ℝ) ∧ 1 - (d.1 : ℝ) / (numClasses : ℝ) ≤ 1 := by
    have hdiv_lt := (div_lt_one hnc_pos).mpr (Nat.cast_lt.mpr d.2)
    have hdiv_nn : 0 ≤ (d.1 : ℝ) / (numClasses : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  let T : Fin numClasses → ℝ := fun d ↦
    (existsUnique_drsUpperTailProb_eq hσ (hp_bounds d).1 (hp_bounds d).2).exists.choose
  have hT_spec (d : Fin numClasses) :
      0 ≤ T d ∧ drsUpperTailProb σ (T d) = 1 - (d.1 : ℝ) / (numClasses : ℝ) :=
    (existsUnique_drsUpperTailProb_eq hσ (hp_bounds d).1 (hp_bounds d).2).exists.choose_spec
  have hT_zero : T ⟨0, hpos⟩ = 0 := by
    apply (strictAnti_drsUpperTailProb hσ).injective
    rw [(hT_spec ⟨0, hpos⟩).2, drsUpperTailProb_zero]; simp
  have hT_mono : StrictMono T := by
    intro d₁ d₂ hlt
    have hdiv := div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hnc_pos
    have hprob : drsUpperTailProb σ (T d₂) < drsUpperTailProb σ (T d₁) := by
      rw [(hT_spec d₁).2, (hT_spec d₂).2]; linarith
    by_contra hnot
    exact hprob.not_ge ((strictAnti_drsUpperTailProb hσ).antitone (not_lt.mp hnot))
  have hT_ivl (d : Fin numClasses) (hd : d.1 + 1 < numClasses) :
      drsIntervalProb σ (T d) (T ⟨d.1 + 1, hd⟩) = 1 / (numClasses : ℝ) := by
    rw [drsIntervalProb_eq_drsUpperTailProb_sub, (hT_spec d).2, (hT_spec ⟨d.1 + 1, hd⟩).2]
    push_cast; field_simp; ring
  have hT_top :
      drsUpperTailProb σ (T ⟨numClasses - 1, Nat.sub_lt hpos zero_lt_one⟩) =
        1 / (numClasses : ℝ) := by
    rw [(hT_spec ⟨numClasses - 1, Nat.sub_lt hpos zero_lt_one⟩).2]
    have h1 : 1 ≤ numClasses := hpos
    have hcast : ((numClasses - 1 : ℕ) : ℝ) = (numClasses : ℝ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [hcast]; field_simp; ring
  refine ⟨T, ⟨hT_zero, hT_mono, hT_ivl, hT_top⟩, fun T' ⟨hT'0, _, hT'ivl, _⟩ ↦ ?_⟩
  have hT'_tail : ∀ (k : ℕ) (hk : k < numClasses),
      drsUpperTailProb σ (T' ⟨k, hk⟩) = 1 - (k : ℝ) / (numClasses : ℝ) := by
    intro k; induction k with
    | zero => intro hk; rw [hT'0, drsUpperTailProb_zero]; simp
    | succ k ih =>
      intro hk1
      have hk : k < numClasses := Nat.lt_of_succ_lt hk1
      have hstep := hT'ivl ⟨k, hk⟩ hk1
      rw [drsIntervalProb_eq_drsUpperTailProb_sub, ih hk] at hstep; push_cast
      have hgoal : 1 - (k : ℝ) / (numClasses : ℝ) - 1 / (numClasses : ℝ) =
          1 - ((k : ℝ) + 1) / (numClasses : ℝ) := by field_simp; ring
      linarith
  ext d
  exact (strictAnti_drsUpperTailProb hσ).injective
    ((hT'_tail d.1 d.2).trans (hT_spec d).2.symm)

private theorem classical_decide_eq_true (P : Prop) :
    @decide P (Classical.dec P) = true ↔ P := by
  cases Classical.dec P with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

private noncomputable def initBitDrsSet (dMin dMax : ℕ) (T : ℕ → ℝ) (yTilde : ℝ) : Finset ℕ :=
  (Finset.Icc dMin dMax).filter fun d ↦ @decide (T d ≤ |yTilde|) (Classical.dec _)

private theorem mem_initBitDrsSet_iff {dMin dMax k : ℕ} {T : ℕ → ℝ} {yTilde : ℝ} :
    k ∈ initBitDrsSet dMin dMax T yTilde ↔ (dMin ≤ k ∧ k ≤ dMax) ∧ T k ≤ |yTilde| := by
  simp [initBitDrsSet]

/-- Initial variable-node DRS quantizer assigning the largest $d \in [D_{\min}, D_{\max}]$ with
$T_d \le |\tilde{y}|$ (or $D_{\min}$ if none). -/
noncomputable def initBitDrs (dMin dMax : ℕ) (T : ℕ → ℝ) (yTilde : ℝ) : ℕ :=
  let S := (Finset.Icc dMin dMax).filter fun d ↦ @decide (T d ≤ |yTilde|) (Classical.dec _)
  if h : S.Nonempty then S.max' h else dMin

theorem initBitDrs_def (dMin dMax : ℕ) (T : ℕ → ℝ) (yTilde : ℝ) :
    initBitDrs dMin dMax T yTilde =
      let S := (Finset.Icc dMin dMax).filter fun d ↦ @decide (T d ≤ |yTilde|) (Classical.dec _)
      if h : S.Nonempty then S.max' h else dMin := rfl

private theorem initBitDrs_eq_ite (dMin dMax : ℕ) (T : ℕ → ℝ) (yTilde : ℝ) :
    initBitDrs dMin dMax T yTilde =
      if h : (initBitDrsSet dMin dMax T yTilde).Nonempty then
        (initBitDrsSet dMin dMax T yTilde).max' h
      else dMin := rfl

/-- When $D_{\min} \le D_{\max}$, `initBitDrs` lies in $[D_{\min}, D_{\max}]$. -/
theorem initBitDrs_mem_Icc {dMin dMax : ℕ} (hle : dMin ≤ dMax) (T : ℕ → ℝ) (yTilde : ℝ) :
    dMin ≤ initBitDrs dMin dMax T yTilde ∧ initBitDrs dMin dMax T yTilde ≤ dMax := by
  rw [initBitDrs_eq_ite]; split_ifs with h
  · exact (mem_initBitDrsSet_iff.mp (Finset.max'_mem _ h)).1
  · exact ⟨le_rfl, hle⟩

/-- For monotone $T$, $D_{\min} \le d < D_{\max}$, and $T_d \le |\tilde{y}| < T_{d+1}$,
`initBitDrs` assigns $d$. -/
theorem initBitDrs_eq_of_mem_Ico {dMin dMax d : ℕ} {T : ℕ → ℝ} {yTilde : ℝ}
    (hmono : Monotone T) (hdMin : dMin ≤ d) (hdMax : d < dMax)
    (hlo : T d ≤ |yTilde|) (hhi : |yTilde| < T (d + 1)) :
    initBitDrs dMin dMax T yTilde = d := by
  have hd_mem : d ∈ initBitDrsSet dMin dMax T yTilde :=
    mem_initBitDrsSet_iff.mpr ⟨⟨hdMin, hdMax.le⟩, hlo⟩
  have hne : (initBitDrsSet dMin dMax T yTilde).Nonempty := ⟨d, hd_mem⟩
  rw [initBitDrs_eq_ite]; simp only [hne, ↓reduceDIte]
  refine le_antisymm (Finset.max'_le _ hne d fun k hk ↦ ?_) (Finset.le_max' _ d hd_mem)
  have hk' := mem_initBitDrsSet_iff.mp hk
  by_contra hgt
  exact (hhi.trans_le (hmono (by omega : d + 1 ≤ k))).not_ge hk'.2

/-- When $D_{\min} \le D_{\max}$ and $T_{D_{\max}} \le |\tilde{y}|$, `initBitDrs` assigns
$D_{\max}$. -/
theorem initBitDrs_eq_dMax_of_le {dMin dMax : ℕ} {T : ℕ → ℝ} {yTilde : ℝ}
    (hle : dMin ≤ dMax) (hhi : T dMax ≤ |yTilde|) :
    initBitDrs dMin dMax T yTilde = dMax := by
  have hd_mem : dMax ∈ initBitDrsSet dMin dMax T yTilde :=
    mem_initBitDrsSet_iff.mpr ⟨⟨hle, le_rfl⟩, hhi⟩
  have hne : (initBitDrsSet dMin dMax T yTilde).Nonempty := ⟨dMax, hd_mem⟩
  rw [initBitDrs_eq_ite]; simp only [hne, ↓reduceDIte]
  exact le_antisymm
    (Finset.max'_le _ hne dMax fun _ hk ↦ (mem_initBitDrsSet_iff.mp hk).1.2)
    (Finset.le_max' _ dMax hd_mem)

/-- Under monotone $T$ with $T_{D_{\min}} = 0$ and $D_{\min} \le d < D_{\max}$,
`initBitDrs dMin dMax T yTilde = d` iff $T_d \le |\tilde{y}| < T_{d+1}$. -/
theorem initBitDrs_eq_iff_mem_Ico {dMin dMax d : ℕ} {T : ℕ → ℝ} {yTilde : ℝ}
    (hmono : Monotone T) (hT0 : T dMin = 0) (hdMin : dMin ≤ d) (hdMax : d < dMax) :
    initBitDrs dMin dMax T yTilde = d ↔ T d ≤ |yTilde| ∧ |yTilde| < T (d + 1) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hlo, hhi⟩ ↦ initBitDrs_eq_of_mem_Ico hmono hdMin hdMax hlo hhi⟩
  have h0_mem : dMin ∈ initBitDrsSet dMin dMax T yTilde :=
    mem_initBitDrsSet_iff.mpr ⟨⟨le_rfl, hdMin.trans hdMax.le⟩, hT0 ▸ abs_nonneg yTilde⟩
  have hne : (initBitDrsSet dMin dMax T yTilde).Nonempty := ⟨dMin, h0_mem⟩
  rw [initBitDrs_eq_ite] at heq; simp only [hne, ↓reduceDIte] at heq
  have hd_mem := mem_initBitDrsSet_iff.mp (heq ▸ Finset.max'_mem _ hne)
  refine ⟨hd_mem.2, ?_⟩
  by_contra hnot
  have hd1_mem : d + 1 ∈ initBitDrsSet dMin dMax T yTilde :=
    mem_initBitDrsSet_iff.mpr ⟨⟨by omega, by omega⟩, not_lt.mp hnot⟩
  have hle_max := Finset.le_max' _ (d + 1) hd1_mem
  omega

/-- Under $D_{\min} \le D_{\max}$ and $T_{D_{\min}} = 0$, `initBitDrs` assigns $D_{\max}$ iff
$T_{D_{\max}} \le |\tilde{y}|$. -/
theorem initBitDrs_eq_dMax_iff {dMin dMax : ℕ} {T : ℕ → ℝ} {yTilde : ℝ}
    (hle : dMin ≤ dMax) (hT0 : T dMin = 0) :
    initBitDrs dMin dMax T yTilde = dMax ↔ T dMax ≤ |yTilde| := by
  refine ⟨fun heq ↦ ?_, initBitDrs_eq_dMax_of_le hle⟩
  have h0_mem : dMin ∈ initBitDrsSet dMin dMax T yTilde :=
    mem_initBitDrsSet_iff.mpr ⟨⟨le_rfl, hle⟩, hT0 ▸ abs_nonneg yTilde⟩
  have hne : (initBitDrsSet dMin dMax T yTilde).Nonempty := ⟨dMin, h0_mem⟩
  rw [initBitDrs_eq_ite] at heq; simp only [hne, ↓reduceDIte] at heq
  exact (mem_initBitDrsSet_iff.mp (heq ▸ Finset.max'_mem _ hne)).2

/-- **Exact Gaussian law of `initBitDrs` on finite classes**: for $\sigma > 0$, monotone $T$ with
$T_{D_{\min}} = 0$, $D_{\min} \le d < D_{\max}$, and $x \in \mathbb{F}_2$, `initBitDrs` assigns $d$
with probability `drsIntervalProb σ (T d) (T (d + 1))`. -/
theorem measureReal_initBitDrs_eq_drsIntervalProb
    {dMin dMax d : ℕ} {T : ℕ → ℝ} {σ : ℝ} (x : ZMod 2) (hσ : 0 < σ)
    (hmono : Monotone T) (hT0 : T dMin = 0) (hdMin : dMin ≤ d) (hdMax : d < dMax) :
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | initBitDrs dMin dMax T (bpskMod x + n) = d} =
      drsIntervalProb σ (T d) (T (d + 1)) := by
  have hset : {n : ℝ | initBitDrs dMin dMax T (bpskMod x + n) = d} =
      {n : ℝ | T d ≤ |bpskMod x + n| ∧ |bpskMod x + n| < T (d + 1)} :=
    Set.ext fun _ ↦ initBitDrs_eq_iff_mem_Ico hmono hT0 hdMin hdMax
  rw [hset, measureReal_abs_bpskMod_add_mem_Ico_eq_drsIntervalProb x hσ
    (hT0 ▸ hmono hdMin) (hmono (Nat.le_succ d))]

/-- **Exact Gaussian law of `initBitDrs` on the top class**: for $\sigma > 0$, monotone $T$ with
$T_{D_{\min}} = 0$, $D_{\min} \le D_{\max}$, and $x \in \mathbb{F}_2$, `initBitDrs` assigns
$D_{\max}$ with probability `drsUpperTailProb σ (T dMax)`. -/
theorem measureReal_initBitDrs_dMax_eq_drsUpperTailProb
    {dMin dMax : ℕ} {T : ℕ → ℝ} {σ : ℝ} (x : ZMod 2) (hσ : 0 < σ)
    (hmono : Monotone T) (hT0 : T dMin = 0) (hle : dMin ≤ dMax) :
    (gaussianReal 0 (awgnStdVar σ)).real
      {n : ℝ | initBitDrs dMin dMax T (bpskMod x + n) = dMax} =
      drsUpperTailProb σ (T dMax) := by
  have hset : {n : ℝ | initBitDrs dMin dMax T (bpskMod x + n) = dMax} =
      {n : ℝ | T dMax ≤ |bpskMod x + n|} :=
    Set.ext fun _ ↦ initBitDrs_eq_dMax_iff hle hT0
  rw [hset, measureReal_le_abs_bpskMod_add_eq_drsUpperTailProb x hσ (hT0 ▸ hmono hle)]

end DrsInitialization

/-! ### Section V-A1 & V-A2: Check-Node DRS, Effective Bit DRS, and DRS Miscorrection Detection
Source: `content.tex` lines 368–394 (`\label{subsec:miscorrectionDetection}`, Eq. (2)
`\label{eq:miscorrectionCheck}`) and line 412; `algorithms/DRSD.tex` lines 20, 27, 46, and 49. -/

section MiscorrectionDetection

/-- Binary projection of a ternary word obtained by replacing erased coordinates (`none`) with `0`
for syndrome computation. -/
def erasureZeroFill {ι : Type*} (y : ι → Option (ZMod 2)) : ι → ZMod 2 := fillErasures y 0

theorem erasureZeroFill_def {ι : Type*} (y : ι → Option (ZMod 2)) :
    erasureZeroFill y = fillErasures y 0 := rfl

@[simp, grind =]
theorem erasureZeroFill_apply {ι : Type*} (y : ι → Option (ZMod 2)) (i : ι) :
    erasureZeroFill y i = (y i).getD 0 := rfl

@[simp]
theorem erasureZeroFill_some {ι : Type*} (c : ι → ZMod 2) :
    erasureZeroFill (fun i ↦ some (c i)) = c := by ext i; simp

/-- A finite ternary word `y` has zero erasures iff `y = fun i ↦ some (erasureZeroFill y i)`. -/
theorem erasureCount_eq_zero_iff_eq_some_erasureZeroFill {ι : Type*} [Fintype ι]
    {y : ι → Option (ZMod 2)} :
    erasureCount y = 0 ↔ y = fun i ↦ some (erasureZeroFill y i) := by
  constructor
  · intro h0
    have hemp : erasurePositions y = ∅ := Finset.card_eq_zero.mp h0
    refine funext fun i ↦ ?_
    rcases hy : y i with _ | b
    · exfalso; have hmem := mem_erasurePositions_iff.mpr hy; simp [hemp] at hmem
    · simp [hy]
  · intro hy; rw [hy]; exact erasureCount_some (erasureZeroFill y)

/-- Having zero erasures and `erasureZeroFill y ∈ C` is equivalent to `y` being `some ∘ c` for
some $c \in C$. -/
theorem erasureCount_eq_zero_and_erasureZeroFill_mem_iff {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} {y : ι → Option (ZMod 2)} :
    erasureCount y = 0 ∧ erasureZeroFill y ∈ C ↔ ∃ c ∈ C, y = fun i ↦ some (c i) := by
  constructor
  · rintro ⟨h0, hmem⟩
    exact ⟨erasureZeroFill y, hmem, erasureCount_eq_zero_iff_eq_some_erasureZeroFill.mp h0⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨erasureCount_some c, (erasureZeroFill_some c).symm ▸ hc⟩

/-- Check node $j$ of a `GeneralizedProductCode` is already a valid codeword when it has no
erasures and its zero-filled word belongs to `G.componentCode`. -/
def gpcCNIsCodeword {N M n : ℕ} (G : GeneralizedProductCode N M n)
    (y : Fin N → Option (ZMod 2)) (j : Fin M) : Prop :=
  erasureCount (fun κ ↦ y (G.phiCV j κ)) = 0 ∧
    erasureZeroFill (fun κ ↦ y (G.phiCV j κ)) ∈ G.componentCode

theorem gpcCNIsCodeword_def {N M n : ℕ} (G : GeneralizedProductCode N M n)
    (y : Fin N → Option (ZMod 2)) (j : Fin M) :
    gpcCNIsCodeword G y j =
      (erasureCount (fun κ ↦ y (G.phiCV j κ)) = 0 ∧
        erasureZeroFill (fun κ ↦ y (G.phiCV j κ)) ∈ G.componentCode) := rfl

@[simp, grind =]
theorem gpcCNIsCodeword_iff {N M n : ℕ} {G : GeneralizedProductCode N M n}
    {y : Fin N → Option (ZMod 2)} {j : Fin M} :
    gpcCNIsCodeword G y j ↔
      erasureCount (fun κ ↦ y (G.phiCV j κ)) = 0 ∧
        erasureZeroFill (fun κ ↦ y (G.phiCV j κ)) ∈ G.componentCode := Iff.rfl

/-- Check node $j$ satisfies `gpcCNIsCodeword` iff its symbols match `some ∘ w` for some
$w \in G.\mathrm{componentCode}$. -/
theorem gpcCNIsCodeword_iff_exists_mem {N M n : ℕ} {G : GeneralizedProductCode N M n}
    {y : Fin N → Option (ZMod 2)} {j : Fin M} :
    gpcCNIsCodeword G y j ↔
      ∃ w ∈ G.componentCode, (fun κ ↦ y (G.phiCV j κ)) = fun κ ↦ some (w κ) :=
  erasureCount_eq_zero_and_erasureZeroFill_mem_iff (C := (G.componentCode : Set (Fin n → ZMod 2)))

/-- Classical decidability instance for `gpcCNIsCodeword`. -/
noncomputable instance instDecidableGpcCNIsCodeword {N M n : ℕ}
    (G : GeneralizedProductCode N M n) (y : Fin N → Option (ZMod 2)) (j : Fin M) :
    Decidable (gpcCNIsCodeword G y j) := Classical.propDecidable _

/-- **Global early-stopping equivalence for rDRSD**: all check nodes satisfy `gpcCNIsCodeword` iff
`y` is the erasure-free lift of a global GPC codeword $c \in G.\mathrm{code}$. -/
theorem forall_gpcCNIsCodeword_iff {N M n : ℕ} {G : GeneralizedProductCode N M n}
    {y : Fin N → Option (ZMod 2)} :
    (∀ j : Fin M, gpcCNIsCodeword G y j) ↔ ∃ c ∈ G.code, y = fun v ↦ some (c v) := by
  constructor
  · intro hall
    refine ⟨erasureZeroFill y, GeneralizedProductCode.mem_code_iff.mpr fun j ↦ (hall j).2,
      funext fun v ↦ ?_⟩
    obtain ⟨j, κ, rfl⟩ := G.surjective_phiCV v
    exact congrFun (erasureCount_eq_zero_iff_eq_some_erasureZeroFill.mp (hall j).1) κ
  · rintro ⟨c, hc, rfl⟩ j
    exact ⟨erasureCount_some _, GeneralizedProductCode.mem_code_iff.mp hc j⟩

/-- Scalar effective bit-DRS selector: returns `dCN` if the partner check node is valid, else
`dVN`. -/
def effectiveBitDrs (partnerIsValid : Bool) (dCN dVN : ℕ) : ℕ :=
  if partnerIsValid then dCN else dVN

theorem effectiveBitDrs_def (partnerIsValid : Bool) (dCN dVN : ℕ) :
    effectiveBitDrs partnerIsValid dCN dVN = if partnerIsValid then dCN else dVN := rfl

@[simp, grind =]
theorem effectiveBitDrs_true (dCN dVN : ℕ) : effectiveBitDrs true dCN dVN = dCN := rfl

@[simp, grind =]
theorem effectiveBitDrs_false (dCN dVN : ℕ) : effectiveBitDrs false dCN dVN = dVN := rfl

/-- Effective bit reliability score for slot $\kappa$ of check node $j$: returns
$D_{\mathrm{CN}, \phi_{\mathrm{cc}}(j, \kappa)}$ if partner check node $\phi_{\mathrm{cc}}(j,
\kappa)$ is already a valid codeword, and $D_{\phi_{\mathrm{cv}}(j, \kappa)}$ otherwise. -/
noncomputable def gpcEffectiveBitDrs {N M n : ℕ} (G : GeneralizedProductCode N M n)
    (y : Fin N → Option (ZMod 2)) (D : Fin N → ℕ) (Dcn : Fin M → ℕ) (j : Fin M) (κ : Fin n) : ℕ :=
  effectiveBitDrs (decide (gpcCNIsCodeword G y (G.phiCC j κ)))
    (Dcn (G.phiCC j κ)) (D (G.phiCV j κ))

theorem gpcEffectiveBitDrs_def {N M n : ℕ} (G : GeneralizedProductCode N M n)
    (y : Fin N → Option (ZMod 2)) (D : Fin N → ℕ) (Dcn : Fin M → ℕ) (j : Fin M) (κ : Fin n) :
    gpcEffectiveBitDrs G y D Dcn j κ =
      effectiveBitDrs (decide (gpcCNIsCodeword G y (G.phiCC j κ)))
        (Dcn (G.phiCC j κ)) (D (G.phiCV j κ)) := rfl

/-- When partner check node `G.phiCC j κ` is valid, `gpcEffectiveBitDrs` equals
`Dcn (G.phiCC j κ)`. -/
theorem gpcEffectiveBitDrs_of_partner_valid {N M n : ℕ} {G : GeneralizedProductCode N M n}
    {y : Fin N → Option (ZMod 2)} (D : Fin N → ℕ) (Dcn : Fin M → ℕ)
    {j : Fin M} {κ : Fin n} (h : gpcCNIsCodeword G y (G.phiCC j κ)) :
    gpcEffectiveBitDrs G y D Dcn j κ = Dcn (G.phiCC j κ) := by
  rw [gpcEffectiveBitDrs_def, decide_eq_true h, effectiveBitDrs_true]

/-- When partner check node `G.phiCC j κ` is not valid, `gpcEffectiveBitDrs` equals
`D (G.phiCV j κ)`. -/
theorem gpcEffectiveBitDrs_of_partner_not_valid {N M n : ℕ} {G : GeneralizedProductCode N M n}
    {y : Fin N → Option (ZMod 2)} (D : Fin N → ℕ) (Dcn : Fin M → ℕ)
    {j : Fin M} {κ : Fin n} (h : ¬ gpcCNIsCodeword G y (G.phiCC j κ)) :
    gpcEffectiveBitDrs G y D Dcn j κ = D (G.phiCV j κ) := by
  rw [gpcEffectiveBitDrs_def, decide_eq_false h, effectiveBitDrs_false]

/-- $q$-bit bounds on `D` and `Dcn` imply $q$-bit bounds on `gpcEffectiveBitDrs`. -/
theorem gpcEffectiveBitDrs_le_drsMax {N M n q : ℕ} (G : GeneralizedProductCode N M n)
    (y : Fin N → Option (ZMod 2)) {D : Fin N → ℕ} {Dcn : Fin M → ℕ}
    (hD : ∀ v, D v ≤ drsMax q) (hDcn : ∀ j', Dcn j' ≤ drsMax q) (j : Fin M) (κ : Fin n) :
    gpcEffectiveBitDrs G y D Dcn j κ ≤ drsMax q := by
  rw [gpcEffectiveBitDrs_def]
  cases decide (gpcCNIsCodeword G y (G.phiCC j κ)) <;> simp [hD _, hDcn _]

variable {ι : Type*} [Fintype ι]

/-- Flipped anchor-bit positions $\{i \in \iota : w_i \neq y_i,\, y_i \neq \mathord{?},\, D_i >
\mathsf{T}_{\mathrm{a}}\}$. -/
def anchorConflictPositions (y : ι → Option (ZMod 2)) (w : ι → ZMod 2)
    (D : ι → ℕ) (Ta : ℕ) : Finset ι :=
  (nonErasedErrorPositions y w).filter fun i ↦ Ta < D i

theorem anchorConflictPositions_def (y : ι → Option (ZMod 2)) (w : ι → ZMod 2)
    (D : ι → ℕ) (Ta : ℕ) :
    anchorConflictPositions y w D Ta =
      (nonErasedErrorPositions y w).filter fun i ↦ Ta < D i := rfl

@[simp, grind =]
theorem mem_anchorConflictPositions_iff {y : ι → Option (ZMod 2)} {w : ι → ZMod 2}
    {D : ι → ℕ} {Ta : ℕ} {i : ι} :
    i ∈ anchorConflictPositions y w D Ta ↔ (y i ≠ none ∧ y i ≠ some (w i)) ∧ Ta < D i := by
  simp [anchorConflictPositions_def]

/-- Sum of reliability scores over flipped non-erased positions
$\sum_{i : w_i \neq y_i,\, y_i \neq \mathord{?}} D_i$. -/
def flippedDrsSum (y : ι → Option (ZMod 2)) (w : ι → ZMod 2) (D : ι → ℕ) : ℕ :=
  ∑ i ∈ nonErasedErrorPositions y w, D i

theorem flippedDrsSum_def (y : ι → Option (ZMod 2)) (w : ι → ZMod 2) (D : ι → ℕ) :
    flippedDrsSum y w D = ∑ i ∈ nonErasedErrorPositions y w, D i := rfl

/-- **DRS-based miscorrection detection predicate**: flags candidate `w` if it flips an anchor bit
($D_i > \mathsf{T}_{\mathrm{a}}$) or if `Te < flippedDrsSum y w D`. -/
def isDrsMiscorrectionDetected (y : ι → Option (ZMod 2)) (w : ι → ZMod 2)
    (D : ι → ℕ) (Ta Te : ℕ) : Prop :=
  (anchorConflictPositions y w D Ta).Nonempty ∨ Te < flippedDrsSum y w D

theorem isDrsMiscorrectionDetected_def (y : ι → Option (ZMod 2)) (w : ι → ZMod 2)
    (D : ι → ℕ) (Ta Te : ℕ) :
    isDrsMiscorrectionDetected y w D Ta Te =
      ((anchorConflictPositions y w D Ta).Nonempty ∨ Te < flippedDrsSum y w D) := rfl

@[simp, grind =]
theorem isDrsMiscorrectionDetected_iff {y : ι → Option (ZMod 2)} {w : ι → ZMod 2}
    {D : ι → ℕ} {Ta Te : ℕ} :
    isDrsMiscorrectionDetected y w D Ta Te ↔
      (anchorConflictPositions y w D Ta).Nonempty ∨ Te < flippedDrsSum y w D := Iff.rfl

/-- Decidability instance for `isDrsMiscorrectionDetected`. -/
instance instDecidableIsDrsMiscorrectionDetected (y : ι → Option (ZMod 2)) (w : ι → ZMod 2)
    (D : ι → ℕ) (Ta Te : ℕ) : Decidable (isDrsMiscorrectionDetected y w D Ta Te) := by
  rw [isDrsMiscorrectionDetected_def]; infer_instance

/-- Flipping zero non-erased positions never triggers DRS miscorrection detection. -/
theorem not_isDrsMiscorrectionDetected_of_nonErasedDist_eq_zero
    {y : ι → Option (ZMod 2)} {w : ι → ZMod 2}
    (h0 : nonErasedDist y w = 0) (D : ι → ℕ) (Ta Te : ℕ) :
    ¬ isDrsMiscorrectionDetected y w D Ta Te := by
  have hempty : nonErasedErrorPositions y w = ∅ := Finset.card_eq_zero.mp h0
  rw [isDrsMiscorrectionDetected_iff, anchorConflictPositions_def, flippedDrsSum_def, hempty]
  simp

/-- Increasing `Ta` and `Te` relaxes DRS miscorrection detection. -/
theorem isDrsMiscorrectionDetected_mono_thresholds
    {y : ι → Option (ZMod 2)} {w : ι → ZMod 2} {D : ι → ℕ}
    {Ta₁ Ta₂ Te₁ Te₂ : ℕ} (hTa : Ta₁ ≤ Ta₂) (hTe : Te₁ ≤ Te₂)
    (h : isDrsMiscorrectionDetected y w D Ta₂ Te₂) :
    isDrsMiscorrectionDetected y w D Ta₁ Te₁ := by
  rcases h with ⟨i, hi⟩ | hsum
  · exact Or.inl ⟨i, mem_anchorConflictPositions_iff.mpr
      ⟨(mem_anchorConflictPositions_iff.mp hi).1,
        lt_of_le_of_lt hTa (mem_anchorConflictPositions_iff.mp hi).2⟩⟩
  · exact Or.inr (lt_of_le_of_lt hTe hsum)

/-- Flipping at most $t$ non-erased bits with $q$-bit scores gives
`flippedDrsSum y w D ≤ t * drsMax q`. -/
theorem flippedDrsSum_le_mul_drsMax {y : ι → Option (ZMod 2)} {w : ι → ZMod 2}
    {D : ι → ℕ} {t q : ℕ} (ht : nonErasedDist y w ≤ t) (hD : ∀ i, D i ≤ drsMax q) :
    flippedDrsSum y w D ≤ t * drsMax q := by
  rw [flippedDrsSum_def]
  calc
    ∑ i ∈ nonErasedErrorPositions y w, D i
      ≤ ∑ _i ∈ nonErasedErrorPositions y w, drsMax q := Finset.sum_le_sum fun i _ ↦ hD i
    _ = nonErasedDist y w * drsMax q := by simp [nonErasedDist_def]
    _ ≤ t * drsMax q := Nat.mul_le_mul_right _ ht

/-- Stepwise threshold schedule increasing $T_0$ by $\Delta$ every five iterations. -/
def fiveIterThresholdSchedule (T0 Δ ℓ : ℕ) : ℕ := T0 + (ℓ / 5) * Δ

theorem fiveIterThresholdSchedule_def (T0 Δ ℓ : ℕ) :
    fiveIterThresholdSchedule T0 Δ ℓ = T0 + (ℓ / 5) * Δ := rfl

/-- `fiveIterThresholdSchedule` is monotone in the iteration index $\ell$. -/
theorem monotone_fiveIterThresholdSchedule (T0 Δ : ℕ) :
    Monotone (fiveIterThresholdSchedule T0 Δ) :=
  fun _ _ hle ↦ Nat.add_le_add_left (Nat.mul_le_mul_right Δ (Nat.div_le_div_right hle)) T0

end MiscorrectionDetection

/-! ### Section IV-A & V-C3: Component-Code EaED with Miscorrection Detection and Guarantees
Source: `algorithms/EaED.tex` lines 7–44, `content.tex` line 217, and
Section V-C3 line 477. -/

section ComponentEaED

variable {ι : Type*} [Fintype ι]

/-- Expands base filling patterns for component EaED: keeps `pairs` when `erasureCount y = 0` and
expands each `p` into `[p, complementPattern p]` when `0 < erasureCount y`. -/
def expandPatternPairs (y : ι → Option (ZMod 2)) (pairs : List (ι → ZMod 2)) :
    List (ι → ZMod 2) :=
  if erasureCount y = 0 then pairs else pairs.flatMap fun p ↦ [p, complementPattern p]

theorem expandPatternPairs_def (y : ι → Option (ZMod 2)) (pairs : List (ι → ZMod 2)) :
    expandPatternPairs y pairs =
      if erasureCount y = 0 then pairs else pairs.flatMap fun p ↦ [p, complementPattern p] := rfl

/-- When `erasureCount y = 0`, `expandPatternPairs y pairs` leaves `pairs` unexpanded. -/
theorem expandPatternPairs_of_erasureCount_eq_zero {y : ι → Option (ZMod 2)}
    (hE : erasureCount y = 0) (pairs : List (ι → ZMod 2)) :
    expandPatternPairs y pairs = pairs := by simp [expandPatternPairs_def, hE]

/-- When `0 < erasureCount y`, `expandPatternPairs` maps each `p` to
`[p, complementPattern p]`. -/
theorem expandPatternPairs_of_erasureCount_pos {y : ι → Option (ZMod 2)}
    (hE : 0 < erasureCount y) (pairs : List (ι → ZMod 2)) :
    expandPatternPairs y pairs = pairs.flatMap fun p ↦ [p, complementPattern p] := by
  simp [expandPatternPairs_def, hE.ne']

private theorem length_flatMap_pair {α : Type*} (l : List α) (f : α → α) :
    (l.flatMap fun a ↦ [a, f a]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]; omega

/-- Expanding `pairs` produces at most `2 * pairs.length` binary test patterns. -/
theorem length_expandPatternPairs_le (y : ι → Option (ZMod 2)) (pairs : List (ι → ZMod 2)) :
    (expandPatternPairs y pairs).length ≤ 2 * pairs.length := by
  rw [expandPatternPairs_def]
  split_ifs with hE
  · omega
  · rw [length_flatMap_pair]

/-- Every `p ∈ pairs` belongs to `expandPatternPairs y pairs`, along with `complementPattern p`
whenever `erasureCount y > 0`. -/
theorem mem_expandPatternPairs_of_mem {y : ι → Option (ZMod 2)} {pairs : List (ι → ZMod 2)}
    {p : ι → ZMod 2} (hp : p ∈ pairs) :
    p ∈ expandPatternPairs y pairs ∧
      (erasureCount y = 0 ∨ complementPattern p ∈ expandPatternPairs y pairs) := by
  rw [expandPatternPairs_def]
  split_ifs with hE
  · exact ⟨hp, Or.inl hE⟩
  · exact ⟨List.mem_flatMap.mpr ⟨p, hp, by simp⟩,
      Or.inr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)⟩

/-- Truncates `pairs` to `eaedListSize (erasureCount y) Jmax` entries and expands them via
`expandPatternPairs`. -/
def eaedPatternsFromPairs (Jmax : ℕ) (y : ι → Option (ZMod 2))
    (pairs : List (ι → ZMod 2)) : List (ι → ZMod 2) :=
  expandPatternPairs y (pairs.take (eaedListSize (erasureCount y) Jmax))

theorem eaedPatternsFromPairs_def (Jmax : ℕ) (y : ι → Option (ZMod 2))
    (pairs : List (ι → ZMod 2)) :
    eaedPatternsFromPairs Jmax y pairs =
      expandPatternPairs y (pairs.take (eaedListSize (erasureCount y) Jmax)) := rfl

/-- For $\mathcal{J} \ge 1$, `eaedPatternsFromPairs` yields at most $2\mathcal{J}$ test
patterns. -/
theorem length_eaedPatternsFromPairs_le {Jmax : ℕ} (hJ : 1 ≤ Jmax)
    (y : ι → Option (ZMod 2)) (pairs : List (ι → ZMod 2)) :
    (eaedPatternsFromPairs Jmax y pairs).length ≤ 2 * Jmax := by
  rw [eaedPatternsFromPairs_def]
  have hlen : (pairs.take (eaedListSize (erasureCount y) Jmax)).length ≤ Jmax :=
    (List.length_take_le _ pairs).trans (eaedListSize_mem_Icc hJ).2
  exact (length_expandPatternPairs_le y _).trans (Nat.mul_le_mul_left 2 hlen)

/-- `nonErasedDist y w` is bounded above by `hammingDist (fillErasures y p) w`. -/
theorem nonErasedDist_le_hammingDist_fillErasures (y : ι → Option (ZMod 2)) (p w : ι → ZMod 2) :
    nonErasedDist y w ≤ hammingDist (fillErasures y p) w := by
  rw [hammingDist_fillErasures_eq]; exact Nat.le_add_right _ _

/-- **Per-candidate non-erased flip bound**: `bdd C t (fillErasures y p)` flips at most $t$
non-erased coordinates of `y`. -/
theorem nonErasedDist_bdd_fillErasures_le (C : Set (ι → ZMod 2)) (t : ℕ)
    (y : ι → Option (ZMod 2)) (p : ι → ZMod 2) :
    nonErasedDist y (bdd C t (fillErasures y p)) ≤ t :=
  (nonErasedDist_le_hammingDist_fillErasures y p _).trans (hammingDist_bdd_le C t _)

/-- Union of non-erased conflict positions `{j | y j ≠ none ∧ w j ≠ y j}` across candidate
codewords `ws` (Algorithm 3, Line 27). -/
noncomputable def conflictPositionsUnion (y : ι → Option (ZMod 2))
    (ws : List (ι → ZMod 2)) : Finset ι := by
  classical exact ws.foldr (fun w acc ↦ nonErasedErrorPositions y w ∪ acc) ∅

/-- Set-union internal data-flow bound: if every candidate in `ws` flips at most $t$ non-erased
coordinates of `y`, then `conflictPositionsUnion y ws` has cardinality at most `ws.length * t`. -/
theorem card_conflictPositionsUnion_le
    (y : ι → Option (ZMod 2)) (t : ℕ) (ws : List (ι → ZMod 2))
    (hws : ∀ w ∈ ws, nonErasedDist y w ≤ t) :
    (conflictPositionsUnion y ws).card ≤ ws.length * t := by
  classical
  dsimp only [conflictPositionsUnion]
  induction ws with
  | nil => simp
  | cons w tl ih =>
    simp only [List.foldr_cons, List.length_cons]
    have hw : nonErasedDist y w ≤ t := hws w List.mem_cons_self
    have htl : ∀ w' ∈ tl, nonErasedDist y w' ≤ t :=
      fun w' hw' ↦ hws w' (List.mem_cons_of_mem w hw')
    calc
      (nonErasedErrorPositions y w ∪
          tl.foldr (fun w' acc ↦ nonErasedErrorPositions y w' ∪ acc) ∅).card
        ≤ (nonErasedErrorPositions y w).card +
            (tl.foldr (fun w' acc ↦ nonErasedErrorPositions y w' ∪ acc) ∅).card :=
          Finset.card_union_le _ _
      _ ≤ t + tl.length * t := by rw [← nonErasedDist_def]; exact Nat.add_le_add hw (ih htl)
      _ = (tl.length + 1) * t := by ring

/-- Component-code **Error-and-Erasure Decoder (EaED) step** with optional DRS miscorrection
detection: exits with `(y, ∅)` if `dmin < erasureCount y`; else decodes filled test patterns via
`bdd C t`, keeps valid codewords in `C`, records the conflict union `F` and filters out flagged
miscorrections when `useMD = true`, and selects `argmin` of `nonErasedDist y c`. -/
noncomputable def eaedStep (C : Set (ι → ZMod 2)) (t dmin : ℕ) (useMD : Bool)
    (D : ι → ℕ) (Ta Te : ℕ) (patterns : List (ι → ZMod 2)) (y : ι → Option (ZMod 2)) :
    (ι → Option (ZMod 2)) × Finset ι :=
  if dmin < erasureCount y then (y, ∅)
  else
    let decoded := (patterns.map fun p ↦ bdd C t (fillErasures y p)).filter
      fun w ↦ @decide (w ∈ C) (Classical.dec _)
    let F := if useMD then conflictPositionsUnion y decoded else ∅
    let validCandidates :=
      if useMD then decoded.filter fun w ↦ !decide (isDrsMiscorrectionDetected y w D Ta Te)
      else decoded
    match validCandidates.argmin (fun c ↦ nonErasedDist y c) with
    | none => (y, F)
    | some w => (fun i ↦ some (w i), F)

theorem eaedStep_def (C : Set (ι → ZMod 2)) (t dmin : ℕ) (useMD : Bool)
    (D : ι → ℕ) (Ta Te : ℕ) (patterns : List (ι → ZMod 2)) (y : ι → Option (ZMod 2)) :
    eaedStep C t dmin useMD D Ta Te patterns y =
      if dmin < erasureCount y then (y, ∅)
      else
        let decoded := (patterns.map fun p ↦ bdd C t (fillErasures y p)).filter
          fun w ↦ @decide (w ∈ C) (Classical.dec _)
        let F := if useMD then conflictPositionsUnion y decoded else ∅
        let validCandidates :=
          if useMD then decoded.filter fun w ↦ !decide (isDrsMiscorrectionDetected y w D Ta Te)
          else decoded
        match validCandidates.argmin (fun c ↦ nonErasedDist y c) with
        | none => (y, F)
        | some w => (fun i ↦ some (w i), F) := rfl

/-- Early-exit rule: when $\mathrm{E}(\bm{y}) > d_{\mathrm{min}}$, `eaedStep` returns `(y, ∅)`. -/
theorem eaedStep_of_dmin_lt_erasureCount (C : Set (ι → ZMod 2)) (t dmin : ℕ)
    (useMD : Bool) (D : ι → ℕ) (Ta Te : ℕ) (patterns : List (ι → ZMod 2))
    {y : ι → Option (ZMod 2)} (hE : dmin < erasureCount y) :
    eaedStep C t dmin useMD D Ta Te patterns y = (y, ∅) := by
  rw [eaedStep_def]; simp [hE]

/-- For $E = 0$ and `useMD = false`, `eaedStep` on `[p]` reduces to conventional `bdd C t`. -/
theorem eaedStep_eq_bdd_of_erasureFree (C : Set (ι → ZMod 2)) (t dmin : ℕ)
    (D : ι → ℕ) (Ta Te : ℕ) (p y : ι → ZMod 2) :
    (eaedStep C t dmin false D Ta Te [p] (fun i ↦ some (y i))).1 =
      fun i ↦ some (bdd C t y i) := by
  have hE : erasureCount (fun i ↦ some (y i)) = 0 := erasureCount_some y
  have hnot_lt : ¬ dmin < erasureCount (fun i ↦ some (y i)) := by simp [hE]
  have hfill : fillErasures (fun i ↦ some (y i)) p = y := by ext i; simp
  rw [eaedStep_def]
  simp only [hnot_lt, ↓reduceIte, List.map_cons, List.map_nil, hfill, Bool.false_eq_true]
  by_cases hmem : bdd C t y ∈ C
  · simp [hmem]
  · have hforall : ∀ c ∈ C, t < hammingDist y c := by
      by_contra hnot; push Not at hnot; exact hmem (bdd_mem_and_hammingDist_le hnot).1
    have hbdd : bdd C t y = y := bdd_eq_self_of_forall_gt hforall
    simp [hbdd, hbdd ▸ hmem]

/-- **Internal data-flow bound on `eaedStep`**: whenever `patterns.length ≤ 2 * Jmax`, the conflict
set $\mathcal{F} = (\mathrm{eaedStep}\ldots).2$ has cardinality at most $2 \mathcal{J} t$. -/
theorem card_eaedStep_conflict_le (C : Set (ι → ZMod 2)) (t dmin : ℕ)
    (useMD : Bool) (D : ι → ℕ) (Ta Te : ℕ) {Jmax : ℕ}
    {patterns : List (ι → ZMod 2)} (hpat : patterns.length ≤ 2 * Jmax)
    (y : ι → Option (ZMod 2)) :
    (eaedStep C t dmin useMD D Ta Te patterns y).2.card ≤ 2 * Jmax * t := by
  by_cases hE : dmin < erasureCount y
  · rw [eaedStep_of_dmin_lt_erasureCount C t dmin useMD D Ta Te patterns hE]; simp
  · let decoded := (patterns.map fun p ↦ bdd C t (fillErasures y p)).filter
      fun w ↦ @decide (w ∈ C) (Classical.dec _)
    let F := if useMD then conflictPositionsUnion y decoded else ∅
    let validCandidates :=
      if useMD then decoded.filter fun w ↦ !decide (isDrsMiscorrectionDetected y w D Ta Te)
      else decoded
    have hsnd : (eaedStep C t dmin useMD D Ta Te patterns y).2 = F := by
      rw [eaedStep_def]; simp only [hE, ↓reduceIte]
      change (match validCandidates.argmin (fun c ↦ nonErasedDist y c) with
        | none => (y, F)
        | some w => (fun i ↦ some (w i), F)).2 = F
      rcases validCandidates.argmin (fun c ↦ nonErasedDist y c) with _ | w <;> rfl
    rw [hsnd]; dsimp only [F]
    split_ifs with hMD
    · have hlen : decoded.length ≤ 2 * Jmax :=
        (List.length_filter_le _ _).trans ((List.length_map _).trans_le hpat)
      have hflip : ∀ w ∈ decoded, nonErasedDist y w ≤ t := by
        intro w hw
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
        exact nonErasedDist_bdd_fillErasures_le C t y p
      exact (card_conflictPositionsUnion_le y t decoded hflip).trans
        (Nat.mul_le_mul_right t hlen)
    · simp

/-- For $\mathcal{J} \ge 1$, `eaedStep` with `eaedPatternsFromPairs` sends decrease signals to at
most $2 \mathcal{J} t$ bit-DRS entries. -/
theorem card_eaedStep_eaedPatternsFromPairs_conflict_le
    (C : Set (ι → ZMod 2)) (t dmin : ℕ) (useMD : Bool) (D : ι → ℕ) (Ta Te : ℕ)
    {Jmax : ℕ} (hJ : 1 ≤ Jmax) (pairs : List (ι → ZMod 2)) (y : ι → Option (ZMod 2)) :
    (eaedStep C t dmin useMD D Ta Te (eaedPatternsFromPairs Jmax y pairs) y).2.card ≤
      2 * Jmax * t :=
  card_eaedStep_conflict_le C t dmin useMD D Ta Te (length_eaedPatternsFromPairs_le hJ y pairs) y

/-- **Component-code recovery guarantee for `eaedStep`**: if $2t + 1 \le C.\mathrm{hammingMinDist}$,
$d_{\mathrm{min}} \le C.\mathrm{hammingMinDist}$, $x \in C$, $2U + E \le 2t + 1$,
$2U + E < d_{\mathrm{min}}$, `patterns` contains $(p, p + \mathbf{1})$ (or $p$ when $E = 0$), and
$x$ is not rejected by miscorrection detection, `eaedStep` recovers `fun i ↦ some (x i)`. -/
theorem eaedStep_eq_some_of_two_mul_add_erasureCount_le
    {C : Set (ι → ZMod 2)} {t dmin : ℕ}
    (ht : 2 * t + 1 ≤ C.hammingMinDist) (hdmin : dmin ≤ C.hammingMinDist)
    {x : ι → ZMod 2} (hx : x ∈ C) {y : ι → Option (ZMod 2)}
    (hUE_le : 2 * nonErasedDist y x + erasureCount y ≤ 2 * t + 1)
    (hUE_lt : 2 * nonErasedDist y x + erasureCount y < dmin)
    {patterns : List (ι → ZMod 2)}
    (hpat : ∃ p ∈ patterns, erasureCount y = 0 ∨ complementPattern p ∈ patterns)
    {useMD : Bool} {D : ι → ℕ} {Ta Te : ℕ}
    (hMD : useMD = false ∨ ¬ isDrsMiscorrectionDetected y x D Ta Te) :
    (eaedStep C t dmin useMD D Ta Te patterns y).1 = fun i ↦ some (x i) := by
  classical
  have hnot_gt : ¬ dmin < erasureCount y := by omega
  obtain ⟨p, hp, hp_comp⟩ := hpat
  have hex_q : ∃ q ∈ patterns, bdd C t (fillErasures y q) = x := by
    rcases hp_comp with hE0 | hcp
    · refine ⟨p, hp, ?_⟩
      have hfeq :=
        fillErasures_eq_fillErasures_of_erasureCount_eq_zero hE0 (complementPattern p) p
      rcases bdd_fillErasures_eq_or_complementPattern_eq ht hx hUE_le p with h1 | h2
      · exact h1
      · rwa [hfeq] at h2
    · rcases bdd_fillErasures_eq_or_complementPattern_eq ht hx hUE_le p with h1 | h2
      · exact ⟨p, hp, h1⟩
      · exact ⟨complementPattern p, hcp, h2⟩
  obtain ⟨q, hq_mem, hq_bdd⟩ := hex_q
  let decoded := (patterns.map fun r ↦ bdd C t (fillErasures y r)).filter
    fun w ↦ @decide (w ∈ C) (Classical.dec _)
  let validCandidates :=
    if useMD then decoded.filter fun w ↦ !decide (isDrsMiscorrectionDetected y w D Ta Te)
    else decoded
  have hx_dec : x ∈ decoded :=
    List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨q, hq_mem, hq_bdd⟩, (classical_decide_eq_true _).mpr hx⟩
  have hx_cand : x ∈ validCandidates := by
    dsimp only [validCandidates]
    rcases hMD with rfl | hnotMD
    · simp [hx_dec]
    · split_ifs with huse
      · exact List.mem_filter.mpr ⟨hx_dec, by rw [Bool.not_eq_true', decide_eq_false hnotMD]⟩
      · exact hx_dec
  have hcand_mem_C : ∀ c ∈ validCandidates, c ∈ C := by
    intro c hc; dsimp only [validCandidates] at hc
    split_ifs at hc with huse
    · exact (classical_decide_eq_true _).mp (List.mem_filter.mp (List.mem_filter.mp hc).1).2
    · exact (classical_decide_eq_true _).mp (List.mem_filter.mp hc).2
  have harg_eq : validCandidates.argmin (fun c ↦ nonErasedDist y c) = some x := by
    rcases harg : validCandidates.argmin (fun c ↦ nonErasedDist y c) with _ | w
    · exfalso
      have hemp : validCandidates = [] := List.argmin_eq_none.mp harg
      simp [hemp] at hx_cand
    · congr 1
      have hw_cand : w ∈ validCandidates := List.argmin_mem harg
      have hnot_lt := List.not_lt_of_mem_argmin hx_cand harg
      by_contra hne
      exact hnot_lt (nonErasedDist_lt_of_two_mul_add_erasureCount_lt
        hx (hcand_mem_C w hw_cand) hne (hUE_lt.trans_le hdmin))
  rw [eaedStep_def]; simp only [hnot_gt, ↓reduceIte]
  change (match validCandidates.argmin (fun c ↦ nonErasedDist y c) with
    | none => (y, _)
    | some w => (fun i ↦ some (w i), _)).1 = fun i ↦ some (x i)
  rw [harg_eq]

end ComponentEaED

/-! ### Section V-B & V-C: Block and Windowed rDRSD Algorithms and Memory Analysis
Source: `content.tex` lines 406–478 and `algorithms/DRSD.tex` lines 1–68. -/

section BlockAndWindowedRDRSD

variable {N M n : ℕ}

/-- Decoder buffers maintained across iterations of rDRSD on a `GeneralizedProductCode`. -/
@[ext]
structure RdrsdRegisters (N M : ℕ) where
  /-- Ternary variable-node buffer storing `none` for an erasure and `some b` for a binary bit. -/
  data : Fin N → Option (ZMod 2)
  /-- Quantized $q$-bit reliability score $D_i$ of each variable node $i \in \mathrm{Fin}\,N$. -/
  bitDrs : Fin N → ℕ
  /-- Quantized $q$-bit reliability score $D_{\mathrm{CN},j}$ of each check node
  $j \in \mathrm{Fin}\,M$. -/
  cnDrs : Fin M → ℕ

/-- Range-bound predicate asserting that all `bitDrs` and `cnDrs` entries are $\le 2^q - 1$. -/
def RdrsdRegisters.BoundedBy (q : ℕ) (reg : RdrsdRegisters N M) : Prop :=
  (∀ v : Fin N, reg.bitDrs v ≤ drsMax q) ∧ (∀ j : Fin M, reg.cnDrs j ≤ drsMax q)

theorem RdrsdRegisters.boundedBy_def (q : ℕ) (reg : RdrsdRegisters N M) :
    reg.BoundedBy q =
      ((∀ v : Fin N, reg.bitDrs v ≤ drsMax q) ∧ (∀ j : Fin M, reg.cnDrs j ≤ drsMax q)) := rfl

/-- Initializes block rDRSD registers from `yTilde : Fin N → ℝ` via `quantizeEaE`, `initBitDrs`,
and initial check-node score `d0`. -/
noncomputable def gpcRdrsdInit (q : ℕ) (Tchan : ℝ) (dMin dMax : ℕ)
    (Tdrs : ℕ → ℝ) (d0 : ℕ) (yTilde : Fin N → ℝ) : RdrsdRegisters N M where
  data := fun v ↦ quantizeEaE Tchan (yTilde v)
  bitDrs := fun v ↦ drsClip q (initBitDrs dMin dMax Tdrs (yTilde v))
  cnDrs := fun _ ↦ drsClip q d0

theorem gpcRdrsdInit_def (q : ℕ) (Tchan : ℝ) (dMin dMax : ℕ) (Tdrs : ℕ → ℝ) (d0 : ℕ)
    (yTilde : Fin N → ℝ) :
    gpcRdrsdInit (M := M) q Tchan dMin dMax Tdrs d0 yTilde =
      { data := fun v ↦ quantizeEaE Tchan (yTilde v)
        bitDrs := fun v ↦ drsClip q (initBitDrs dMin dMax Tdrs (yTilde v))
        cnDrs := fun _ ↦ drsClip q d0 } := rfl

@[simp, grind =]
theorem gpcRdrsdInit_data (q : ℕ) (Tchan : ℝ) (dMin dMax : ℕ) (Tdrs : ℕ → ℝ) (d0 : ℕ)
    (yTilde : Fin N → ℝ) (v : Fin N) :
    (gpcRdrsdInit (M := M) q Tchan dMin dMax Tdrs d0 yTilde).data v =
      quantizeEaE Tchan (yTilde v) := rfl

@[simp, grind =]
theorem gpcRdrsdInit_bitDrs (q : ℕ) (Tchan : ℝ) (dMin dMax : ℕ) (Tdrs : ℕ → ℝ) (d0 : ℕ)
    (yTilde : Fin N → ℝ) (v : Fin N) :
    (gpcRdrsdInit (M := M) q Tchan dMin dMax Tdrs d0 yTilde).bitDrs v =
      drsClip q (initBitDrs dMin dMax Tdrs (yTilde v)) := rfl

@[simp, grind =]
theorem gpcRdrsdInit_cnDrs (q : ℕ) (Tchan : ℝ) (dMin dMax : ℕ) (Tdrs : ℕ → ℝ) (d0 : ℕ)
    (yTilde : Fin N → ℝ) (j : Fin M) :
    (gpcRdrsdInit (M := M) q Tchan dMin dMax Tdrs d0 yTilde).cnDrs j = drsClip q d0 := rfl

/-- `gpcRdrsdInit` produces $q$-bit bounded `bitDrs` and `cnDrs` buffers. -/
theorem boundedBy_gpcRdrsdInit (q : ℕ) (Tchan : ℝ) (dMin dMax : ℕ) (Tdrs : ℕ → ℝ) (d0 : ℕ)
    (yTilde : Fin N → ℝ) :
    (gpcRdrsdInit (M := M) q Tchan dMin dMax Tdrs d0 yTilde).BoundedBy q :=
  ⟨fun _ ↦ drsClip_le_drsMax q _, fun _ ↦ drsClip_le_drsMax q d0⟩

/-- Single check-node rDRSD step for check node `j`: increments `cnDrs j` via `drsInc q` if `j` is
already a codeword; else runs `eaedStep` with `gpcEffectiveBitDrs`, writes back along `G.phiCV j`,
and decrements `bitDrs (G.phiCV j κ)` via `drsDec q` for `κ ∈ F`. -/
noncomputable def gpcRdrsdCNStep (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (Ta Te : ℕ) (patterns : List (Fin n → ZMod 2)) (j : Fin M)
    (reg : RdrsdRegisters N M) : RdrsdRegisters N M :=
  if gpcCNIsCodeword G reg.data j then
    { data := reg.data, bitDrs := reg.bitDrs,
      cnDrs := Function.update reg.cnDrs j (drsInc q (reg.cnDrs j)) }
  else
    let res := eaedStep (G.componentCode : Set (Fin n → ZMod 2)) t dmin useMD
      (gpcEffectiveBitDrs G reg.data reg.bitDrs reg.cnDrs j) Ta Te patterns
      (fun κ ↦ reg.data (G.phiCV j κ))
    { data := fun v ↦ if h : ∃ κ : Fin n, G.phiCV j κ = v then res.1 h.choose else reg.data v
      bitDrs := fun v ↦
        if h : ∃ κ : Fin n, G.phiCV j κ = v then
          if h.choose ∈ res.2 then drsDec q (reg.bitDrs v) else reg.bitDrs v
        else reg.bitDrs v
      cnDrs := reg.cnDrs }

theorem gpcRdrsdCNStep_def (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (Ta Te : ℕ) (patterns : List (Fin n → ZMod 2)) (j : Fin M) (reg : RdrsdRegisters N M) :
    gpcRdrsdCNStep G q t dmin useMD Ta Te patterns j reg =
      if gpcCNIsCodeword G reg.data j then
        { data := reg.data, bitDrs := reg.bitDrs,
          cnDrs := Function.update reg.cnDrs j (drsInc q (reg.cnDrs j)) }
      else
        let res := eaedStep (G.componentCode : Set (Fin n → ZMod 2)) t dmin useMD
          (gpcEffectiveBitDrs G reg.data reg.bitDrs reg.cnDrs j) Ta Te patterns
          (fun κ ↦ reg.data (G.phiCV j κ))
        { data := fun v ↦ if h : ∃ κ : Fin n, G.phiCV j κ = v then res.1 h.choose else reg.data v
          bitDrs := fun v ↦
            if h : ∃ κ : Fin n, G.phiCV j κ = v then
              if h.choose ∈ res.2 then drsDec q (reg.bitDrs v) else reg.bitDrs v
            else reg.bitDrs v
          cnDrs := reg.cnDrs } := rfl

/-- When check node `j` is already a valid codeword, `gpcRdrsdCNStep` increments `cnDrs j` and
leaves `data` and `bitDrs` unchanged. -/
theorem gpcRdrsdCNStep_of_isCodeword {G : GeneralizedProductCode N M n} (q t dmin : ℕ)
    (useMD : Bool) (Ta Te : ℕ) (patterns : List (Fin n → ZMod 2))
    {j : Fin M} {reg : RdrsdRegisters N M} (hj : gpcCNIsCodeword G reg.data j) :
    gpcRdrsdCNStep G q t dmin useMD Ta Te patterns j reg =
      { data := reg.data, bitDrs := reg.bitDrs,
        cnDrs := Function.update reg.cnDrs j (drsInc q (reg.cnDrs j)) } := by
  rw [gpcRdrsdCNStep_def]; simp only [hj, ↓reduceIte]

/-- When check node `j` is not valid, `data (G.phiCV j κ)` after `gpcRdrsdCNStep` equals the
$\kappa$-th symbol of the `eaedStep` output. -/
theorem gpcRdrsdCNStep_data_phiCV_of_not_isCodeword {G : GeneralizedProductCode N M n}
    (q t dmin : ℕ) (useMD : Bool) (Ta Te : ℕ) (patterns : List (Fin n → ZMod 2))
    {j : Fin M} {reg : RdrsdRegisters N M} (hj : ¬ gpcCNIsCodeword G reg.data j) (κ : Fin n) :
    (gpcRdrsdCNStep G q t dmin useMD Ta Te patterns j reg).data (G.phiCV j κ) =
      (eaedStep (G.componentCode : Set (Fin n → ZMod 2)) t dmin useMD
        (gpcEffectiveBitDrs G reg.data reg.bitDrs reg.cnDrs j) Ta Te patterns
        (fun κ' ↦ reg.data (G.phiCV j κ'))).1 κ := by
  have hex : ∃ κ' : Fin n, G.phiCV j κ' = G.phiCV j κ := ⟨κ, rfl⟩
  rw [gpcRdrsdCNStep_def]
  simp only [hj, ↓reduceIte, hex, ↓reduceDIte, G.phiCV_injective j hex.choose_spec]

/-- When `eaedStep` recovers $x_{\mathrm{loc}} \in G.\mathrm{componentCode}$ within $2U + E \le
2t + 1$ and $2U + E < d_{\mathrm{min}}$, check node `j` is valid after `gpcRdrsdCNStep`. -/
theorem gpcCNIsCodeword_gpcRdrsdCNStep_of_recovery {G : GeneralizedProductCode N M n}
    {q t dmin : ℕ} (ht : 2 * t + 1 ≤ (G.componentCode : Set (Fin n → ZMod 2)).hammingMinDist)
    (hdmin : dmin ≤ (G.componentCode : Set (Fin n → ZMod 2)).hammingMinDist)
    {useMD : Bool} {Ta Te : ℕ} {patterns : List (Fin n → ZMod 2)}
    {j : Fin M} {reg : RdrsdRegisters N M} {xLoc : Fin n → ZMod 2}
    (hxLoc : xLoc ∈ G.componentCode)
    (hUE_le : 2 * nonErasedDist (fun κ ↦ reg.data (G.phiCV j κ)) xLoc +
      erasureCount (fun κ ↦ reg.data (G.phiCV j κ)) ≤ 2 * t + 1)
    (hUE_lt : 2 * nonErasedDist (fun κ ↦ reg.data (G.phiCV j κ)) xLoc +
      erasureCount (fun κ ↦ reg.data (G.phiCV j κ)) < dmin)
    (hpat : ∃ p ∈ patterns,
      erasureCount (fun κ ↦ reg.data (G.phiCV j κ)) = 0 ∨ complementPattern p ∈ patterns)
    (hMD : useMD = false ∨
      ¬ isDrsMiscorrectionDetected (fun κ ↦ reg.data (G.phiCV j κ)) xLoc
        (gpcEffectiveBitDrs G reg.data reg.bitDrs reg.cnDrs j) Ta Te) :
    gpcCNIsCodeword G (gpcRdrsdCNStep G q t dmin useMD Ta Te patterns j reg).data j := by
  by_cases hj : gpcCNIsCodeword G reg.data j
  · rwa [gpcRdrsdCNStep_of_isCodeword q t dmin useMD Ta Te patterns hj]
  · rw [gpcCNIsCodeword_iff_exists_mem]
    refine ⟨xLoc, hxLoc, funext fun κ ↦ ?_⟩
    rw [gpcRdrsdCNStep_data_phiCV_of_not_isCodeword q t dmin useMD Ta Te patterns hj κ,
      eaedStep_eq_some_of_two_mul_add_erasureCount_le ht hdmin hxLoc hUE_le hUE_lt hpat hMD]

/-- `gpcRdrsdCNStep` preserves `RdrsdRegisters.BoundedBy q`. -/
theorem boundedBy_gpcRdrsdCNStep (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (Ta Te : ℕ) (patterns : List (Fin n → ZMod 2)) (j : Fin M)
    {reg : RdrsdRegisters N M} (hb : reg.BoundedBy q) :
    (gpcRdrsdCNStep G q t dmin useMD Ta Te patterns j reg).BoundedBy q := by
  rw [gpcRdrsdCNStep_def]
  split_ifs with hj
  · refine ⟨hb.1, fun j' ↦ ?_⟩
    by_cases hjj : j' = j
    · subst hjj; simpa using drsInc_le_drsMax q (reg.cnDrs j')
    · simpa [Function.update_of_ne hjj] using hb.2 j'
  · refine ⟨fun v ↦ ?_, hb.2⟩; dsimp only
    split_ifs with hex hmem
    · exact drsDec_le_drsMax q (reg.bitDrs v)
    · exact hb.1 v
    · exact hb.1 v

/-- One sequential rDRSD sweep over all $M$ check nodes `0, ..., M - 1`. -/
noncomputable def gpcRdrsdSweep (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (Ta Te : ℕ) (patterns : Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (reg : RdrsdRegisters N M) : RdrsdRegisters N M :=
  (List.finRange M).foldl
    (fun acc j ↦ gpcRdrsdCNStep G q t dmin useMD Ta Te
      (patterns j (fun κ ↦ acc.data (G.phiCV j κ))) j acc) reg

theorem gpcRdrsdSweep_def (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (Ta Te : ℕ) (patterns : Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (reg : RdrsdRegisters N M) :
    gpcRdrsdSweep G q t dmin useMD Ta Te patterns reg =
      (List.finRange M).foldl
        (fun acc j ↦ gpcRdrsdCNStep G q t dmin useMD Ta Te
          (patterns j (fun κ ↦ acc.data (G.phiCV j κ))) j acc) reg := rfl

private theorem boundedBy_foldl_gpcRdrsdCNStep (G : GeneralizedProductCode N M n) (q t dmin : ℕ)
    (useMD : Bool) (Ta Te : ℕ)
    (patterns : Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (js : List (Fin M)) {reg : RdrsdRegisters N M} (hb : reg.BoundedBy q) :
    (js.foldl (fun acc j ↦ gpcRdrsdCNStep G q t dmin useMD Ta Te
      (patterns j (fun κ ↦ acc.data (G.phiCV j κ))) j acc) reg).BoundedBy q := by
  induction js generalizing reg with
  | nil => exact hb
  | cons j _ ih => exact ih (boundedBy_gpcRdrsdCNStep G q t dmin useMD Ta Te _ j hb)

/-- `gpcRdrsdSweep` preserves `RdrsdRegisters.BoundedBy q`. -/
theorem boundedBy_gpcRdrsdSweep (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (Ta Te : ℕ) (patterns : Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    {reg : RdrsdRegisters N M} (hb : reg.BoundedBy q) :
    (gpcRdrsdSweep G q t dmin useMD Ta Te patterns reg).BoundedBy q :=
  boundedBy_foldl_gpcRdrsdCNStep G q t dmin useMD Ta Te patterns (List.finRange M) hb

private theorem foldl_gpcRdrsdCNStep_of_mem_code {G : GeneralizedProductCode N M n} (q t dmin : ℕ)
    (useMD : Bool) (Ta Te : ℕ)
    (patterns : Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    {js : List (Fin M)} (hnodup : js.Nodup) {x : Fin N → ZMod 2} (hx : x ∈ G.code)
    (reg : RdrsdRegisters N M) (hdata : reg.data = fun v ↦ some (x v)) :
    js.foldl (fun acc j ↦ gpcRdrsdCNStep G q t dmin useMD Ta Te
      (patterns j (fun κ ↦ acc.data (G.phiCV j κ))) j acc) reg =
      { data := fun v ↦ some (x v), bitDrs := reg.bitDrs,
        cnDrs := fun j' ↦ if j' ∈ js then drsInc q (reg.cnDrs j') else reg.cnDrs j' } := by
  induction js generalizing reg with
  | nil => ext v <;> simp [hdata]
  | cons j tl ih =>
    obtain ⟨hj_not_mem, htl_nodup⟩ := List.nodup_cons.mp hnodup
    have hj_cw : gpcCNIsCodeword G reg.data j := by
      rw [hdata]; exact ⟨erasureCount_some _, GeneralizedProductCode.mem_code_iff.mp hx j⟩
    let reg₁ : RdrsdRegisters N M :=
      { data := reg.data, bitDrs := reg.bitDrs,
        cnDrs := Function.update reg.cnDrs j (drsInc q (reg.cnDrs j)) }
    simp only [List.foldl_cons, gpcRdrsdCNStep_of_isCodeword q t dmin useMD Ta Te _ hj_cw]
    change tl.foldl _ reg₁ = _
    rw [ih htl_nodup reg₁ hdata]
    ext j'
    · rfl
    · rfl
    · dsimp only [reg₁]
      by_cases hjj : j' = j
      · subst hjj; simp [hj_not_mem]
      · simp [hjj]

/-- **Valid codeword preservation and CN-DRS reinforcement across `gpcRdrsdSweep`**: if
$x \in G.\mathrm{code}$ and `reg.data = fun v ↦ some (x v)`, `gpcRdrsdSweep` preserves `data` and
`bitDrs` and updates every `cnDrs j` to `drsInc q (reg.cnDrs j)`. -/
theorem gpcRdrsdSweep_of_mem_code {G : GeneralizedProductCode N M n} (q t dmin : ℕ) (useMD : Bool)
    (Ta Te : ℕ) (patterns : Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    {x : Fin N → ZMod 2} (hx : x ∈ G.code)
    {reg : RdrsdRegisters N M} (hdata : reg.data = fun v ↦ some (x v)) :
    gpcRdrsdSweep G q t dmin useMD Ta Te patterns reg =
      { data := fun v ↦ some (x v), bitDrs := reg.bitDrs,
        cnDrs := fun j ↦ drsInc q (reg.cnDrs j) } := by
  rw [gpcRdrsdSweep_def, foldl_gpcRdrsdCNStep_of_mem_code q t dmin useMD Ta Te patterns
    (List.nodup_finRange M) hx reg hdata]
  ext j <;> simp [List.mem_finRange]

/-- Iterative block rDRSD loop for `rem` remaining sweeps from iteration `ℓ`, stopping early as
soon as `∀ j, gpcCNIsCodeword G reg'.data j` holds. -/
noncomputable def gpcRdrsdLoop (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2)) :
    ℕ → ℕ → RdrsdRegisters N M → RdrsdRegisters N M
  | 0, _, reg => reg
  | rem + 1, ℓ, reg =>
    let reg' := gpcRdrsdSweep G q t dmin useMD (TaSched ℓ) (TeSched ℓ) (patterns ℓ) reg
    if ∀ j : Fin M, gpcCNIsCodeword G reg'.data j then reg'
    else gpcRdrsdLoop G q t dmin useMD TaSched TeSched patterns rem (ℓ + 1) reg'

@[simp, grind =]
theorem gpcRdrsdLoop_zero (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (ℓ : ℕ) (reg : RdrsdRegisters N M) :
    gpcRdrsdLoop G q t dmin useMD TaSched TeSched patterns 0 ℓ reg = reg := rfl

theorem gpcRdrsdLoop_succ (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (rem ℓ : ℕ) (reg : RdrsdRegisters N M) :
    gpcRdrsdLoop G q t dmin useMD TaSched TeSched patterns (rem + 1) ℓ reg =
      let reg' := gpcRdrsdSweep G q t dmin useMD (TaSched ℓ) (TeSched ℓ) (patterns ℓ) reg
      if ∀ j : Fin M, gpcCNIsCodeword G reg'.data j then reg'
      else gpcRdrsdLoop G q t dmin useMD TaSched TeSched patterns rem (ℓ + 1) reg' := rfl

/-- `gpcRdrsdLoop` preserves `RdrsdRegisters.BoundedBy q`. -/
theorem boundedBy_gpcRdrsdLoop (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (useMD : Bool)
    (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (rem ℓ : ℕ) {reg : RdrsdRegisters N M} (hb : reg.BoundedBy q) :
    (gpcRdrsdLoop G q t dmin useMD TaSched TeSched patterns rem ℓ reg).BoundedBy q := by
  induction rem generalizing ℓ reg with
  | zero => exact hb
  | succ rem ih =>
    rw [gpcRdrsdLoop_succ]; dsimp only
    have hb' := boundedBy_gpcRdrsdSweep G q t dmin useMD (TaSched ℓ) (TeSched ℓ) (patterns ℓ) hb
    split_ifs with hall
    · exact hb'
    · exact ih (ℓ + 1) hb'

/-- When `reg.data = fun v ↦ some (x v)` for $x \in G.\mathrm{code}$ and `1 ≤ L`, `gpcRdrsdLoop`
reinforces all check-node DRS entries once and terminates immediately. -/
theorem gpcRdrsdLoop_of_mem_code_of_pos {G : GeneralizedProductCode N M n} (q t dmin : ℕ)
    (useMD : Bool) (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    {L : ℕ} (hL : 1 ≤ L) (ℓ : ℕ) {x : Fin N → ZMod 2} (hx : x ∈ G.code)
    {reg : RdrsdRegisters N M} (hdata : reg.data = fun v ↦ some (x v)) :
    gpcRdrsdLoop G q t dmin useMD TaSched TeSched patterns L ℓ reg =
      { data := fun v ↦ some (x v), bitDrs := reg.bitDrs,
        cnDrs := fun j ↦ drsInc q (reg.cnDrs j) } := by
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [gpcRdrsdLoop_succ,
    gpcRdrsdSweep_of_mem_code q t dmin useMD (TaSched ℓ) (TeSched ℓ) (patterns ℓ) hx hdata]
  have hall : ∀ j : Fin M, gpcCNIsCodeword G (fun v ↦ some (x v)) j :=
    forall_gpcCNIsCodeword_iff.mpr ⟨x, hx, rfl⟩
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hall hnot

/-- Complete **block rDRSD decoder**: initializes registers via `gpcRdrsdInit`, runs up to `L`
iterations of `gpcRdrsdLoop`, and fills remaining erasures using `bernoulliBits`. -/
noncomputable def gpcRdrsdDecode (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (Tchan : ℝ)
    (dMin dMax : ℕ) (Tdrs : ℕ → ℝ) (d0 : ℕ) (useMD : Bool) (L : ℕ) (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (bernoulliBits : Fin N → ZMod 2) (yTilde : Fin N → ℝ) : Fin N → ZMod 2 :=
  fillErasures
    (gpcRdrsdLoop G q t dmin useMD TaSched TeSched patterns L 0
      (gpcRdrsdInit (M := M) q Tchan dMin dMax Tdrs d0 yTilde)).data
    bernoulliBits

theorem gpcRdrsdDecode_def (G : GeneralizedProductCode N M n) (q t dmin : ℕ) (Tchan : ℝ)
    (dMin dMax : ℕ) (Tdrs : ℕ → ℝ) (d0 : ℕ) (useMD : Bool) (L : ℕ) (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (bernoulliBits : Fin N → ZMod 2) (yTilde : Fin N → ℝ) :
    gpcRdrsdDecode G q t dmin Tchan dMin dMax Tdrs d0 useMD L TaSched TeSched
      patterns bernoulliBits yTilde =
      fillErasures
        (gpcRdrsdLoop G q t dmin useMD TaSched TeSched patterns L 0
          (gpcRdrsdInit (M := M) q Tchan dMin dMax Tdrs d0 yTilde)).data
        bernoulliBits := rfl

/-- When `reg.data = fun v ↦ some (x v)` for $x \in G.\mathrm{code}$, finalizing `gpcRdrsdLoop`
outputs `x` for every `L` and every `bernoulliBits`. -/
theorem fillErasures_gpcRdrsdLoop_of_mem_code {G : GeneralizedProductCode N M n} (q t dmin : ℕ)
    (useMD : Bool) (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (L ℓ : ℕ) (bernoulliBits : Fin N → ZMod 2) {x : Fin N → ZMod 2} (hx : x ∈ G.code)
    {reg : RdrsdRegisters N M} (hdata : reg.data = fun v ↦ some (x v)) :
    fillErasures
      (gpcRdrsdLoop G q t dmin useMD TaSched TeSched patterns L ℓ reg).data
      bernoulliBits = x := by
  cases L with
  | zero => rw [gpcRdrsdLoop_zero, hdata]; ext v; simp
  | succ rem =>
    rw [gpcRdrsdLoop_of_mem_code_of_pos q t dmin useMD TaSched TeSched patterns
      (Nat.succ_pos rem) ℓ hx hdata]; ext v; simp

/-- When `quantizeEaE Tchan (yTilde v) = some (x v)` for $x \in G.\mathrm{code}$, `gpcRdrsdDecode`
outputs `x` regardless of `bernoulliBits`. -/
theorem gpcRdrsdDecode_eq_of_quantizeEaE_eq_some {G : GeneralizedProductCode N M n}
    (q t dmin : ℕ) (Tchan : ℝ) (dMin dMax : ℕ) (Tdrs : ℕ → ℝ) (d0 : ℕ) (useMD : Bool) (L : ℕ)
    (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (bernoulliBits : Fin N → ZMod 2) {yTilde : Fin N → ℝ}
    {x : Fin N → ZMod 2} (hx : x ∈ G.code)
    (hy : ∀ v : Fin N, quantizeEaE Tchan (yTilde v) = some (x v)) :
    gpcRdrsdDecode G q t dmin Tchan dMin dMax Tdrs d0 useMD L TaSched TeSched
      patterns bernoulliBits yTilde = x :=
  fillErasures_gpcRdrsdLoop_of_mem_code q t dmin useMD TaSched TeSched patterns L 0
    bernoulliBits hx (funext hy)

/-- Continuous BI-AWGN recovery guarantee: if $x \in G.\mathrm{code}$, $0 \le \mathsf{T}$, and
$|n_v| < 1 - \mathsf{T}$ for all $v$, `gpcRdrsdDecode` on `bpskMod (x v) + noise v` recovers `x`. -/
theorem gpcRdrsdDecode_eq_of_abs_noise_lt {G : GeneralizedProductCode N M n} (q t dmin : ℕ)
    {Tchan : ℝ} (hT : 0 ≤ Tchan) (dMin dMax : ℕ) (Tdrs : ℕ → ℝ) (d0 : ℕ) (useMD : Bool) (L : ℕ)
    (TaSched TeSched : ℕ → ℕ)
    (patterns : ℕ → Fin M → (Fin n → Option (ZMod 2)) → List (Fin n → ZMod 2))
    (bernoulliBits : Fin N → ZMod 2) {noise : Fin N → ℝ}
    {x : Fin N → ZMod 2} (hx : x ∈ G.code) (hnoise : ∀ v : Fin N, |noise v| < 1 - Tchan) :
    gpcRdrsdDecode G q t dmin Tchan dMin dMax Tdrs d0 useMD L TaSched TeSched
      patterns bernoulliBits (fun v ↦ bpskMod (x v) + noise v) = x := by
  refine gpcRdrsdDecode_eq_of_quantizeEaE_eq_some q t dmin Tchan dMin dMax Tdrs d0
    useMD L TaSched TeSched patterns bernoulliBits hx fun v ↦ ?_
  have hnv := abs_lt.mp (hnoise v)
  have hbit : x v = 0 ∨ x v = 1 := by generalize x v = b; revert b; decide
  rcases hbit with h0 | h1
  · rw [h0, bpskMod_zero, quantizeEaE_eq_some_zero_iff]; linarith
  · rw [h1, bpskMod_one, quantizeEaE_eq_some_one_iff hT]; linarith

/-- Effective check-node decoding count $\lfloor (W - 1 - \mathrm{pos}) / \omega \rfloor L + \ell$
for windowed rDRSD of spatially coupled GPCs with window width $W$ and shift step $\omega$. -/
def windowedEffectiveCNCount (L ω W pos ℓ : ℕ) : ℕ := ((W - 1 - pos) / ω) * L + ℓ

theorem windowedEffectiveCNCount_def (L ω W pos ℓ : ℕ) :
    windowedEffectiveCNCount L ω W pos ℓ = ((W - 1 - pos) / ω) * L + ℓ := rfl

/-- `windowedEffectiveCNCount` is monotone in the local window iteration index $\ell$. -/
theorem monotone_windowedEffectiveCNCount (L ω W pos : ℕ) :
    Monotone (windowedEffectiveCNCount L ω W pos) := fun _ _ hle ↦ Nat.add_le_add_left hle _

/-- `windowedEffectiveCNCount` is antitone in the local window offset `pos`. -/
theorem antitone_windowedEffectiveCNCount_pos (L ω W ℓ : ℕ) :
    Antitone (fun pos ↦ windowedEffectiveCNCount L ω W pos ℓ) := by
  intro pos₁ pos₂ hle; dsimp only
  rw [windowedEffectiveCNCount_def, windowedEffectiveCNCount_def]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right L (Nat.div_le_div_right (Nat.sub_le_sub_left hle (W - 1)))) ℓ

@[simp, grind =]
theorem windowedEffectiveCNCount_newest (L ω W ℓ : ℕ) :
    windowedEffectiveCNCount L ω W (W - 1) ℓ = ℓ := by simp [windowedEffectiveCNCount_def]

/-- When $\omega = W > 0$, `windowedEffectiveCNCount` reduces to $\ell$ for all `pos < W`. -/
theorem windowedEffectiveCNCount_of_shift_eq_width (L : ℕ) {W pos : ℕ} (hpos : pos < W) (ℓ : ℕ) :
    windowedEffectiveCNCount L W W pos ℓ = ℓ := by
  rw [windowedEffectiveCNCount_def, Nat.div_eq_zero_iff.mpr (Or.inr (by omega)),
    zero_mul, zero_add]

/-- **Exact prior-window incidence count for `activeWindowCNs`**: for $\omega > 0$ and `pos < W`,
the number of prior windows $s' < s$ containing `windowStartIndex ω s + pos` equals
$\min(s, \lfloor (W - 1 - \mathrm{pos}) / \omega \rfloor)$. -/
theorem card_priorWindows_containing_cn {ω W s pos : ℕ} (hω : 0 < ω) (hpos : pos < W) :
    ((Finset.range s).filter
        fun s' ↦ windowStartIndex ω s + pos ∈ activeWindowCNs ω W s').card =
      min s ((W - 1 - pos) / ω) := by
  let K := min s ((W - 1 - pos) / ω)
  have hset : ((Finset.range s).filter
      fun s' ↦ windowStartIndex ω s + pos ∈ activeWindowCNs ω W s') = Finset.Ico (s - K) s := by
    ext s'
    simp only [Finset.mem_filter, Finset.mem_range, activeWindowCNs_def, Finset.mem_Ico,
      windowStartIndex_def]
    constructor
    · rintro ⟨hs', _, hhi⟩
      have hmul : (s - s') * ω = s * ω - s' * ω := Nat.sub_mul s s' ω
      have hle_mul : s' * ω ≤ s * ω := Nat.mul_le_mul_right ω hs'.le
      have hdiv : s - s' ≤ (W - 1 - pos) / ω := (Nat.le_div_iff_mul_le hω).mpr (by omega)
      have hK : s - s' ≤ K := le_min (Nat.sub_le s s') hdiv
      exact ⟨by omega, hs'⟩
    · rintro ⟨hlo, hs'⟩
      have hle_mul : s' * ω ≤ s * ω := Nat.mul_le_mul_right ω hs'.le
      have hdiv : s - s' ≤ (W - 1 - pos) / ω := (by omega : s - s' ≤ K).trans (min_le_right _ _)
      have hbound : (s - s') * ω ≤ W - 1 - pos := (Nat.le_div_iff_mul_le hω).mp hdiv
      have hmul : (s - s') * ω = s * ω - s' * ω := Nat.sub_mul s s' ω
      exact ⟨hs', by omega, by omega⟩
  rw [hset, Nat.card_Ico]; exact Nat.sub_sub_self (min_le_left _ _)

/-- Total memory $M_{\mathrm{rDRSD}} = (q + 2)N + (q + bt)M$ (in bits) of block rDRSD. -/
def rdrsdMemory (q N b t M : ℕ) : ℕ := (q + 2) * N + (q + b * t) * M

theorem rdrsdMemory_def (q N b t M : ℕ) :
    rdrsdMemory q N b t M = (q + 2) * N + (q + b * t) * M := rfl

/-- Decomposition of `rdrsdMemory` into ternary data ($2N$), syndrome ($btM$), bit-DRS ($qN$), and
CN-DRS ($qM$) buffers. -/
theorem rdrsdMemory_eq_buffer_sum (q N b t M : ℕ) :
    rdrsdMemory q N b t M = 2 * N + b * t * M + q * N + q * M := by rw [rdrsdMemory_def]; ring

/-- `rdrsdMemory` equals `ibddMemory N b t M + (q + 1) * N + q * M`. -/
theorem rdrsdMemory_eq_ibddMemory_add (q N b t M : ℕ) :
    rdrsdMemory q N b t M = ibddMemory N b t M + (q + 1) * N + q * M := by
  rw [rdrsdMemory_def, ibddMemory_def]; ring

end BlockAndWindowedRDRSD

end Papers.arxiv_2607_13719
