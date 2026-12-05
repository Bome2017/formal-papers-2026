module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "Optimization of Sparse VLSF Codes for Short-Packet Transmission via
   Saddlepoint Methods", arXiv:2604.16049 (v1), https://arxiv.org/abs/2604.16049v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Section II-A: System Model and Sparse VLSF Code Optimization Problems

This module formalizes Section II-A (`2_preliminary.tex`, lines 1–90, Eq. (1)–(10)) of
Guodong Sun, Samir M. Perlaza, Philippe Mary, and Jean-Marie Gorce,
*"Optimization of Sparse VLSF Codes for Short-Packet Transmission via Saddlepoint Methods"*
(`arXiv:2604.16049v1`).

## Main declarations

1. **Memoryless channel information density (Eq. (1)–(3))**:
   - Single-letter information density `singleLetterInfoDensity` via `Measure.rnDeriv`, density
     ratio form `singleLetterInfoDensityOfPDF`, and agreement theorems
     `singleLetterInfoDensity_eq_of_rnDeriv` and `singleLetterInfoDensity_withDensity_ae`.
   - Blocklength-$n$ additive information density `blockInfoDensity` (Eq. (3)) and product density
     log-ratio decomposition `log_prod_density_ratio_eq_blockInfoDensity` (Eq. (2)–(3)).
2. **Sparse VLSF code configuration and threshold decoding rule (Eq. (4)–(7))**:
   - Code structure `SparseVLSFCode` representing $(\mathcal{T}, M, \epsilon)$, final blocklength
     `finalBlocklength` ($n_t$), and Section IV benchmark instantiation `sectionIVBenchmarkCode`.
   - Three-way threshold decision rule `ThresholdDecision` and `thresholdDecision` with exact
     characterizations of continuation, message declaration, and collision errors.
   - Per-codeword stopping time `codewordStoppingTime` ($\tau_m$, Eq. (5)), decoder stopping time
     `decoderStoppingTime` ($\tau^*$, Eq. (6)), sandwich bounds $n_1 \le \tau^* \le \tau_m \le n_t$,
     threshold monotonicity, and achievable rate `achievableRate` (Eq. (7)).
3. **Optimization problems P. (8) and P. (9), tail-sum bound, and cumulative density
   (Eq. (8)–(10))**:
   - Objective `expectedTimeObjective` (Eq. (8a)/(9a)), telescoping evaluations, pointwise and
     integrated stopping-time bounds $\mathbb{E}[\tau^*] \le \mathbb{E}[\tau_m] \le
     \mathrm{expectedTimeObjective}$ (`expected_decoderStoppingTime_le_expectedTimeObjective`).
   - Literature error constraint `LiteratureErrorBound` / `IsLiteratureFeasible` (Eq. (8b)) and
     refined two-stage ML final-attempt constraint `RefinedErrorBound` / `IsRefinedFeasible`
     (Eq. (9b)), measure-theoretic error bounds `measureLiteratureErrorBound` and
     `measureRefinedErrorBound`, feasibility relaxation, strict threshold reduction via
     `minFeasibleThreshold`, and achievable-rate improvement `achievableRate_ge_of_threshold_le`.
   - Cumulative information density `cumulativeInfoDensity` ($S_n = \sum_{i=1}^n Z_i$, Eq. (10)).

## Source correspondence

- Section II-A (`2_preliminary.tex`, lines 1–90, Eq. (1)–(10)).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ENNReal BigOperators

namespace Papers.arxiv_2604_16049

/-! ### 1. Information Density on Memoryless Channels (Eq. (1)–(3)) -/

/-- Single-letter information density
$\imath(x, y) = \log \frac{\mathrm{d}P_{Y|X=x}}{\mathrm{d}P_Y}(y)$ defined via the Radon-Nikodym
derivative (Eq. (2)–(3)). -/
def singleLetterInfoDensity {α β : Type*} [MeasurableSpace β]
    (P_YX : α → Measure β) (P_Y : Measure β) (x : α) (y : β) : ℝ :=
  Real.log (((P_YX x).rnDeriv P_Y y).toReal)

/-- Single-letter information density in terms of probability densities $f_{Y|X}(y|x)$ and
$f_Y(y)$: $\log(f_{Y|X}(y|x) / f_Y(y))$. -/
def singleLetterInfoDensityOfPDF {α β : Type*}
    (f_YX : α → β → ℝ) (f_Y : β → ℝ) (x : α) (y : β) : ℝ :=
  Real.log (f_YX x y / f_Y y)

/-- Pointwise agreement between the Radon-Nikodym information density and the density-ratio
information density when the Radon-Nikodym derivative equals `ENNReal.ofReal (f_YX x y / f_Y y)`. -/
theorem singleLetterInfoDensity_eq_of_rnDeriv {α β : Type*} [MeasurableSpace β]
    (P_YX : α → Measure β) (P_Y : Measure β) (f_YX : α → β → ℝ) (f_Y : β → ℝ)
    (x : α) (y : β)
    (hrn : (P_YX x).rnDeriv P_Y y = ENNReal.ofReal (f_YX x y / f_Y y))
    (hnonneg : 0 ≤ f_YX x y / f_Y y) :
    singleLetterInfoDensity P_YX P_Y x y = singleLetterInfoDensityOfPDF f_YX f_Y x y := by
  simp [singleLetterInfoDensity, singleLetterInfoDensityOfPDF, hrn,
    ENNReal.toReal_ofReal hnonneg]

/-- Almost-everywhere agreement between `singleLetterInfoDensity` and
`singleLetterInfoDensityOfPDF` when $P_{Y|X=x}$ has density $f_{Y|X}(\cdot|x)/f_Y(\cdot)$ with
respect to $P_Y$. -/
theorem singleLetterInfoDensity_withDensity_ae {α β : Type*} [MeasurableSpace β]
    (P_YX : α → Measure β) (P_Y : Measure β) [SigmaFinite P_Y]
    (f_YX : α → β → ℝ) (f_Y : β → ℝ) (x : α)
    (hP : P_YX x = P_Y.withDensity (fun y => ENNReal.ofReal (f_YX x y / f_Y y)))
    (hmeas : Measurable (fun y => f_YX x y / f_Y y))
    (hnonneg : ∀ᵐ y ∂P_Y, 0 ≤ f_YX x y / f_Y y) :
    ∀ᵐ y ∂P_Y,
      singleLetterInfoDensity P_YX P_Y x y = singleLetterInfoDensityOfPDF f_YX f_Y x y := by
  have hrn : (P_YX x).rnDeriv P_Y =ᵐ[P_Y] fun y => ENNReal.ofReal (f_YX x y / f_Y y) := by
    rw [hP]
    exact Measure.rnDeriv_withDensity P_Y hmeas.ennreal_ofReal
  filter_upwards [hrn, hnonneg] with y hy_rn hy_nn
  exact singleLetterInfoDensity_eq_of_rnDeriv P_YX P_Y f_YX f_Y x y hy_rn hy_nn

/-- Blocklength-$n$ additive information density
$\imath_n(x^n, y^n) = \sum_{i=1}^n \imath(x_i, y_i)$ on a memoryless channel (Eq. (3)). -/
def blockInfoDensity {α β : Type*} (n : ℕ) (ι_single : α → β → ℝ)
    (x : Fin n → α) (y : Fin n → β) : ℝ :=
  ∑ i : Fin n, ι_single (x i) (y i)

@[simp]
theorem blockInfoDensity_zero {α β : Type*} (ι_single : α → β → ℝ)
    (x : Fin 0 → α) (y : Fin 0 → β) :
    blockInfoDensity 0 ι_single x y = 0 := by
  simp [blockInfoDensity]

/-- Recursive decomposition of `blockInfoDensity` at blocklength $n + 1$. -/
theorem blockInfoDensity_succ {α β : Type*} (n : ℕ) (ι_single : α → β → ℝ)
    (x : Fin (n + 1) → α) (y : Fin (n + 1) → β) :
    blockInfoDensity (n + 1) ι_single x y =
      blockInfoDensity n ι_single (fun i => x i.castSucc) (fun i => y i.castSucc) +
        ι_single (x (Fin.last n)) (y (Fin.last n)) := by
  simp [blockInfoDensity, Fin.sum_univ_castSucc]

/-- Shifting the single-letter information density by a constant $c$ shifts `blockInfoDensity` at
blocklength $n$ by $n c$. -/
theorem blockInfoDensity_add_const {α β : Type*} (n : ℕ) (ι_single : α → β → ℝ) (c : ℝ)
    (x : Fin n → α) (y : Fin n → β) :
    blockInfoDensity n (fun a b => ι_single a b + c) x y =
      blockInfoDensity n ι_single x y + (n : ℝ) * c := by
  simp [blockInfoDensity, Finset.sum_add_distrib]

/-- For positive product densities $f_{Y^n|X^n}(y^n|x^n) = \prod_{i=1}^n f_{Y|X}(y_i|x_i)$ and
$f_{Y^n}(y^n) = \prod_{i=1}^n f_Y(y_i)$, the block log-likelihood ratio (Eq. (2)) equals the sum of
single-letter log density ratios (Eq. (3)). -/
theorem log_prod_density_ratio_eq_blockInfoDensity {α β : Type*} (n : ℕ)
    (f_YX : α → β → ℝ) (f_Y : β → ℝ) (x : Fin n → α) (y : Fin n → β)
    (hf_YX : ∀ i : Fin n, 0 < f_YX (x i) (y i))
    (hf_Y : ∀ i : Fin n, 0 < f_Y (y i)) :
    Real.log ((∏ i : Fin n, f_YX (x i) (y i)) / (∏ i : Fin n, f_Y (y i))) =
      blockInfoDensity n (singleLetterInfoDensityOfPDF f_YX f_Y) x y := by
  rw [← Finset.prod_div_distrib, Real.log_prod]
  · rfl
  · intro i _
    exact ne_of_gt (div_pos (hf_YX i) (hf_Y i))

/-! ### 2. Sparse VLSF Code Configuration and Threshold Decoding Rule (Eq. (4)–(7)) -/

/-- A sparse variable-length stop-feedback (VLSF) code $(\mathcal{T}, M, \epsilon)$ with
$t = |\mathcal{T}|$ admissible decoding instants $\mathcal{T} = \{n_1, \dots, n_t\} \subset
\mathbb{N}_{>0}$, message cardinality $M \ge 1$, and average error probability constraint
$\epsilon > 0$ (Section II-A, line 28). -/
@[ext]
structure SparseVLSFCode (t : ℕ) where
  /-- Sequence of admissible decoding instants $n_1 < n_2 < \dots < n_t$. -/
  schedule : Fin t → ℕ
  /-- Positivity of the number of decoding attempts $t = |\mathcal{T}| > 0$. -/
  ht : 0 < t
  /-- Every admissible decoding instant $n_j \in \mathcal{T}$ is a positive integer. -/
  schedule_pos : ∀ j : Fin t, 0 < schedule j
  /-- Admissible decoding instants are strictly increasing: $n_1 < \dots < n_t$. -/
  schedule_strictMono : StrictMono schedule
  /-- Number of messages $M = |\mathcal{M}|$. -/
  M : ℕ
  /-- The message set $\mathcal{M} = \{1, \dots, M\}$ is nonempty ($M \ge 1$). -/
  hM : 1 ≤ M
  /-- Target average error probability constraint $\epsilon$. -/
  ε : ℝ
  /-- Positivity of the target error probability constraint $\epsilon > 0$. -/
  hε : 0 < ε

/-- Final admissible decoding instant $n_t$ of a sparse VLSF code. -/
def finalBlocklength {t : ℕ} (code : SparseVLSFCode t) : ℕ :=
  code.schedule ⟨t - 1, Nat.sub_lt code.ht Nat.one_pos⟩

/-- Dot-notation projection for `finalBlocklength`. -/
abbrev SparseVLSFCode.finalBlocklength {t : ℕ} (code : SparseVLSFCode t) : ℕ :=
  Papers.arxiv_2604_16049.finalBlocklength code

/-- The final decoding instant $n_t$ is strictly positive. -/
theorem finalBlocklength_pos {t : ℕ} (code : SparseVLSFCode t) :
    0 < finalBlocklength code :=
  code.schedule_pos ⟨t - 1, Nat.sub_lt code.ht Nat.one_pos⟩

/-- Every decoding instant $n_j \in \mathcal{T}$ is at most the final decoding instant $n_t$. -/
theorem schedule_le_finalBlocklength {t : ℕ} (code : SparseVLSFCode t) (j : Fin t) :
    code.schedule j ≤ finalBlocklength code :=
  code.schedule_strictMono.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j.2))

/-- The initial decoding instant $n_1$ is at most every decoding instant $n_j \in \mathcal{T}$. -/
theorem schedule_zero_le {t : ℕ} (code : SparseVLSFCode t) (j : Fin t) :
    code.schedule ⟨0, code.ht⟩ ≤ code.schedule j :=
  code.schedule_strictMono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1))

/-- Outcome of the threshold decoding rule at an intermediate decoding instant $n \in \mathcal{T}$
(Section II-A, lines 36–37): continue decoding, declare unique message $m$, or collision error. -/
inductive ThresholdDecision (M : ℕ) where
  /-- Rule (1): no codeword's information density reaches $\gamma$; decoding continues. -/
  | continueDecoding : ThresholdDecision M
  /-- Rule (2): a unique codeword $m$ has information density $\ge \gamma$; message $m$ is
  declared. -/
  | declareMessage (m : Fin M) : ThresholdDecision M
  /-- Rule (3): two or more distinct codewords have information density $\ge \gamma$; an error is
  declared. -/
  | collisionError : ThresholdDecision M
  deriving DecidableEq

/-- Threshold decision rule evaluating the information density scores of all $M$ codewords against
a threshold $\gamma$ at a decoding instant (Section II-A, lines 36–37). -/
def thresholdDecision {M : ℕ} (γ : ℝ) (scores : Fin M → ℝ) : ThresholdDecision M :=
  @dite _ (∀ m : Fin M, scores m < γ) (Classical.propDecidable _)
    (fun _ => .continueDecoding)
    (fun _ =>
      @dite _ (∃ m : Fin M, γ ≤ scores m ∧ ∀ m' : Fin M, γ ≤ scores m' → m' = m)
        (Classical.propDecidable _)
        (fun h1 => .declareMessage (Classical.choose h1))
        (fun _ => .collisionError))

/-- The decoder continues decoding iff every codeword has information density below $\gamma$. -/
theorem thresholdDecision_eq_continueDecoding_iff {M : ℕ} (γ : ℝ) (scores : Fin M → ℝ) :
    thresholdDecision γ scores = .continueDecoding ↔ ∀ m : Fin M, scores m < γ := by
  classical
  unfold thresholdDecision
  split_ifs with h0 h1 <;> simp [h0]

/-- The decoder declares message $m$ iff $m$ is the unique codeword reaching $\gamma$. -/
theorem thresholdDecision_eq_declareMessage_iff {M : ℕ} (γ : ℝ) (scores : Fin M → ℝ)
    (m : Fin M) :
    thresholdDecision γ scores = .declareMessage m ↔
      (γ ≤ scores m ∧ ∀ m' : Fin M, γ ≤ scores m' → m' = m) := by
  classical
  unfold thresholdDecision
  split_ifs with h0 h1
  · simp only [false_iff, not_and]
    exact fun hm _ => absurd hm (not_le.mpr (h0 m))
  · obtain ⟨hm_choose, huniq_choose⟩ := Classical.choose_spec h1
    constructor
    · intro hEq
      injection hEq with hchoose
      subst hchoose
      exact ⟨hm_choose, huniq_choose⟩
    · rintro ⟨hm, _⟩
      congr 1
      exact (huniq_choose m hm).symm
  · simp only [false_iff]
    exact fun hm => h1 ⟨m, hm⟩

/-- The decoder declares a collision error iff at least two distinct codewords reach $\gamma$. -/
theorem thresholdDecision_eq_collisionError_iff {M : ℕ} (γ : ℝ) (scores : Fin M → ℝ) :
    thresholdDecision γ scores = .collisionError ↔
      ∃ m₁ m₂ : Fin M, m₁ ≠ m₂ ∧ γ ≤ scores m₁ ∧ γ ≤ scores m₂ := by
  classical
  unfold thresholdDecision
  split_ifs with h0 h1
  · simp only [false_iff, not_exists, not_and]
    exact fun m₁ _ _ hm₁ _ => absurd hm₁ (not_le.mpr (h0 m₁))
  · obtain ⟨m, _, huniq⟩ := h1
    simp only [false_iff, not_exists, not_and]
    exact fun m₁ m₂ hne hm₁ hm₂ => hne ((huniq m₁ hm₁).trans (huniq m₂ hm₂).symm)
  · simp only [true_iff]
    push Not at h0 h1
    obtain ⟨m₁, hm₁⟩ := h0
    obtain ⟨m₂, hm₂, hne⟩ := h1 m₁ hm₁
    exact ⟨m₁, m₂, hne.symm, hm₁, hm₂⟩

private def codewordCandidateTimes {t M : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin M → Fin t → ℝ) (m : Fin M) : Finset ℕ :=
  insert (finalBlocklength code)
    ((@Finset.filter (Fin t) (fun j : Fin t => γ ≤ infoAt m j)
      (fun _ => Classical.propDecidable _) Finset.univ).image code.schedule)

/-- Stopping time $\tau_m \triangleq \min\{n \in \mathcal{T} : \imath(X_m^n, Y^n) \ge \gamma\}$ of
the $m$-th codeword, defaulting to $n_t$ when no instant reaches $\gamma$ (Eq. (5)). -/
def codewordStoppingTime {t M : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin M → Fin t → ℝ) (m : Fin M) : ℕ :=
  (codewordCandidateTimes code γ infoAt m).min' (Finset.insert_nonempty _ _)

/-- Stopping time $\tau^* \triangleq \min_{m \in \mathcal{M}} \tau_m$ of the threshold decoder
(Eq. (6)), defaulting to $n_t$ when no codeword reaches $\gamma$ by $n_t$. -/
def decoderStoppingTime {t : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin code.M → Fin t → ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin code.M)).image (codewordStoppingTime code γ infoAt)).min'
    (Finset.Nonempty.image ⟨⟨0, code.hM⟩, Finset.mem_univ _⟩ _)

/-- Every codeword stopping time $\tau_m$ is at most the final decoding instant $n_t$. -/
theorem codewordStoppingTime_le_finalBlocklength {t M : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin M → Fin t → ℝ) (m : Fin M) :
    codewordStoppingTime code γ infoAt m ≤ finalBlocklength code :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

/-- If codeword $m$ reaches $\gamma$ at decoding stage $j$, then $\tau_m \le n_j$. -/
theorem codewordStoppingTime_le_schedule_of_le {t M : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin M → Fin t → ℝ) (m : Fin M) (j : Fin t) (hj : γ ≤ infoAt m j) :
    codewordStoppingTime code γ infoAt m ≤ code.schedule j := by
  classical
  apply Finset.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
  exact ⟨Finset.mem_univ j, hj⟩

/-- Every codeword stopping time $\tau_m$ is at least the first decoding instant $n_1$. -/
theorem schedule_zero_le_codewordStoppingTime {t M : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin M → Fin t → ℝ) (m : Fin M) :
    code.schedule ⟨0, code.ht⟩ ≤ codewordStoppingTime code γ infoAt m := by
  classical
  apply Finset.le_min'
  intro n hn
  rcases Finset.mem_insert.mp hn with rfl | hn_img
  · exact schedule_zero_le code ⟨t - 1, Nat.sub_lt code.ht Nat.one_pos⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn_img
    exact schedule_zero_le code j

/-- The decoder stopping time $\tau^*$ is at most each individual codeword stopping time
$\tau_m$. -/
theorem decoderStoppingTime_le_codewordStoppingTime {t : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin code.M → Fin t → ℝ) (m : Fin code.M) :
    decoderStoppingTime code γ infoAt ≤ codewordStoppingTime code γ infoAt m :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)

/-- The decoder stopping time $\tau^*$ is at least the first decoding instant $n_1$. -/
theorem schedule_zero_le_decoderStoppingTime {t : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin code.M → Fin t → ℝ) :
    code.schedule ⟨0, code.ht⟩ ≤ decoderStoppingTime code γ infoAt := by
  apply Finset.le_min'
  intro n hn
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn
  exact schedule_zero_le_codewordStoppingTime code γ infoAt m

/-- The decoder stopping time $\tau^*$ is at most the final decoding instant $n_t$. -/
theorem decoderStoppingTime_le_finalBlocklength {t : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin code.M → Fin t → ℝ) :
    decoderStoppingTime code γ infoAt ≤ finalBlocklength code :=
  (decoderStoppingTime_le_codewordStoppingTime code γ infoAt ⟨0, code.hM⟩).trans
    (codewordStoppingTime_le_finalBlocklength code γ infoAt ⟨0, code.hM⟩)

/-- The decoder stopping time equals $n_t$ iff no codeword reaches $\gamma$ at any $j < t - 1$. -/
theorem decoderStoppingTime_eq_finalBlocklength_iff {t : ℕ} (code : SparseVLSFCode t) (γ : ℝ)
    (infoAt : Fin code.M → Fin t → ℝ) :
    decoderStoppingTime code γ infoAt = finalBlocklength code ↔
      ∀ (m : Fin code.M) (j : Fin t), j.1 < t - 1 → infoAt m j < γ := by
  classical
  constructor
  · intro hEq m j hj
    by_contra hge
    have hle : decoderStoppingTime code γ infoAt ≤ code.schedule j :=
      (decoderStoppingTime_le_codewordStoppingTime code γ infoAt m).trans
        (codewordStoppingTime_le_schedule_of_le code γ infoAt m j (not_lt.mp hge))
    have hlt : code.schedule j < finalBlocklength code :=
      code.schedule_strictMono (Fin.lt_def.mpr hj)
    omega
  · intro hlt
    apply le_antisymm (decoderStoppingTime_le_finalBlocklength code γ infoAt)
    apply Finset.le_min'
    intro n hn
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.le_min'
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk_img
    · exact le_rfl
    · obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hk_img
      rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)] at hj_mem
      have hj_ge : γ ≤ infoAt m j := hj_mem.2
      have hj_not_lt : ¬ j.1 < t - 1 := fun h => not_lt.mpr hj_ge (hlt m j h)
      have hj_eq : j = ⟨t - 1, Nat.sub_lt code.ht Nat.one_pos⟩ := by
        ext; dsimp; omega
      rw [hj_eq]
      exact le_rfl

/-- Monotonicity of codeword stopping time $\tau_m(\gamma)$ with respect to threshold $\gamma$. -/
theorem codewordStoppingTime_mono_threshold {t M : ℕ} (code : SparseVLSFCode t)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (infoAt : Fin M → Fin t → ℝ) (m : Fin M) :
    codewordStoppingTime code γ₁ infoAt m ≤ codewordStoppingTime code γ₂ infoAt m := by
  classical
  apply Finset.le_min'
  intro n hn
  apply Finset.min'_le
  rcases Finset.mem_insert.mp hn with rfl | hn_img
  · exact Finset.mem_insert_self _ _
  · obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hn_img
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)] at hj_mem
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
    exact ⟨Finset.mem_univ j, hγ.trans hj_mem.2⟩

/-- Monotonicity of decoder stopping time $\tau^*(\gamma)$ with respect to threshold $\gamma$. -/
theorem decoderStoppingTime_mono_threshold {t : ℕ} (code : SparseVLSFCode t)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (infoAt : Fin code.M → Fin t → ℝ) :
    decoderStoppingTime code γ₁ infoAt ≤ decoderStoppingTime code γ₂ infoAt := by
  apply Finset.le_min'
  intro n hn
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn
  exact (decoderStoppingTime_le_codewordStoppingTime code γ₁ infoAt m).trans
    (codewordStoppingTime_mono_threshold code hγ infoAt m)

/-- Achievable rate $r = \log_2(M) / \mathbb{E}[\tau^*]$ of a sparse VLSF code (Eq. (7)). -/
def achievableRate (M : ℕ) (expectedStoppingTime : ℝ) : ℝ :=
  Real.logb 2 (M : ℝ) / expectedStoppingTime

/-- For $M > 1$ and positive expected stopping time, the achievable rate Eq. (7) is strictly
positive. -/
theorem achievableRate_pos {M : ℕ} (hM : 1 < M) {expectedStoppingTime : ℝ}
    (hτ : 0 < expectedStoppingTime) :
    0 < achievableRate M expectedStoppingTime :=
  div_pos (Real.logb_pos (by norm_num) (by exact_mod_cast hM)) hτ

/-- For $M \ge 1$ and positive expected stopping times $\tau_1 \le \tau_2$, reducing the expected
stopping time from $\tau_2$ to $\tau_1$ increases the achievable rate Eq. (7). -/
theorem achievableRate_anti_expectedStoppingTime {M : ℕ} (hM : 1 ≤ M)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    achievableRate M τ₂ ≤ achievableRate M τ₁ :=
  div_le_div_of_nonneg_left (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)) hτ₁ hτ

/-! ### 3. Optimization Problems P. (8) and P. (9), Tail-Sum Bound, and Rate Comparison -/

/-- Objective function of P. (8) (`opt:literature`, Eq. (8a)) and P. (9) (`opt:refined`, Eq. (9a)):
$n_1 + \sum_{j=1}^{t-1} (n_{j+1} - n_j) \mathbb{P}[\imath(X_1^{n_j}, Y^{n_j}) < \gamma]$. -/
def expectedTimeObjective (t : ℕ) (n : Fin t → ℕ) (cdfAt : Fin t → ℝ) : ℝ :=
  if ht : 0 < t then
    (n ⟨0, ht⟩ : ℝ) +
      ∑ j : Fin (t - 1),
        ((n ⟨j.1 + 1, by omega⟩ : ℝ) - (n ⟨j.1, by omega⟩ : ℝ)) * cdfAt ⟨j.1, by omega⟩
  else 0

/-- Monotonicity of `expectedTimeObjective` with respect to the intermediate missed-detection
probabilities $\mathbb{P}[S_{n_j} < \gamma]$. -/
theorem expectedTimeObjective_mono {t : ℕ} (code : SparseVLSFCode t)
    {cdf₁ cdf₂ : Fin t → ℝ} (h : ∀ j : Fin t, cdf₁ j ≤ cdf₂ j) :
    expectedTimeObjective t code.schedule cdf₁ ≤
      expectedTimeObjective t code.schedule cdf₂ := by
  unfold expectedTimeObjective
  simp only [code.ht, ↓reduceDIte]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  have hle : code.schedule ⟨j.1, by omega⟩ ≤ code.schedule ⟨j.1 + 1, by omega⟩ :=
    code.schedule_strictMono.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_succ j.1))
  exact mul_le_mul_of_nonneg_left (h ⟨j.1, by omega⟩)
    (sub_nonneg.mpr (by exact_mod_cast hle))

/-- Telescoping evaluation of `expectedTimeObjective` on step indicator functions. -/
theorem expectedTimeObjective_indicator_lt {t : ℕ} (n : Fin t → ℕ) (k : Fin t) :
    expectedTimeObjective t n (fun j => if j.1 < k.1 then 1 else 0) = (n k : ℝ) := by
  have ht : 0 < t := Nat.zero_lt_of_lt k.2
  unfold expectedTimeObjective
  simp only [ht, ↓reduceDIte]
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < t := Nat.lt_of_succ_lt hm
    have ih' := ih hm_lt
    let j₀ : Fin (t - 1) := ⟨m, by omega⟩
    have hsplit : ∀ j : Fin (t - 1),
        (if j.1 < m + 1 then (1 : ℝ) else 0) =
          (if j.1 < m then 1 else 0) + (if j.1 = m then 1 else 0) := by
      intro j
      split_ifs <;> first | omega | norm_num
    simp_rw [hsplit, mul_add]
    rw [Finset.sum_add_distrib, ← add_assoc, ih']
    have hsingle :
        (∑ j : Fin (t - 1),
          ((n ⟨j.1 + 1, by omega⟩ : ℝ) - (n ⟨j.1, by omega⟩ : ℝ)) *
            (if j.1 = m then 1 else 0)) =
          (n ⟨m + 1, hm⟩ : ℝ) - (n ⟨m, hm_lt⟩ : ℝ) := by
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hjne
        have hne : j.1 ≠ m := fun h => hjne (Fin.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [hsingle]
    ring

/-- If $\mathbb{P}[S_{n_j} < \gamma] = 0$ for all $j$, the objective equals $n_1$. -/
theorem expectedTimeObjective_eq_first_of_cdf_zero {t : ℕ} (ht : 0 < t)
    (n : Fin t → ℕ) (cdfAt : Fin t → ℝ) (h0 : ∀ j : Fin t, cdfAt j = 0) :
    expectedTimeObjective t n cdfAt = (n ⟨0, ht⟩ : ℝ) := by
  have hEq : expectedTimeObjective t n cdfAt =
      expectedTimeObjective t n (fun j => if j.1 < (⟨0, ht⟩ : Fin t).1 then 1 else 0) := by
    unfold expectedTimeObjective; simp [ht, h0]
  rw [hEq, expectedTimeObjective_indicator_lt]

/-- If $\mathbb{P}[S_{n_j} < \gamma] = 1$ for all $j$, the objective telescopes to $n_t$. -/
theorem expectedTimeObjective_eq_last_of_cdf_one {t : ℕ} (ht : 0 < t)
    (n : Fin t → ℕ) (cdfAt : Fin t → ℝ) (h1 : ∀ j : Fin t, cdfAt j = 1) :
    expectedTimeObjective t n cdfAt = (n ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ : ℝ) := by
  let kLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩
  have hEq : expectedTimeObjective t n cdfAt =
      expectedTimeObjective t n (fun j => if j.1 < kLast.1 then 1 else 0) := by
    unfold expectedTimeObjective
    simp only [ht, ↓reduceDIte]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hj_lt : j.1 < kLast.1 := j.2
    simp [h1, hj_lt]
  rw [hEq, expectedTimeObjective_indicator_lt]

/-- Pointwise tail-sum upper bound for each codeword stopping time $\tau_m$. -/
theorem codewordStoppingTime_le_expectedTimeObjective_indicator {t M : ℕ}
    (code : SparseVLSFCode t) (γ : ℝ) (infoAt : Fin M → Fin t → ℝ) (m : Fin M) :
    (codewordStoppingTime code γ infoAt m : ℝ) ≤
      expectedTimeObjective t code.schedule (fun j => if infoAt m j < γ then 1 else 0) := by
  classical
  have hmem : codewordStoppingTime code γ infoAt m ∈ codewordCandidateTimes code γ infoAt m :=
    Finset.min'_mem _ _
  have hex : ∃ k : Fin t, codewordStoppingTime code γ infoAt m = code.schedule k := by
    rcases Finset.mem_insert.mp hmem with hEq | himg
    · exact ⟨⟨t - 1, Nat.sub_lt code.ht Nat.one_pos⟩, hEq⟩
    · obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp himg
      exact ⟨j, hj_eq.symm⟩
  obtain ⟨k, hk⟩ := hex
  rw [hk, ← expectedTimeObjective_indicator_lt code.schedule k]
  apply expectedTimeObjective_mono code
  intro j
  split_ifs with hj hinfo
  · exact le_rfl
  · exfalso
    have hle : codewordStoppingTime code γ infoAt m ≤ code.schedule j :=
      codewordStoppingTime_le_schedule_of_le code γ infoAt m j (not_lt.mp hinfo)
    have hlt : code.schedule j < code.schedule k := code.schedule_strictMono hj
    omega
  · norm_num
  · exact le_rfl

/-- Pointwise tail-sum upper bound for the decoder stopping time $\tau^*$:
$\tau^* \le n_1 + \sum_{j=1}^{t-1} (n_{j+1} - n_j)
\mathbf{1}_{\{\imath(X_m^{n_j}, Y^{n_j}) < \gamma\}}$. -/
theorem decoderStoppingTime_le_expectedTimeObjective_indicator {t : ℕ}
    (code : SparseVLSFCode t) (γ : ℝ) (infoAt : Fin code.M → Fin t → ℝ) (m : Fin code.M) :
    (decoderStoppingTime code γ infoAt : ℝ) ≤
      expectedTimeObjective t code.schedule (fun j => if infoAt m j < γ then 1 else 0) :=
  (Nat.cast_le.mpr (decoderStoppingTime_le_codewordStoppingTime code γ infoAt m)).trans
    (codewordStoppingTime_le_expectedTimeObjective_indicator code γ infoAt m)

private theorem measurable_codewordStoppingTime {t M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (code : SparseVLSFCode t) (γ : ℝ) (infoAt : Ω → Fin M → Fin t → ℝ) (m : Fin M)
    (hmeas : ∀ j : Fin t, Measurable (fun ω => infoAt ω m j)) :
    Measurable (fun ω => (codewordStoppingTime code γ (infoAt ω) m : ℝ)) := by
  classical
  let mask : Ω → Fin t → Bool := fun ω j => if γ ≤ infoAt ω m j then true else false
  let evalMask : (Fin t → Bool) → ℝ := fun b =>
    (((insert (finalBlocklength code)
      ((Finset.univ.filter (fun j : Fin t => b j = true)).image code.schedule)).min'
        (Finset.insert_nonempty _ _) : ℕ) : ℝ)
  have hEq : (fun ω => (codewordStoppingTime code γ (infoAt ω) m : ℝ)) = evalMask ∘ mask := by
    funext ω
    dsimp [evalMask, mask, codewordStoppingTime, codewordCandidateTimes]
    congr 3
    ext j
    simp [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
  rw [hEq]
  refine (measurable_of_countable evalMask).comp (measurable_pi_iff.mpr fun j => ?_)
  exact Measurable.ite (measurableSet_Ici.preimage (hmeas j)) measurable_const measurable_const

private theorem measurable_decoderStoppingTime {t : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (code : SparseVLSFCode t) (γ : ℝ) (infoAt : Ω → Fin code.M → Fin t → ℝ)
    (hmeas : ∀ (m : Fin code.M) (j : Fin t), Measurable (fun ω => infoAt ω m j)) :
    Measurable (fun ω => (decoderStoppingTime code γ (infoAt ω) : ℝ)) := by
  classical
  let mask : Ω → Fin code.M → Fin t → Bool :=
    fun ω m j => if γ ≤ infoAt ω m j then true else false
  let evalCw : (Fin t → Bool) → ℕ := fun b =>
    (insert (finalBlocklength code)
      ((Finset.univ.filter (fun j : Fin t => b j = true)).image code.schedule)).min'
      (Finset.insert_nonempty _ _)
  let evalMask : (Fin code.M → Fin t → Bool) → ℝ := fun b =>
    ((((Finset.univ : Finset (Fin code.M)).image (fun m => evalCw (b m))).min'
      (Finset.Nonempty.image ⟨⟨0, code.hM⟩, Finset.mem_univ _⟩ _) : ℕ) : ℝ)
  have hcw : ∀ ω : Ω,
      codewordStoppingTime code γ (infoAt ω) = fun m => evalCw (mask ω m) := by
    intro ω; funext m
    dsimp [evalCw, mask, codewordStoppingTime, codewordCandidateTimes]
    congr 2
    ext j
    simp [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
  have hEq : (fun ω => (decoderStoppingTime code γ (infoAt ω) : ℝ)) = evalMask ∘ mask := by
    funext ω
    simp [evalMask, decoderStoppingTime, hcw ω]
  rw [hEq]
  refine (measurable_of_countable evalMask).comp (measurable_pi_iff.mpr fun m => ?_)
  refine measurable_pi_iff.mpr fun j => ?_
  exact Measurable.ite (measurableSet_Ici.preimage (hmeas m j)) measurable_const measurable_const

private theorem integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω => f a ω + ∑ i ∈ s, f i ω := funext fun _ => Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun ω => ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_fun s fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun ω => ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω => f a ω + ∑ i ∈ s, f i ω := funext fun _ => Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

/-- The Bochner expectation of the indicator tail-sum objective under any probability measure $\mu$
equals `expectedTimeObjective` evaluated at the missed-threshold probabilities
$\mu.real \{\omega \mid S_j(\omega) < \gamma\}$. -/
theorem integral_expectedTimeObjective_indicator {t : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : Fin t → ℕ) (γ : ℝ)
    (S : Fin t → Ω → ℝ) (hmeas : ∀ j : Fin t, Measurable (S j)) :
    (∫ ω, expectedTimeObjective t n (fun j => if S j ω < γ then 1 else 0) ∂μ) =
      expectedTimeObjective t n (fun j => μ.real {ω : Ω | S j ω < γ}) := by
  unfold expectedTimeObjective
  split_ifs with ht
  · have h_ind_eq : ∀ j : Fin t,
        (fun ω : Ω => if S j ω < γ then (1 : ℝ) else 0) =
          {ω : Ω | S j ω < γ}.indicator (fun _ => (1 : ℝ)) := by
      intro j; funext ω; simp [Set.indicator]
    have h_mset : ∀ j : Fin t, MeasurableSet {ω : Ω | S j ω < γ} :=
      fun j => measurableSet_Iio.preimage (hmeas j)
    have h_int : ∀ j : Fin (t - 1),
        Integrable (fun ω : Ω =>
          ((n ⟨j.1 + 1, by omega⟩ : ℝ) - (n ⟨j.1, by omega⟩ : ℝ)) *
            (if S ⟨j.1, by omega⟩ ω < γ then 1 else 0)) μ := by
      intro j
      apply Integrable.const_mul
      rw [h_ind_eq]
      exact (integrable_const (1 : ℝ)).indicator (h_mset ⟨j.1, by omega⟩)
    rw [integral_add (integrable_const _) (integrable_finset_sum_fun _ fun j _ => h_int j)]
    rw [integral_const, probReal_univ, one_smul, integral_finset_sum_fun _ fun j _ => h_int j]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, h_ind_eq ⟨j.1, by omega⟩,
      integral_indicator_const _ (h_mset ⟨j.1, by omega⟩), smul_eq_mul, mul_one]
  · simp

/-- Expected stopping time upper bound (Eq. (8a)/(9a)): for any probability space $(\Omega, \mu)$
and message $m \in \mathcal{M}$ (in particular the transmitted codeword $m = 1$),
$\mathbb{E}[\tau^*] \le \mathbb{E}[\tau_m] \le n_1 + \sum_{j=1}^{t-1} (n_{j+1} - n_j)
\mathbb{P}[\imath(X_m^{n_j}, Y^{n_j}) < \gamma]$. -/
theorem expected_decoderStoppingTime_le_expectedTimeObjective {t : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (code : SparseVLSFCode t) (γ : ℝ) (infoAt : Ω → Fin code.M → Fin t → ℝ)
    (m : Fin code.M)
    (hmeas : ∀ (m' : Fin code.M) (j : Fin t), Measurable (fun ω => infoAt ω m' j)) :
    (∫ ω, (decoderStoppingTime code γ (infoAt ω) : ℝ) ∂μ) ≤
      (∫ ω, (codewordStoppingTime code γ (infoAt ω) m : ℝ) ∂μ) ∧
    (∫ ω, (codewordStoppingTime code γ (infoAt ω) m : ℝ) ∂μ) ≤
      expectedTimeObjective t code.schedule (fun j => μ.real {ω : Ω | infoAt ω m j < γ}) := by
  have hint_dec : Integrable (fun ω => (decoderStoppingTime code γ (infoAt ω) : ℝ)) μ := by
    refine Integrable.of_bound
      (measurable_decoderStoppingTime code γ infoAt hmeas).aestronglyMeasurable
      (finalBlocklength code : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast decoderStoppingTime_le_finalBlocklength code γ (infoAt ω)
  have hint_cw : Integrable (fun ω => (codewordStoppingTime code γ (infoAt ω) m : ℝ)) μ := by
    refine Integrable.of_bound
      (measurable_codewordStoppingTime code γ infoAt m (hmeas m)).aestronglyMeasurable
      (finalBlocklength code : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast codewordStoppingTime_le_finalBlocklength code γ (infoAt ω) m
  have hint_obj : Integrable (fun ω => expectedTimeObjective t code.schedule
      (fun j => if infoAt ω m j < γ then 1 else 0)) μ := by
    have hEq : (fun ω => expectedTimeObjective t code.schedule
        (fun j => if infoAt ω m j < γ then 1 else 0)) =
        fun ω => (code.schedule ⟨0, code.ht⟩ : ℝ) +
          ∑ j : Fin (t - 1),
            ((code.schedule ⟨j.1 + 1, by omega⟩ : ℝ) - (code.schedule ⟨j.1, by omega⟩ : ℝ)) *
              (if infoAt ω m ⟨j.1, by omega⟩ < γ then 1 else 0) := by
      funext ω; simp [expectedTimeObjective, code.ht]
    rw [hEq]
    apply (integrable_const _).add
    apply integrable_finset_sum_fun
    intro j _
    apply Integrable.const_mul
    have h_ind : (fun ω : Ω => if infoAt ω m ⟨j.1, by omega⟩ < γ then (1 : ℝ) else 0) =
        {ω : Ω | infoAt ω m ⟨j.1, by omega⟩ < γ}.indicator (fun _ => (1 : ℝ)) := by
      funext ω; simp [Set.indicator]
    rw [h_ind]
    exact (integrable_const (1 : ℝ)).indicator
      (measurableSet_Iio.preimage (hmeas m ⟨j.1, by omega⟩))
  constructor
  · exact integral_mono hint_dec hint_cw fun ω =>
      Nat.cast_le.mpr (decoderStoppingTime_le_codewordStoppingTime code γ (infoAt ω) m)
  · rw [← integral_expectedTimeObjective_indicator μ code.schedule γ
      (fun j ω => infoAt ω m j) (hmeas m)]
    exact integral_mono hint_cw hint_obj fun ω =>
      codewordStoppingTime_le_expectedTimeObjective_indicator code γ (infoAt ω) m

/-- Literature decoding error probability upper bound (Eq. (8b), `con:decoding_error_literature`):
$\mathbb{P}[\imath(X_1^{n_t}, Y^{n_t}) < \gamma] + (M - 1)e^{-\gamma}$. -/
def LiteratureErrorBound (M : ℕ) (γ : ℝ) (missedDetProb : ℝ) : ℝ :=
  missedDetProb + ((M : ℝ) - 1) * Real.exp (-γ)

/-- Feasibility predicate for the literature optimization problem P. (8) (Eq. (8b)). -/
def IsLiteratureFeasible (M : ℕ) (ε γ : ℝ) (missedDetProb : ℝ) : Prop :=
  LiteratureErrorBound M γ missedDetProb ≤ ε

/-- Refined two-stage decoding error probability upper bound (Eq. (9b), `con:decoding_error`):
$(M - 1)e^{-\gamma} + \epsilon^*_{fb}(n_t, M)$. -/
def RefinedErrorBound (M : ℕ) (γ : ℝ) (epsFB : ℝ) : ℝ :=
  ((M : ℝ) - 1) * Real.exp (-γ) + epsFB

/-- Feasibility predicate for the refined two-stage optimization problem P. (9) (Eq. (9b)). -/
def IsRefinedFeasible (M : ℕ) (ε γ : ℝ) (epsFB : ℝ) : Prop :=
  RefinedErrorBound M γ epsFB ≤ ε

/-- Measure-theoretic literature error bound on $(\Omega, \mu)$ at the final decoding instant $n_t$
(Eq. (8b)): $\mu.real \{\omega \mid S_{n_t}(\omega) < \gamma\} + (M - 1)e^{-\gamma}$. -/
def measureLiteratureErrorBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℕ) (γ : ℝ) (finalInfo : Ω → ℝ) : ℝ :=
  LiteratureErrorBound M γ (μ.real {ω : Ω | finalInfo ω < γ})

/-- Measure-theoretic refined two-stage error bound on $(\Omega, \mu)$ with final-attempt fixed
blocklength ML error event $E_{\mathrm{fb}} \subseteq \Omega$ (Eq. (9b)):
$(M - 1)e^{-\gamma} + \mu.real E_{\mathrm{fb}}$. -/
def measureRefinedErrorBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℕ) (γ : ℝ) (finalErrorEvent : Set Ω) : ℝ :=
  RefinedErrorBound M γ (μ.real finalErrorEvent)

/-- Whenever $\epsilon^*_{fb}(n_t, M) \le \mathbb{P}[\imath(X_1^{n_t}, Y^{n_t}) < \gamma]$, the
refined error bound (Eq. (9b)) is at most the literature error bound (Eq. (8b)). -/
theorem RefinedErrorBound_le_LiteratureErrorBound (M : ℕ) (γ : ℝ)
    {epsFB missedDetProb : ℝ} (h : epsFB ≤ missedDetProb) :
    RefinedErrorBound M γ epsFB ≤ LiteratureErrorBound M γ missedDetProb := by
  unfold RefinedErrorBound LiteratureErrorBound; linarith

/-- Measure-theoretic error-bound domination: if the final-attempt ML decoding error event
$E_{\mathrm{fb}}$ is contained in the threshold missed-detection event
$\{\omega \mid \imath(X_1^{n_t}, Y^{n_t})(\omega) < \gamma\}$ on a finite measure space
$(\Omega, \mu)$, then `measureRefinedErrorBound` is at most `measureLiteratureErrorBound`. -/
theorem measureRefinedErrorBound_le_measureLiteratureErrorBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (M : ℕ) (γ : ℝ) (finalInfo : Ω → ℝ)
    (finalErrorEvent : Set Ω) (hsub : finalErrorEvent ⊆ {ω : Ω | finalInfo ω < γ}) :
    measureRefinedErrorBound μ M γ finalErrorEvent ≤
      measureLiteratureErrorBound μ M γ finalInfo :=
  RefinedErrorBound_le_LiteratureErrorBound M γ (measureReal_mono hsub)

/-- Strict error-bound reduction whenever
$\epsilon^*_{fb}(n_t, M) < \mathbb{P}[\imath(X_1^{n_t}, Y^{n_t}) < \gamma]$. -/
theorem RefinedErrorBound_lt_LiteratureErrorBound (M : ℕ) (γ : ℝ)
    {epsFB missedDetProb : ℝ} (h : epsFB < missedDetProb) :
    RefinedErrorBound M γ epsFB < LiteratureErrorBound M γ missedDetProb := by
  unfold RefinedErrorBound LiteratureErrorBound; linarith

/-- Feasibility relaxation from P. (8) to P. (9): any $(\gamma, \mathcal{T})$ feasible for P. (8) is
feasible for P. (9) whenever $\epsilon^*_{fb}(n_t, M) \le \mathbb{P}[S_{n_t} < \gamma]$. -/
theorem IsLiteratureFeasible.to_isRefinedFeasible {M : ℕ} {ε γ epsFB missedDetProb : ℝ}
    (hFeas : IsLiteratureFeasible M ε γ missedDetProb) (hFB : epsFB ≤ missedDetProb) :
    IsRefinedFeasible M ε γ epsFB :=
  (RefinedErrorBound_le_LiteratureErrorBound M γ hFB).trans hFeas

/-- Minimal threshold $\gamma^*(M, \epsilon, p) = -\log\frac{\epsilon - p}{M - 1}$ solving the
tight false-alarm plus final-stage error constraint $(M - 1)e^{-\gamma} + p = \epsilon$. -/
def minFeasibleThreshold (M : ℕ) (ε residualError : ℝ) : ℝ :=
  -Real.log ((ε - residualError) / ((M : ℝ) - 1))

/-- At `minFeasibleThreshold M ε epsFB`, the refined error bound (Eq. (9b)) holds with exact
equality `RefinedErrorBound M (minFeasibleThreshold M ε epsFB) epsFB = ε`. -/
theorem RefinedErrorBound_minFeasibleThreshold {M : ℕ} (hM : 1 < M) {ε epsFB : ℝ}
    (hε : epsFB < ε) :
    RefinedErrorBound M (minFeasibleThreshold M ε epsFB) epsFB = ε := by
  have hM_pos : 0 < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  have hdiv_pos : 0 < (ε - epsFB) / ((M : ℝ) - 1) := div_pos (sub_pos.mpr hε) hM_pos
  unfold RefinedErrorBound minFeasibleThreshold
  rw [neg_neg, Real.exp_log hdiv_pos, mul_div_cancel₀ _ (ne_of_gt hM_pos)]
  ring

/-- `minFeasibleThreshold M ε epsFB` is feasible for the refined two-stage optimization problem
P. (9) whenever $\epsilon^*_{fb}(n_t, M) < \epsilon$ and $M > 1$. -/
theorem isRefinedFeasible_minFeasibleThreshold {M : ℕ} (hM : 1 < M) {ε epsFB : ℝ}
    (hε : epsFB < ε) :
    IsRefinedFeasible M ε (minFeasibleThreshold M ε epsFB) epsFB :=
  le_of_eq (RefinedErrorBound_minFeasibleThreshold hM hε)

/-- Any threshold $\gamma$ feasible for P. (8) must be at least
`minFeasibleThreshold M ε missedDetProb`. -/
theorem minFeasibleThreshold_le_of_isLiteratureFeasible {M : ℕ} (hM : 1 < M)
    {ε γ missedDetProb : ℝ} (hFeas : IsLiteratureFeasible M ε γ missedDetProb) :
    minFeasibleThreshold M ε missedDetProb ≤ γ := by
  have hM_pos : 0 < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  have hexp_le : Real.exp (-γ) ≤ (ε - missedDetProb) / ((M : ℝ) - 1) := by
    rw [le_div_iff₀ hM_pos]
    unfold IsLiteratureFeasible LiteratureErrorBound at hFeas
    linarith
  have hlog_le : -γ ≤ Real.log ((ε - missedDetProb) / ((M : ℝ) - 1)) := by
    calc -γ = Real.log (Real.exp (-γ)) := (Real.log_exp (-γ)).symm
      _ ≤ Real.log ((ε - missedDetProb) / ((M : ℝ) - 1)) :=
        Real.log_le_log (Real.exp_pos (-γ)) hexp_le
  unfold minFeasibleThreshold
  exact neg_le.mp hlog_le

/-- Strict threshold reduction of P. (9) relative to P. (8) when
$\epsilon^*_{fb}(n_t, M) < \mathbb{P}[\imath(X_1^{n_t}, Y^{n_t}) < \gamma] < \epsilon$. -/
theorem minFeasibleThreshold_lt_of_lt {M : ℕ} (hM : 1 < M)
    {ε epsFB missedDetProb : ℝ} (hFB : epsFB < missedDetProb) (hε : missedDetProb < ε) :
    minFeasibleThreshold M ε epsFB < minFeasibleThreshold M ε missedDetProb := by
  have hM_pos : 0 < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  have hdiv_pos : 0 < (ε - missedDetProb) / ((M : ℝ) - 1) := div_pos (sub_pos.mpr hε) hM_pos
  have hdiv_lt : (ε - missedDetProb) / ((M : ℝ) - 1) < (ε - epsFB) / ((M : ℝ) - 1) :=
    div_lt_div_of_pos_right (by linarith) hM_pos
  unfold minFeasibleThreshold
  exact neg_lt_neg (Real.log_lt_log hdiv_pos hdiv_lt)

/-- Lowering the threshold from $\gamma_{\mathrm{lit}}$ to $\gamma_{\mathrm{ref}} \le
\gamma_{\mathrm{lit}}$ reduces `expectedTimeObjective` and increases `achievableRate`. -/
theorem achievableRate_ge_of_threshold_le {t : ℕ} (code : SparseVLSFCode t)
    (cdf : Fin t → ℝ → ℝ) (hcdf_mono : ∀ j : Fin t, Monotone (cdf j))
    (hcdf_nonneg : ∀ (j : Fin t) (γ : ℝ), 0 ≤ cdf j γ)
    {γ_ref γ_lit : ℝ} (hγ : γ_ref ≤ γ_lit) :
    expectedTimeObjective t code.schedule (fun j => cdf j γ_ref) ≤
      expectedTimeObjective t code.schedule (fun j => cdf j γ_lit) ∧
    achievableRate code.M (expectedTimeObjective t code.schedule (fun j => cdf j γ_lit)) ≤
      achievableRate code.M (expectedTimeObjective t code.schedule (fun j => cdf j γ_ref)) := by
  have hobj_le : expectedTimeObjective t code.schedule (fun j => cdf j γ_ref) ≤
      expectedTimeObjective t code.schedule (fun j => cdf j γ_lit) :=
    expectedTimeObjective_mono code fun j => hcdf_mono j hγ
  have hobj_pos : 0 < expectedTimeObjective t code.schedule (fun j => cdf j γ_ref) := by
    have hfirst_pos : 0 < (code.schedule ⟨0, code.ht⟩ : ℝ) := by
      exact_mod_cast code.schedule_pos ⟨0, code.ht⟩
    have hfirst_le : (code.schedule ⟨0, code.ht⟩ : ℝ) ≤
        expectedTimeObjective t code.schedule (fun j => cdf j γ_ref) := by
      rw [← expectedTimeObjective_eq_first_of_cdf_zero code.ht code.schedule (fun _ => 0)
        (fun _ => rfl)]
      exact expectedTimeObjective_mono code fun j => hcdf_nonneg j γ_ref
    exact lt_of_lt_of_le hfirst_pos hfirst_le
  exact ⟨hobj_le, achievableRate_anti_expectedStoppingTime code.hM hobj_pos hobj_le⟩

/-- Concrete non-degenerate instantiation of `SparseVLSFCode 3` matching the Section IV-A
benchmark configuration (`4_numerical_results.tex`, line 9): $t = 3$ decoding attempts,
$30$-bit message set ($M = 2^{30}$), target error probability $\epsilon = 10^{-3}$, and strictly
increasing decoding schedule $\mathcal{T} = \{n_1, n_2, n_3\} = \{50, 60, 70\}$. -/
def sectionIVBenchmarkCode : SparseVLSFCode 3 where
  schedule := ![50, 60, 70]
  ht := by decide
  schedule_pos := by decide
  schedule_strictMono := by decide
  M := 2 ^ 30
  hM := by decide
  ε := 1e-3
  hε := by norm_num

/-- The final blocklength $n_3$ of `sectionIVBenchmarkCode` is $70$. -/
theorem finalBlocklength_sectionIVBenchmarkCode :
    finalBlocklength sectionIVBenchmarkCode = 70 := by
  rfl

/-! ### 4. Cumulative Information Density Process (Eq. (10)) -/

/-- Cumulative information density $S_n \triangleq \sum_{i=1}^n Z_i$ of the transmitted codeword
after $n$ channel uses (Eq. (10)). -/
def cumulativeInfoDensity {Ω : Type*} (n : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, Z i ω

@[simp]
theorem cumulativeInfoDensity_zero {Ω : Type*} (Z : ℕ → Ω → ℝ) (ω : Ω) :
    cumulativeInfoDensity 0 Z ω = 0 := by
  simp [cumulativeInfoDensity]

/-- Recursive step $S_{n+1} = S_n + Z_{n+1}$ for the cumulative information density (Eq. (10)). -/
theorem cumulativeInfoDensity_succ {Ω : Type*} (n : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    cumulativeInfoDensity (n + 1) Z ω = cumulativeInfoDensity n Z ω + Z n ω := by
  simp [cumulativeInfoDensity, Finset.sum_range_succ]

@[simp]
theorem cumulativeInfoDensity_one {Ω : Type*} (Z : ℕ → Ω → ℝ) (ω : Ω) :
    cumulativeInfoDensity 1 Z ω = Z 0 ω := by
  simp [cumulativeInfoDensity]

/-- The cumulative information density $S_n$ (Eq. (10)) coincides with `blockInfoDensity` (Eq. (3))
when $Z_i(\omega) = \imath(X_{1,i}(\omega), Y_i(\omega))$. -/
theorem cumulativeInfoDensity_eq_blockInfoDensity {α β Ω : Type*} (n : ℕ)
    (ι_single : α → β → ℝ) (X : ℕ → Ω → α) (Y : ℕ → Ω → β) (ω : Ω) :
    cumulativeInfoDensity n (fun i ω' => ι_single (X i ω') (Y i ω')) ω =
      blockInfoDensity n ι_single (fun i : Fin n => X i.1 ω) (fun i : Fin n => Y i.1 ω) :=
  (Fin.sum_univ_eq_sum_range (fun i => ι_single (X i ω) (Y i ω)) n).symm

end Papers.arxiv_2604_16049

end
