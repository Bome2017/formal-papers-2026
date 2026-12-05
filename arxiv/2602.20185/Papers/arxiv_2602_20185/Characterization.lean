module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Grieshop, "On the Failure of
   Step-Response Tests to Certify Admissibility of Spectral Averaging Operators",
   arXiv:2602.20185 (v1), https://arxiv.org/abs/2602.20185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20185.Defs

/-!
# Characterization of Admissibility and Certified Worst-Case Violation Bounds (`arXiv:2602.20185v1`)

This module proves the necessary and sufficient characterization of unit-interval admissibility for
periodic convolution operators (and general row-sum-one matrices), establishes the constructive
binary witness identities, and derives the certified worst-case violation bounds and exact minimax
excursion identities in terms of negative kernel mass.

## Main declarations

* `Papers.arxiv_2602_20185.mulVecLin_isAdmissible_iff_mem_rowStochastic`: a general square matrix
  operator on $\mathbb{R}^\iota$ is admissible on $[0, 1]^\iota$ if and only if the matrix is
  row-stochastic (`Matrix.rowStochastic`).
* `Papers.arxiv_2602_20185.convOp_preservesUnitInterval_iff_nonneg`,
  `Papers.arxiv_2602_20185.convOp_isAdmissible_iff`,
  `Papers.arxiv_2602_20185.convOp_isAdmissible_iff_circulant_mem_rowStochastic`,
  `Papers.arxiv_2602_20185.circulant_entry_nonneg_iff`,
  `Papers.arxiv_2602_20185.convOp_isAdmissible_iff_circulant_nonneg`,
  `Papers.arxiv_2602_20185.convOp_isAdmissible_iff_kernelMin_nonneg`,
  `Papers.arxiv_2602_20185.convOp_preservesUnitInterval_iff_forall_binary`,
  `Papers.arxiv_2602_20185.convOp_isAdmissible_iff_forall_subset_sum_mem_Icc`:
  admissibility of periodic convolution is equivalent to pointwise kernel nonnegativity under unit
  mass, entrywise nonnegativity of `Matrix.circulant h`, `Matrix.circulant h ∈ Matrix.rowStochastic
  ℝ (ZMod N)`, binary-signal unit-interval preservation, and subset sums lying in $[0, 1]$.
* `Papers.arxiv_2602_20185.posMass_add_negMass`,
  `Papers.arxiv_2602_20185.posMass_eq_one_sub_negMass`,
  `Papers.arxiv_2602_20185.convOp_negWitness_apply_self`,
  `Papers.arxiv_2602_20185.convOp_posWitness_apply_self`: signed mass decomposition and exact
  attainment at row `r` by `negWitness h r` and `posWitness h r`.
* `Papers.arxiv_2602_20185.certified_violation_of_negMass_lt_zero`: constructive binary witnesses
  forcing output $\le S_-(h) < 0$ and $\ge 1 + |S_-(h)| > 1$ whenever $S_-(h) < 0$.
* `Papers.arxiv_2602_20185.max_neg_negMass_posMass_sub_one`,
  `Papers.arxiv_2602_20185.signalMin_convOp_negWitness`,
  `Papers.arxiv_2602_20185.signalMax_convOp_posWitness`,
  `Papers.arxiv_2602_20185.excursion_convOp_le_worstLB`,
  `Papers.arxiv_2602_20185.excursion_convOp_negWitness`,
  `Papers.arxiv_2602_20185.excursion_convOp_posWitness`: `worstLB h` is the exact worst-case
  excursion outside $[0, 1]$ over $[0, 1]^N$ and $\{0, 1\}^N$, attained on `signalMin` and
  `signalMax` by `negWitness h r` and `posWitness h r`.
* `Papers.arxiv_2602_20185.convOp_halfStepLower_apply_zero`,
  `Papers.arxiv_2602_20185.IsAdmissible.stepOut_eq_zero`: step block-sum representation and
  necessity of zero step overshoot for admissible operators.
* `Papers.arxiv_2602_20185.characterization_nonvacuity_witness`: explicit `ZMod 4` witness
  inhabiting both admissible kernels and negative-mass inadmissible kernels.

## Source correspondence

* `Paper_1_StepResponse.tex`, `\label{sec:scope}` (L185–189) & `\label{sec:characterization}`
  (L261–265): `mulVecLin_preservesUnitInterval_iff_nonneg`,
  `mulVecLin_isAdmissible_iff_mem_rowStochastic`.
* `Paper_1_StepResponse.tex`, `\label{thm:main}` (L240–300) & `\label{app:proof-main}`
  (L1513–1603): `convOp_preservesUnitInterval_iff_nonneg`, `convOp_isAdmissible_iff`,
  `convOp_isAdmissible_iff_circulant_mem_rowStochastic`, `circulant_entry_nonneg_iff`,
  `convOp_isAdmissible_iff_circulant_nonneg`.
* `Paper_1_StepResponse.tex`, `\label{cor:violation}` (L303–318), `\label{sec:complete-cert}`
  (L1230–1265), & `\label{app:violation-bound}` (L1612–1632):
  `certified_violation_of_negMass_lt_zero`, `convOp_isAdmissible_iff_kernelMin_nonneg`,
  `signalMin_convOp_negWitness`, `signalMax_convOp_posWitness`, `excursion_convOp_negWitness`,
  `excursion_convOp_posWitness`.
* `Paper_1_StepResponse.tex`, `\label{sec:mechanism}` (L644–646), `\label{sec:why-step-fails}`
  (L868–909), & `\label{sec:ops-diag}` (L1010–1015): `convOp_indicator_apply_zero`,
  `convOp_preservesUnitInterval_iff_forall_binary`,
  `convOp_isAdmissible_iff_forall_subset_sum_mem_Icc`, `convOp_halfStepLower_apply_zero`,
  `IsAdmissible.stepOut_eq_zero`, `max_neg_negMass_posMass_sub_one`.

## Formalization notes

* `Paper_1_StepResponse.tex`, `\label{cor:violation}` (L310–315) and `\label{cor:nyquist}`
  (L483–492): the displayed equations quantify a single $x \in \{0, 1\}^N$ simultaneously
  satisfying $\min_n (T_h x)[n] \le S_-$ and $\max_n (T_h x)[n] \ge 1 - S_-$, whereas L316–317,
  L470–480, and Appendix Corollary A.1 (L1614–1627) use the two separate witnesses
  $x_{\mathrm{neg}}$ and $x_{\mathrm{pos}}$. Both `certified_violation_of_negMass_lt_zero` and the
  counterexample in `NyquistBlindSpot.lean` (see `## Formalization Notes` in
  `Papers/arxiv_2602_20185/README.md`) capture the intended two-witness theorem.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2602_20185

/-! ### General Row-Stochastic Matrix Characterization -/

section GeneralMatrix

/-- Constant preservation of `M.mulVecLin` is equivalent to `M *ᵥ 1 = 1`. -/
theorem mulVecLin_preservesConstants_iff {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    PreservesConstants M.mulVecLin ↔ M *ᵥ 1 = 1 := by
  simp

/-- Under the row-sum condition `M *ᵥ 1 = 1`, `M.mulVecLin` maps $[0, 1]^\iota$ into
$[0, 1]^\iota$ if and only if every entry of `M` is nonnegative. -/
theorem mulVecLin_preservesUnitInterval_iff_nonneg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hrow : M *ᵥ 1 = 1) :
    PreservesUnitInterval M.mulVecLin ↔ ∀ i j : ι, 0 ≤ M i j := by
  rw [preservesUnitInterval_def]
  have hsum : ∀ i : ι, ∑ j : ι, M i j = 1 := by
    intro i
    simpa [Matrix.mulVec, dotProduct] using congr_fun hrow i
  constructor
  · intro hpres i j
    by_contra hlt
    push Not at hlt
    classical
    let w : ι → ℝ := fun k ↦ if M i k < 0 then 1 else 0
    have hw : w ∈ Set.Icc (0 : ι → ℝ) 1 := by
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> by_cases hk : M i k < 0 <;> simp [w, hk]
    have hMw : 0 ≤ M.mulVecLin w i := (hpres hw).1 i
    have heval : M.mulVecLin w i = ∑ k : ι with M i k < 0, M i k := by
      simp [Matrix.mulVec, dotProduct, w, Finset.sum_filter]
    have hneg : ∑ k : ι with M i k < 0, M i k < 0 := by
      refine Finset.sum_neg (fun k hk ↦ (Finset.mem_filter.mp hk).2) ⟨j, ?_⟩
      simp [hlt]
    linarith
  · intro hnonneg x hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Pi.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnonneg i j) (hx.1 j)
    · simp only [Pi.one_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      calc
        ∑ j : ι, M i j * x j ≤ ∑ j : ι, M i j * 1 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx.2 j) (hnonneg i j)
        _ = 1 := by simpa using hsum i

/-- A matrix linear operator `M.mulVecLin` on $\mathbb{R}^\iota$ is admissible on $[0, 1]^\iota$
if and only if `M` is row-stochastic (`M ∈ Matrix.rowStochastic ℝ ι`). -/
theorem mulVecLin_isAdmissible_iff_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    IsAdmissible M.mulVecLin ↔ M ∈ Matrix.rowStochastic ℝ ι := by
  rw [isAdmissible_iff, mulVecLin_preservesConstants_iff, Matrix.mem_rowStochastic]
  constructor
  · rintro ⟨hrow, hpres⟩
    exact ⟨(mulVecLin_preservesUnitInterval_iff_nonneg hrow).mp hpres, hrow⟩
  · rintro ⟨hnonneg, hrow⟩
    exact ⟨hrow, (mulVecLin_preservesUnitInterval_iff_nonneg hrow).mpr hnonneg⟩

end GeneralMatrix

/-! ### Signed Kernel Mass Decomposition and Constructive Row Witnesses -/

section SignedMass

variable {N : ℕ} [NeZero N]

theorem negMass_nonpos (h : ZMod N → ℝ) : negMass h ≤ 0 := by
  rw [negMass_def]
  exact Finset.sum_nonpos fun m hm ↦ (Finset.mem_filter.mp hm).2.le

theorem posMass_nonneg (h : ZMod N → ℝ) : 0 ≤ posMass h := by
  rw [posMass_def]
  exact Finset.sum_nonneg fun m hm ↦ (Finset.mem_filter.mp hm).2.le

@[simp]
theorem worstLB_eq_neg_negMass (h : ZMod N → ℝ) : worstLB h = -negMass h := by
  rw [worstLB_def, abs_of_nonpos (negMass_nonpos h)]

theorem worstLB_nonneg (h : ZMod N → ℝ) : 0 ≤ worstLB h := by
  rw [worstLB_def]
  exact abs_nonneg _

@[simp]
theorem negMass_eq_zero_iff {h : ZMod N → ℝ} :
    negMass h = 0 ↔ ∀ m : ZMod N, 0 ≤ h m := by
  rw [negMass_def]
  constructor
  · intro hzero m
    by_contra hlt
    push Not at hlt
    have hneg : ∑ k : ZMod N with h k < 0, h k < 0 :=
      Finset.sum_neg (fun k hk ↦ (Finset.mem_filter.mp hk).2) ⟨m, by simp [hlt]⟩
    linarith
  · intro hnonneg
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    exact absurd (Finset.mem_filter.mp hm).2 (not_lt.mpr (hnonneg m))

@[simp]
theorem negMass_lt_zero_iff {h : ZMod N → ℝ} :
    negMass h < 0 ↔ ∃ m : ZMod N, h m < 0 := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    exact absurd (negMass_eq_zero_iff.mpr hno) (ne_of_lt hlt)
  · rintro ⟨m, hm⟩
    rw [negMass_def]
    exact Finset.sum_neg (fun k hk ↦ (Finset.mem_filter.mp hk).2) ⟨m, by simp [hm]⟩

theorem worstLB_eq_zero_iff {h : ZMod N → ℝ} :
    worstLB h = 0 ↔ ∀ m : ZMod N, 0 ≤ h m := by
  rw [worstLB_eq_neg_negMass, neg_eq_zero, negMass_eq_zero_iff]

theorem worstLB_pos_iff {h : ZMod N → ℝ} :
    0 < worstLB h ↔ ∃ m : ZMod N, h m < 0 := by
  rw [worstLB_eq_neg_negMass, neg_pos, negMass_lt_zero_iff]

@[simp]
theorem kernelMin_nonneg_iff {h : ZMod N → ℝ} :
    0 ≤ kernelMin h ↔ ∀ m : ZMod N, 0 ≤ h m := by
  rw [kernelMin_def, le_signalMin_iff]

@[simp]
theorem kernelMin_lt_zero_iff {h : ZMod N → ℝ} :
    kernelMin h < 0 ↔ ∃ m : ZMod N, h m < 0 := by
  rw [kernelMin_def, signalMin_lt_iff]

/-- Exact signed-mass decomposition $S_+(h) + S_-(h) = \sum_{m \in \mathbb{Z}_N} h(m)$. -/
theorem posMass_add_negMass (h : ZMod N → ℝ) :
    posMass h + negMass h = ∑ m : ZMod N, h m := by
  rw [posMass_def, negMass_def]
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun m ↦ 0 < h m) h).symm
  rw [hsplit]
  congr 1
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, not_lt.mpr (Finset.mem_filter.mp hm).2.le⟩
  · have hle : h m ≤ 0 := not_lt.mp (Finset.mem_filter.mp hm).2
    have hge : 0 ≤ h m := not_lt.mp fun hlt ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩)
    exact le_antisymm hle hge

/-- Under unit mass $\sum_m h(m) = 1$, $S_+(h) = 1 - S_-(h)$. -/
theorem posMass_eq_one_sub_negMass {h : ZMod N → ℝ} (hsum : ∑ m : ZMod N, h m = 1) :
    posMass h = 1 - negMass h := by
  linarith [posMass_add_negMass h]

/-- Under unit mass $\sum_m h(m) = 1$, $S_+(h) = 1 + \mathrm{LB}(h)$. -/
theorem posMass_eq_one_add_worstLB {h : ZMod N → ℝ} (hsum : ∑ m : ZMod N, h m = 1) :
    posMass h = 1 + worstLB h := by
  rw [worstLB_eq_neg_negMass, ← sub_eq_add_neg, posMass_eq_one_sub_negMass hsum]

/-- Applying `convOp h` to the row-`r` negative-support witness `negWitness h r` evaluates at
coordinate `r` to $S_-(h)$. -/
theorem convOp_negWitness_apply_self (h : ZMod N → ℝ) (r : ZMod N) :
    convOp h (negWitness h r) r = negMass h := by
  rw [convOp_apply, negMass_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : h m < 0 <;> simp [hm]

/-- Applying `convOp h` to the row-`r` positive-support witness `posWitness h r` evaluates at
coordinate `r` to $S_+(h)$. -/
theorem convOp_posWitness_apply_self (h : ZMod N → ℝ) (r : ZMod N) :
    convOp h (posWitness h r) r = posMass h := by
  rw [convOp_apply, posMass_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : 0 < h m <;> simp [hm]

theorem convOp_posWitness_apply_self_of_sum_eq_one {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) (r : ZMod N) :
    convOp h (posWitness h r) r = 1 - negMass h := by
  rw [convOp_posWitness_apply_self, posMass_eq_one_sub_negMass hsum]

end SignedMass

/-! ### Characterization of Admissibility for Periodic Convolution -/

section MainCharacterization

/-- Every entry of `Matrix.circulant h` is nonnegative if and only if the kernel `h` is
entrywise nonnegative. -/
theorem circulant_entry_nonneg_iff {N : ℕ} (h : ZMod N → ℝ) :
    (∀ i j : ZMod N, 0 ≤ Matrix.circulant h i j) ↔ ∀ m : ZMod N, 0 ≤ h m := by
  constructor
  · intro hnonneg m
    simpa [Matrix.circulant_apply] using hnonneg m 0
  · intro hnonneg i j
    simpa [Matrix.circulant_apply] using hnonneg (i - j)

variable {N : ℕ} [NeZero N]

/-- Under the row-sum condition $\sum_m h(m) = 1$, the periodic convolution operator `convOp h`
preserves $[0, 1]^N$ if and only if its kernel is entrywise nonnegative ($h(m) \ge 0$ for all
$m \in \mathbb{Z}_N$). -/
theorem convOp_preservesUnitInterval_iff_nonneg {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) :
    PreservesUnitInterval (convOp h) ↔ ∀ m : ZMod N, 0 ≤ h m := by
  rw [preservesUnitInterval_def]
  constructor
  · intro hpres m
    by_contra hlt
    push Not at hlt
    have hneg : negMass h < 0 := negMass_lt_zero_iff.mpr ⟨m, hlt⟩
    have hw : negWitness h 0 ∈ Set.Icc (0 : ZMod N → ℝ) 1 :=
      (isBinarySignal_negWitness h 0).mem_Icc
    have h0 : 0 ≤ convOp h (negWitness h 0) 0 := (hpres hw).1 0
    rw [convOp_negWitness_apply_self] at h0
    linarith
  · intro hnonneg x hx
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · simp only [Pi.zero_apply, convOp_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnonneg m) (hx.1 (n - m))
    · simp only [Pi.one_apply, convOp_apply]
      calc
        ∑ m : ZMod N, h m * x (n - m) ≤ ∑ m : ZMod N, h m * 1 :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hx.2 (n - m)) (hnonneg m)
        _ = 1 := by simpa using hsum

/-- Admissibility characterization for periodic convolution: `convOp h` is admissible on
$[0, 1]^N$ if and only if $\sum_m h(m) = 1$ and $h(m) \ge 0$ for all $m \in \mathbb{Z}_N$. -/
theorem convOp_isAdmissible_iff (h : ZMod N → ℝ) :
    IsAdmissible (convOp h) ↔ (∑ m : ZMod N, h m = 1) ∧ ∀ m : ZMod N, 0 ≤ h m := by
  rw [isAdmissible_iff, preservesConstants_convOp_iff]
  exact and_congr_right fun hsum ↦ convOp_preservesUnitInterval_iff_nonneg hsum

/-- Equivalence of periodic convolution admissibility with row-stochasticity of the associated
circulant matrix `Matrix.circulant h`. -/
theorem convOp_isAdmissible_iff_circulant_mem_rowStochastic (h : ZMod N → ℝ) :
    IsAdmissible (convOp h) ↔ Matrix.circulant h ∈ Matrix.rowStochastic ℝ (ZMod N) := by
  rw [convOp_def]
  exact mulVecLin_isAdmissible_iff_mem_rowStochastic (Matrix.circulant h)

/-- Admissibility of periodic convolution is equivalent to unit kernel mass together with
entrywise nonnegativity of `Matrix.circulant h`. -/
theorem convOp_isAdmissible_iff_circulant_nonneg (h : ZMod N → ℝ) :
    IsAdmissible (convOp h) ↔
      (∑ m : ZMod N, h m = 1) ∧ ∀ i j : ZMod N, 0 ≤ Matrix.circulant h i j := by
  rw [convOp_isAdmissible_iff, circulant_entry_nonneg_iff]

/-- Complete minimum-coefficient certificate: under unit mass $\sum_m h(m) = 1$, `convOp h` is
admissible if and only if $\min_n h(n) \ge 0$. -/
theorem convOp_isAdmissible_iff_kernelMin_nonneg {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) :
    IsAdmissible (convOp h) ↔ 0 ≤ kernelMin h := by
  rw [convOp_isAdmissible_iff, kernelMin_nonneg_iff]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hsum, h'⟩⟩

/-- Negative-mass certificate: under unit mass $\sum_m h(m) = 1$, `convOp h` is admissible if and
only if $S_-(h) = 0$. -/
theorem convOp_isAdmissible_iff_negMass_eq_zero {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) :
    IsAdmissible (convOp h) ↔ negMass h = 0 := by
  rw [convOp_isAdmissible_iff, negMass_eq_zero_iff]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hsum, h'⟩⟩

/-- Under unit mass $\sum_m h(m) = 1$, `convOp h` preserves $[0, 1]^N$ if and only if it maps every
binary signal $x \in \{0, 1\}^N$ into $[0, 1]^N$. -/
theorem convOp_preservesUnitInterval_iff_forall_binary {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) :
    PreservesUnitInterval (convOp h) ↔
      ∀ x : ZMod N → ℝ, IsBinarySignal x → convOp h x ∈ Set.Icc (0 : ZMod N → ℝ) 1 := by
  constructor
  · intro hpres x hx
    rw [preservesUnitInterval_def] at hpres
    exact hpres hx.mem_Icc
  · intro hbin
    rw [convOp_preservesUnitInterval_iff_nonneg hsum]
    intro m
    by_contra hlt
    push Not at hlt
    have hneg : negMass h < 0 := negMass_lt_zero_iff.mpr ⟨m, hlt⟩
    have h0 : 0 ≤ convOp h (negWitness h 0) 0 :=
      (hbin (negWitness h 0) (isBinarySignal_negWitness h 0)).1 0
    rw [convOp_negWitness_apply_self] at h0
    linarith

/-- Admissibility of `convOp h` is equivalent to unit kernel mass together with every subset sum
$\sum_{m \in S} h(m)$ lying in $[0, 1]$. -/
theorem convOp_isAdmissible_iff_forall_subset_sum_mem_Icc (h : ZMod N → ℝ) :
    IsAdmissible (convOp h) ↔
      (∑ m : ZMod N, h m = 1) ∧ ∀ S : Finset (ZMod N), ∑ m ∈ S, h m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [convOp_isAdmissible_iff]
  constructor
  · rintro ⟨hsum, hnonneg⟩
    refine ⟨hsum, fun S ↦ ⟨Finset.sum_nonneg fun m _ ↦ hnonneg m, ?_⟩⟩
    calc
      ∑ m ∈ S, h m ≤ ∑ m : ZMod N, h m := Finset.sum_le_univ_sum_of_nonneg hnonneg
      _ = 1 := hsum
  · rintro ⟨hsum, hsub⟩
    refine ⟨hsum, fun m ↦ ?_⟩
    simpa using (hsub {m}).1

end MainCharacterization

/-! ### Certified Worst-Case Violation Bounds and Exact Minimax Excursion -/

section ViolationBounds

variable {N : ℕ} [NeZero N]

theorem signalMin_convOp_negWitness_le (h : ZMod N → ℝ) (r : ZMod N) :
    signalMin (convOp h (negWitness h r)) ≤ negMass h := by
  calc
    signalMin (convOp h (negWitness h r)) ≤ convOp h (negWitness h r) r :=
      signalMin_le (convOp h (negWitness h r)) r
    _ = negMass h := convOp_negWitness_apply_self h r

theorem one_sub_negMass_le_signalMax_convOp_posWitness {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) (r : ZMod N) :
    1 - negMass h ≤ signalMax (convOp h (posWitness h r)) := by
  calc
    1 - negMass h = convOp h (posWitness h r) r :=
      (convOp_posWitness_apply_self_of_sum_eq_one hsum r).symm
    _ ≤ signalMax (convOp h (posWitness h r)) :=
      le_signalMax (convOp h (posWitness h r)) r

/-- Certified worst-case violation from negative kernel mass: under unit mass $\sum_m h(m) = 1$,
if $S_-(h) < 0$, then there exist explicit binary inputs $x_{\mathrm{neg}}, x_{\mathrm{pos}} \in
\{0, 1\}^N$ forcing $(T_h x_{\mathrm{neg}})(0) = S_-(h) < 0$ (hence
$\min_n (T_h x_{\mathrm{neg}})(n) \le S_-(h)$) and
$(T_h x_{\mathrm{pos}})(0) = 1 - S_-(h) = 1 + |S_-(h)| > 1$ (hence
$\max_n (T_h x_{\mathrm{pos}})(n) \ge 1 + |S_-(h)|$). -/
theorem certified_violation_of_negMass_lt_zero {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) (hneg : negMass h < 0) :
    ∃ xneg xpos : ZMod N → ℝ,
      IsBinarySignal xneg ∧
      IsBinarySignal xpos ∧
      convOp h xneg 0 = negMass h ∧
      signalMin (convOp h xneg) ≤ negMass h ∧
      convOp h xpos 0 = 1 - negMass h ∧
      1 + worstLB h ≤ signalMax (convOp h xpos) ∧
      convOp h xneg 0 < 0 ∧
      1 < convOp h xpos 0 := by
  refine ⟨negWitness h 0, posWitness h 0, isBinarySignal_negWitness h 0,
    isBinarySignal_posWitness h 0, convOp_negWitness_apply_self h 0,
    signalMin_convOp_negWitness_le h 0, convOp_posWitness_apply_self_of_sum_eq_one hsum 0, ?_, ?_,
    ?_⟩
  · rw [worstLB_eq_neg_negMass, ← sub_eq_add_neg]
    exact one_sub_negMass_le_signalMax_convOp_posWitness hsum 0
  · rw [convOp_negWitness_apply_self]
    exact hneg
  · rw [convOp_posWitness_apply_self_of_sum_eq_one hsum 0]
    linarith

/-- Pointwise lower bound over the unit hypercube: for every $x \in [0, 1]^N$ and $n \in
\mathbb{Z}_N$, $(T_h x)(n) \ge S_-(h)$. -/
theorem negMass_le_convOp_of_mem_Icc {h x : ZMod N → ℝ}
    (hx : x ∈ Set.Icc (0 : ZMod N → ℝ) 1) (n : ZMod N) :
    negMass h ≤ convOp h x n := by
  rw [negMass_def, Finset.sum_filter, convOp_apply]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hm : h m < 0
  · simp only [hm, ↓reduceIte]
    have hx1 : x (n - m) ≤ 1 := hx.2 (n - m)
    nlinarith
  · simp only [hm, ↓reduceIte]
    exact mul_nonneg (not_lt.mp hm) (hx.1 (n - m))

/-- Pointwise upper bound over the unit hypercube: for every $x \in [0, 1]^N$ and $n \in
\mathbb{Z}_N$, $(T_h x)(n) \le S_+(h)$. -/
theorem convOp_le_posMass_of_mem_Icc {h x : ZMod N → ℝ}
    (hx : x ∈ Set.Icc (0 : ZMod N → ℝ) 1) (n : ZMod N) :
    convOp h x n ≤ posMass h := by
  rw [posMass_def, Finset.sum_filter, convOp_apply]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hm : 0 < h m
  · simp only [hm, ↓reduceIte]
    have hx1 : x (n - m) ≤ 1 := hx.2 (n - m)
    exact mul_le_of_le_one_right hm.le hx1
  · simp only [hm, ↓reduceIte]
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hm) (hx.1 (n - m))

/-- Under unit mass $\sum_m h(m) = 1$, both sides of the worst-case excursion formula
$\max\{-S_-(h), S_+(h) - 1\}$ coincide with `worstLB h`. -/
theorem max_neg_negMass_posMass_sub_one {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) :
    max (-negMass h) (posMass h - 1) = worstLB h := by
  have hsub : posMass h - 1 = -negMass h := by linarith [posMass_eq_one_sub_negMass hsum]
  rw [hsub, max_self, worstLB_eq_neg_negMass]

/-- Exact minimum attainment: the minimum grid value of `convOp h (negWitness h r)` equals
`negMass h`. -/
@[simp]
theorem signalMin_convOp_negWitness (h : ZMod N → ℝ) (r : ZMod N) :
    signalMin (convOp h (negWitness h r)) = negMass h := by
  apply le_antisymm (signalMin_convOp_negWitness_le h r)
  rw [le_signalMin_iff]
  exact fun n ↦ negMass_le_convOp_of_mem_Icc (isBinarySignal_negWitness h r).mem_Icc n

/-- Exact maximum attainment under unit mass: the maximum grid value of `convOp h (posWitness h r)`
equals `1 - negMass h`. -/
@[simp]
theorem signalMax_convOp_posWitness {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) (r : ZMod N) :
    signalMax (convOp h (posWitness h r)) = 1 - negMass h := by
  apply le_antisymm _ (one_sub_negMass_le_signalMax_convOp_posWitness hsum r)
  rw [← posMass_eq_one_sub_negMass hsum, signalMax_le_iff]
  exact fun n ↦ convOp_le_posMass_of_mem_Icc (isBinarySignal_posWitness h r).mem_Icc n

/-- Under unit mass $\sum_m h(m) = 1$, no input $x \in [0, 1]^N$ can exceed `worstLB h` in
excursion outside $[0, 1]$. -/
theorem excursion_convOp_le_worstLB {h x : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) (hx : x ∈ Set.Icc (0 : ZMod N → ℝ) 1) :
    excursion (convOp h x) ≤ worstLB h := by
  have hmin : negMass h ≤ signalMin (convOp h x) :=
    le_signalMin_iff.mpr fun n ↦ negMass_le_convOp_of_mem_Icc hx n
  have hmax : signalMax (convOp h x) ≤ 1 - negMass h := by
    rw [← posMass_eq_one_sub_negMass hsum, signalMax_le_iff]
    exact fun n ↦ convOp_le_posMass_of_mem_Icc hx n
  rw [excursion_def, worstLB_eq_neg_negMass, max_le_iff, max_le_iff]
  exact ⟨⟨neg_nonneg.mpr (negMass_nonpos h), neg_le_neg hmin⟩, by linarith⟩

/-- Every row-aligned negative witness `negWitness h r` attains the exact worst-case excursion
`worstLB h`. -/
@[simp]
theorem excursion_convOp_negWitness {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) (r : ZMod N) :
    excursion (convOp h (negWitness h r)) = worstLB h := by
  apply le_antisymm
  · exact excursion_convOp_le_worstLB hsum (isBinarySignal_negWitness h r).mem_Icc
  · rw [excursion_def, worstLB_eq_neg_negMass]
    exact le_trans (neg_le_neg (signalMin_convOp_negWitness_le h r))
      (le_trans (le_max_right 0 _) (le_max_left _ _))

/-- Every row-aligned positive witness `posWitness h r` attains the exact worst-case excursion
`worstLB h`. -/
@[simp]
theorem excursion_convOp_posWitness {h : ZMod N → ℝ}
    (hsum : ∑ m : ZMod N, h m = 1) (r : ZMod N) :
    excursion (convOp h (posWitness h r)) = worstLB h := by
  apply le_antisymm
  · exact excursion_convOp_le_worstLB hsum (isBinarySignal_posWitness h r).mem_Icc
  · rw [excursion_def, worstLB_eq_neg_negMass]
    have hle := one_sub_negMass_le_signalMax_convOp_posWitness hsum r
    exact le_trans (by linarith : -negMass h ≤ signalMax (convOp h (posWitness h r)) - 1)
      (le_max_right _ _)

end ViolationBounds

/-! ### Step-Test Block Sums and Necessary Sanity Check -/

section StepMechanism

variable {N : ℕ} [NeZero N]

/-- Evaluating `convOp h` at `0` on the indicator of a subset $I \subseteq \mathbb{Z}_N$ aggregates
the kernel coefficients over the reflected block $\{m \in \mathbb{Z}_N \mid -m \in I\}$. -/
theorem convOp_indicator_apply_zero (h : ZMod N → ℝ) (I : Finset (ZMod N)) :
    convOp h (fun m ↦ if m ∈ I then 1 else 0) 0 = ∑ m : ZMod N with -m ∈ I, h m := by
  rw [convOp_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : -m ∈ I <;> simp [hm]

/-- At coordinate `0`, applying `convOp h` to the midpoint step `halfStepLower N` measures the
contiguous half-domain sum $\sum_{m : (-m).\mathrm{val} < N / 2} h(m)$. -/
theorem convOp_halfStepLower_apply_zero (h : ZMod N → ℝ) :
    convOp h (halfStepLower N) 0 = ∑ m : ZMod N with (-m).val < N / 2, h m := by
  rw [convOp_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : (-m).val < N / 2 <;> simp [hm]

/-- Step testing is a necessary sanity check for admissibility: every admissible operator has
zero step overshoot (`stepOut T = 0`). -/
theorem IsAdmissible.stepOut_eq_zero {T : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)}
    (hT : IsAdmissible T) :
    stepOut T = 0 := by
  rw [stepOut_def, excursion_eq_zero_iff]
  have hpres := hT.preservesUnitInterval
  rw [preservesUnitInterval_def] at hpres
  exact hpres (isBinarySignal_halfStepUpper N).mem_Icc

/-- Every admissible operator also has zero overshoot on the complementary midpoint step
(`stepOutLower T = 0`). -/
theorem IsAdmissible.stepOutLower_eq_zero {T : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)}
    (hT : IsAdmissible T) :
    stepOutLower T = 0 := by
  rw [stepOutLower_eq_stepOut hT.preservesConstants, hT.stepOut_eq_zero]

end StepMechanism

/-! ### Non-Vacuity Witness -/

section Nonvacuity

/-- Unconditional joint-satisfiability witness on `ZMod 4` exhibiting both an admissible uniform
kernel and a unit-mass kernel with negative mass $S_-(h) = -1/4 < 0$ failing admissibility. -/
theorem characterization_nonvacuity_witness :
    IsAdmissible (convOp (fun _ : ZMod 4 ↦ (1 / 4 : ℝ))) ∧
      (let h : ZMod 4 → ℝ := fun m ↦ if m = 0 then 5 / 4 else -1 / 12
       (∑ m : ZMod 4, h m = 1) ∧
         negMass h = -1 / 4 ∧
         negMass h < 0 ∧
         ¬ IsAdmissible (convOp h)) := by
  refine ⟨?_, ?_⟩
  · rw [convOp_isAdmissible_iff]
    refine ⟨?_, fun _ ↦ by norm_num⟩
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
  · dsimp only
    have hsum : ∑ m : ZMod 4, (if m = (0 : ZMod 4) then (5 / 4 : ℝ) else -1 / 12) = 1 := by
      change ∑ m : Fin 4, (if m = 0 then (5 / 4 : ℝ) else -1 / 12) = 1
      rw [Fin.sum_univ_four]
      norm_num
    have hnegMass : negMass (fun m : ZMod 4 ↦ if m = 0 then (5 / 4 : ℝ) else -1 / 12) = -1 / 4 := by
      rw [negMass_def, Finset.sum_filter]
      change ∑ m : Fin 4, (if (if m = 0 then (5 / 4 : ℝ) else -1 / 12) < 0 then
        (if m = 0 then (5 / 4 : ℝ) else -1 / 12) else 0) = -1 / 4
      rw [Fin.sum_univ_four]
      norm_num
    refine ⟨hsum, hnegMass, by linarith, ?_⟩
    rw [convOp_isAdmissible_iff_negMass_eq_zero hsum]
    linarith

end Nonvacuity

end Papers.arxiv_2602_20185
