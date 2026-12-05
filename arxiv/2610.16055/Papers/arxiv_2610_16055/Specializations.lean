module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_16055.Policy

/-!
# Two-Experiment (`2E-RCUSUM`, `T2E-RCUSUM`) and Known-Law (`m`E-CUSUM) Specializations

This module formalizes Algorithms 1 and 2 (`\label{alg:2e-rcusum}`, `\label{alg:trunc-2e-rcusum}`)
and Remark 1 (Section 3.3, `main.tex:970–972`) from Section 3 of Lubenia and Banerjee
(`arXiv:2610.16055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».twoERCUSUMParams`, `Papers.«arxiv-2610.16055».twoERCUSUMPolicy` —
  two-experiment `2E-RCUSUM` specialization (`\label{alg:2e-rcusum}`).
* `Papers.«arxiv-2610.16055».truncTwoERCUSUMStopTime`,
  `Papers.«arxiv-2610.16055».truncTwoERCUSUMPolicy` — truncated two-experiment `T2E-RCUSUM`
  specialization (`\label{alg:trunc-2e-rcusum}`) with `τ_{T2RC} ≤ τ_{2RC}`.
* `Papers.«arxiv-2610.16055».mecusumPolicy`,
  `Papers.«arxiv-2610.16055».mercPolicy_eq_mecusum_of_lfl_eq` — Remark 1 specialization to
  known-law `m`E-CUSUM when `G = M.Gbar`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Specializations: 2E-RCUSUM, Truncated 2E-RCUSUM, and Known-Law `m`E-CUSUM (Remark 1) -/

section Specializations

/-- Parameter bundle `(A, a_X, a_Y, N_0, N_X, μ)` for the two-experiment `2E-RCUSUM` algorithm
(`\label{alg:2e-rcusum}`), packaged into `MERCUSUMParams 2` with experiment `0 = X` and `1 = Y`. -/
def twoERCUSUMParams (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY)
    (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) : MERCUSUMParams 2 where
  A := A
  hA := hA
  a := ![aX, aY]
  ha := fun i ↦ by fin_cases i <;> simp [haX, haY]
  N := ![N0, NX]
  hN := fun j ↦ by fin_cases j <;> simp [hN0, hNX]
  μ := μ
  hμ := hμ

theorem twoERCUSUMParams_def (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A) (haX : 0 < aX)
    (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) :
    twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ =
      { A := A, hA := hA, a := ![aX, aY], ha := fun i ↦ by fin_cases i <;> simp [haX, haY],
        N := ![N0, NX], hN := fun j ↦ by fin_cases j <;> simp [hN0, hNX], μ := μ, hμ := hμ } := by
  rw [twoERCUSUMParams]

@[simp] theorem twoERCUSUMParams_A (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A) (haX : 0 < aX)
    (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) :
    (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ).A = A := by rw [twoERCUSUMParams_def]

@[simp] theorem twoERCUSUMParams_a_zero (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A)
    (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) :
    (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ).a 0 = aX := by
  rw [twoERCUSUMParams_def]; simp

@[simp] theorem twoERCUSUMParams_a_one (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A)
    (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) :
    (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ).a 1 = aY := by
  rw [twoERCUSUMParams_def]; simp

@[simp] theorem twoERCUSUMParams_N_zero (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A)
    (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) :
    (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ).N 0 = N0 := by
  rw [twoERCUSUMParams_def]; simp

@[simp] theorem twoERCUSUMParams_N_one (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A)
    (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) :
    (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ).N 1 = NX := by
  rw [twoERCUSUMParams_def]; simp

/-- Two-experiment `2E-RCUSUM` policy (`\label{alg:2e-rcusum}`). Uses the Section 3.3 recursive
unwinding rule (`main.tex:944`) rather than the literal Step 2(c) continuation loop
(`main.tex:859`) and the shifted-zero Step 2(c) starting level `a_Y U_Y + a_X (U_X - a_Y U_Y)`
(`main.tex:938–945`) rather than the literal unshifted `a_X U_X` (`main.tex:857`); see
`README.md#formalization-notes`
and `literalStepTwoC_counterexample`, `literalStepTwoC_start_exceeds_exit_of_lt_one`. -/
noncomputable def twoERCUSUMPolicy {𝓧 : Fin 2 → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY)
    (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ)
    (hllr : ∀ i : Fin 2, Measurable (llrFn i)) : Policy 2 𝓧 :=
  mercPolicy le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn hllr

theorem twoERCUSUMPolicy_def {𝓧 : Fin 2 → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY)
    (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ)
    (hllr : ∀ i : Fin 2, Measurable (llrFn i)) :
    twoERCUSUMPolicy A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn hllr =
      mercPolicy le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn hllr := by
  rw [twoERCUSUMPolicy]

@[simp] theorem twoERCUSUMPolicy_eq_mercPolicy {𝓧 : Fin 2 → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY)
    (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ)
    (hllr : ∀ i : Fin 2, Measurable (llrFn i)) :
    twoERCUSUMPolicy A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn hllr =
      mercPolicy le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn hllr := by
  rw [twoERCUSUMPolicy]

/-- Cumulative observations of experiment `Y` (`1 : Fin 2`) used during steps `0, ..., n - 1`. -/
noncomputable def twoERCUSUMYCount {𝓧 : Fin 2 → Type*} (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ)
    (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (n : ℕ) (ω : ExpSample 2 𝓧) : ℕ :=
  ∑ k ∈ Finset.range n,
    if mercAct le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn k ω =
      some 1 then 1 else 0

theorem twoERCUSUMYCount_def {𝓧 : Fin 2 → Type*} (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ)
    (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (n : ℕ) (ω : ExpSample 2 𝓧) :
    twoERCUSUMYCount A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn n ω =
      ∑ k ∈ Finset.range n,
        if mercAct le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn k ω =
          some 1 then 1 else 0 := by rw [twoERCUSUMYCount]

/-- Stopping time `τ_{T2RC}` of the Truncated 2E-RCUSUM algorithm (`\label{alg:trunc-2e-rcusum}`),
requiring `1 ≤ NY` (`N_Y > 0` at `main.tex:879`) and stopping when `D_n ≥ A` or total `Y` samples
reach `N_Y` (`main.tex:908`, rather than consecutive `Y` samples in the `:874` prose summary). -/
noncomputable def truncTwoERCUSUMStopTime {𝓧 : Fin 2 → Type*} (A aX aY : ℝ) (N0 NX NY : ℕ) (μ : ℝ)
    (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hNY : 1 ≤ NY)
    (hμ : 0 < μ) (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧
    (A ≤ mercStat le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn n ω ∨
      ((⟨NY, hNY⟩ : ℕ+) : ℕ) ≤
        twoERCUSUMYCount A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn n ω)})

theorem truncTwoERCUSUMStopTime_def {𝓧 : Fin 2 → Type*} (A aX aY : ℝ) (N0 NX NY : ℕ) (μ : ℝ)
    (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hNY : 1 ≤ NY)
    (hμ : 0 < μ) (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧) :
    truncTwoERCUSUMStopTime A aX aY N0 NX NY μ hA haX haY hN0 hNX hNY hμ llrFn ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧
        (A ≤ mercStat le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn n ω ∨
          NY ≤ twoERCUSUMYCount A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn n ω)}) := by
  rw [truncTwoERCUSUMStopTime]

theorem truncTwoERCUSUMStopTime_le_twoERCUSUM {𝓧 : Fin 2 → Type*} (A aX aY : ℝ) (N0 NX NY : ℕ)
    (μ : ℝ) (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY) (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX)
    (hNY : 1 ≤ NY) (hμ : 0 < μ) (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (ω : ExpSample 2 𝓧) :
    truncTwoERCUSUMStopTime A aX aY N0 NX NY μ hA haX haY hN0 hNX hNY hμ llrFn ω ≤
      mercStopTime le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn ω := by
  rw [truncTwoERCUSUMStopTime_def, mercStopTime_apply]
  refine sInf_le_sInf ?_; rintro x ⟨n, ⟨hn1, hnA⟩, rfl⟩; exact ⟨n, ⟨hn1, Or.inl hnA⟩, rfl⟩

private lemma measurable_twoERCUSUMYCount {𝓧 : Fin 2 → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (A aX aY : ℝ) (N0 NX : ℕ) (μ : ℝ) (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY)
    (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hμ : 0 < μ) {llrFn : ∀ i : Fin 2, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin 2, Measurable (llrFn i)) :
    ∀ n : ℕ, Measurable[infoFiltrationSeq
        (mercAct le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn) n]
        (twoERCUSUMYCount A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn n)
  | 0 => by
    have h0 : twoERCUSUMYCount A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn 0 = fun _ ↦ 0 := by
      funext ω; simp [twoERCUSUMYCount_def]
    rw [h0]; exact measurable_const
  | n + 1 => by
    let p2 := twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ
    let ℳ := infoFiltrationSeq (mercAct le_rfl p2 llrFn) (n + 1)
    have hle : infoFiltrationSeq (mercAct le_rfl p2 llrFn) n ≤ ℳ := by
      change _ ≤ infoFiltrationSeq (mercAct le_rfl p2 llrFn) (n + 1)
      rw [infoFiltrationSeq_succ]; exact le_sup_left
    have ih := (measurable_twoERCUSUMYCount A aX aY N0 NX μ hA haX haY hN0 hNX hμ hllr n).mono
      hle le_rfl
    have hact := (measurable_mercAct le_rfl p2 hllr n).mono hle le_rfl
    have hsome1 : MeasurableSet ({some (1 : Fin 2)} : Set (ExpAction 2)) := by
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton (1 : Fin 2))
    have hind : Measurable[ℳ]
        (fun ω ↦ if mercAct le_rfl p2 llrFn n ω = some 1 then (1 : ℕ) else 0) :=
      Measurable.ite (hact hsome1) measurable_const measurable_const
    have hfun : twoERCUSUMYCount A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn (n + 1) =
        fun ω ↦ twoERCUSUMYCount A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn n ω +
          if mercAct le_rfl p2 llrFn n ω = some 1 then 1 else 0 := by
      funext ω; rw [twoERCUSUMYCount_def, Finset.sum_range_succ, ← twoERCUSUMYCount_def]
    rw [hfun]; exact ih.add hind

/-- Causal `Policy 2 𝓧` realizing the Truncated 2E-RCUSUM algorithm
(`\label{alg:trunc-2e-rcusum}`) with `1 ≤ NY`. Follows Section 3.3 (`main.tex:938–945`) for
Step 2(c) starting level and unwinding (`README.md#formalization-notes`), and uses the formal
stopping condition
`D_n ≥ A ∨ N_Y ≤ Y-count` (`main.tex:908`). -/
noncomputable def truncTwoERCUSUMPolicy {𝓧 : Fin 2 → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (A aX aY : ℝ) (N0 NX NY : ℕ) (μ : ℝ) (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY)
    (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hNY : 1 ≤ NY) (hμ : 0 < μ)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (hllr : ∀ i : Fin 2, Measurable (llrFn i)) : Policy 2 𝓧 where
  act := mercAct le_rfl (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) llrFn
  act_measurable := measurable_mercAct le_rfl
    (twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ) hllr
  stopTime := truncTwoERCUSUMStopTime A aX aY N0 NX NY μ hA haX haY hN0 hNX hNY hμ llrFn
  one_le_stopTime ω := by
    rw [truncTwoERCUSUMStopTime_def]; refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨n, hn, rfl⟩; exact WithTop.coe_le_coe.mpr hn.1
  isStoppingTime n := by
    let p2 := twoERCUSUMParams A aX aY N0 NX μ hA haX haY hN0 hNX hμ
    change MeasurableSet[infoFiltration (mercAct le_rfl p2 llrFn)
      (measurable_mercAct le_rfl p2 hllr) n] {ω : ExpSample 2 𝓧 | truncTwoERCUSUMStopTime A aX aY
        N0 NX NY μ hA haX haY hN0 hNX hNY hμ llrFn ω ≤ (n : WithTop ℕ)}
    have heq : {ω : ExpSample 2 𝓧 | truncTwoERCUSUMStopTime A aX aY N0 NX NY μ hA haX haY hN0 hNX
        hNY hμ llrFn ω ≤ (n : WithTop ℕ)} = ⋃ k ∈ Finset.Icc 1 n, ({ω : ExpSample 2 𝓧 | A ≤
          mercStat le_rfl p2 llrFn k ω} ∪ {ω : ExpSample 2 𝓧 | NY ≤ twoERCUSUMYCount A aX aY N0 NX
            μ hA haX haY hN0 hNX hμ llrFn k ω}) := by
      ext ω; change truncTwoERCUSUMStopTime A aX aY N0 NX NY μ hA haX haY hN0 hNX hNY hμ llrFn ω ≤
        (n : WithTop ℕ) ↔ _
      rw [truncTwoERCUSUMStopTime_def, withTop_nat_sInf_image_le_iff]
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_Icc, exists_prop, p2]
      exact ⟨fun ⟨k, hk, hkn⟩ ↦ ⟨k, ⟨hk.1, hkn⟩, hk.2⟩,
        fun ⟨k, ⟨hk1, hkn⟩, hkA⟩ ↦ ⟨k, ⟨hk1, hkA⟩, hkn⟩⟩
    rw [heq, infoFiltration_apply]; refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hmono : infoFiltrationSeq (mercAct le_rfl p2 llrFn) k ≤
        infoFiltrationSeq (mercAct le_rfl p2 llrFn) n := by
      rw [← infoFiltration_apply (mercAct le_rfl p2 llrFn) (measurable_mercAct le_rfl p2 hllr) k,
        ← infoFiltration_apply (mercAct le_rfl p2 llrFn) (measurable_mercAct le_rfl p2 hllr) n]
      exact (infoFiltration (mercAct le_rfl p2 llrFn) (measurable_mercAct le_rfl p2 hllr)).mono hk.2
    exact hmono _ (MeasurableSet.union
      (measurableSet_le measurable_const (measurable_mercStat le_rfl p2 hllr k))
      ((measurable_twoERCUSUMYCount A aX aY N0 NX μ hA haX haY hN0 hNX hμ hllr k)
        (measurableSet_Ici : MeasurableSet (Set.Ici NY))))

/-- Exact control-law agreement between `truncTwoERCUSUMPolicy` and `twoERCUSUMPolicy`. -/
@[simp] theorem truncTwoERCUSUMPolicy_act {𝓧 : Fin 2 → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (A aX aY : ℝ) (N0 NX NY : ℕ) (μ : ℝ) (hA : 0 < A) (haX : 0 < aX) (haY : 0 < aY)
    (hN0 : 1 ≤ N0) (hNX : 1 ≤ NX) (hNY : 1 ≤ NY) (hμ : 0 < μ)
    (llrFn : ∀ i : Fin 2, 𝓧 i → ℝ) (hllr : ∀ i : Fin 2, Measurable (llrFn i)) :
    (truncTwoERCUSUMPolicy A aX aY N0 NX NY μ hA haX haY hN0 hNX hNY hμ llrFn hllr).act =
      (twoERCUSUMPolicy A aX aY N0 NX μ hA haX haY hN0 hNX hμ llrFn hllr).act := by
  rw [truncTwoERCUSUMPolicy, twoERCUSUMPolicy_def, mercPolicy_act]

/-- Known-law `m`E-CUSUM policy (`\Psi_{\mathrm{DE}m\mathrm{E}}`) using the true post-change
distributions `G` in place of the least favorable laws `M.Gbar`
(Remark 1, Section 3.3, `main.tex:970–972`). -/
noncomputable def mecusumPolicy {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (G : ∀ i : Fin m, Measure (𝓧 i)) (p : MERCUSUMParams m) :
    Policy m 𝓧 :=
  mercPolicy M.hm p (fun i ↦ MeasureTheory.llr (G i) (M.F i))
    (fun i ↦ MeasureTheory.measurable_llr (G i) (M.F i))

theorem mecusumPolicy_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (G : ∀ i : Fin m, Measure (𝓧 i)) (p : MERCUSUMParams m) :
    mecusumPolicy M G p = mercPolicy M.hm p (fun i ↦ MeasureTheory.llr (G i) (M.F i))
      (fun i ↦ MeasureTheory.measurable_llr (G i) (M.F i)) := by rw [mecusumPolicy]

/-- Remark 1 (Section 3.3, `main.tex:970–972`): when the LFLs `M.Gbar` coincide with the
actual post-change distributions `G`, `mercPolicyOfModel M p` specializes identically to
`mecusumPolicy M G p`. -/
theorem mercPolicy_eq_mecusum_of_lfl_eq {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (G : ∀ i : Fin m, Measure (𝓧 i))
    (hG : ∀ i : Fin m, G i = M.Gbar i) (p : MERCUSUMParams m) :
    mercPolicyOfModel M p = mecusumPolicy M G p := by
  rw [mercPolicyOfModel_def, mecusumPolicy_def, funext hG]

end Specializations

end Papers.arxiv_2610_16055
