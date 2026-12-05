module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Violetta E. Piperigou and Malvina G. Vamvakari,
"A Class of Multiparameter Signless Stirling Numbers of the First Kind and their q-Analogues",
arXiv:2606.13163 (EPTCS 445, 2026, pp. 158-163, doi:10.4204/EPTCS.445.19),
https://arxiv.org/abs/2606.13163.
Original paper copyright (c) 2026 V. E. Piperigou & M.G. Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated and formalized in
Lean 4; no endorsement by or affiliation with the original authors is implied.
See Papers/arxiv-2606.13163/README.md.
-/

public import Papers.arxiv_2606_13163.ChainTrials
public import Papers.arxiv_2606_13163.QNumbers

/-!
# Multiparameter Signless Stirling Numbers of the First Kind (Central and Noncentral)

This module formalizes Sections 2.1 and 2.2 of Piperigou and Vamvakari (`arXiv:2606.13163v1`),
covering the multiparameter signless Stirling numbers of the first kind
$|s(n, x_1, \ldots, x_k)|$, their noncentral generalizations
$|s(n, x_1, \ldots, x_k; r_1, \ldots, r_k)|$, and the lined-cells Pólya-type urn probability
models whose joint success-count distributions generate them.

In a chamber of $k$ consecutive lined cells with initial trial budget $n$, stage $j$ performs
$n - \sum_{\nu < j} x_\nu$ drawings with replacement and addition of batches of $s$ red balls
after each trial. In the central model, cell $j$ initially holds $m_j$ grey balls of shade $c_j$
($\theta_j = m_j / s$), yielding trial success probabilities $\theta_j / (\theta_j + i)$ for
$0$-indexed trial $i = 0, \ldots, n - \sum_{\nu < j} x_\nu - 1$. In the noncentral model, cell $j$
additionally holds $b_j$ balls of color $c_{2:j}$ ($r_j = b_j / s$), yielding trial success
probabilities $\theta_j / (\theta_j + r_j + i)$.

## Main declarations

* `Combinatorics.multiparamStirlingFirst`: multiparameter signless Stirling numbers of the first
  kind $|s(n, x_1, \ldots, x_k)|$, defined as a multiple sum over combinations of failure indices
  and shown to factor into stagewise `Nat.stirlingFirst` factors.
* `Combinatorics.multiparamStirlingFirst_fin_one_eq_sum`,
  `Combinatorics.multiparamStirlingFirst_fin_one`: univariate ($k = 1$) specialization to unsigned
  Stirling numbers of the first kind.
* `ProbabilityTheory.centralUrnProb`, `ProbabilityTheory.centralUrnProb_ball_ratio`,
  `ProbabilityTheory.chainTrialMeasure_centralUrnProb_pmf_shifted`,
  `ProbabilityTheory.chainTrialMeasure_centralUrnProb_pmf`,
  `ProbabilityTheory.iIndepFun.measureReal_centralUrnProb_eq`: central lined-cells urn trial
  probabilities, joint stage event factorization, and exact multivariate Stirling probability mass
  functions on the canonical product space and on arbitrary probability spaces.
* `Combinatorics.multiparamNoncentralStirlingFirst`: multiparameter signless noncentral Stirling
  numbers of the first kind $|s(n, x_1, \ldots, x_k; r_1, \ldots, r_k)|$ over any commutative
  semiring, with stagewise factorization into `Combinatorics.noncentralStirlingFirst`, ring-map
  functoriality, $r = 0$ specialization to `Combinatorics.multiparamStirlingFirst`, and univariate
  ($k = 1$) specialization.
* `ProbabilityTheory.noncentralUrnProb`, `ProbabilityTheory.noncentralUrnProb_ball_ratio`,
  `ProbabilityTheory.chainTrialMeasure_noncentralUrnProb_pmf`,
  `ProbabilityTheory.chainTrialMeasure_shiftedNoncentralUrnProb_pmf`,
  `ProbabilityTheory.iIndepFun.measureReal_noncentralUrnProb_eq`: noncentral lined-cells urn trial
  probabilities and exact multivariate noncentral Stirling probability mass functions.
* `Combinatorics.noncentralStirling_literal_def3_counterexample`,
  `Combinatorics.noncentralStirling_literal_stage_index_counterexample`,
  `Combinatorics.multiparamStirling_intended_domain_witness`: concrete witnesses for the Section
  2.2 index-range and stage-parameter conventions and non-degenerate $k = 2$ evaluation.

## Source correspondence

Source paper: V. E. Piperigou and M. G. Vamvakari, *A Class of Multiparameter Signless Stirling
Numbers of the First Kind and their $q$-Analogues*, `arXiv:2606.13163v1`
(`GASCOM2026_7_PIPERVAMV.tex`):

* Section 2.1 (lines 85–156), central lined-cells urn model and multivariate
  Stirling distribution: `ProbabilityTheory.centralUrnProb`,
  `ProbabilityTheory.centralUrnProb_ball_ratio`,
  `ProbabilityTheory.chainTrialMeasure_centralUrnProb_event`,
  `ProbabilityTheory.chainTrialMeasure_centralUrnProb_event_compl`,
  `ProbabilityTheory.chainTrialMeasure_centralUrnProb_iInter_stage_events`,
  `ProbabilityTheory.chainTrialMeasure_centralUrnProb_pmf_shifted`,
  `ProbabilityTheory.chainTrialMeasure_centralUrnProb_pmf`,
  `ProbabilityTheory.chainTrialMeasure_centralUrnProb_pmf_ascPochhammer`,
  `ProbabilityTheory.chainTrialMeasure_centralUrnProb_pmf_pos`,
  `ProbabilityTheory.sum_chainTrialMeasure_centralUrnProb_pmf`,
  `ProbabilityTheory.iIndepFun.measureReal_centralUrnProb_eq`.
* Section 2.1, Definition 1 (lines 157–174), multiparameter signless Stirling
  numbers of the first kind: `Combinatorics.multiparamStirlingFirst`,
  `Combinatorics.multiparamStirlingFirst_eq_prod_sum`,
  `Combinatorics.multiparamStirlingFirst_eq_prod_stirlingFirst`,
  `Combinatorics.multiparamStirlingFirst_pos`,
  `Combinatorics.multiparamStirlingFirst_eq_zero_of_zero_mem`.
* Section 2.1, Remark 2 (lines 177–185), univariate case $k = 1$:
  `Combinatorics.multiparamStirlingFirst_fin_one_eq_sum`,
  `Combinatorics.multiparamStirlingFirst_fin_one`.
* Section 2.2 (lines 186–210), noncentral lined-cells urn model and multivariate noncentral
  Stirling distribution: `ProbabilityTheory.noncentralUrnProb`,
  `ProbabilityTheory.noncentralUrnProb_ball_ratio`,
  `ProbabilityTheory.chainTrialMeasure_noncentralUrnProb_event`,
  `ProbabilityTheory.chainTrialMeasure_noncentralUrnProb_event_compl`,
  `ProbabilityTheory.chainTrialMeasure_noncentralUrnProb_iInter_stage_events`,
  `ProbabilityTheory.chainTrialMeasure_noncentralUrnProb_pmf`,
  `ProbabilityTheory.chainTrialMeasure_noncentralUrnProb_pmf_ascPochhammer`,
  `ProbabilityTheory.chainTrialMeasure_noncentralUrnProb_pmf_pos`,
  `ProbabilityTheory.sum_chainTrialMeasure_noncentralUrnProb_pmf`,
  `ProbabilityTheory.chainTrialMeasure_shiftedNoncentralUrnProb_pmf`,
  `ProbabilityTheory.iIndepFun.measureReal_noncentralUrnProb_eq`.
* Section 2.2, Definition 3 (lines 211–222), multiparameter signless noncentral Stirling numbers
  of the first kind: `Combinatorics.multiparamNoncentralStirlingFirst`,
  `Combinatorics.multiparamNoncentralStirlingFirst_eq_prod_sum`,
  `Combinatorics.multiparamNoncentralStirlingFirst_eq_prod_noncentralStirlingFirst`,
  `Combinatorics.map_multiparamNoncentralStirlingFirst`,
  `Combinatorics.multiparamNoncentralStirlingFirst_zero_right`,
  `Combinatorics.multiparamNoncentralStirlingFirst_pos`.
* Section 2.2, Remark 4 (lines 223–232), univariate noncentral case $k = 1$:
  `Combinatorics.multiparamNoncentralStirlingFirst_fin_one_eq_sum`,
  `Combinatorics.multiparamNoncentralStirlingFirst_fin_one`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval
open _root_.ProbabilityTheory

namespace Papers.arxiv_2606_13163

/-! ### Multiparameter signless Stirling numbers of the first kind -/

namespace Combinatorics

/-- Multiparameter signless Stirling numbers of the first kind $|s(n, x_1, \ldots, x_k)|$, defined
as the multiple sum over stagewise failure-combination tuples
$M_j \in \binom{\{1, \ldots, n - \sum_{\nu < j} x_\nu - 1\}}{n - \sum_{\nu \le j} x_\nu}$ of
$\prod_{j} \prod_{m \in M_j} m$. -/
def multiparamStirlingFirst {k : ℕ} (n : ℕ) (x : Fin k → ℕ) : ℕ :=
  ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
      (Finset.Ico 1 (remainingTrials n x j)).powersetCard (stageFailures n x j)),
    ∏ j : Fin k, ∏ m ∈ M j, m

/-- Explicit unfolding of `Combinatorics.multiparamStirlingFirst`. -/
lemma multiparamStirlingFirst_def {k : ℕ} (n : ℕ) (x : Fin k → ℕ) :
    multiparamStirlingFirst n x =
      ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
          (Finset.Ico 1 (remainingTrials n x j)).powersetCard (stageFailures n x j)),
        ∏ j : Fin k, ∏ m ∈ M j, m :=
  rfl

/-- Factorization of `Combinatorics.multiparamStirlingFirst` as a product over stages `j : Fin k`
of elementary symmetric sums over `(Finset.Ico 1 (remainingTrials n x j)).powersetCard`. -/
theorem multiparamStirlingFirst_eq_prod_sum {k : ℕ} (n : ℕ) (x : Fin k → ℕ) :
    multiparamStirlingFirst n x =
      ∏ j : Fin k,
        ∑ M ∈ (Finset.Ico 1 (remainingTrials n x j)).powersetCard (stageFailures n x j),
          ∏ m ∈ M, m := by
  rw [multiparamStirlingFirst_def]
  exact (Finset.prod_univ_sum _ fun _ S ↦ ∏ m ∈ S, m).symm

/-- Whenever `∑ j, x j ≤ n`, the multiparameter signless Stirling number of the first kind factors
as the product of classical unsigned Stirling numbers
`Nat.stirlingFirst (remainingTrials n x j) (x j)` across stages `j : Fin k`. -/
theorem multiparamStirlingFirst_eq_prod_stirlingFirst {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) :
    multiparamStirlingFirst n x =
      ∏ j : Fin k, Nat.stirlingFirst (remainingTrials n x j) (x j) := by
  rw [multiparamStirlingFirst_eq_prod_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [stirlingFirst_eq_sum_powersetCard_Ico (le_remainingTrials_of_sum_le hx j),
    remainingTrials_sub_eq_stageFailures]

private lemma stirlingFirst_pos_of_le {r m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    0 < Nat.stirlingFirst r m := by
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    cases c with
    | zero =>
      rw [zero_add, Nat.stirlingFirst_one_right]
      exact Nat.factorial_pos r
    | succ c =>
      rcases eq_or_lt_of_le hmr with hEq | hLt
      · have hcr : c + 2 = r + 1 := hEq
        rw [hcr, Nat.stirlingFirst_self]
        exact Nat.zero_lt_one
      · have hle : c + 1 ≤ r := by omega
        have hpos : 0 < Nat.stirlingFirst r (c + 1) := ih (by omega) hle
        have hrec := Nat.stirlingFirst_succ_succ r (c + 1)
        omega

/-- Strict positivity of `Combinatorics.multiparamStirlingFirst` on the positive-count simplex
`∑ j, x j ≤ n` with `1 ≤ x j` for every stage `j`. -/
theorem multiparamStirlingFirst_pos {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) (hpos : ∀ j, 1 ≤ x j) :
    0 < multiparamStirlingFirst n x := by
  rw [multiparamStirlingFirst_eq_prod_stirlingFirst hx]
  exact Finset.prod_pos fun j _ ↦
    stirlingFirst_pos_of_le (hpos j) (le_remainingTrials_of_sum_le hx j)

/-- If `∑ j, x j ≤ n` and some stage `j` has `x j = 0` while `0 < remainingTrials n x j`, then
`multiparamStirlingFirst n x = 0`. -/
theorem multiparamStirlingFirst_eq_zero_of_zero_mem {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) (j : Fin k) (hxj : x j = 0)
    (hrem : 0 < remainingTrials n x j) :
    multiparamStirlingFirst n x = 0 := by
  rw [multiparamStirlingFirst_eq_prod_stirlingFirst hx]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hrem
  rw [hr, hxj, Nat.stirlingFirst_succ_zero]

/-- For a single stage (`k = 1`), `Combinatorics.multiparamStirlingFirst` reduces to the single
sum of `(n - x 0)`-fold products over `Finset.Ico 1 n`. -/
theorem multiparamStirlingFirst_fin_one_eq_sum (n : ℕ) (x : Fin 1 → ℕ) :
    multiparamStirlingFirst n x =
      ∑ M ∈ (Finset.Ico 1 n).powersetCard (n - x 0), ∏ m ∈ M, m := by
  rw [multiparamStirlingFirst_eq_prod_sum, Fin.prod_univ_one, remainingTrials_fin_one,
    stageFailures_fin_one]

/-- For a single stage (`k = 1`) and `x 0 ≤ n`, `Combinatorics.multiparamStirlingFirst n x` equals
the classical unsigned Stirling number `Nat.stirlingFirst n (x 0)`. -/
theorem multiparamStirlingFirst_fin_one {n : ℕ} (x : Fin 1 → ℕ) (hx : x 0 ≤ n) :
    multiparamStirlingFirst n x = Nat.stirlingFirst n (x 0) := by
  rw [multiparamStirlingFirst_fin_one_eq_sum, ← stirlingFirst_eq_sum_powersetCard_Ico hx]

private lemma sum_powersetCard_Ico_eq_range {A : Type*} [CommSemiring A] (r f : ℕ) :
    (∑ M ∈ (Finset.Ico 1 r).powersetCard f, ∏ m ∈ M, (m : A)) =
      ∑ M ∈ (Finset.range r).powersetCard f, ∏ m ∈ M, (m : A) := by
  have hsub : (Finset.Ico 1 r).powersetCard f ⊆ (Finset.range r).powersetCard f := by
    refine Finset.powersetCard_mono fun m hm ↦ ?_
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
  refine Finset.sum_subset hsub fun M hM hMnot ↦ ?_
  have hMsub : M ⊆ Finset.range r := (Finset.mem_powersetCard.mp hM).1
  have hMcard : M.card = f := (Finset.mem_powersetCard.mp hM).2
  have hnotSub : ¬ M ⊆ Finset.Ico 1 r := fun h ↦
    hMnot (Finset.mem_powersetCard.mpr ⟨h, hMcard⟩)
  rw [Finset.not_subset] at hnotSub
  rcases hnotSub with ⟨m, hmM, hmNot⟩
  have hmr : m < r := Finset.mem_range.mp (hMsub hmM)
  have hm0 : m = 0 := by
    simp only [Finset.mem_Ico, not_and_or, not_le] at hmNot
    omega
  exact Finset.prod_eq_zero (hm0 ▸ hmM) (by simp)

private lemma sum_powersetCard_Ico_eq_Icc_shifted (r f : ℕ) :
    (∑ M ∈ (Finset.Ico 1 r).powersetCard f, ∏ m ∈ M, (m : ℝ)) =
      ∑ S ∈ (Finset.Icc 2 r).powersetCard f, ∏ i ∈ S, ((i - 1 : ℕ) : ℝ) := by
  refine Finset.sum_bij (fun M _ ↦ M.image (· + 1))
    (fun M hM ↦ ?_)
    (fun M₁ _ M₂ _ hEq ↦ ?_)
    (fun S hS ↦ ?_)
    (fun M _ ↦ ?_)
  · rw [Finset.mem_powersetCard] at hM ⊢
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
      have hmIco := Finset.mem_Ico.mp (hM.1 hm)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.card_image_of_injective _ (add_left_injective 1), hM.2]
  · exact Finset.image_injective (add_left_injective 1) hEq
  · rw [Finset.mem_powersetCard] at hS
    refine ⟨S.image (· - 1), ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
        have hiIcc := Finset.mem_Icc.mp (hS.1 hi)
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · have hinj : Set.InjOn (· - 1) (S : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha2 : 2 ≤ a := (Finset.mem_Icc.mp (hS.1 ha)).1
          have hb2 : 2 ≤ b := (Finset.mem_Icc.mp (hS.1 hb)).1
          omega
        rw [Finset.card_image_of_injOn hinj, hS.2]
    · ext i
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨m, ⟨j, hj, rfl⟩, rfl⟩
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp (hS.1 hj)).1
        convert hj
        omega
      · intro hi
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp (hS.1 hi)).1
        exact ⟨i - 1, ⟨i, hi, rfl⟩, by omega⟩
  · rw [Finset.prod_image (fun a _ b _ h ↦ add_left_injective 1 h)]
    simp

end Combinatorics

/-! ### Central lined-cells urn probability model -/

namespace ProbabilityTheory

open MeasureTheory

noncomputable section

private lemma ascPochhammer_eval_pos {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) (m : ℕ) :
    0 < (ascPochhammer ℝ m).eval (θ + r) := by
  rw [Combinatorics.eval_ascPochhammer_eq_prod_range]
  exact Finset.prod_pos fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]

private lemma stage_failure_sum_div_eq {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r)
    {rem c : ℕ} (hc : c ≤ rem) :
    (∑ T ∈ (Finset.range rem).powersetCard (rem - c),
        (∏ i ∈ Finset.range rem \ T, (θ / (θ + r + (i : ℝ)))) *
          (∏ i ∈ T, ((r + (i : ℝ)) / (θ + r + (i : ℝ))))) =
      (θ ^ c / (descPochhammer ℝ rem).eval (θ + r + (rem : ℝ) - 1)) *
        ∑ T ∈ (Finset.range rem).powersetCard (rem - c), ∏ i ∈ T, (r + (i : ℝ)) := by
  have hden_eq : (descPochhammer ℝ rem).eval (θ + r + (rem : ℝ) - 1) =
      ∏ i ∈ Finset.range rem, (θ + r + (i : ℝ)) := by
    rw [Combinatorics.eval_descPochhammer_add_nat_sub_one,
      Combinatorics.eval_ascPochhammer_eq_prod_range]
  have hden_ne : (∏ i ∈ Finset.range rem, (θ + r + (i : ℝ))) ≠ 0 := by
    rw [← Combinatorics.eval_ascPochhammer_eq_prod_range]
    exact (ascPochhammer_eval_pos hθ hr rem).ne'
  rw [hden_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTsub : T ⊆ Finset.range rem := (Finset.mem_powersetCard.mp hT).1
  have hTcard : T.card = rem - c := (Finset.mem_powersetCard.mp hT).2
  have hsdiff_card : (Finset.range rem \ T).card = c := by
    rw [Finset.card_sdiff_of_subset hTsub, Finset.card_range, hTcard]
    omega
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const, hsdiff_card,
    div_mul_div_comm, Finset.prod_sdiff hTsub]
  ring

/-- Stagewise trial success probabilities $p_{j, i} = \theta_j / (\theta_j + i)$ in the central
lined-cells Pólya-type urn model for $\theta_j > 0$ and $0$-indexed trial $i \in \mathbb{N}$. -/
def centralUrnProb {k : ℕ} (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) : Fin k → ℕ → unitInterval :=
  fun j i ↦ ⟨θ j / (θ j + (i : ℝ)),
    ⟨div_nonneg (hθ j).le (add_nonneg (hθ j).le (Nat.cast_nonneg i)),
      div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg i))
        (add_nonneg (hθ j).le (Nat.cast_nonneg i))⟩⟩

lemma centralUrnProb_def {k : ℕ} (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (j : Fin k) (i : ℕ) :
    centralUrnProb θ hθ j i = ⟨θ j / (θ j + (i : ℝ)),
      ⟨div_nonneg (hθ j).le (add_nonneg (hθ j).le (Nat.cast_nonneg i)),
        div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg i))
          (add_nonneg (hθ j).le (Nat.cast_nonneg i))⟩⟩ :=
  rfl

@[simp]
theorem coe_centralUrnProb {k : ℕ} (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (j : Fin k) (i : ℕ) :
    (centralUrnProb θ hθ j i : ℝ) = θ j / (θ j + (i : ℝ)) :=
  rfl

/-- Complementary single-trial failure probability
$1 - p_{j, i} = i / (\theta_j + i)$ in the central lined-cells urn model. -/
theorem one_sub_coe_centralUrnProb {k : ℕ} (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j)
    (j : Fin k) (i : ℕ) :
    1 - (centralUrnProb θ hθ j i : ℝ) = (i : ℝ) / (θ j + (i : ℝ)) := by
  rw [coe_centralUrnProb]
  have hden : θ j + (i : ℝ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (hθ j) (Nat.cast_nonneg i)).ne'
  field_simp
  ring

/-- Physical ball-ratio derivation of `ProbabilityTheory.centralUrnProb`: in cell `j` initially
holding `m j > 0` balls of color $c_j$ after `i` batches of `s > 0` red balls have been added,
the proportions of color-$c_j$ and red balls equal `centralUrnProb (fun ν ↦ m ν / s) _ j i` and
its complement. -/
theorem centralUrnProb_ball_ratio {k : ℕ} (m : Fin k → ℝ) (s : ℝ)
    (hm : ∀ j, 0 < m j) (hs : 0 < s) (j : Fin k) (i : ℕ) :
    m j / (m j + (i : ℝ) * s) =
      (centralUrnProb (fun ν ↦ m ν / s) (fun ν ↦ div_pos (hm ν) hs) j i : ℝ) ∧
    ((i : ℝ) * s) / (m j + (i : ℝ) * s) =
      1 - (centralUrnProb (fun ν ↦ m ν / s) (fun ν ↦ div_pos (hm ν) hs) j i : ℝ) := by
  rw [one_sub_coe_centralUrnProb, coe_centralUrnProb]
  have hs0 : s ≠ 0 := hs.ne'
  have hden1 : m j + (i : ℝ) * s ≠ 0 := by
    have : 0 < m j + (i : ℝ) * s :=
      add_pos_of_pos_of_nonneg (hm j) (mul_nonneg (Nat.cast_nonneg i) hs.le)
    exact this.ne'
  have hden2 : m j / s + (i : ℝ) ≠ 0 := by
    have : 0 < m j / s + (i : ℝ) :=
      add_pos_of_pos_of_nonneg (div_pos (hm j) hs) (Nat.cast_nonneg i)
    exact this.ne'
  constructor <;> field_simp

/-- Single-trial success event probability $P(A_{j, i}) = \theta_j / (\theta_j + i)$ under
`chainTrialMeasure (centralUrnProb θ hθ)`. -/
theorem chainTrialMeasure_centralUrnProb_event {k n : ℕ} (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j)
    (j : Fin k) (i : Fin n) :
    (chainTrialMeasure (n := n) (centralUrnProb θ hθ)).real (chainTrialEvent j i) =
      θ j / (θ j + (i.1 : ℝ)) := by
  rw [chainTrialMeasure_real_chainTrialEvent, coe_centralUrnProb]

/-- Single-trial failure event probability $P(A'_{j, i}) = i / (\theta_j + i)$ under
`chainTrialMeasure (centralUrnProb θ hθ)`. -/
theorem chainTrialMeasure_centralUrnProb_event_compl {k n : ℕ} (θ : Fin k → ℝ)
    (hθ : ∀ j, 0 < θ j) (j : Fin k) (i : Fin n) :
    (chainTrialMeasure (n := n) (centralUrnProb θ hθ)).real (chainTrialEvent j i)ᶜ =
      (i.1 : ℝ) / (θ j + (i.1 : ℝ)) := by
  rw [chainTrialMeasure_real_chainTrialEvent_compl, one_sub_coe_centralUrnProb]

/-- Product factorization of the probability of any joint stagewise choice of success index sets
`S j` and complementary failure index sets `(S j)ᶜ` in the central lined-cells urn model. -/
theorem chainTrialMeasure_centralUrnProb_iInter_stage_events {k n : ℕ}
    (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (x : Fin k → ℕ)
    (S : ∀ j : Fin k, Finset (Fin (Combinatorics.remainingTrials n x j))) :
    (chainTrialMeasure (n := n) (centralUrnProb θ hθ)).real
      (⋂ j : Fin k,
        (⋂ i ∈ S j,
          chainTrialEvent j ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩) ∩
        (⋂ i ∈ (S j)ᶜ,
          (chainTrialEvent j
            ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩)ᶜ)) =
      ∏ j : Fin k,
        (∏ i ∈ S j, (θ j / (θ j + (i.1 : ℝ)))) *
          (∏ i ∈ (S j)ᶜ, ((i.1 : ℝ) / (θ j + (i.1 : ℝ)))) := by
  rw [chainTrialMeasure_real_iInter_stage_events]
  simp_rw [one_sub_coe_centralUrnProb, coe_centralUrnProb]

/-- Joint probability mass function of the central lined-cells urn model in terms of
`Combinatorics.multiparamStirlingFirst` and falling Pochhammer denominators, for any count vector
`x` with `∑ j, x j ≤ n`. -/
theorem chainTrialMeasure_centralUrnProb_pmf {k n : ℕ}
    (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (n := n) (centralUrnProb θ hθ)).real {ω | chainSuccessCount n ω = x} =
      ((∏ j : Fin k, (θ j) ^ (x j)) /
        ∏ j : Fin k,
          (descPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval
            (θ j + (Combinatorics.remainingTrials n x j : ℝ) - 1)) *
      (Combinatorics.multiparamStirlingFirst n x : ℝ) := by
  rw [chainTrialMeasure_real_chainSuccessCount_eq_prod_sum_failures (centralUrnProb θ hθ) hx]
  simp_rw [one_sub_coe_centralUrnProb, coe_centralUrnProb]
  have hstage : ∀ j : Fin k,
      (∑ T ∈ (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
            (Combinatorics.stageFailures n x j),
          (∏ i ∈ Finset.range (Combinatorics.remainingTrials n x j) \ T,
              (θ j / (θ j + (i : ℝ)))) *
            (∏ i ∈ T, ((i : ℝ) / (θ j + (i : ℝ))))) =
        ((θ j) ^ (x j) /
          (descPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval
            (θ j + (Combinatorics.remainingTrials n x j : ℝ) - 1)) *
        ∑ M ∈ (Finset.Ico 1 (Combinatorics.remainingTrials n x j)).powersetCard
            (Combinatorics.stageFailures n x j), ∏ m ∈ M, (m : ℝ) := by
    intro j
    have h0 := stage_failure_sum_div_eq (r := 0) (hθ j) le_rfl
      (Combinatorics.le_remainingTrials_of_sum_le hx j)
    simp only [add_zero, zero_add, Combinatorics.remainingTrials_sub_eq_stageFailures] at h0
    rw [h0, Combinatorics.sum_powersetCard_Ico_eq_range]
  rw [Finset.prod_congr rfl fun j _ ↦ hstage j, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Combinatorics.multiparamStirlingFirst_eq_prod_sum]
  push_cast
  rfl

/-- Unshifted $1$-indexed combination form of the central lined-cells urn probability mass
function, summing $\prod_j \prod_{i \in S_j} (i - 1)$ over failure-trial subsets
$S_j \subseteq \{2, \ldots, n - \sum_{\nu < j} x_\nu\}$ of size `stageFailures n x j`. -/
theorem chainTrialMeasure_centralUrnProb_pmf_shifted {k n : ℕ}
    (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (n := n) (centralUrnProb θ hθ)).real {ω | chainSuccessCount n ω = x} =
      ((∏ j : Fin k, (θ j) ^ (x j)) /
        ∏ j : Fin k,
          (descPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval
            (θ j + (Combinatorics.remainingTrials n x j : ℝ) - 1)) *
      ∑ S ∈ Fintype.piFinset (fun j : Fin k ↦
          (Finset.Icc 2 (Combinatorics.remainingTrials n x j)).powersetCard
            (Combinatorics.stageFailures n x j)),
        ∏ j : Fin k, ∏ i ∈ S j, ((i - 1 : ℕ) : ℝ) := by
  rw [chainTrialMeasure_centralUrnProb_pmf θ hθ hx,
    ← Finset.prod_univ_sum _ (fun _ S ↦ ∏ i ∈ S, ((i - 1 : ℕ) : ℝ)),
    Combinatorics.multiparamStirlingFirst_eq_prod_sum]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact Combinatorics.sum_powersetCard_Ico_eq_Icc_shifted _ _

/-- Rising-Pochhammer form of the central lined-cells urn probability mass function. -/
theorem chainTrialMeasure_centralUrnProb_pmf_ascPochhammer {k n : ℕ}
    (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (n := n) (centralUrnProb θ hθ)).real {ω | chainSuccessCount n ω = x} =
      ((∏ j : Fin k, (θ j) ^ (x j)) /
        ∏ j : Fin k,
          (ascPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval (θ j)) *
      (Combinatorics.multiparamStirlingFirst n x : ℝ) := by
  rw [chainTrialMeasure_centralUrnProb_pmf θ hθ hx]
  simp_rw [Combinatorics.eval_descPochhammer_add_nat_sub_one]

/-- Strict positivity of the central lined-cells urn probability mass function on the positive
simplex `∑ j, x j ≤ n` with `1 ≤ x j` for all `j`. -/
theorem chainTrialMeasure_centralUrnProb_pmf_pos {k n : ℕ}
    (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) (hpos : ∀ j, 1 ≤ x j) :
    0 < (chainTrialMeasure (n := n) (centralUrnProb θ hθ)).real
      {ω | chainSuccessCount n ω = x} := by
  rw [chainTrialMeasure_centralUrnProb_pmf_ascPochhammer θ hθ hx]
  refine mul_pos (div_pos (Finset.prod_pos fun j _ ↦ pow_pos (hθ j) _)
    (Finset.prod_pos fun j _ ↦ ?_))
    (Nat.cast_pos.mpr (Combinatorics.multiparamStirlingFirst_pos hx hpos))
  simpa using ascPochhammer_eval_pos (hθ j) le_rfl (Combinatorics.remainingTrials n x j)

/-- Normalization of the closed-form multiparameter Stirling probability mass function over the
simplex `∑ j, x j ≤ n`. -/
theorem sum_chainTrialMeasure_centralUrnProb_pmf {k n : ℕ}
    (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n),
      (((∏ j : Fin k, (θ j) ^ (x j : ℕ)) /
        ∏ j : Fin k,
          (descPochhammer ℝ
            (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j)).eval
            (θ j + (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j : ℝ) - 1)) *
      (Combinatorics.multiparamStirlingFirst n (fun ν ↦ (x ν : ℕ)) : ℝ)) = 1 := by
  refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans
    (sum_chainTrialMeasure_real_chainSuccessCount (n := n) (centralUrnProb θ hθ))
  exact (chainTrialMeasure_centralUrnProb_pmf θ hθ (Finset.mem_filter.mp hx).2).symm

/-- On any probability space carrying mutually independent Bernoulli trials `B j i` with success
probabilities `θ j / (θ j + i)`, the sequential count vector `chainSuccessCount n` has the
multiparameter Stirling probability mass function. -/
theorem iIndepFun.measureReal_centralUrnProb_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k n : ℕ}
    {θ : Fin k → ℝ} (hθ : ∀ j, 0 < θ j) {B : Fin k → Fin n → Ω → Bool}
    (hindep : iIndepFun (fun (ji : Fin k × Fin n) ↦ B ji.1 ji.2) μ)
    (hmeas : ∀ j i, Measurable (B j i))
    (hprob : ∀ j i, μ.real {ω | B j i ω = true} = θ j / (θ j + (i.1 : ℝ)))
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    μ.real {ω | chainSuccessCount n (fun j i ↦ B j i ω) = x} =
      ((∏ j : Fin k, (θ j) ^ (x j)) /
        ∏ j : Fin k,
          (descPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval
            (θ j + (Combinatorics.remainingTrials n x j : ℝ) - 1)) *
      (Combinatorics.multiparamStirlingFirst n x : ℝ) := by
  rw [iIndepFun.measureReal_chainSuccessCount_eq hindep (p := centralUrnProb θ hθ) hmeas
    (fun j i ↦ by rw [hprob, coe_centralUrnProb]),
    chainTrialMeasure_centralUrnProb_pmf θ hθ hx]

end

end ProbabilityTheory

/-! ### Multiparameter signless noncentral Stirling numbers of the first kind -/

namespace Combinatorics

/-- Multiparameter signless noncentral Stirling numbers of the first kind
$|s(n, x_1, \ldots, x_k; r_1, \ldots, r_k)|$ over a commutative semiring `A`, defined as the
multiple sum over stagewise failure-combination tuples
$M_j \in \binom{\{0, \ldots, n - \sum_{\nu < j} x_\nu - 1\}}{n - \sum_{\nu \le j} x_\nu}$ of
$\prod_j \prod_{m \in M_j} (r_j + m)$. -/
def multiparamNoncentralStirlingFirst {A : Type*} [CommSemiring A] {k : ℕ}
    (n : ℕ) (x : Fin k → ℕ) (r : Fin k → A) : A :=
  ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
      (Finset.range (remainingTrials n x j)).powersetCard (stageFailures n x j)),
    ∏ j : Fin k, ∏ m ∈ M j, (r j + (m : A))

/-- Explicit unfolding of `Combinatorics.multiparamNoncentralStirlingFirst`. -/
lemma multiparamNoncentralStirlingFirst_def {A : Type*} [CommSemiring A] {k : ℕ}
    (n : ℕ) (x : Fin k → ℕ) (r : Fin k → A) :
    multiparamNoncentralStirlingFirst n x r =
      ∑ M ∈ Fintype.piFinset (fun j : Fin k ↦
          (Finset.range (remainingTrials n x j)).powersetCard (stageFailures n x j)),
        ∏ j : Fin k, ∏ m ∈ M j, (r j + (m : A)) :=
  rfl

/-- Factorization of `Combinatorics.multiparamNoncentralStirlingFirst` as a product over stages
`j : Fin k` of elementary symmetric sums of `r j + m` over
`Finset.range (remainingTrials n x j)`. -/
theorem multiparamNoncentralStirlingFirst_eq_prod_sum {A : Type*} [CommSemiring A] {k : ℕ}
    (n : ℕ) (x : Fin k → ℕ) (r : Fin k → A) :
    multiparamNoncentralStirlingFirst n x r =
      ∏ j : Fin k,
        ∑ M ∈ (Finset.range (remainingTrials n x j)).powersetCard (stageFailures n x j),
          ∏ m ∈ M, (r j + (m : A)) := by
  rw [multiparamNoncentralStirlingFirst_def]
  exact (Finset.prod_univ_sum _ fun j (S : Finset ℕ) ↦ ∏ m ∈ S, (r j + (m : A))).symm

/-- Whenever `∑ j, x j ≤ n`, `Combinatorics.multiparamNoncentralStirlingFirst` factors as the
product across stages `j : Fin k` of univariate signless noncentral Stirling numbers
`Combinatorics.noncentralStirlingFirst (r j) (remainingTrials n x j) (x j)`. -/
theorem multiparamNoncentralStirlingFirst_eq_prod_noncentralStirlingFirst
    {A : Type*} [CommSemiring A] {k : ℕ} {n : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j, x j ≤ n) (r : Fin k → A) :
    multiparamNoncentralStirlingFirst n x r =
      ∏ j : Fin k, noncentralStirlingFirst (r j) (remainingTrials n x j) (x j) := by
  rw [multiparamNoncentralStirlingFirst_eq_prod_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [noncentralStirlingFirst_eq_sum_powersetCard (r j) (le_remainingTrials_of_sum_le hx j),
    remainingTrials_sub_eq_stageFailures]

/-- Ring homomorphisms preserve `Combinatorics.multiparamNoncentralStirlingFirst`. -/
theorem map_multiparamNoncentralStirlingFirst {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {k : ℕ} (n : ℕ) (x : Fin k → ℕ) (r : Fin k → A) :
    f (multiparamNoncentralStirlingFirst n x r) =
      multiparamNoncentralStirlingFirst n x (fun j ↦ f (r j)) := by
  simp only [multiparamNoncentralStirlingFirst_def, map_sum, map_prod, map_add, map_natCast]

/-- Specializing `Combinatorics.multiparamNoncentralStirlingFirst` at `r = 0` recovers the cast of
`Combinatorics.multiparamStirlingFirst`. -/
@[simp, grind =]
theorem multiparamNoncentralStirlingFirst_zero_right {A : Type*} [CommSemiring A] {k : ℕ}
    (n : ℕ) (x : Fin k → ℕ) :
    multiparamNoncentralStirlingFirst n x (0 : Fin k → A) = (multiparamStirlingFirst n x : A) := by
  rw [multiparamNoncentralStirlingFirst_eq_prod_sum, multiparamStirlingFirst_eq_prod_sum]
  push_cast
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa only [Pi.zero_apply, zero_add] using
    (sum_powersetCard_Ico_eq_range (A := A) (remainingTrials n x j) (stageFailures n x j)).symm

/-- Strict positivity of real `Combinatorics.multiparamNoncentralStirlingFirst` when every
noncentrality parameter satisfies `0 < r j` (allowing `x j = 0` as well as `x j ≥ 1`). -/
theorem multiparamNoncentralStirlingFirst_pos {k : ℕ} (n : ℕ) (x : Fin k → ℕ)
    {r : Fin k → ℝ} (hr : ∀ j, 0 < r j) :
    0 < multiparamNoncentralStirlingFirst n x r := by
  rw [multiparamNoncentralStirlingFirst_eq_prod_sum]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hle : stageFailures n x j ≤ (Finset.range (remainingTrials n x j)).card := by
    rw [Finset.card_range, ← remainingTrials_sub_eq_stageFailures]
    exact Nat.sub_le _ _
  have hne : ((Finset.range (remainingTrials n x j)).powersetCard (stageFailures n x j)).Nonempty :=
    Finset.powersetCard_nonempty.mpr hle
  exact Finset.sum_pos (fun M _ ↦ Finset.prod_pos fun m _ ↦
    add_pos_of_pos_of_nonneg (hr j) (Nat.cast_nonneg m)) hne

/-- For a single stage (`k = 1`), `Combinatorics.multiparamNoncentralStirlingFirst` reduces to the
elementary symmetric sum of `(r 0 + m)` over `(n - x 0)`-subsets of `Finset.range n`. -/
theorem multiparamNoncentralStirlingFirst_fin_one_eq_sum {A : Type*} [CommSemiring A]
    (n : ℕ) (x : Fin 1 → ℕ) (r : Fin 1 → A) :
    multiparamNoncentralStirlingFirst n x r =
      ∑ M ∈ (Finset.range n).powersetCard (n - x 0), ∏ m ∈ M, (r 0 + (m : A)) := by
  rw [multiparamNoncentralStirlingFirst_eq_prod_sum, Fin.prod_univ_one, remainingTrials_fin_one,
    stageFailures_fin_one]

/-- For a single stage (`k = 1`) and `x 0 ≤ n`, `Combinatorics.multiparamNoncentralStirlingFirst`
coincides with the univariate signless noncentral Stirling number
`Combinatorics.noncentralStirlingFirst (r 0) n (x 0)`. -/
theorem multiparamNoncentralStirlingFirst_fin_one {A : Type*} [CommSemiring A]
    {n : ℕ} (x : Fin 1 → ℕ) (r : Fin 1 → A) (hx : x 0 ≤ n) :
    multiparamNoncentralStirlingFirst n x r = noncentralStirlingFirst (r 0) n (x 0) := by
  rw [multiparamNoncentralStirlingFirst_fin_one_eq_sum,
    ← noncentralStirlingFirst_eq_sum_powersetCard (r 0) hx]

end Combinatorics

/-! ### Noncentral lined-cells urn probability model -/

namespace ProbabilityTheory

open MeasureTheory

noncomputable section

/-- Stagewise trial success probabilities $p_{j, i} = \theta_j / (\theta_j + r_j + i)$ in the
noncentral lined-cells Pólya-type urn model for $\theta_j > 0$, $r_j \ge 0$, and $0$-indexed trial
$i \in \mathbb{N}$. -/
def noncentralUrnProb {k : ℕ} (θ r : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j) :
    Fin k → ℕ → unitInterval :=
  fun j i ↦ ⟨θ j / (θ j + r j + (i : ℝ)),
    ⟨div_nonneg (hθ j).le
        (add_nonneg (add_nonneg (hθ j).le (hr j)) (Nat.cast_nonneg i)),
      div_le_one_of_le₀
        (by linarith [hr j, Nat.cast_nonneg (α := ℝ) i])
        (add_nonneg (add_nonneg (hθ j).le (hr j)) (Nat.cast_nonneg i))⟩⟩

lemma noncentralUrnProb_def {k : ℕ} (θ r : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j)
    (j : Fin k) (i : ℕ) :
    noncentralUrnProb θ r hθ hr j i = ⟨θ j / (θ j + r j + (i : ℝ)),
      ⟨div_nonneg (hθ j).le
          (add_nonneg (add_nonneg (hθ j).le (hr j)) (Nat.cast_nonneg i)),
        div_le_one_of_le₀
          (by linarith [hr j, Nat.cast_nonneg (α := ℝ) i])
          (add_nonneg (add_nonneg (hθ j).le (hr j)) (Nat.cast_nonneg i))⟩⟩ :=
  rfl

@[simp]
theorem coe_noncentralUrnProb {k : ℕ} (θ r : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j)
    (j : Fin k) (i : ℕ) :
    (noncentralUrnProb θ r hθ hr j i : ℝ) = θ j / (θ j + r j + (i : ℝ)) :=
  rfl

/-- Complementary single-trial failure probability
$1 - p_{j, i} = (r_j + i) / (\theta_j + r_j + i)$ in the noncentral lined-cells urn model. -/
theorem one_sub_coe_noncentralUrnProb {k : ℕ} (θ r : Fin k → ℝ)
    (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j) (j : Fin k) (i : ℕ) :
    1 - (noncentralUrnProb θ r hθ hr j i : ℝ) = (r j + (i : ℝ)) / (θ j + r j + (i : ℝ)) := by
  rw [coe_noncentralUrnProb]
  have hden : θ j + r j + (i : ℝ) ≠ 0 := by
    have : 0 < θ j + r j + (i : ℝ) := by linarith [hθ j, hr j, Nat.cast_nonneg (α := ℝ) i]
    exact this.ne'
  field_simp
  ring

@[simp]
theorem noncentralUrnProb_zero_right {k : ℕ} (θ : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) :
    noncentralUrnProb θ 0 hθ (fun _ ↦ le_rfl) = centralUrnProb θ hθ := by
  funext j i
  ext
  simp [coe_noncentralUrnProb, coe_centralUrnProb]

/-- Physical ball-ratio derivation of `ProbabilityTheory.noncentralUrnProb`: in cell `j` initially
holding `m j > 0` balls of color $c_{1:j}$ and `b j ≥ 0` balls of color $c_{2:j}$ after `i`
batches of `s > 0` red balls have been added, the proportions of color-$c_{1:j}$ and
non-$c_{1:j}$ balls equal `noncentralUrnProb (fun ν ↦ m ν / s) (fun ν ↦ b ν / s) _ _ j i` and
its complement. -/
theorem noncentralUrnProb_ball_ratio {k : ℕ} (m b : Fin k → ℝ) (s : ℝ)
    (hm : ∀ j, 0 < m j) (hb : ∀ j, 0 ≤ b j) (hs : 0 < s) (j : Fin k) (i : ℕ) :
    m j / (m j + b j + (i : ℝ) * s) =
      (noncentralUrnProb (fun ν ↦ m ν / s) (fun ν ↦ b ν / s)
        (fun ν ↦ div_pos (hm ν) hs) (fun ν ↦ div_nonneg (hb ν) hs.le) j i : ℝ) ∧
    (b j + (i : ℝ) * s) / (m j + b j + (i : ℝ) * s) =
      1 - (noncentralUrnProb (fun ν ↦ m ν / s) (fun ν ↦ b ν / s)
        (fun ν ↦ div_pos (hm ν) hs) (fun ν ↦ div_nonneg (hb ν) hs.le) j i : ℝ) := by
  rw [one_sub_coe_noncentralUrnProb, coe_noncentralUrnProb]
  have hs0 : s ≠ 0 := hs.ne'
  have hden1 : m j + b j + (i : ℝ) * s ≠ 0 := by
    have : 0 < m j + b j + (i : ℝ) * s := by
      linarith [hm j, hb j, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hs.le]
    exact this.ne'
  have hden2 : m j / s + b j / s + (i : ℝ) ≠ 0 := by
    have : 0 < m j / s + b j / s + (i : ℝ) := by
      linarith [div_pos (hm j) hs, div_nonneg (hb j) hs.le, Nat.cast_nonneg (α := ℝ) i]
    exact this.ne'
  constructor <;> field_simp

/-- Single-trial success event probability $P(A_{j, i}) = \theta_j / (\theta_j + r_j + i)$ under
`chainTrialMeasure (noncentralUrnProb θ r hθ hr)`. -/
theorem chainTrialMeasure_noncentralUrnProb_event {k n : ℕ} (θ r : Fin k → ℝ)
    (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j) (j : Fin k) (i : Fin n) :
    (chainTrialMeasure (n := n) (noncentralUrnProb θ r hθ hr)).real (chainTrialEvent j i) =
      θ j / (θ j + r j + (i.1 : ℝ)) := by
  rw [chainTrialMeasure_real_chainTrialEvent, coe_noncentralUrnProb]

/-- Single-trial failure event probability $P(A'_{j, i}) = (r_j + i) / (\theta_j + r_j + i)$ under
`chainTrialMeasure (noncentralUrnProb θ r hθ hr)`. -/
theorem chainTrialMeasure_noncentralUrnProb_event_compl {k n : ℕ} (θ r : Fin k → ℝ)
    (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j) (j : Fin k) (i : Fin n) :
    (chainTrialMeasure (n := n) (noncentralUrnProb θ r hθ hr)).real (chainTrialEvent j i)ᶜ =
      (r j + (i.1 : ℝ)) / (θ j + r j + (i.1 : ℝ)) := by
  rw [chainTrialMeasure_real_chainTrialEvent_compl, one_sub_coe_noncentralUrnProb]

/-- Product factorization of the probability of any joint stagewise choice of success index sets
`S j` and complementary failure index sets `(S j)ᶜ` in the noncentral lined-cells urn model. -/
theorem chainTrialMeasure_noncentralUrnProb_iInter_stage_events {k n : ℕ}
    (θ r : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j) (x : Fin k → ℕ)
    (S : ∀ j : Fin k, Finset (Fin (Combinatorics.remainingTrials n x j))) :
    (chainTrialMeasure (n := n) (noncentralUrnProb θ r hθ hr)).real
      (⋂ j : Fin k,
        (⋂ i ∈ S j,
          chainTrialEvent j ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩) ∩
        (⋂ i ∈ (S j)ᶜ,
          (chainTrialEvent j
            ⟨i.1, lt_of_lt_of_le i.2 (Combinatorics.remainingTrials_le n x j)⟩)ᶜ)) =
      ∏ j : Fin k,
        (∏ i ∈ S j, (θ j / (θ j + r j + (i.1 : ℝ)))) *
          (∏ i ∈ (S j)ᶜ, ((r j + (i.1 : ℝ)) / (θ j + r j + (i.1 : ℝ)))) := by
  rw [chainTrialMeasure_real_iInter_stage_events]
  simp_rw [one_sub_coe_noncentralUrnProb, coe_noncentralUrnProb]

/-- Exact joint probability mass function of the noncentral lined-cells urn model in terms of
`Combinatorics.multiparamNoncentralStirlingFirst` and falling Pochhammer denominators, valid for
every count vector `x` in the simplex `∑ j, x j ≤ n` (including coordinates with `x j = 0`). -/
theorem chainTrialMeasure_noncentralUrnProb_pmf {k n : ℕ}
    (θ r : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j)
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (n := n) (noncentralUrnProb θ r hθ hr)).real
      {ω | chainSuccessCount n ω = x} =
      ((∏ j : Fin k, (θ j) ^ (x j)) /
        ∏ j : Fin k,
          (descPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval
            (θ j + r j + (Combinatorics.remainingTrials n x j : ℝ) - 1)) *
      Combinatorics.multiparamNoncentralStirlingFirst n x r := by
  rw [chainTrialMeasure_real_chainSuccessCount_eq_prod_sum_failures
    (noncentralUrnProb θ r hθ hr) hx]
  simp_rw [one_sub_coe_noncentralUrnProb, coe_noncentralUrnProb]
  have hstage : ∀ j : Fin k,
      (∑ T ∈ (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
            (Combinatorics.stageFailures n x j),
          (∏ i ∈ Finset.range (Combinatorics.remainingTrials n x j) \ T,
              (θ j / (θ j + r j + (i : ℝ)))) *
            (∏ i ∈ T, ((r j + (i : ℝ)) / (θ j + r j + (i : ℝ))))) =
        ((θ j) ^ (x j) /
          (descPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval
            (θ j + r j + (Combinatorics.remainingTrials n x j : ℝ) - 1)) *
        ∑ M ∈ (Finset.range (Combinatorics.remainingTrials n x j)).powersetCard
            (Combinatorics.stageFailures n x j), ∏ m ∈ M, (r j + (m : ℝ)) := by
    intro j
    simpa only [Combinatorics.remainingTrials_sub_eq_stageFailures] using
      stage_failure_sum_div_eq (hθ j) (hr j) (Combinatorics.le_remainingTrials_of_sum_le hx j)
  rw [Finset.prod_congr rfl fun j _ ↦ hstage j, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Combinatorics.multiparamNoncentralStirlingFirst_eq_prod_sum]

/-- Rising-Pochhammer form of the noncentral lined-cells urn probability mass function. -/
theorem chainTrialMeasure_noncentralUrnProb_pmf_ascPochhammer {k n : ℕ}
    (θ r : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j)
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (n := n) (noncentralUrnProb θ r hθ hr)).real
      {ω | chainSuccessCount n ω = x} =
      ((∏ j : Fin k, (θ j) ^ (x j)) /
        ∏ j : Fin k,
          (ascPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval
            (θ j + r j)) *
      Combinatorics.multiparamNoncentralStirlingFirst n x r := by
  rw [chainTrialMeasure_noncentralUrnProb_pmf θ r hθ hr hx]
  simp_rw [Combinatorics.eval_descPochhammer_add_nat_sub_one]

/-- Strict positivity of the noncentral lined-cells urn probability mass function across the entire
simplex `∑ j, x j ≤ n` when `0 < θ j` and `0 < r j` for all `j`. -/
theorem chainTrialMeasure_noncentralUrnProb_pmf_pos {k n : ℕ}
    (θ r : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 < r j)
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    0 < (chainTrialMeasure (n := n) (noncentralUrnProb θ r hθ (fun j ↦ (hr j).le))).real
      {ω | chainSuccessCount n ω = x} := by
  rw [chainTrialMeasure_noncentralUrnProb_pmf_ascPochhammer θ r hθ (fun j ↦ (hr j).le) hx]
  exact mul_pos (div_pos (Finset.prod_pos fun j _ ↦ pow_pos (hθ j) _)
    (Finset.prod_pos fun j _ ↦
      ascPochhammer_eval_pos (hθ j) (hr j).le (Combinatorics.remainingTrials n x j)))
    (Combinatorics.multiparamNoncentralStirlingFirst_pos n x hr)

/-- Normalization of the closed-form multiparameter noncentral Stirling probability mass function
over the full simplex `∑ j, x j ≤ n`. -/
theorem sum_chainTrialMeasure_noncentralUrnProb_pmf {k n : ℕ}
    (θ r : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin k → Fin (n + 1) ↦ ∑ j, (x j : ℕ) ≤ n),
      (((∏ j : Fin k, (θ j) ^ (x j : ℕ)) /
        ∏ j : Fin k,
          (descPochhammer ℝ
            (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j)).eval
            (θ j + r j + (Combinatorics.remainingTrials n (fun ν ↦ (x ν : ℕ)) j : ℝ) - 1)) *
      Combinatorics.multiparamNoncentralStirlingFirst n (fun ν ↦ (x ν : ℕ)) r) = 1 := by
  refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans
    (sum_chainTrialMeasure_real_chainSuccessCount (n := n) (noncentralUrnProb θ r hθ hr))
  exact (chainTrialMeasure_noncentralUrnProb_pmf θ r hθ hr (Finset.mem_filter.mp hx).2).symm

/-- Probability mass function under the shifted trial success probabilities
$p_{j, i} = \theta_j / (\theta_j + (r_j + 1) + i) = \theta_j / (\theta_j + r_j + (i + 1))$: the
joint count distribution has shifted noncentrality parameter `fun j ↦ r j + 1`. -/
theorem chainTrialMeasure_shiftedNoncentralUrnProb_pmf {k n : ℕ}
    (θ r : Fin k → ℝ) (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j)
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    (chainTrialMeasure (n := n)
      (noncentralUrnProb θ (fun j ↦ r j + 1) hθ
        (fun j ↦ add_nonneg (hr j) zero_le_one))).real
      {ω | chainSuccessCount n ω = x} =
      ((∏ j : Fin k, (θ j) ^ (x j)) /
        ∏ j : Fin k,
          (descPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval
            (θ j + r j + (Combinatorics.remainingTrials n x j : ℝ))) *
      Combinatorics.multiparamNoncentralStirlingFirst n x (fun j ↦ r j + 1) := by
  rw [chainTrialMeasure_noncentralUrnProb_pmf θ (fun j ↦ r j + 1) hθ
    (fun j ↦ add_nonneg (hr j) zero_le_one) hx]
  congr 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  ring

/-- On any probability space carrying mutually independent Bernoulli trials `B j i` with success
probabilities `θ j / (θ j + r j + i)`, the sequential count vector `chainSuccessCount n` has the
multiparameter noncentral Stirling probability mass function. -/
theorem iIndepFun.measureReal_noncentralUrnProb_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k n : ℕ}
    {θ r : Fin k → ℝ} (hθ : ∀ j, 0 < θ j) (hr : ∀ j, 0 ≤ r j)
    {B : Fin k → Fin n → Ω → Bool}
    (hindep : iIndepFun (fun (ji : Fin k × Fin n) ↦ B ji.1 ji.2) μ)
    (hmeas : ∀ j i, Measurable (B j i))
    (hprob : ∀ j i, μ.real {ω | B j i ω = true} = θ j / (θ j + r j + (i.1 : ℝ)))
    {x : Fin k → ℕ} (hx : ∑ j, x j ≤ n) :
    μ.real {ω | chainSuccessCount n (fun j i ↦ B j i ω) = x} =
      ((∏ j : Fin k, (θ j) ^ (x j)) /
        ∏ j : Fin k,
          (descPochhammer ℝ (Combinatorics.remainingTrials n x j)).eval
            (θ j + r j + (Combinatorics.remainingTrials n x j : ℝ) - 1)) *
      Combinatorics.multiparamNoncentralStirlingFirst n x r := by
  rw [iIndepFun.measureReal_chainSuccessCount_eq hindep (p := noncentralUrnProb θ r hθ hr) hmeas
    (fun j i ↦ by rw [hprob, coe_noncentralUrnProb]),
    chainTrialMeasure_noncentralUrnProb_pmf θ r hθ hr hx]

end

end ProbabilityTheory

/-! ### Source-discrepancy counterexamples and non-degenerate intended-domain witness -/

namespace Combinatorics

open ProbabilityTheory

/-- On concrete parameters $k = 1$, $n = 2$, $x = (1)$, $r = (1)$, $\theta = (1)$ satisfying all
standing hypotheses ($1 \le k$, $1 \le x_j$, $\sum_j x_j \le n$, $\theta_j > 0$, $r_j > 0$):
1. summing $\prod_{m \in M} (1 + m)$ over `(Finset.Ico 1 (remainingTrials 2 ![1] 0)).powersetCard`
   gives `2`, whereas the univariate signless noncentral Stirling number
   `noncentralStirlingFirst (1 : ℝ) 2 1` (and `multiparamNoncentralStirlingFirst 2 ![1] ![1]`)
   equals `3 ≠ 2`;
2. the noncentral lined-cells urn probability of observing `x = ![1]` equals `1 / 2` (matching
   numerator `3` over `(1 + 1) * (1 + 1 + 1) = 6`, not `2 / 6 = 1 / 3`), while under the shifted
   probabilities $\theta_1 / (\theta_1 + r_1 + (i + 1))$ the probability equals `5 / 12`
   (numerator `5 ≠ 2` over `3 * 4 = 12`). -/
theorem noncentralStirling_literal_def3_counterexample :
    (1 ≤ (1 : ℕ)) ∧
    (∀ j : Fin 1, 1 ≤ (![1] : Fin 1 → ℕ) j) ∧
    (∑ j : Fin 1, (![1] : Fin 1 → ℕ) j ≤ 2) ∧
    (∀ j : Fin 1, 0 < (![(1 : ℝ)] : Fin 1 → ℝ) j) ∧
    (∑ M ∈ (Finset.Ico 1 (remainingTrials 2 ![1] 0)).powersetCard (stageFailures 2 ![1] 0),
        ∏ m ∈ M, ((1 : ℝ) + (m : ℝ)) = 2) ∧
    (noncentralStirlingFirst (1 : ℝ) 2 1 = 3) ∧
    (multiparamNoncentralStirlingFirst 2 ![1] ![(1 : ℝ)] = 3) ∧
    (noncentralStirlingFirst (1 : ℝ) 2 1 ≠
      ∑ M ∈ (Finset.Ico 1 (remainingTrials 2 ![1] 0)).powersetCard (stageFailures 2 ![1] 0),
        ∏ m ∈ M, ((1 : ℝ) + (m : ℝ))) ∧
    ((chainTrialMeasure (n := 2)
        (noncentralUrnProb ![(1 : ℝ)] ![(1 : ℝ)]
          (fun j ↦ by fin_cases j; norm_num) (fun j ↦ by fin_cases j; norm_num))).real
        {ω | chainSuccessCount 2 ω = ![1]} = 1 / 2) ∧
    ((chainTrialMeasure (n := 2)
        (noncentralUrnProb ![(1 : ℝ)] (fun j ↦ (![(1 : ℝ)] : Fin 1 → ℝ) j + 1)
          (fun j ↦ by fin_cases j; norm_num) (fun j ↦ by fin_cases j; norm_num))).real
        {ω | chainSuccessCount 2 ω = ![1]} = 5 / 12) := by
  have hx : ∑ j : Fin 1, (![1] : Fin 1 → ℕ) j ≤ 2 := by simp
  have hlit :
      ∑ M ∈ (Finset.Ico 1 (remainingTrials 2 ![1] 0)).powersetCard (stageFailures 2 ![1] 0),
        ∏ m ∈ M, ((1 : ℝ) + (m : ℝ)) = 2 := by
    rw [remainingTrials_fin_one, stageFailures_fin_one]
    simp only [Matrix.cons_val_zero]
    have hpow : (Finset.Ico 1 2).powersetCard 1 = {{1}} := by decide
    rw [hpow]
    norm_num
  have hnc : noncentralStirlingFirst (1 : ℝ) 2 1 = 3 := by
    simp only [noncentralStirlingFirst_succ_succ, noncentralStirlingFirst_succ_zero,
      noncentralStirlingFirst_self]
    norm_num
  have hmnc : multiparamNoncentralStirlingFirst 2 ![1] ![(1 : ℝ)] = 3 := by
    rw [multiparamNoncentralStirlingFirst_fin_one ![1] ![(1 : ℝ)] (by norm_num)]
    simpa using hnc
  have hpmf1 :
      (chainTrialMeasure (n := 2)
        (noncentralUrnProb ![(1 : ℝ)] ![(1 : ℝ)]
          (fun j ↦ by fin_cases j; norm_num) (fun j ↦ by fin_cases j; norm_num))).real
        {ω | chainSuccessCount 2 ω = ![1]} = 1 / 2 := by
    rw [chainTrialMeasure_noncentralUrnProb_pmf_ascPochhammer _ _ _ _ hx, hmnc,
      Fin.prod_univ_one, Fin.prod_univ_one, remainingTrials_fin_one,
      eval_ascPochhammer_eq_prod_range]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Matrix.cons_val_zero]
    norm_num
  have hpmf2 :
      (chainTrialMeasure (n := 2)
        (noncentralUrnProb ![(1 : ℝ)] (fun j ↦ (![(1 : ℝ)] : Fin 1 → ℝ) j + 1)
          (fun j ↦ by fin_cases j; norm_num) (fun j ↦ by fin_cases j; norm_num))).real
        {ω | chainSuccessCount 2 ω = ![1]} = 5 / 12 := by
    rw [chainTrialMeasure_noncentralUrnProb_pmf_ascPochhammer _ _ _ _ hx,
      multiparamNoncentralStirlingFirst_fin_one ![1] _ (by norm_num),
      Fin.prod_univ_one, Fin.prod_univ_one, remainingTrials_fin_one,
      eval_ascPochhammer_eq_prod_range]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Matrix.cons_val_zero,
      noncentralStirlingFirst_succ_succ, noncentralStirlingFirst_succ_zero,
      noncentralStirlingFirst_self]
    norm_num
  refine ⟨le_rfl, fun j ↦ by fin_cases j; norm_num, hx,
    fun j ↦ by fin_cases j; norm_num, hlit, hnc, hmnc, ?_, hpmf1, hpmf2⟩
  rw [hnc, hlit]
  norm_num

/-- On concrete parameters $k = 2$, $n = 4$, $x = (1, 1)$, $r = (1, 2)$ satisfying all standing
hypotheses ($1 \le k$, $1 \le x_j$, $\sum_j x_j \le n$, $r_j > 0$), replacing the stage parameter
$r_j$ by $r_0$ on the smallest element $m_{j, 1}$ of each failure combination $M_j$ yields `750`
(on `Finset.range`) and `192` (on `Finset.Ico 1`), both strictly disagreeing with
`multiparamNoncentralStirlingFirst 4 ![1, 1] ![(1 : ℝ), 2] = 1300`. -/
theorem noncentralStirling_literal_stage_index_counterexample :
    (1 ≤ (2 : ℕ)) ∧
    (∀ j : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) j) ∧
    (∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j ≤ 4) ∧
    (∀ j : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) j) ∧
    (multiparamNoncentralStirlingFirst 4 ![1, 1] ![(1 : ℝ), 2] = 1300) ∧
    (∑ M ∈ Fintype.piFinset (fun j : Fin 2 ↦
        (Finset.range (remainingTrials 4 ![1, 1] j)).powersetCard (stageFailures 4 ![1, 1] j)),
      ∏ j : Fin 2,
        (if h : (M j).Nonempty then
          ((![(1 : ℝ), 2] : Fin 2 → ℝ) 0 + ((M j).min' h : ℝ)) *
            ∏ m ∈ (M j).erase ((M j).min' h), ((![(1 : ℝ), 2] : Fin 2 → ℝ) j + (m : ℝ))
        else 1) = 750) ∧
    (∑ M ∈ Fintype.piFinset (fun j : Fin 2 ↦
        (Finset.Ico 1 (remainingTrials 4 ![1, 1] j)).powersetCard (stageFailures 4 ![1, 1] j)),
      ∏ j : Fin 2,
        (if h : (M j).Nonempty then
          ((![(1 : ℝ), 2] : Fin 2 → ℝ) 0 + ((M j).min' h : ℝ)) *
            ∏ m ∈ (M j).erase ((M j).min' h), ((![(1 : ℝ), 2] : Fin 2 → ℝ) j + (m : ℝ))
        else 1) = 192) ∧
    ((750 : ℝ) ≠ multiparamNoncentralStirlingFirst 4 ![1, 1] ![(1 : ℝ), 2]) ∧
    ((192 : ℝ) ≠ multiparamNoncentralStirlingFirst 4 ![1, 1] ![(1 : ℝ), 2]) := by
  have hx : ∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j ≤ 4 := by
    simp [Fin.sum_univ_two]
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  have hrem0 : remainingTrials 4 ![1, 1] 0 = 4 := by
    simp [remainingTrials_def, prefixSum_def, hIio0]
  have hrem1 : remainingTrials 4 ![1, 1] 1 = 3 := by
    simp [remainingTrials_def, prefixSum_def, hIio1]
  have hsf0 : stageFailures 4 ![1, 1] 0 = 3 := by
    rw [← remainingTrials_sub_eq_stageFailures, hrem0]
    rfl
  have hsf1 : stageFailures 4 ![1, 1] 1 = 2 := by
    rw [← remainingTrials_sub_eq_stageFailures, hrem1]
    rfl
  have hmnc : multiparamNoncentralStirlingFirst 4 ![1, 1] ![(1 : ℝ), 2] = 1300 := by
    rw [multiparamNoncentralStirlingFirst_eq_prod_noncentralStirlingFirst hx, Fin.prod_univ_two,
      hrem0, hrem1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      noncentralStirlingFirst_succ_succ, noncentralStirlingFirst_succ_zero,
      noncentralStirlingFirst_self]
    norm_num
  have hcast1 : ∀ S : Finset ℕ,
      (if h : S.Nonempty then
        ((1 : ℝ) + (S.min' h : ℝ)) * ∏ m ∈ S.erase (S.min' h), ((1 : ℝ) + (m : ℝ))
      else 1) =
      ((if h : S.Nonempty then
        (1 + S.min' h) * ∏ m ∈ S.erase (S.min' h), (1 + m)
      else 1 : ℕ) : ℝ) := by
    intro S
    split_ifs with h <;> simp
  have hcast2 : ∀ S : Finset ℕ,
      (if h : S.Nonempty then
        ((1 : ℝ) + (S.min' h : ℝ)) * ∏ m ∈ S.erase (S.min' h), ((2 : ℝ) + (m : ℝ))
      else 1) =
      ((if h : S.Nonempty then
        (1 + S.min' h) * ∏ m ∈ S.erase (S.min' h), (2 + m)
      else 1 : ℕ) : ℝ) := by
    intro S
    split_ifs with h <;> simp
  have hlit_range :
      ∑ M ∈ Fintype.piFinset (fun j : Fin 2 ↦
          (Finset.range (remainingTrials 4 ![1, 1] j)).powersetCard (stageFailures 4 ![1, 1] j)),
        ∏ j : Fin 2,
          (if h : (M j).Nonempty then
            ((![(1 : ℝ), 2] : Fin 2 → ℝ) 0 + ((M j).min' h : ℝ)) *
              ∏ m ∈ (M j).erase ((M j).min' h), ((![(1 : ℝ), 2] : Fin 2 → ℝ) j + (m : ℝ))
          else 1) = 750 := by
    have hnat :
        (∑ S ∈ (Finset.range 4).powersetCard 3,
            if h : S.Nonempty then (1 + S.min' h) * ∏ m ∈ S.erase (S.min' h), (1 + m) else 1) *
          (∑ S ∈ (Finset.range 3).powersetCard 2,
            if h : S.Nonempty then (1 + S.min' h) * ∏ m ∈ S.erase (S.min' h), (2 + m) else 1) =
          750 := by decide
    rw [← Finset.prod_univ_sum _ (fun (j : Fin 2) (S : Finset ℕ) ↦
        if h : S.Nonempty then
          ((![(1 : ℝ), 2] : Fin 2 → ℝ) 0 + (S.min' h : ℝ)) *
            ∏ m ∈ S.erase (S.min' h), ((![(1 : ℝ), 2] : Fin 2 → ℝ) j + (m : ℝ))
        else 1),
      Fin.prod_univ_two, hrem0, hrem1, hsf0, hsf1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp_rw [hcast1, hcast2, ← Nat.cast_sum, ← Nat.cast_mul, hnat]
    norm_num
  have hlit_ico :
      ∑ M ∈ Fintype.piFinset (fun j : Fin 2 ↦
          (Finset.Ico 1 (remainingTrials 4 ![1, 1] j)).powersetCard (stageFailures 4 ![1, 1] j)),
        ∏ j : Fin 2,
          (if h : (M j).Nonempty then
            ((![(1 : ℝ), 2] : Fin 2 → ℝ) 0 + ((M j).min' h : ℝ)) *
              ∏ m ∈ (M j).erase ((M j).min' h), ((![(1 : ℝ), 2] : Fin 2 → ℝ) j + (m : ℝ))
          else 1) = 192 := by
    have hnat :
        (∑ S ∈ (Finset.Ico 1 4).powersetCard 3,
            if h : S.Nonempty then (1 + S.min' h) * ∏ m ∈ S.erase (S.min' h), (1 + m) else 1) *
          (∑ S ∈ (Finset.Ico 1 3).powersetCard 2,
            if h : S.Nonempty then (1 + S.min' h) * ∏ m ∈ S.erase (S.min' h), (2 + m) else 1) =
          192 := by decide
    rw [← Finset.prod_univ_sum _ (fun (j : Fin 2) (S : Finset ℕ) ↦
        if h : S.Nonempty then
          ((![(1 : ℝ), 2] : Fin 2 → ℝ) 0 + (S.min' h : ℝ)) *
            ∏ m ∈ S.erase (S.min' h), ((![(1 : ℝ), 2] : Fin 2 → ℝ) j + (m : ℝ))
        else 1),
      Fin.prod_univ_two, hrem0, hrem1, hsf0, hsf1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp_rw [hcast1, hcast2, ← Nat.cast_sum, ← Nat.cast_mul, hnat]
    norm_num
  refine ⟨by norm_num, fun j ↦ by fin_cases j <;> norm_num, hx,
    fun j ↦ by fin_cases j <;> norm_num, hmnc, hlit_range, hlit_ico, ?_, ?_⟩ <;>
  · rw [hmnc]
    norm_num

/-- Non-degenerate two-stage ($k = 2$, $n = 4$, $x = (1, 2)$, $\theta = (1, 2)$, $r = (1, 2)$)
witness verifying simultaneous satisfiability of all hypotheses and explicit evaluation of both
`multiparamStirlingFirst` (`18`), `multiparamNoncentralStirlingFirst` (`450`), and their
associated lined-cells urn probability mass functions (`1 / 8` in both models). -/
theorem multiparamStirling_intended_domain_witness :
    (1 ≤ (2 : ℕ)) ∧
    (∀ j : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) j) ∧
    (∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j ≤ 4) ∧
    (∀ j : Fin 2, 0 < stageFailures 4 ![1, 2] j) ∧
    (∀ j : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) j) ∧
    (multiparamStirlingFirst 4 ![1, 2] = 18) ∧
    (multiparamNoncentralStirlingFirst 4 ![1, 2] ![(1 : ℝ), 2] = 450) ∧
    ((chainTrialMeasure (n := 4)
        (centralUrnProb ![(1 : ℝ), 2] (fun j ↦ by fin_cases j <;> norm_num))).real
        {ω | chainSuccessCount 4 ω = ![1, 2]} = 1 / 8) ∧
    ((chainTrialMeasure (n := 4)
        (noncentralUrnProb ![(1 : ℝ), 2] ![(1 : ℝ), 2]
          (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num))).real
        {ω | chainSuccessCount 4 ω = ![1, 2]} = 1 / 8) := by
  have hx : ∑ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j ≤ 4 := by
    simp [Fin.sum_univ_two]
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
  have hrem0 : remainingTrials 4 ![1, 2] 0 = 4 := by
    simp [remainingTrials_def, prefixSum_def, hIio0]
  have hrem1 : remainingTrials 4 ![1, 2] 1 = 3 := by
    simp [remainingTrials_def, prefixSum_def, hIio1]
  have hsf : ∀ j : Fin 2, 0 < stageFailures 4 ![1, 2] j := by
    intro j
    fin_cases j
    · change 0 < stageFailures 4 ![1, 2] 0
      rw [← remainingTrials_sub_eq_stageFailures, hrem0]
      norm_num
    · change 0 < stageFailures 4 ![1, 2] 1
      rw [← remainingTrials_sub_eq_stageFailures, hrem1]
      norm_num
  have hst : multiparamStirlingFirst 4 ![1, 2] = 18 := by
    rw [multiparamStirlingFirst_eq_prod_stirlingFirst hx, Fin.prod_univ_two, hrem0, hrem1]
    decide
  have hnc : multiparamNoncentralStirlingFirst 4 ![1, 2] ![(1 : ℝ), 2] = 450 := by
    rw [multiparamNoncentralStirlingFirst_eq_prod_noncentralStirlingFirst hx, Fin.prod_univ_two,
      hrem0, hrem1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      noncentralStirlingFirst_succ_succ, noncentralStirlingFirst_succ_zero,
      noncentralStirlingFirst_self]
    norm_num
  have hpmf_c :
      (chainTrialMeasure (n := 4)
        (centralUrnProb ![(1 : ℝ), 2] (fun j ↦ by fin_cases j <;> norm_num))).real
        {ω | chainSuccessCount 4 ω = ![1, 2]} = 1 / 8 := by
    rw [chainTrialMeasure_centralUrnProb_pmf_ascPochhammer _ _ hx, hst,
      Fin.prod_univ_two, Fin.prod_univ_two, hrem0, hrem1]
    simp only [eval_ascPochhammer_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hpmf_nc :
      (chainTrialMeasure (n := 4)
        (noncentralUrnProb ![(1 : ℝ), 2] ![(1 : ℝ), 2]
          (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num))).real
        {ω | chainSuccessCount 4 ω = ![1, 2]} = 1 / 8 := by
    rw [chainTrialMeasure_noncentralUrnProb_pmf_ascPochhammer _ _ _ _ hx, hnc,
      Fin.prod_univ_two, Fin.prod_univ_two, hrem0, hrem1]
    simp only [eval_ascPochhammer_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  exact ⟨by norm_num, fun j ↦ by fin_cases j <;> norm_num, hx, hsf,
    fun j ↦ by fin_cases j <;> norm_num, hst, hnc, hpmf_c, hpmf_nc⟩

end Combinatorics

end Papers.arxiv_2606_13163
