module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaixuan Ji, Qingyue Zhao, Heyang Zhao,
   Qiwei Di, Quanquan Gu, "Near-Optimal Regret for KL-Regularized Multi-Armed Bandits",
   arXiv:2603.02155 (v1), https://arxiv.org/abs/2603.02155. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2603_02155.TrajectoryTheory
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Hypercube Suboptimality Separation and Sparse-Perturbation Dilution

This module formalizes the geometric and information-theoretic core of the high-regularization
(fast-rate) minimax lower bound of `arXiv:2603.02155v1` under standard Lean axioms:
- continuous base rewards `fastBaseReward` and hypercube-shifted rewards `fastHardReward` over an
  active subset $S \subseteq A$, $[0, 1]$ boundedness, and active-subset existence ($|A| \ge 2$),
- pairwise Hamming suboptimality separation across $\{\pm 1\}^S$ for all $\pi \in \Delta(A)$,
- single-coordinate hypercube flip trajectory KL identity and sum bound $\le 2 t \delta^2$, and
- sparse-perturbation and two-spike $\Theta(\eta \delta^2 / |A|)$ dilution when $\eta \delta \le 1$.

## Main declarations

- `Papers.arxiv_2603_02155.fastBaseReward`, `Papers.arxiv_2603_02155.fastHardReward`,
  `Papers.arxiv_2603_02155.fastHardReward_eq_fastBaseReward`,
  `Papers.arxiv_2603_02155.fastBaseReward_mem_Icc`,
  `Papers.arxiv_2603_02155.fastHardReward_mem_Icc`,
  `Papers.arxiv_2603_02155.exists_active_finset_half`.
- `Papers.arxiv_2603_02155.fast_hypercube_subOptGap_add_ge`.
- `Papers.arxiv_2603_02155.toReal_klDiv_trajMeasure_fastHardReward_flip`,
  `Papers.arxiv_2603_02155.sum_flip_toReal_klDiv_trajMeasure_fastHardReward_le`.
- `Papers.arxiv_2603_02155.add_subOptGap_gibbsPolicy_midpoint`,
  `Papers.arxiv_2603_02155.sparse_subOptGap_midpoint_le`,
  `Papers.arxiv_2603_02155.two_spike_subOptGap_midpoint_eq`,
  `Papers.arxiv_2603_02155.two_spike_subOptGap_dilution_bounds`.

## Source correspondence

- High-regularization dilution:
  `add_subOptGap_gibbsPolicy_midpoint`, `sparse_subOptGap_midpoint_le`,
  `two_spike_subOptGap_midpoint_eq`, `two_spike_subOptGap_dilution_bounds`.
- Hypercube instance design and Step 1 separation: `fastBaseReward`,
  `fastHardReward`, `fastHardReward_eq_fastBaseReward`, `fastBaseReward_mem_Icc`,
  `fastHardReward_mem_Icc`, `exists_active_finset_half`, `fast_hypercube_subOptGap_add_ge`.
- Single-coordinate flip KL decomposition: `toReal_klDiv_trajMeasure_fastHardReward_flip`,
  `sum_flip_toReal_klDiv_trajMeasure_fastHardReward_le`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_02155

/-! ### Continuous and hypercube-shifted hard-instance rewards -/

/-- Continuous base mean-reward instance equal to $1 / 2 + u(a)$ on $S \subseteq A$ and
$1 / 2 + \alpha$ on $A \setminus S$. -/
noncomputable def fastBaseReward {A : Type*} [DecidableEq A] (S : Finset A) (α : ℝ) (u : S → ℝ)
    (a : A) : ℝ :=
  if h : a ∈ S then 1 / 2 + u ⟨a, h⟩ else 1 / 2 + α

lemma fastBaseReward_def {A : Type*} [DecidableEq A] (S : Finset A) (α : ℝ) (u : S → ℝ) :
    fastBaseReward S α u = fun a ↦ if h : a ∈ S then 1 / 2 + u ⟨a, h⟩ else 1 / 2 + α := by rfl

lemma fastBaseReward_apply {A : Type*} [DecidableEq A] (S : Finset A) (α : ℝ) (u : S → ℝ) (a : A) :
    fastBaseReward S α u a = if h : a ∈ S then 1 / 2 + u ⟨a, h⟩ else 1 / 2 + α := by rfl

@[simp] lemma fastBaseReward_of_mem {A : Type*} [DecidableEq A] (S : Finset A) (α : ℝ) (u : S → ℝ)
    {a : A} (ha : a ∈ S) : fastBaseReward S α u a = 1 / 2 + u ⟨a, ha⟩ := by
  simp [fastBaseReward, ha]

@[simp] lemma fastBaseReward_of_notMem {A : Type*} [DecidableEq A] (S : Finset A) (α : ℝ)
    (u : S → ℝ) {a : A} (ha : a ∉ S) : fastBaseReward S α u a = 1 / 2 + α := by
  simp [fastBaseReward, ha]

/-- Hypercube-shifted hard-instance mean reward equal to $1 / 2 + x_a \pm \delta$ for $a \in S$
(with sign determined by $\mu(a) \in \mathrm{Bool}$) and $1 / 2 + \alpha$ for $a \notin S$. -/
noncomputable def fastHardReward {A : Type*} [DecidableEq A] (S : Finset A) (x : S → ℝ) (α δ : ℝ)
    (μ : S → Bool) (a : A) : ℝ :=
  if h : a ∈ S then 1 / 2 + x ⟨a, h⟩ + (if μ ⟨a, h⟩ then δ else -δ) else 1 / 2 + α

lemma fastHardReward_def {A : Type*} [DecidableEq A] (S : Finset A) (x : S → ℝ) (α δ : ℝ)
    (μ : S → Bool) : fastHardReward S x α δ μ = fun a ↦
      if h : a ∈ S then 1 / 2 + x ⟨a, h⟩ + (if μ ⟨a, h⟩ then δ else -δ) else 1 / 2 + α := by rfl

lemma fastHardReward_apply {A : Type*} [DecidableEq A] (S : Finset A) (x : S → ℝ) (α δ : ℝ)
    (μ : S → Bool) (a : A) : fastHardReward S x α δ μ a =
      if h : a ∈ S then 1 / 2 + x ⟨a, h⟩ + (if μ ⟨a, h⟩ then δ else -δ) else 1 / 2 + α := by rfl

@[simp] lemma fastHardReward_of_mem {A : Type*} [DecidableEq A] (S : Finset A) (x : S → ℝ)
    (α δ : ℝ) (μ : S → Bool) {a : A} (ha : a ∈ S) :
    fastHardReward S x α δ μ a = 1 / 2 + x ⟨a, ha⟩ + (if μ ⟨a, ha⟩ then δ else -δ) := by
  simp [fastHardReward, ha]

@[simp] lemma fastHardReward_of_notMem {A : Type*} [DecidableEq A] (S : Finset A) (x : S → ℝ)
    (α δ : ℝ) (μ : S → Bool) {a : A} (ha : a ∉ S) : fastHardReward S x α δ μ a = 1 / 2 + α := by
  simp [fastHardReward, ha]

/-- `fastHardReward` equals `fastBaseReward` at the shifted vector $i \mapsto x_i \pm \delta$. -/
theorem fastHardReward_eq_fastBaseReward {A : Type*} [DecidableEq A] (S : Finset A) (x : S → ℝ)
    (α δ : ℝ) (μ : S → Bool) :
    fastHardReward S x α δ μ = fastBaseReward S α (fun i ↦ x i + if μ i then δ else -δ) := by
  funext a; dsimp [fastHardReward, fastBaseReward]; split_ifs <;> ring

/-- Unit-interval boundedness of `fastBaseReward` when $0 \le \alpha \le 1 / 2$ and
$u(i) \in [-\alpha, \alpha]$ for all $i \in S$. -/
theorem fastBaseReward_mem_Icc {A : Type*} [DecidableEq A] {S : Finset A} {α : ℝ} {u : S → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hu : ∀ i : S, u i ∈ Set.Icc (-α) α) (a : A) :
    fastBaseReward S α u a ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases ha : a ∈ S
  · rw [fastBaseReward_of_mem S α u ha]
    exact ⟨by linarith [(hu ⟨a, ha⟩).1], by linarith [(hu ⟨a, ha⟩).2]⟩
  · rw [fastBaseReward_of_notMem S α u ha]; exact ⟨by linarith, by linarith⟩

/-- Unit-interval boundedness of `fastHardReward` when $0 \le \delta \le \alpha \le 1 / 2$ and
$|x_i| \le \alpha - \delta$ for all $i \in S$. -/
theorem fastHardReward_mem_Icc {A : Type*} [DecidableEq A] {S : Finset A} {x : S → ℝ} {α δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδα : δ ≤ α) (hα1 : α ≤ 1 / 2) (hx : ∀ i : S, |x i| ≤ α - δ)
    (μ : S → Bool) (a : A) : fastHardReward S x α δ μ a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fastHardReward_eq_fastBaseReward]
  refine fastBaseReward_mem_Icc (hδ0.trans hδα) hα1 (fun i ↦ ?_) a
  rcases abs_le.mp (hx i) with ⟨hlo, hhi⟩; cases μ i <;> simp <;> constructor <;> linarith

/-- Every finite action set $A$ with $|A| \ge 2$ admits an active subset $S \subseteq A$ of
cardinality $\lfloor |A| / 2 \rfloor$ with $1 \le |S|$, $2 |S| \le |A|$, and $|A| \le 3 |S|$. -/
theorem exists_active_finset_half {A : Type*} [Fintype A] (hK : 2 ≤ Fintype.card A) :
    ∃ S : Finset A, S.card = Fintype.card A / 2 ∧
      1 ≤ S.card ∧ 2 * S.card ≤ Fintype.card A ∧ Fintype.card A ≤ 3 * S.card := by
  have hle : Fintype.card A / 2 ≤ (Finset.univ : Finset A).card := by rw [Finset.card_univ]; omega
  obtain ⟨S, -, hcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨S, hcard, ?_, ?_, ?_⟩ <;> omega

private lemma toReal_uniformFintype_apply {A : Type*} [Fintype A] [Nonempty A] (a : A) :
    (PMF.uniformFintype A a).toReal = (Fintype.card A : ℝ)⁻¹ := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma sq_le_exp_add_exp_neg_sub_two_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 ≤ Real.exp t + Real.exp (-t) - 2 := by
  let u : ℝ := t / 2
  have hu : 0 ≤ u := div_nonneg ht zero_le_two
  have hpos := Real.quadratic_le_exp_of_nonneg hu
  have hneg := Real.exp_le_one_add_add_sq_div_two_of_nonpos (neg_nonpos.mpr hu)
  have hdiff : t ≤ Real.exp u - Real.exp (-u) := by
    have hsq : (-u) ^ 2 = u ^ 2 := by ring
    dsimp [u] at hpos hneg hsq ⊢; linarith
  have h1 : Real.exp u ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; dsimp [u]; congr 1; ring
  have h2 : Real.exp (-u) ^ 2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]; dsimp [u]; congr 1; ring
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact (pow_le_pow_left₀ ht hdiff 2).trans_eq (by linear_combination h1 + h2 - 2 * h3)

private lemma exp_add_exp_neg_sub_two_le_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u + Real.exp (-u) - 2 ≤ (3 / 2) * u ^ 2 := by
  rcases abs_le.mp hu with ⟨hlo, hhi⟩
  have h1 := Real.exp_le_one_add_add_sq_div_of_le (c := 1) hhi zero_le_one (by norm_num)
  have h2 := Real.exp_le_one_add_add_sq_div_of_le (c := 1) (by linarith : -u ≤ 1) zero_le_one
    (by norm_num)
  norm_num at h1 h2; linarith [show (-u) ^ 2 = u ^ 2 by ring]

private lemma half_le_log_one_add_of_le_two {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    z / 2 ≤ Real.log (1 + z) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hz0)
  rw [div_le_div_iff₀ zero_lt_two (by linarith)]; nlinarith

/-! ### Pairwise Hamming suboptimality separation -/

/-- Pairwise Hamming suboptimality separation: for any active subset $S \subseteq A$ with
$2 |S| \le |A|$, shift vector $x : S \to [-\alpha + \delta, \alpha - \delta]$ ($0 < \delta \le
\alpha$, $\eta > 0$), hypercube vertices $\mu_1, \mu_2 : S \to \mathrm{Bool}$, and policy
$\pi \in \Delta(A)$,
$$\mathrm{SubOpt}_{r_{\mu_1}}(\pi) + \mathrm{SubOpt}_{r_{\mu_2}}(\pi) \ge
\frac{d_H(\mu_1, \mu_2)}{4 |A| \exp(2 \eta \alpha)} \, \eta \delta^2.$$ -/
theorem fast_hypercube_subOptGap_add_ge {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {S : Finset A}
    (hS : 2 * S.card ≤ Fintype.card A) {x : S → ℝ} {η α δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hα : δ ≤ α) (hx : ∀ i : S, |x i| ≤ α - δ) (μ₁ μ₂ : S → Bool) (π : PMF A) :
    (((hammingDist μ₁ μ₂ : ℝ) / (4 * (Fintype.card A : ℝ) * Real.exp (2 * η * α))) *
        (η * δ ^ 2)) ≤
      subOptGap (fastHardReward S x α δ μ₁) η (PMF.uniformFintype A) π +
        subOptGap (fastHardReward S x α δ μ₂) η (PMF.uniformFintype A) π := by
  let r₁ := fastHardReward S x α δ μ₁
  let r₂ := fastHardReward S x α δ μ₂
  let rMid : A → ℝ := fun a ↦ (r₁ a + r₂ a) / 2
  have hsub : π.support ⊆ (PMF.uniformFintype A).support := by
    rw [PMF.support_uniformFintype]; exact Set.subset_univ _
  have hbase := add_subOptGap_ge_log_gibbsPartition (r₁ := r₁) (r₂ := r₂) hη hsub
  have hK_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  let s₁ : A → ℝ := fun a ↦ r₁ a - 1 / 2
  let s₂ : A → ℝ := fun a ↦ r₂ a - 1 / 2
  let sMid : A → ℝ := fun a ↦ (s₁ a + s₂ a) / 2
  let c₀ : ℝ := (Fintype.card A : ℝ)⁻¹ * Real.exp (η / 2)
  have hc₀_pos : 0 < c₀ := mul_pos (inv_pos.mpr hK_pos) (Real.exp_pos _)
  have hpart_scale : ∀ (r s : A → ℝ), (∀ a, r a = 1 / 2 + s a) →
      gibbsPartition (PMF.uniformFintype A) η r = c₀ * ∑ a : A, Real.exp (η * s a) := by
    intro r s hrs; rw [gibbsPartition_def]
    simp_rw [toReal_uniformFintype_apply, hrs, mul_add, mul_one_div, Real.exp_add, ← mul_assoc,
      ← Finset.mul_sum]; rfl
  let N₁ : ℝ := ∑ a : A, Real.exp (η * s₁ a)
  let N₂ : ℝ := ∑ a : A, Real.exp (η * s₂ a)
  let Nmid : ℝ := ∑ a : A, Real.exp (η * sMid a)
  have hN₁_pos : 0 < N₁ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hN₂_pos : 0 < N₂ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hNmid_pos : 0 < Nmid := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog_eq : Real.log (gibbsPartition (PMF.uniformFintype A) η r₁) +
      Real.log (gibbsPartition (PMF.uniformFintype A) η r₂) -
      2 * Real.log (gibbsPartition (PMF.uniformFintype A) η rMid) =
      Real.log (N₁ * N₂ / Nmid ^ 2) := by
    rw [hpart_scale r₁ s₁ (fun a ↦ by dsimp [s₁]; ring),
      hpart_scale r₂ s₂ (fun a ↦ by dsimp [s₂]; ring),
      hpart_scale rMid sMid (fun a ↦ by dsimp [rMid, sMid, s₁, s₂]; ring),
      Real.log_mul hc₀_pos.ne' hN₁_pos.ne', Real.log_mul hc₀_pos.ne' hN₂_pos.ne',
      Real.log_mul hc₀_pos.ne' hNmid_pos.ne',
      Real.log_div (mul_pos hN₁_pos hN₂_pos).ne' (pow_pos hNmid_pos 2).ne',
      Real.log_mul hN₁_pos.ne' hN₂_pos.ne', Real.log_pow]; push_cast; ring
  rw [hlog_eq] at hbase
  let D : Finset S := Finset.univ.filter fun i : S ↦ μ₁ i ≠ μ₂ i
  let E : Finset S := Finset.univ.filter fun i : S ↦ ¬ (μ₁ i ≠ μ₂ i)
  let Dpos : Finset S := D.filter fun i : S ↦ μ₁ i = true
  let Dneg : Finset S := D.filter fun i : S ↦ ¬ (μ₁ i = true)
  let Upos : ℝ := ∑ i ∈ Dpos, Real.exp (η * x i)
  let Uneg : ℝ := ∑ i ∈ Dneg, Real.exp (η * x i)
  let U : ℝ := ∑ i ∈ D, Real.exp (η * x i)
  let M : ℝ := (∑ i ∈ E, Real.exp (η * s₁ i)) + ∑ a ∈ Sᶜ, Real.exp (η * α)
  have hU_split : U = Upos + Uneg :=
    (Finset.sum_filter_add_sum_filter_not D (fun i ↦ μ₁ i = true) (fun i ↦ Real.exp (η * x i))).symm
  let ePos : ℝ := Real.exp (η * δ)
  let eNeg : ℝ := Real.exp (-(η * δ))
  have he_prod : ePos * eNeg = 1 := by
    dsimp [ePos, eNeg]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs_compl : ∀ a ∈ Sᶜ, s₁ a = α ∧ s₂ a = α ∧ sMid a = α := fun a ha ↦ by
    have ha' : a ∉ S := Finset.mem_compl.mp ha
    have h1 : s₁ a = α := by simp [s₁, r₁, ha']
    have h2 : s₂ a = α := by simp [s₂, r₂, ha']
    exact ⟨h1, h2, by dsimp [sMid]; rw [h1, h2]; ring⟩
  have hs_E : ∀ i ∈ E, s₂ i = s₁ i ∧ sMid i = s₁ i := fun i hi ↦ by
    have h12 : s₂ i = s₁ i := by simp [s₁, s₂, r₁, r₂, not_not.mp (Finset.mem_filter.mp hi).2]
    exact ⟨h12, by dsimp [sMid]; rw [h12]; ring⟩
  have hs_Dpos : ∀ i ∈ Dpos, Real.exp (η * s₁ i) = ePos * Real.exp (η * x i) ∧
      Real.exp (η * s₂ i) = eNeg * Real.exp (η * x i) ∧
      Real.exp (η * sMid i) = Real.exp (η * x i) := fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨hiD, hμ₁⟩
    have hne : μ₁ i ≠ μ₂ i := (Finset.mem_filter.mp hiD).2
    have hμ₂ : μ₂ i = false := by cases h : μ₂ i <;> simp_all
    have hv1 : s₁ i = x i + δ := by simp [s₁, r₁, hμ₁]; ring
    have hv2 : s₂ i = x i - δ := by simp [s₂, r₂, hμ₂]; ring
    exact ⟨by rw [hv1, mul_add, Real.exp_add, mul_comm],
      by rw [hv2, show η * (x i - δ) = -(η * δ) + η * x i by ring, Real.exp_add],
      by rw [show sMid i = x i by dsimp [sMid]; rw [hv1, hv2]; ring]⟩
  have hs_Dneg : ∀ i ∈ Dneg, Real.exp (η * s₁ i) = eNeg * Real.exp (η * x i) ∧
      Real.exp (η * s₂ i) = ePos * Real.exp (η * x i) ∧
      Real.exp (η * sMid i) = Real.exp (η * x i) := fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨hiD, hμ₁_not⟩
    have hμ₁ : μ₁ i = false := by cases h : μ₁ i <;> simp_all
    have hne : μ₁ i ≠ μ₂ i := (Finset.mem_filter.mp hiD).2
    have hμ₂ : μ₂ i = true := by cases h : μ₂ i <;> simp_all
    have hv1 : s₁ i = x i - δ := by simp [s₁, r₁, hμ₁]; ring
    have hv2 : s₂ i = x i + δ := by simp [s₂, r₂, hμ₂]; ring
    exact ⟨by rw [hv1, show η * (x i - δ) = -(η * δ) + η * x i by ring, Real.exp_add],
      by rw [hv2, mul_add, Real.exp_add, mul_comm],
      by rw [show sMid i = x i by dsimp [sMid]; rw [hv1, hv2]; ring]⟩
  have hdecomp : ∀ f : A → ℝ, ∑ a : A, f a =
      ((∑ i ∈ Dpos, f i) + ∑ i ∈ Dneg, f i) + ((∑ i ∈ E, f i) + ∑ a ∈ Sᶜ, f a) := fun f ↦ by
    rw [← Finset.sum_add_sum_compl S f, ← Finset.sum_coe_sort S f,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : S ↦ μ₁ i ≠ μ₂ i) (fun i ↦ f i),
      ← Finset.sum_filter_add_sum_filter_not D (fun i : S ↦ μ₁ i = true) (fun i ↦ f i), add_assoc]
  have hN₁_eq : N₁ = ePos * Upos + eNeg * Uneg + M := by
    dsimp [N₁]; rw [hdecomp]
    rw [show ∑ i ∈ Dpos, Real.exp (η * s₁ i) = ePos * Upos by
        rw [Finset.sum_congr rfl fun i hi ↦ (hs_Dpos i hi).1, ← Finset.mul_sum],
      show ∑ i ∈ Dneg, Real.exp (η * s₁ i) = eNeg * Uneg by
        rw [Finset.sum_congr rfl fun i hi ↦ (hs_Dneg i hi).1, ← Finset.mul_sum],
      show ∑ a ∈ Sᶜ, Real.exp (η * s₁ a) = ∑ a ∈ Sᶜ, Real.exp (η * α) from
        Finset.sum_congr rfl fun a ha ↦ by rw [(hs_compl a ha).1]]
  have hN₂_eq : N₂ = eNeg * Upos + ePos * Uneg + M := by
    dsimp [N₂]; rw [hdecomp]
    rw [show ∑ i ∈ Dpos, Real.exp (η * s₂ i) = eNeg * Upos by
        rw [Finset.sum_congr rfl fun i hi ↦ (hs_Dpos i hi).2.1, ← Finset.mul_sum],
      show ∑ i ∈ Dneg, Real.exp (η * s₂ i) = ePos * Uneg by
        rw [Finset.sum_congr rfl fun i hi ↦ (hs_Dneg i hi).2.1, ← Finset.mul_sum],
      show ∑ i ∈ E, Real.exp (η * s₂ i) = ∑ i ∈ E, Real.exp (η * s₁ i) from
        Finset.sum_congr rfl fun i hi ↦ by rw [(hs_E i hi).1],
      show ∑ a ∈ Sᶜ, Real.exp (η * s₂ a) = ∑ a ∈ Sᶜ, Real.exp (η * α) from
        Finset.sum_congr rfl fun a ha ↦ by rw [(hs_compl a ha).2.1]]
  have hNmid_eq : Nmid = U + M := by
    dsimp [Nmid]; rw [hdecomp]
    rw [show ∑ i ∈ Dpos, Real.exp (η * sMid i) = Upos from
        Finset.sum_congr rfl fun i hi ↦ (hs_Dpos i hi).2.2,
      show ∑ i ∈ Dneg, Real.exp (η * sMid i) = Uneg from
        Finset.sum_congr rfl fun i hi ↦ (hs_Dneg i hi).2.2,
      show ∑ i ∈ E, Real.exp (η * sMid i) = ∑ i ∈ E, Real.exp (η * s₁ i) from
        Finset.sum_congr rfl fun i hi ↦ by rw [(hs_E i hi).2],
      show ∑ a ∈ Sᶜ, Real.exp (η * sMid a) = ∑ a ∈ Sᶜ, Real.exp (η * α) from
        Finset.sum_congr rfl fun a ha ↦ by rw [(hs_compl a ha).2.2], ← hU_split]
  have hdiff_ge : M * (ePos + eNeg - 2) * U ≤ N₁ * N₂ - Nmid ^ 2 := by
    have hpoly : N₁ * N₂ - Nmid ^ 2 =
        (ePos - eNeg) ^ 2 * Upos * Uneg + M * (ePos + eNeg - 2) * U := by
      rw [hN₁_eq, hN₂_eq, hNmid_eq, hU_split]; linear_combination (Upos + Uneg) ^ 2 * he_prod
    have hnn : 0 ≤ (ePos - eNeg) ^ 2 * Upos * Uneg :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
    linarith
  have hcosh_ge : (η * δ) ^ 2 ≤ ePos + eNeg - 2 :=
    sq_le_exp_add_exp_neg_sub_two_of_nonneg (by positivity)
  let K : ℝ := Fintype.card A
  let m : ℝ := hammingDist μ₁ μ₂
  have hU_ge : m * Real.exp (-(η * α)) ≤ U := by
    change (D.card : ℝ) * Real.exp (-(η * α)) ≤ ∑ i ∈ D, Real.exp (η * x i)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hx i)).1])
  have hM_ge : (K / 2) * Real.exp (η * α) ≤ M := by
    have hc_real : K ≤ 2 * ((Sᶜ).card : ℝ) := by
      dsimp [K]; exact_mod_cast (by rw [Finset.card_compl]; omega : Fintype.card A ≤ 2 * (Sᶜ).card)
    have hE_nn : 0 ≤ ∑ i ∈ E, Real.exp (η * s₁ i) := Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hSc_eq : ∑ _a ∈ Sᶜ, Real.exp (η * α) = ((Sᶜ).card : ℝ) * Real.exp (η * α) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (by linarith : K / 2 ≤ (Sᶜ).card)
      (Real.exp_nonneg (η * α))]
  have hNmid_le : Nmid ≤ K * Real.exp (η * α) := by
    dsimp [K]; rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a _ ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hη.le)
    by_cases ha : a ∈ S
    · have hhi : x ⟨a, ha⟩ ≤ α - δ := (abs_le.mp (hx ⟨a, ha⟩)).2
      dsimp [sMid, s₁, s₂, r₁, r₂]
      simp only [fastHardReward_of_mem S x α δ μ₁ ha, fastHardReward_of_mem S x α δ μ₂ ha]
      cases μ₁ ⟨a, ha⟩ <;> cases μ₂ ⟨a, ha⟩ <;> simp <;> linarith
    · simp [sMid, s₁, s₂, r₁, r₂, ha]
  let z : ℝ := m * (η * δ) ^ 2 / (2 * K * Real.exp (2 * η * α))
  have hz_nn : 0 ≤ z := by dsimp [z, K, m]; positivity
  have hnum_ge : (K / 2) * m * (η * δ) ^ 2 ≤ M * (ePos + eNeg - 2) * U := by
    have hexp_cancel : Real.exp (η * α) * Real.exp (-(η * α)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hM_nn : 0 ≤ M := le_trans (by dsimp [K]; positivity) hM_ge
    calc (K / 2) * m * (η * δ) ^ 2
        = ((K / 2) * Real.exp (η * α)) * (η * δ) ^ 2 * (m * Real.exp (-(η * α))) := by
          linear_combination ((K / 2) * m * (η * δ) ^ 2) * hexp_cancel.symm
      _ ≤ M * (ePos + eNeg - 2) * U :=
          mul_le_mul (mul_le_mul hM_ge hcosh_ge (sq_nonneg _) hM_nn) hU_ge
            (by dsimp [m]; positivity) (mul_nonneg hM_nn (le_trans (sq_nonneg _) hcosh_ge))
  have hden_le : Nmid ^ 2 ≤ K ^ 2 * Real.exp (2 * η * α) :=
    (pow_le_pow_left₀ hNmid_pos.le hNmid_le 2).trans_eq
      (by rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring)
  have hratio_ge : 1 + z ≤ N₁ * N₂ / Nmid ^ 2 := by
    have hz_rew : z = ((K / 2) * m * (η * δ) ^ 2) / (K ^ 2 * Real.exp (2 * η * α)) := by
      dsimp [z, K]; field_simp [hK_pos.ne', (Real.exp_pos (2 * η * α)).ne']
    have hquot : z ≤ (N₁ * N₂ - Nmid ^ 2) / Nmid ^ 2 := by
      rw [hz_rew]
      exact (div_le_div_of_nonneg_right hnum_ge (by dsimp [K]; positivity)).trans
        ((div_le_div_of_nonneg_left (le_trans (by dsimp [K, m]; positivity) hnum_ge)
          (pow_pos hNmid_pos 2) hden_le).trans (div_le_div_of_nonneg_right hdiff_ge (sq_nonneg _)))
    linarith [show 1 + (N₁ * N₂ - Nmid ^ 2) / Nmid ^ 2 = N₁ * N₂ / Nmid ^ 2 by
      field_simp [hNmid_pos.ne']; ring]
  have hz_le_two : z ≤ 2 := by
    have hleS : hammingDist μ₁ μ₂ ≤ S.card := by
      simpa [hammingDist] using Finset.card_le_univ (Finset.univ.filter fun i : S ↦ μ₁ i ≠ μ₂ i)
    have hm_real : 2 * m ≤ K := by
      dsimp [K, m]; exact_mod_cast (by omega : 2 * hammingDist μ₁ μ₂ ≤ Fintype.card A)
    have h1 : η * δ ≤ Real.exp (η * α) := by
      linarith [mul_le_mul_of_nonneg_left hα hη.le, Real.add_one_le_exp (η * α)]
    have hexp_dom : (η * δ) ^ 2 ≤ Real.exp (2 * η * α) :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
    have hnum_le := mul_le_mul (by linarith : m ≤ K / 2) hexp_dom (sq_nonneg _)
      (by dsimp [K]; positivity)
    have hprod_pos : 0 < K * Real.exp (2 * η * α) := by dsimp [K]; positivity
    dsimp [z]; rw [div_le_iff₀ (by positivity)]; linarith
  have hlog_ge : z / 2 ≤ Real.log (N₁ * N₂ / Nmid ^ 2) :=
    (half_le_log_one_add_of_le_two hz_nn hz_le_two).trans
      (Real.log_le_log (by positivity) hratio_ge)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hη.le)).trans hbase)
  dsimp [z, K, m]; field_simp [hη.ne', hK_pos.ne', (Real.exp_pos (2 * η * α)).ne']; ring

/-! ### Single-coordinate hypercube flip trajectory KL divergence -/

private lemma integrable_cast_pullCountHist' {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {t : ℕ} (a : A) (μ : Measure (Hist A t)) [IsFiniteMeasure μ] :
    Integrable (fun h : Hist A t ↦ (pullCountHist a h : ℝ)) μ := by
  have hm : Measurable (fun h : Hist A t ↦ (pullCountHist a h : ℝ)) := by
    simp_rw [pullCountHist_def]
    exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
        (measurable_fst.comp (measurable_pi_apply i) (measurableSet_singleton a))
        measurable_const measurable_const)
  refine Integrable.of_bound hm.aestronglyMeasurable t (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (pullCountHist_le a h)

/-- Trajectory KL divergence between a hypercube instance $\mu$ and its single-coordinate flip
$\mathrm{Function.update}\,\mu\,j\,(!\mu\,j)$ under unit-variance Gaussian noise. -/
theorem toReal_klDiv_trajMeasure_fastHardReward_flip {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (S : Finset A) (x : S → ℝ) (α δ : ℝ)
    (μ : S → Bool) (j : S) (alg : BanditAlg A) (t : ℕ) :
    (klDiv (trajMeasure (gaussianBanditEnv (fastHardReward S x α δ μ)) alg t)
        (trajMeasure
          (gaussianBanditEnv (fastHardReward S x α δ (Function.update μ j (!μ j)))) alg t)).toReal =
      (∫ ω, (pullCountHist (j : A) ω : ℝ)
        ∂(trajMeasure (gaussianBanditEnv (fastHardReward S x α δ μ)) alg t)) * (2 * δ ^ 2) := by
  rw [toReal_klDiv_trajMeasure_gaussian, Fintype.sum_eq_single (j : A)]
  · congr 1; rw [fastHardReward_of_mem S x α δ μ j.2, fastHardReward_of_mem S x α δ _ j.2,
      Subtype.coe_eta j j.2, Function.update_self]; cases μ j <;> simp <;> ring
  · intro a haj; by_cases ha : a ∈ S
    · rw [fastHardReward_of_mem S x α δ μ ha, fastHardReward_of_mem S x α δ _ ha,
        Function.update_of_ne fun h ↦ haj (congr_arg Subtype.val h)]; ring
    · rw [fastHardReward_of_notMem S x α δ μ ha, fastHardReward_of_notMem S x α δ _ ha]; ring

/-- Summing trajectory KL divergences over all single-coordinate flips $j \in S$ of $\mu$ gives at
most $2 t \delta^2$. -/
theorem sum_flip_toReal_klDiv_trajMeasure_fastHardReward_le {A : Type*} [Fintype A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] (S : Finset A) (x : S → ℝ)
    (α δ : ℝ) (μ : S → Bool) (alg : BanditAlg A) (t : ℕ) :
    ∑ j : S, (klDiv (trajMeasure (gaussianBanditEnv (fastHardReward S x α δ μ)) alg t)
        (trajMeasure (gaussianBanditEnv (fastHardReward S x α δ (Function.update μ j (!μ j))))
          alg t)).toReal ≤ 2 * (t : ℝ) * δ ^ 2 := by
  let P := trajMeasure (gaussianBanditEnv (fastHardReward S x α δ μ)) alg t
  simp_rw [toReal_klDiv_trajMeasure_fastHardReward_flip, ← Finset.sum_mul]
  have hsum_le : ∑ j : S, (∫ ω, (pullCountHist (j : A) ω : ℝ) ∂P) ≤ (t : ℝ) := by
    rw [Finset.sum_coe_sort S (fun a ↦ ∫ ω, (pullCountHist a ω : ℝ) ∂P)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun a _ _ ↦
      integral_nonneg fun _ ↦ Nat.cast_nonneg _).trans_eq ?_
    rw [← integral_finsetSum Finset.univ fun a _ ↦ integrable_cast_pullCountHist' a P]
    exact (integral_congr_ae (g := fun _ ↦ (t : ℝ)) (ae_of_all _ fun ω ↦ by
      dsimp only; exact_mod_cast sum_pullCountHist ω)).trans
        (by rw [integral_const, probReal_univ, one_smul])
  exact (mul_le_mul_of_nonneg_right hsum_le (by positivity)).trans_eq (by ring)

/-! ### High-regularization sparse-perturbation and two-spike dilution bounds -/

/-- Exact attainment of the geometric-mean partition bound at the midpoint Gibbs policy
$\hat{\pi} = \mathrm{gibbsPolicy}(\pi^{\mathrm{ref}}, \eta, (r_1 + r_2) / 2)$. -/
theorem add_subOptGap_gibbsPolicy_midpoint {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (r₁ r₂ : A → ℝ) {η : ℝ} (hη : 0 < η) (πref : PMF A) :
    subOptGap r₁ η πref (gibbsPolicy πref η (fun a ↦ (r₁ a + r₂ a) / 2)) +
        subOptGap r₂ η πref (gibbsPolicy πref η (fun a ↦ (r₁ a + r₂ a) / 2)) =
      η⁻¹ * (Real.log (gibbsPartition πref η r₁) + Real.log (gibbsPartition πref η r₂) -
        2 * Real.log (gibbsPartition πref η (fun a ↦ (r₁ a + r₂ a) / 2))) := by
  let rMid : A → ℝ := fun a ↦ (r₁ a + r₂ a) / 2
  let πmid := gibbsPolicy πref η rMid
  have hmid_eq : klObjective r₁ η πref πmid + klObjective r₂ η πref πmid =
      2 * klObjective rMid η πref πmid := by
    rw [klObjective_def, klObjective_def, klObjective_def]
    have hsum : (∑ a : A, (πmid a).toReal * r₁ a) + (∑ a : A, (πmid a).toReal * r₂ a) =
        2 * ∑ a : A, (πmid a).toReal * rMid a := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp [rMid]; ring
    linarith
  rw [subOptGap_def, subOptGap_def, klObjective_gibbsPolicy r₁ hη πref,
    klObjective_gibbsPolicy r₂ hη πref]
  linarith [klObjective_gibbsPolicy rMid hη πref]

/-- Sparse-perturbation dilution bound: when $\eta > 0$ and $\eta \delta \le 1$, any two reward
functions $r_1, r_2 : A \to [c, c + 2\delta]$ agreeing outside $S \subseteq A$ satisfy
$\mathrm{SubOpt}_{r_1}(\hat{\pi}) + \mathrm{SubOpt}_{r_2}(\hat{\pi}) \le
12 |S| \cdot \eta \delta^2 / |A|$ at $\hat{\pi} = \mathrm{gibbsPolicy}(\mathrm{Unif}(A), \eta,
(r_1 + r_2) / 2)$. -/
theorem sparse_subOptGap_midpoint_le {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {S : Finset A} {r₁ r₂ : A → ℝ}
    {c η δ : ℝ} (hη : 0 < η) (hηδ : η * δ ≤ 1)
    (hr₁ : ∀ a : A, r₁ a ∈ Set.Icc c (c + 2 * δ)) (hr₂ : ∀ a : A, r₂ a ∈ Set.Icc c (c + 2 * δ))
    (hS : ∀ a : A, a ∉ S → r₁ a = r₂ a) :
    subOptGap r₁ η (PMF.uniformFintype A)
        (gibbsPolicy (PMF.uniformFintype A) η (fun a ↦ (r₁ a + r₂ a) / 2)) +
      subOptGap r₂ η (PMF.uniformFintype A)
        (gibbsPolicy (PMF.uniformFintype A) η (fun a ↦ (r₁ a + r₂ a) / 2)) ≤
      12 * (S.card : ℝ) * (η * δ ^ 2 / (Fintype.card A : ℝ)) := by
  classical
  let πref := PMF.uniformFintype A
  let rMid : A → ℝ := fun a ↦ (r₁ a + r₂ a) / 2
  let πmid := gibbsPolicy πref η rMid
  let Δ : A → ℝ := fun a ↦ (r₁ a - r₂ a) / 2
  have hK_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hZmid_pos := gibbsPartition_pos πref η rMid
  have hZ_tilt : ∀ (r d : A → ℝ), (∀ a, r a = rMid a + d a) → gibbsPartition πref η r =
      gibbsPartition πref η rMid * ∑ a : A, (πmid a).toReal * Real.exp (η * d a) := by
    intro r d hrd; rw [gibbsPartition_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [toReal_gibbsPolicy_apply, ← mul_assoc, mul_div_cancel₀ _ hZmid_pos.ne', hrd a, mul_add,
      Real.exp_add]; ring
  have hZ₁ := hZ_tilt r₁ Δ fun a ↦ by dsimp [rMid, Δ]; ring
  have hZ₂ := hZ_tilt r₂ (fun a ↦ -Δ a) fun a ↦ by dsimp [rMid, Δ]; ring
  simp_rw [mul_neg] at hZ₂
  have hs₁ := pos_of_mul_pos_right (hZ₁ ▸ gibbsPartition_pos πref η r₁) hZmid_pos.le
  have hs₂ := pos_of_mul_pos_right (hZ₂ ▸ gibbsPartition_pos πref η r₂) hZmid_pos.le
  have hlog_sum : Real.log (gibbsPartition πref η r₁) + Real.log (gibbsPartition πref η r₂) -
      2 * Real.log (gibbsPartition πref η rMid) ≤
      ∑ a ∈ S, (πmid a).toReal * (Real.exp (η * Δ a) + Real.exp (-(η * Δ a)) - 2) := by
    have hl₁ := Real.log_le_sub_one_of_pos hs₁; have hl₂ := Real.log_le_sub_one_of_pos hs₂
    rw [hZ₁, hZ₂, Real.log_mul hZmid_pos.ne' hs₁.ne', Real.log_mul hZmid_pos.ne' hs₂.ne']
    have hlin : (∑ a : A, (πmid a).toReal * Real.exp (η * Δ a) - 1) +
        (∑ a : A, (πmid a).toReal * Real.exp (-(η * Δ a)) - 1) =
        ∑ a : A, (πmid a).toReal * (Real.exp (η * Δ a) + Real.exp (-(η * Δ a)) - 2) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_toReal_pmf πmid, one_mul]; ring
    have hsubS : ∑ a : A, (πmid a).toReal * (Real.exp (η * Δ a) + Real.exp (-(η * Δ a)) - 2) =
        ∑ a ∈ S, (πmid a).toReal * (Real.exp (η * Δ a) + Real.exp (-(η * Δ a)) - 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]; intro a _ haS; simp [Δ, hS a haS]; norm_num
    linarith
  have hZmid_ge : Real.exp (η * c) ≤ gibbsPartition πref η rMid := by
    rw [show Real.exp (η * c) = ∑ _a : A, (Fintype.card A : ℝ)⁻¹ * Real.exp (η * c) by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hK_pos.ne', one_mul], gibbsPartition_def]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [toReal_uniformFintype_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by dsimp [rMid]; nlinarith [(hr₁ a).1, (hr₂ a).1])) (by positivity)
  have hπ_le : ∀ a : A, (πmid a).toReal ≤ 8 / (Fintype.card A : ℝ) := fun a ↦ by
    rw [toReal_gibbsPolicy_apply, toReal_uniformFintype_apply]
    have hrmid_le : rMid a ≤ c + 2 * δ := by dsimp [rMid]; linarith [(hr₁ a).2, (hr₂ a).2]
    have hexp_le : Real.exp (η * rMid a) / gibbsPartition πref η rMid ≤ Real.exp (2 * (η * δ)) :=
      (div_le_div₀ (Real.exp_nonneg _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrmid_le hη.le))
        (Real.exp_pos _) hZmid_ge).trans_eq (by rw [← Real.exp_sub]; congr 1; ring)
    have he1 := Real.exp_le_one_add_add_sq_div_of_le (x := 1) (c := 1) le_rfl zero_le_one
      (by norm_num)
    have hle1 : Real.exp (η * δ) ≤ 11 / 4 :=
      (Real.exp_le_exp.mpr hηδ).trans (by norm_num at he1; linarith)
    have he2 : Real.exp (2 * (η * δ)) ≤ 8 := by
      rw [show 2 * (η * δ) = η * δ + η * δ by ring, Real.exp_add]
      nlinarith [Real.exp_nonneg (η * δ)]
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (hexp_le.trans he2) (by positivity)).trans_eq (by ring)
  have htot : ∑ a ∈ S, (πmid a).toReal * (Real.exp (η * Δ a) + Real.exp (-(η * Δ a)) - 2) ≤
      12 * (S.card : ℝ) * (η ^ 2 * δ ^ 2 / (Fintype.card A : ℝ)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 12 * (η ^ 2 * δ ^ 2 / (Fintype.card A : ℝ)))
      fun a _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    have hΔ_abs : |Δ a| ≤ δ := by
      dsimp [Δ]; rw [abs_le]
      exact ⟨by linarith [(hr₁ a).1, (hr₂ a).2], by linarith [(hr₁ a).2, (hr₂ a).1]⟩
    have hu_abs : |η * Δ a| ≤ η * δ := by
      rw [abs_mul, abs_of_pos hη]; exact mul_le_mul_of_nonneg_left hΔ_abs hη.le
    have hc_le := exp_add_exp_neg_sub_two_le_of_abs_le_one (hu_abs.trans hηδ)
    have hc_nn : 0 ≤ Real.exp (η * Δ a) + Real.exp (-(η * Δ a)) - 2 :=
      le_trans (sq_nonneg _) ((sq_le_exp_add_exp_neg_sub_two_of_nonneg (abs_nonneg _)).trans_eq
        (by cases le_or_gt 0 (η * Δ a) with
          | inl h => rw [abs_of_nonneg h]
          | inr h => rw [abs_of_neg h, neg_neg]; ring))
    have hΔ_sq : (η * Δ a) ^ 2 ≤ η ^ 2 * δ ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hu_abs 2).trans_eq (by ring)
    exact (mul_le_mul (hπ_le a) hc_le hc_nn (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ_sq (by norm_num))
        (by positivity)).trans_eq (by ring))
  rw [add_subOptGap_gibbsPolicy_midpoint r₁ r₂ hη πref]
  exact (mul_le_mul_of_nonneg_left (hlog_sum.trans htot) (inv_nonneg.mpr hη.le)).trans_eq
    (by field_simp [hη.ne', hK_pos.ne'])

private lemma two_le_card_of_ne' {A : Type*} [Fintype A] {a₁ a₂ : A} (ha : a₁ ≠ a₂) :
    2 ≤ Fintype.card A := by
  classical
  have hle : ({a₁, a₂} : Finset A).card ≤ Finset.univ.card :=
    Finset.card_le_card (Finset.subset_univ _)
  rwa [Finset.card_pair ha, Finset.card_univ] at hle

/-- Exact log-partition identity for the two-spike pair $r_1 = \delta \mathbf{1}_{a_1}$ and
$r_2 = \delta \mathbf{1}_{a_1} + 2\delta \mathbf{1}_{a_2}$ ($a_1 \ne a_2$) at the midpoint Gibbs
policy, with $M = |A| - 2 + \mathrm{e}^{\eta \delta}$. -/
theorem two_spike_subOptGap_midpoint_eq {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {a₁ a₂ : A} (ha : a₁ ≠ a₂) {η : ℝ}
    (hη : 0 < η) (δ : ℝ) :
    let r₁ : A → ℝ := fun a ↦ if a = a₁ then δ else 0
    let r₂ : A → ℝ := fun a ↦ if a = a₁ then δ else if a = a₂ then 2 * δ else 0
    let M : ℝ := ((Fintype.card A : ℝ) - 2) + Real.exp (η * δ)
    subOptGap r₁ η (PMF.uniformFintype A)
        (gibbsPolicy (PMF.uniformFintype A) η (fun a ↦ (r₁ a + r₂ a) / 2)) +
      subOptGap r₂ η (PMF.uniformFintype A)
        (gibbsPolicy (PMF.uniformFintype A) η (fun a ↦ (r₁ a + r₂ a) / 2)) =
      η⁻¹ * Real.log (1 + M / (M + Real.exp (η * δ)) ^ 2 * (Real.exp (η * δ) - 1) ^ 2) := by
  intro r₁ r₂ M
  let K : ℝ := Fintype.card A
  have hK2 : 2 ≤ Fintype.card A := two_le_card_of_ne' ha
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  let rMid : A → ℝ := fun a ↦ (r₁ a + r₂ a) / 2
  have hpart : ∀ r : A → ℝ, (∀ a, a ≠ a₁ → a ≠ a₂ → r a = 0) →
      gibbsPartition (PMF.uniformFintype A) η r =
        (Real.exp (η * r a₁) + Real.exp (η * r a₂) + (K - 2)) / K := by
    intro r hr; rw [gibbsPartition_def]; simp_rw [toReal_uniformFintype_apply, ← Finset.mul_sum]
    have ha₂_mem : a₂ ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ a₂⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁),
      ← Finset.add_sum_erase (Finset.univ.erase a₁) _ ha₂_mem]
    have hcard : ((Finset.univ.erase a₁).erase a₂).card = Fintype.card A - 2 := by
      rw [Finset.card_erase_of_mem ha₂_mem, Finset.card_erase_of_mem (Finset.mem_univ a₁),
        Finset.card_univ]; omega
    rw [Finset.sum_congr rfl fun a hm ↦ by
        rcases Finset.mem_erase.mp hm with ⟨ha₂', hm₁⟩
        rw [hr a (Finset.mem_erase.mp hm₁).1 ha₂', mul_zero, Real.exp_zero],
      Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub hK2, Nat.cast_ofNat]
    dsimp [K]; ring
  have hZ₁ : gibbsPartition (PMF.uniformFintype A) η r₁ = (M + 1) / K := by
    rw [hpart r₁ fun a h₁ _ ↦ by simp [r₁, h₁]]; simp [r₁, ha.symm, M, K]; ring
  have hZ₂ : gibbsPartition (PMF.uniformFintype A) η r₂ = (M + Real.exp (2 * (η * δ))) / K := by
    rw [hpart r₂ fun a h₁ h₂ ↦ by simp [r₂, h₁, h₂]]
    simp only [r₂, ↓reduceIte, ha.symm, show η * (2 * δ) = 2 * (η * δ) by ring]; dsimp [M, K]; ring
  have hZmid : gibbsPartition (PMF.uniformFintype A) η rMid = (M + Real.exp (η * δ)) / K := by
    rw [hpart rMid fun a h₁ h₂ ↦ by simp [rMid, r₁, r₂, h₁, h₂]]
    rw [show rMid a₁ = δ by simp [rMid, r₁, r₂], show rMid a₂ = δ by simp [rMid, r₁, r₂, ha.symm]]
    dsimp [M, K]; ring
  have hM_pos : 0 < M := by
    dsimp [M]
    linarith [Real.exp_pos (η * δ), (Nat.ofNat_le_cast.mpr hK2 : (2 : ℝ) ≤ Fintype.card A)]
  have hN₁ : 0 < M + 1 := by linarith
  have hN₂ : 0 < M + Real.exp (2 * (η * δ)) := by linarith [Real.exp_pos (2 * (η * δ))]
  have hNmid : 0 < M + Real.exp (η * δ) := by linarith [Real.exp_pos (η * δ)]
  rw [add_subOptGap_gibbsPolicy_midpoint r₁ r₂ hη (PMF.uniformFintype A), hZ₁, hZ₂, hZmid]
  congr 1
  rw [Real.log_div hN₁.ne' hK_pos.ne', Real.log_div hN₂.ne' hK_pos.ne',
    Real.log_div hNmid.ne' hK_pos.ne',
    show Real.log (M + 1) - Real.log K + (Real.log (M + Real.exp (2 * (η * δ))) - Real.log K) -
        2 * (Real.log (M + Real.exp (η * δ)) - Real.log K) =
      Real.log (((M + 1) * (M + Real.exp (2 * (η * δ)))) / (M + Real.exp (η * δ)) ^ 2) by
      rw [Real.log_div (mul_pos hN₁ hN₂).ne' (pow_pos hNmid 2).ne', Real.log_mul hN₁.ne' hN₂.ne',
        Real.log_pow]; push_cast; ring]
  congr 1
  rw [show Real.exp (2 * (η * δ)) = Real.exp (η * δ) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
  field_simp [hNmid.ne']; ring

/-- Two-spike high-regularization dilution bounds: when $a_1 \ne a_2$, $\eta > 0$, $\delta \ge 0$,
and $\eta \delta \le 1$, the minimax separation of $(r_1, r_2)$ scales as
$\Theta(\eta \delta^2 / |A|)$: every policy $\pi \in \Delta(A)$ incurs at least
$\frac{1}{36} \frac{\eta \delta^2}{|A|}$, while the midpoint Gibbs policy incurs at most
$4 \frac{\eta \delta^2}{|A|}$. -/
theorem two_spike_subOptGap_dilution_bounds {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {a₁ a₂ : A} (ha : a₁ ≠ a₂) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 ≤ δ) (hηδ : η * δ ≤ 1) :
    let r₁ : A → ℝ := fun a ↦ if a = a₁ then δ else 0
    let r₂ : A → ℝ := fun a ↦ if a = a₁ then δ else if a = a₂ then 2 * δ else 0
    let πmid := gibbsPolicy (PMF.uniformFintype A) η (fun a ↦ (r₁ a + r₂ a) / 2)
    (subOptGap r₁ η (PMF.uniformFintype A) πmid + subOptGap r₂ η (PMF.uniformFintype A) πmid ≤
        4 * (η * δ ^ 2 / (Fintype.card A : ℝ))) ∧
      ∀ π : PMF A, (1 / 36 : ℝ) * (η * δ ^ 2 / (Fintype.card A : ℝ)) ≤
        subOptGap r₁ η (PMF.uniformFintype A) π + subOptGap r₂ η (PMF.uniformFintype A) π := by
  intro r₁ r₂ πmid
  let K : ℝ := Fintype.card A
  let e : ℝ := Real.exp (η * δ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hK2 : 2 ≤ K := by dsimp [K]; exact_mod_cast two_le_card_of_ne' ha
  let M : ℝ := (K - 2) + e
  let u : ℝ := M / (M + e) ^ 2 * (e - 1) ^ 2
  have h0 : 0 ≤ η * δ := mul_nonneg hη.le hδ
  have he_ge1 : 1 ≤ e := by dsimp [e]; linarith [Real.add_one_le_exp (η * δ)]
  have hquad := Real.exp_le_one_add_add_sq_div_of_le (c := 1) hηδ zero_le_one (by norm_num)
  norm_num at hquad
  have he_le3 : e ≤ 3 := by dsimp [e]; nlinarith
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hratio_le : M / (M + e) ^ 2 ≤ 1 / K := by
    rw [div_le_div_iff₀ (by positivity) hK_pos]; dsimp [M]; nlinarith
  have hexp_sub_le : (e - 1) ^ 2 ≤ 4 * (η * δ) ^ 2 :=
    (pow_le_pow_left₀ (by linarith) (by dsimp [e]; nlinarith : e - 1 ≤ 2 * (η * δ)) 2).trans_eq
      (by ring)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hu_le : u ≤ 4 * ((η * δ) ^ 2 / K) :=
    (mul_le_mul hratio_le hexp_sub_le (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hid : subOptGap r₁ η (PMF.uniformFintype A) πmid +
      subOptGap r₂ η (PMF.uniformFintype A) πmid = η⁻¹ * Real.log (1 + u) :=
    two_spike_subOptGap_midpoint_eq ha hη δ
  constructor
  · rw [hid]
    have hlog_le : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    exact (mul_le_mul_of_nonneg_left (hlog_le.trans hu_le) (inv_nonneg.mpr hη.le)).trans_eq
      (by dsimp [K]; field_simp [hη.ne', hK_pos.ne'])
  · intro π
    have hsub : π.support ⊆ (PMF.uniformFintype A).support := by
      rw [PMF.support_uniformFintype]; exact Set.subset_univ _
    have hmin : subOptGap r₁ η (PMF.uniformFintype A) πmid +
        subOptGap r₂ η (PMF.uniformFintype A) πmid ≤
        subOptGap r₁ η (PMF.uniformFintype A) π + subOptGap r₂ η (PMF.uniformFintype A) π := by
      rw [add_subOptGap_gibbsPolicy_midpoint r₁ r₂ hη (PMF.uniformFintype A)]
      exact add_subOptGap_ge_log_gibbsPartition hη hsub
    have hM_ge : K / 2 ≤ M := by dsimp [M]; linarith
    have hden_le : (M + e) ^ 2 ≤ 9 * K ^ 2 :=
      (pow_le_pow_left₀ (by linarith) (by dsimp [M]; linarith : M + e ≤ 3 * K) 2).trans_eq (by ring)
    have hratio_ge : 1 / (18 * K) ≤ M / (M + e) ^ 2 := by
      rw [show 1 / (18 * K) = (K / 2) / (9 * K ^ 2) by field_simp [hK_pos.ne']; ring]
      exact (div_le_div_of_nonneg_right hM_ge (by positivity)).trans
        (div_le_div_of_nonneg_left hM_pos.le (pow_pos (by linarith) 2) hden_le)
    have hexp_sub_ge : (η * δ) ^ 2 ≤ (e - 1) ^ 2 :=
      pow_le_pow_left₀ h0 (by dsimp [e]; linarith [Real.add_one_le_exp (η * δ)]) 2
    have hu_ge : (η * δ) ^ 2 / (18 * K) ≤ u := by
      rw [show (η * δ) ^ 2 / (18 * K) = (1 / (18 * K)) * (η * δ) ^ 2 by ring]
      exact mul_le_mul hratio_ge hexp_sub_ge (sq_nonneg _) (by positivity)
    have hu_le2 : u ≤ 2 := by
      have hdiv_le : (η * δ) ^ 2 / K ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hK_pos zero_lt_two]; nlinarith
      linarith
    have hlog_ge : u / 2 ≤ Real.log (1 + u) := half_le_log_one_add_of_le_two hu_nn hu_le2
    refine le_trans ?_ hmin
    rw [hid, show (1 / 36 : ℝ) * (η * δ ^ 2 / (Fintype.card A : ℝ)) =
        η⁻¹ * (((η * δ) ^ 2 / (18 * K)) / 2) by dsimp [K]; field_simp [hη.ne', hK_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_left ((by linarith : _ ≤ u / 2).trans hlog_ge)
      (inv_nonneg.mpr hη.le)

end Papers.arxiv_2603_02155
