module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Birthday Estimators Are
   Uniformly Optimal for Renyi Entropy", arXiv:2610.28581 (v1),
   https://arxiv.org/abs/2610.28581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28581.Preliminaries
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Data.Finset.Powerset

/-!
# The Birthday Estimator and Minimax Sample Complexity Conventions

Formalization of Sections 2.2 and 2.3 (the i.i.d. product sample law, empirical symbol counts,
collision statistics, unbiased collision estimation, the plug-in birthday Rényi entropy estimator
and its $\overline{\mathbb{R}}$-valued extension, order capping, and minimax sample complexity) of
Maciej Skórski, *Birthday Estimators Are Uniformly Optimal for Rényi Entropy*
(`arXiv:2610.28581v1`).

## Main declarations

- Section 2.2 (The birthday estimator):
  - `Papers.arxiv_2610_28581.sampleMeasure`: i.i.d. product sample law $p^{\otimes n}$ on
    $\mathrm{Fin}\, n \to \alpha$, together with the operational $d$-sample coincidence identity
    `sampleMeasure_real_all_eq_eq_collisionProb`.
  - `Papers.arxiv_2610_28581.symbolCount`: empirical symbol frequency $N_x(X)$.
  - `Papers.arxiv_2610_28581.sampleCollisionSubsetSum`,
    `Papers.arxiv_2610_28581.sampleCollisionCountNat`, and
    `Papers.arxiv_2610_28581.sampleCollisionCount`: $d$-subset coincidence sum and histogram
    formula $\widehat{C}_d(X) = \sum_x \binom{N_x}{d}$, their equivalence
    `sampleCollisionCount_eq_subsetSum`, indicator expectation
    `integral_subsetCoincidenceIndicator`, and unbiasedness `integral_sampleCollisionCount` and
    `integral_sampleCollisionCount_div_choose`.
  - `Papers.arxiv_2610_28581.expectedCollisionRoot`: root-mean collision parameter
    $m = (\mathbb{E}[\widehat{C}_d])^{1/d} = (\binom{n}{d} P_d(p))^{1/d}$.
  - `Papers.arxiv_2610_28581.birthdayEstimator` and
    `Papers.arxiv_2610_28581.ebirthdayEstimator`: plug-in birthday Rényi entropy estimator
    $\widehat{H}_d(X) = \frac{1}{d-1}\log(\binom{n}{d} / \widehat{C}_d(X))$ and its
    $\overline{\mathbb{R}}$-valued extension ($+\infty$ when $\widehat{C}_d = 0$), with
    `ebirthdayEstimator_accuracy_iff` and `birthdayEstimator_sub_renyiEntropy`.
  - `Papers.arxiv_2610_28581.cappedOrder`: bias-capped order
    $d' = \min(d, \lceil 1 + 2 \log k / \varepsilon \rceil)$ and its bias bound
    `renyiEntropy_cappedOrder_sub_le_half`.
- Section 2.3 (Minimax conventions):
  - `Papers.arxiv_2610_28581.IsMinimaxAccurateSampleSize`,
    `Papers.arxiv_2610_28581.IsMinimaxAccurateSampleSizeEReal`,
    `Papers.arxiv_2610_28581.isMinimaxAccurateSampleSize_iff_ereal`, and
    `Papers.arxiv_2610_28581.minimaxSampleComplexity`: minimax $(\varepsilon, \delta)$-accurate
    sample size predicates (both $\mathbb{R}$- and $\overline{\mathbb{R}}$-valued) and least
    minimax sample complexity $n^*(k, d, \varepsilon, \delta)$.

## Source correspondence

In `main.tex`:
- Section 2.2 (lines 197–209), lines 228, 256, 332, 456:
  `sampleMeasure`, `symbolCount`, `sampleCollisionSubsetSum`, `sampleCollisionCountNat`,
  `sampleCollisionCount`, `sampleCollisionCount_eq_subsetSum`,
  `integral_subsetCoincidenceIndicator`, `integral_sampleCollisionCount`,
  `integral_sampleCollisionCount_div_choose`, `expectedCollisionRoot`, `birthdayEstimator`,
  `ebirthdayEstimator`, `ebirthdayEstimator_accuracy_iff`, `birthdayEstimator_sub_renyiEntropy`,
  `cappedOrder`, `renyiEntropy_cappedOrder_sub_le_half`.
- Section 2.3 (lines 210–212):
  `IsMinimaxAccurateSampleSize`, `IsMinimaxAccurateSampleSizeEReal`,
  `isMinimaxAccurateSampleSize_iff_ereal`, `minimaxSampleComplexity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2610_28581

variable {α : Type*}

/-! ### Section 2.2: The i.i.d. sample measure and collision statistics -/

/-- The i.i.d. product sample measure $p^{\otimes n}$ on `Fin n → α`. -/
def sampleMeasure [MeasurableSpace α] (n : ℕ) (p : PMF α) : Measure (Fin n → α) :=
  Measure.pi (fun _ : Fin n ↦ p.toMeasure)

/-- Definitional unfolding of `sampleMeasure n p`. -/
lemma sampleMeasure_def [MeasurableSpace α] (n : ℕ) (p : PMF α) :
    sampleMeasure n p = Measure.pi (fun _ : Fin n ↦ p.toMeasure) := by rfl

instance [MeasurableSpace α] (n : ℕ) (p : PMF α) :
    IsProbabilityMeasure (sampleMeasure n p) := by
  rw [sampleMeasure_def]
  infer_instance

/-- Point mass of the i.i.d. sample measure `sampleMeasure n p` at a sample vector `X`. -/
@[simp, grind =]
lemma sampleMeasure_singleton [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (p : PMF α) (X : Fin n → α) :
    sampleMeasure n p {X} = ∏ i : Fin n, p (X i) := by
  have hset : ({X} : Set (Fin n → α)) = Set.univ.pi (fun i : Fin n ↦ {X i}) := by
    ext Y
    simp [funext_iff]
  rw [sampleMeasure_def, hset, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    p.toMeasure_apply_singleton (X i) (measurableSet_singleton _)

/-- Real point mass of `sampleMeasure n p` at a sample vector `X`. -/
@[simp, grind =]
lemma sampleMeasure_real_singleton [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (p : PMF α) (X : Fin n → α) :
    (sampleMeasure n p).real {X} = ∏ i : Fin n, (p (X i)).toReal := by
  rw [Measure.real, sampleMeasure_singleton, ENNReal.toReal_prod]

/-- Cylinder event probability under `sampleMeasure n p`: for any subset $S \subseteq [n]$ and
symbol $x \in \alpha$, the probability that $X_i = x$ for all $i \in S$ is $p(x)^{|S|}$. -/
lemma sampleMeasure_cylinder_const [MeasurableSpace α] [MeasurableSingletonClass α]
    {n : ℕ} (S : Finset (Fin n)) (x : α) (p : PMF α) :
    sampleMeasure n p {X : Fin n → α | ∀ i ∈ S, X i = x} = (p x) ^ S.card := by
  classical
  have hset : {X : Fin n → α | ∀ i ∈ S, X i = x} =
      Set.univ.pi (fun i : Fin n ↦ if i ∈ S then ({x} : Set α) else Set.univ) := by
    ext X
    simp
  rw [sampleMeasure_def, hset, Measure.pi_pi]
  have hfactor : ∀ i : Fin n,
      p.toMeasure (if i ∈ S then ({x} : Set α) else Set.univ) =
        if i ∈ S then p x else 1 := fun i ↦ by
    split_ifs
    · exact p.toMeasure_apply_singleton x (measurableSet_singleton x)
    · exact measure_univ
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
    Finset.prod_const_one, mul_one]

/-- Real cylinder event probability under `sampleMeasure n p`. -/
lemma sampleMeasure_real_cylinder_const [MeasurableSpace α] [MeasurableSingletonClass α]
    {n : ℕ} (S : Finset (Fin n)) (x : α) (p : PMF α) :
    (sampleMeasure n p).real {X : Fin n → α | ∀ i ∈ S, X i = x} =
      (p x).toReal ^ S.card := by
  rw [Measure.real, sampleMeasure_cylinder_const, ENNReal.toReal_pow]

/-- Operational $d$-sample coincidence identity: for $d \ge 1$, the probability under
$p^{\otimes d}$ that $d$ independent draws all coincide equals `collisionProb d p`. -/
theorem sampleMeasure_real_all_eq_eq_collisionProb [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    (sampleMeasure d p).real {ω : Fin d → α | ∀ i j : Fin d, ω i = ω j} =
      collisionProb d p := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  have hset : ({ω : Fin d → α | ∀ i j : Fin d, ω i = ω j} : Set (Fin d → α)) =
      (Finset.univ.image (fun x : α ↦ Function.const (Fin d) x) : Set (Fin d → α)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range, funext_iff, Function.const_apply]
    refine ⟨fun h ↦ ⟨ω i₀, fun i ↦ (h i i₀).symm⟩, fun ⟨x, hx⟩ i j ↦ by rw [← hx i, ← hx j]⟩
  have hinj : Function.Injective (fun x : α ↦ Function.const (Fin d) x) := fun x y hxy ↦
    congr_fun hxy i₀
  rw [hset, ← sum_measureReal_singleton, Finset.sum_image fun x _ y _ hxy ↦ hinj hxy]
  simp only [sampleMeasure_real_singleton, Function.const_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [collisionProb_def]

/-- Operational $d$-sample coincidence identity stated directly on
`Measure.pi (fun _ : Fin d ↦ p.toMeasure)`. -/
theorem measureReal_pi_all_eq_eq_collisionProb [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    (Measure.pi (fun _ : Fin d ↦ p.toMeasure)).real {ω : Fin d → α | ∀ i j : Fin d, ω i = ω j} =
      collisionProb d p :=
  sampleMeasure_real_all_eq_eq_collisionProb hd p

/-- Empirical symbol count $N_x(X) = |\{i \in [n] : X_i = x\}|$ of symbol $x$ in sample $X$. -/
def symbolCount [DecidableEq α] {n : ℕ} (x : α) (X : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ X i = x)).card

/-- Definitional unfolding of `symbolCount x X`. -/
lemma symbolCount_def [DecidableEq α] {n : ℕ} (x : α) (X : Fin n → α) :
    symbolCount x X = (Finset.univ.filter (fun i : Fin n ↦ X i = x)).card := by rfl

/-- Each symbol count $N_x(X)$ is at most the sample size $n$. -/
lemma symbolCount_le [DecidableEq α] {n : ℕ} (x : α) (X : Fin n → α) :
    symbolCount x X ≤ n := by
  simpa [symbolCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ X i = x)

/-- The empirical symbol counts sum to the total sample size: $\sum_{x \in \alpha} N_x(X) = n$. -/
@[simp]
lemma sum_symbolCount_eq [DecidableEq α] [Fintype α] {n : ℕ} (X : Fin n → α) :
    ∑ x : α, symbolCount x X = n := by
  simp only [symbolCount_def]
  rw [← Finset.card_biUnion]
  · have hcov : (Finset.univ : Finset α).biUnion
        (fun x : α ↦ Finset.filter (fun i : Fin n ↦ X i = x) Finset.univ) = Finset.univ := by
      ext i
      simp
    rw [hcov, Finset.card_univ, Fintype.card_fin]
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro i hix hiy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
    exact hxy (hix.symm.trans hiy)

/-- Subset-indicator definition of the sample collision count:
$\sum_{S \in \binom{[n]}{d}} \mathbf{1}\{\exists x, \forall i \in S, X_i = x\}$. -/
def sampleCollisionSubsetSum [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) : ℕ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
    if ∃ x : α, ∀ i ∈ S, X i = x then 1 else 0

/-- Definitional unfolding of `sampleCollisionSubsetSum d X`. -/
lemma sampleCollisionSubsetSum_def [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ)
    (X : Fin n → α) :
    sampleCollisionSubsetSum d X =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        if ∃ x : α, ∀ i ∈ S, X i = x then 1 else 0 := by rfl

/-- Natural-valued histogram definition of the sample collision count
$\widehat{C}_d(X) = \sum_{x \in \alpha} \binom{N_x(X)}{d}$. -/
def sampleCollisionCountNat [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) : ℕ :=
  ∑ x : α, (symbolCount x X).choose d

/-- Definitional unfolding of `sampleCollisionCountNat d X`. -/
lemma sampleCollisionCountNat_def [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) :
    sampleCollisionCountNat d X = ∑ x : α, (symbolCount x X).choose d := by rfl

/-- Real-valued sample collision count
$\widehat{C}_d(X) = \sum_{x \in \alpha} \binom{N_x(X)}{d}$. -/
def sampleCollisionCount [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) : ℝ :=
  ∑ x : α, ((symbolCount x X).choose d : ℝ)

/-- Definitional unfolding of `sampleCollisionCount d X`. -/
lemma sampleCollisionCount_def [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) :
    sampleCollisionCount d X = ∑ x : α, ((symbolCount x X).choose d : ℝ) := by rfl

/-- `sampleCollisionCount d X` is the real cast of `sampleCollisionCountNat d X`. -/
lemma sampleCollisionCount_eq_natCast [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ)
    (X : Fin n → α) :
    sampleCollisionCount d X = (sampleCollisionCountNat d X : ℝ) := by
  simp [sampleCollisionCount_def, sampleCollisionCountNat_def]

/-- The sample collision count $\widehat{C}_d(X)$ is always nonnegative. -/
lemma sampleCollisionCount_nonneg [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) :
    0 ≤ sampleCollisionCount d X :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- When the sample size $n$ is strictly smaller than the order $d$, $\widehat{C}_d(X) = 0$. -/
@[simp, grind =]
lemma sampleCollisionCount_eq_zero_of_lt [DecidableEq α] [Fintype α] {n d : ℕ} (hnd : n < d)
    (X : Fin n → α) : sampleCollisionCount d X = 0 := by
  rw [sampleCollisionCount_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Nat.choose_eq_zero_of_lt ((symbolCount_le x X).trans_lt hnd), Nat.cast_zero]

private lemma choose_symbolCount_eq_sum_powersetCard [DecidableEq α] {n : ℕ} (x : α) (d : ℕ)
    (X : Fin n → α) :
    (symbolCount x X).choose d =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        if ∀ i ∈ S, X i = x then 1 else 0 := by
  rw [symbolCount_def, ← Finset.card_powersetCard, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext S
  simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  tauto

/-- Combinatorial identity equating the histogram sum $\sum_x \binom{N_x}{d}$ and the $d$-subset
coincidence indicator sum for $d \ge 1$. -/
theorem sampleCollisionCountNat_eq_subsetSum [DecidableEq α] [Fintype α] {n d : ℕ}
    (hd : 1 ≤ d) (X : Fin n → α) :
    sampleCollisionCountNat d X = sampleCollisionSubsetSum d X := by
  rw [sampleCollisionCountNat_def, sampleCollisionSubsetSum_def]
  simp_rw [choose_symbolCount_eq_sum_powersetCard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨i₀, hi₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  split_ifs with hex
  · obtain ⟨x₀, hx₀⟩ := hex
    rw [Finset.sum_eq_single x₀]
    · exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hx₀).elim
    · intro y _ hyx
      have hnot : ¬ ∀ i ∈ S, X i = y := fun hy ↦ hyx ((hy i₀ hi₀).symm.trans (hx₀ i₀ hi₀))
      simp [hnot]
    · intro hmem
      exact (hmem (Finset.mem_univ x₀)).elim
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hnot : ¬ ∀ i ∈ S, X i = x := fun hx ↦ hex ⟨x, hx⟩
    simp [hnot]

/-- Real-valued combinatorial identity equating $\widehat{C}_d(X) = \sum_x \binom{N_x}{d}$ and the
$d$-subset coincidence indicator sum for $d \ge 1$. -/
theorem sampleCollisionCount_eq_subsetSum [DecidableEq α] [Fintype α] {n d : ℕ}
    (hd : 1 ≤ d) (X : Fin n → α) :
    sampleCollisionCount d X = (sampleCollisionSubsetSum d X : ℝ) := by
  rw [sampleCollisionCount_eq_natCast, sampleCollisionCountNat_eq_subsetSum hd]

/-- Each $d$-subset coincidence indicator $\mathbf{1}\{\exists x, \forall i \in S, X_i = x\}$ has
expectation $P_d(p)$ under $p^{\otimes n}$ when $|S| = d$ and $1 \le d$. -/
theorem integral_subsetCoincidenceIndicator [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin n)}
    (hScard : S.card = d) (p : PMF α) :
    ∫ X : Fin n → α, (by classical exact if ∃ x : α, ∀ i ∈ S, X i = x then (1 : ℝ) else 0)
      ∂(sampleMeasure n p) = collisionProb d p := by
  classical
  obtain ⟨i₀, hi₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hpoint : ∀ X : Fin n → α,
      (if ∃ x : α, ∀ i ∈ S, X i = x then (1 : ℝ) else 0) =
        ∑ x : α, ({Y : Fin n → α | ∀ i ∈ S, Y i = x} : Set (Fin n → α)).indicator
          (fun _ ↦ (1 : ℝ)) X := fun X ↦ by
    split_ifs with hex
    · obtain ⟨x₀, hx₀⟩ := hex
      symm
      rw [Finset.sum_eq_single x₀]
      · exact Set.indicator_of_mem hx₀ _
      · intro y _ hyx
        have hnot : ¬ ∀ i ∈ S, X i = y := fun hy ↦ hyx ((hy i₀ hi₀).symm.trans (hx₀ i₀ hi₀))
        simp [Set.indicator, hnot]
      · intro hmem
        exact (hmem (Finset.mem_univ x₀)).elim
    · symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnot : ¬ ∀ i ∈ S, X i = x := fun hx ↦ hex ⟨x, hx⟩
      simp [Set.indicator, hnot]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun x _ ↦ Integrable.of_finite]
  have hterm : ∀ x : α,
      (∫ X, ({Y : Fin n → α | ∀ i ∈ S, Y i = x} : Set (Fin n → α)).indicator
        (fun _ ↦ (1 : ℝ)) X ∂(sampleMeasure n p)) = (p x).toReal ^ d := fun x ↦ by
    rw [integral_indicator (MeasurableSet.of_discrete), integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, mul_one,
      sampleMeasure_real_cylinder_const, hScard]
  simp_rw [hterm]
  rw [collisionProb_def]

/-- Unbiased expectation identity for the sample collision count:
$\mathbb{E}[\widehat{C}_d] = \binom{n}{d} P_d(p)$. -/
theorem integral_sampleCollisionCount [DecidableEq α] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n d : ℕ} (p : PMF α) :
    ∫ X, sampleCollisionCount d X ∂(sampleMeasure n p) =
      (n.choose d : ℝ) * collisionProb d p := by
  have hpoint : ∀ X : Fin n → α, sampleCollisionCount d X =
      ∑ x : α, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ({Y : Fin n → α | ∀ i ∈ S, Y i = x} : Set (Fin n → α)).indicator (fun _ ↦ (1 : ℝ)) X := by
    intro X
    rw [sampleCollisionCount_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [choose_symbolCount_eq_sum_powersetCard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : ∀ i ∈ S, X i = x <;> simp [Set.indicator, hS]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun x _ ↦ Integrable.of_finite]
  have hinner : ∀ x : α,
      (∫ X, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ({Y : Fin n → α | ∀ i ∈ S, Y i = x} : Set (Fin n → α)).indicator (fun _ ↦ (1 : ℝ)) X
          ∂(sampleMeasure n p)) = (n.choose d : ℝ) * (p x).toReal ^ d := fun x ↦ by
    rw [integral_finsetSum _ fun S _ ↦ Integrable.of_finite]
    have hS_int : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (∫ X, ({Y : Fin n → α | ∀ i ∈ S, Y i = x} : Set (Fin n → α)).indicator
          (fun _ ↦ (1 : ℝ)) X ∂(sampleMeasure n p)) = (p x).toReal ^ d := fun S hS ↦ by
      rw [integral_indicator (MeasurableSet.of_discrete), integral_const,
        measureReal_restrict_apply_univ, smul_eq_mul, mul_one,
        sampleMeasure_real_cylinder_const, (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hS_int, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum, ← collisionProb_def]

/-- Unbiasedness of the normalized collision estimator $\widehat{C}_d / \binom{n}{d}$ for $P_d(p)$
when $d \le n$. -/
theorem integral_sampleCollisionCount_div_choose [DecidableEq α] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n d : ℕ} (hdn : d ≤ n) (p : PMF α) :
    ∫ X, sampleCollisionCount d X / (n.choose d : ℝ) ∂(sampleMeasure n p) =
      collisionProb d p := by
  have hchoose_pos : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  rw [integral_div, integral_sampleCollisionCount, mul_div_cancel_left₀ _ hchoose_pos.ne']

/-- Root-mean collision parameter
$m = (\mathbb{E}[\widehat{C}_d])^{1/d} = (\binom{n}{d} P_d(p))^{1/d}$. -/
def expectedCollisionRoot [Fintype α] (n d : ℕ) (p : PMF α) : ℝ :=
  ((n.choose d : ℝ) * collisionProb d p) ^ (1 / (d : ℝ))

/-- Definitional unfolding of `expectedCollisionRoot n d p`. -/
lemma expectedCollisionRoot_def [Fintype α] (n d : ℕ) (p : PMF α) :
    expectedCollisionRoot n d p = ((n.choose d : ℝ) * collisionProb d p) ^ (1 / (d : ℝ)) := by rfl

/-- The root-mean collision parameter $m$ is nonnegative. -/
lemma expectedCollisionRoot_nonneg [Fintype α] (n d : ℕ) (p : PMF α) :
    0 ≤ expectedCollisionRoot n d p :=
  Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (collisionProb_nonneg d p)) _

/-- For $1 \le d \le n$, the root-mean collision parameter $m$ is strictly positive. -/
lemma expectedCollisionRoot_pos [Fintype α] {n d : ℕ} (hdn : d ≤ n) (p : PMF α) :
    0 < expectedCollisionRoot n d p :=
  Real.rpow_pos_of_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hdn)) (collisionProb_pos d p)) _

/-- When $1 \le d$ and $n < d$, the root-mean collision parameter $m$ vanishes. -/
@[simp, grind =]
lemma expectedCollisionRoot_eq_zero_of_lt [Fintype α] {n d : ℕ} (hd : 1 ≤ d) (hnd : n < d)
    (p : PMF α) : expectedCollisionRoot n d p = 0 := by
  have hd0 : (1 : ℝ) / (d : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [expectedCollisionRoot_def, Nat.choose_eq_zero_of_lt hnd, Nat.cast_zero, zero_mul,
    Real.zero_rpow hd0]

/-- `expectedCollisionRoot n d p` equals $(\mathbb{E}[\widehat{C}_d])^{1/d}$. -/
theorem expectedCollisionRoot_eq_integral_rpow [DecidableEq α] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n d : ℕ) (p : PMF α) :
    expectedCollisionRoot n d p =
      (∫ X, sampleCollisionCount d X ∂(sampleMeasure n p)) ^ (1 / (d : ℝ)) := by
  rw [integral_sampleCollisionCount p, expectedCollisionRoot_def]

/-- Factorization $m = \binom{n}{d}^{1/d} \|p\|_d$. -/
lemma expectedCollisionRoot_eq_mul [Fintype α] (n d : ℕ) (p : PMF α) :
    expectedCollisionRoot n d p = (n.choose d : ℝ) ^ (1 / (d : ℝ)) * collisionNorm d p := by
  rw [expectedCollisionRoot_def, collisionNorm_def,
    Real.mul_rpow (Nat.cast_nonneg _) (collisionProb_nonneg d p)]

/-- For $d \ge 1$, $m^d = \binom{n}{d} P_d(p)$ in real powers. -/
lemma expectedCollisionRoot_rpow_natCast [Fintype α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    (expectedCollisionRoot n d p) ^ (d : ℝ) = (n.choose d : ℝ) * collisionProb d p := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expectedCollisionRoot_def,
    ← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _) (collisionProb_nonneg d p)),
    one_div_mul_cancel hd0, Real.rpow_one]

/-- For $d \ge 1$, $m^d = \binom{n}{d} P_d(p)$ in natural powers. -/
@[simp, grind =]
lemma expectedCollisionRoot_pow [Fintype α] {n d : ℕ} (hd : 1 ≤ d) (p : PMF α) :
    (expectedCollisionRoot n d p) ^ d = (n.choose d : ℝ) * collisionProb d p := by
  rw [← Real.rpow_natCast, expectedCollisionRoot_rpow_natCast hd]

/-- Lower bound $m \ge \frac{n}{d} \|p\|_d$ on the root-mean collision parameter for
$1 \le d \le n$. -/
theorem div_mul_collisionNorm_le_expectedCollisionRoot [Fintype α] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (p : PMF α) :
    ((n : ℝ) / (d : ℝ)) * collisionNorm d p ≤ expectedCollisionRoot n d p := by
  rw [expectedCollisionRoot_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (collisionNorm_nonneg d p)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose := div_pow_le_choose hd hdn
  have hrpow := Real.rpow_le_rpow (by positivity) hchoose (one_div_nonneg.mpr hd_pos.le)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne',
    Real.rpow_one] at hrpow

/-- The birthday Rényi entropy estimator
$\widehat{H}_d(X) = \frac{1}{d - 1} \log \frac{\binom{n}{d}}{\widehat{C}_d(X)}$. -/
def birthdayEstimator [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) : ℝ :=
  (1 / ((d : ℝ) - 1)) * Real.log ((n.choose d : ℝ) / sampleCollisionCount d X)

/-- Definitional unfolding of `birthdayEstimator d X`. -/
lemma birthdayEstimator_def [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) :
    birthdayEstimator d X =
      (1 / ((d : ℝ) - 1)) * Real.log ((n.choose d : ℝ) / sampleCollisionCount d X) := by rfl

/-- Extended-real birthday Rényi entropy estimator taking the value $+\infty$ (`⊤ : EReal`) when
$\widehat{C}_d(X) = 0$. -/
def ebirthdayEstimator [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) : EReal :=
  if sampleCollisionCount d X = 0 then ⊤ else (birthdayEstimator d X : EReal)

/-- Definitional unfolding of `ebirthdayEstimator d X`. -/
lemma ebirthdayEstimator_def [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) :
    ebirthdayEstimator d X =
      if sampleCollisionCount d X = 0 then ⊤ else (birthdayEstimator d X : EReal) := by rfl

/-- When $\widehat{C}_d(X) = 0$, the extended birthday estimator equals `⊤`. -/
@[simp, grind =]
lemma ebirthdayEstimator_of_eq_zero [DecidableEq α] [Fintype α] {n d : ℕ} {X : Fin n → α}
    (h : sampleCollisionCount d X = 0) : ebirthdayEstimator d X = ⊤ := by
  simp [ebirthdayEstimator_def, h]

/-- When $\widehat{C}_d(X) > 0$, the extended birthday estimator coincides with
`(birthdayEstimator d X : EReal)`. -/
@[simp, grind =]
lemma ebirthdayEstimator_of_pos [DecidableEq α] [Fintype α] {n d : ℕ} {X : Fin n → α}
    (h : 0 < sampleCollisionCount d X) :
    ebirthdayEstimator d X = (birthdayEstimator d X : EReal) := by
  simp [ebirthdayEstimator_def, h.ne']

/-- Exact equivalence between finite $\varepsilon$-accuracy of the extended birthday estimator
`ebirthdayEstimator d X` and positive collision count plus real $\varepsilon$-accuracy of
`birthdayEstimator d X`. -/
theorem ebirthdayEstimator_accuracy_iff [DecidableEq α] [Fintype α] {n d : ℕ} {H ε : ℝ}
    {X : Fin n → α} :
    (∃ y : ℝ, ebirthdayEstimator d X = (y : EReal) ∧ |y - H| ≤ ε) ↔
      0 < sampleCollisionCount d X ∧ |birthdayEstimator d X - H| ≤ ε := by
  constructor
  · rintro ⟨y, hy_eq, hy_le⟩
    have hne0 : sampleCollisionCount d X ≠ 0 := by
      intro h0
      rw [ebirthdayEstimator_of_eq_zero h0] at hy_eq
      exact EReal.coe_ne_top y hy_eq.symm
    have hpos : 0 < sampleCollisionCount d X :=
      lt_of_le_of_ne (sampleCollisionCount_nonneg d X) hne0.symm
    rw [ebirthdayEstimator_of_pos hpos, EReal.coe_eq_coe_iff] at hy_eq
    exact ⟨hpos, hy_eq ▸ hy_le⟩
  · rintro ⟨hpos, hle⟩
    exact ⟨birthdayEstimator d X, ebirthdayEstimator_of_pos hpos, hle⟩

/-- Log-ratio deviation identity in terms of $\widehat{C}_d / m^d$: for $1 \le d \le n$ and
$\widehat{C}_d(X) > 0$,
$\widehat{H}_d(X) - H_d(p) = -\frac{1}{d - 1} \log(\widehat{C}_d(X) / m^d)$. -/
theorem birthdayEstimator_sub_renyiEntropy_eq_neg_div_mul_log [DecidableEq α] [Fintype α]
    {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (p : PMF α) {X : Fin n → α}
    (hX : 0 < sampleCollisionCount d X) :
    birthdayEstimator d X - renyiEntropy d p =
      -(1 / ((d : ℝ) - 1)) *
        Real.log (sampleCollisionCount d X / (expectedCollisionRoot n d p) ^ d) := by
  have hchoose_pos : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  have hP_pos : 0 < collisionProb d p := collisionProb_pos d p
  rw [birthdayEstimator_def, renyiEntropy_def, expectedCollisionRoot_pow hd,
    Real.log_div hchoose_pos.ne' hX.ne',
    Real.log_div hX.ne' (mul_pos hchoose_pos hP_pos).ne',
    Real.log_mul hchoose_pos.ne' hP_pos.ne']
  ring

/-- Root-scale log-ratio deviation identity: for $1 \le d \le n$ and $\widehat{C}_d(X) > 0$,
$\widehat{H}_d(X) - H_d(p) = -\frac{d}{d - 1} \log(\widehat{C}_d(X)^{1/d} / m)$. -/
theorem birthdayEstimator_sub_renyiEntropy [DecidableEq α] [Fintype α]
    {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (p : PMF α) {X : Fin n → α}
    (hX : 0 < sampleCollisionCount d X) :
    birthdayEstimator d X - renyiEntropy d p =
      -((d : ℝ) / ((d : ℝ) - 1)) *
        Real.log ((sampleCollisionCount d X) ^ (1 / (d : ℝ)) / expectedCollisionRoot n d p) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : 0 < expectedCollisionRoot n d p := expectedCollisionRoot_pos hdn p
  have hroot_pos : 0 < (sampleCollisionCount d X) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hX _
  rw [birthdayEstimator_sub_renyiEntropy_eq_neg_div_mul_log hd hdn p hX,
    ← Real.rpow_natCast (expectedCollisionRoot n d p) d,
    Real.log_div hX.ne' (Real.rpow_pos_of_pos hm_pos _).ne',
    Real.log_rpow hm_pos,
    Real.log_div hroot_pos.ne' hm_pos.ne',
    Real.log_rpow hX]
  field_simp [hd0]

/-- Absolute-value root-scale log-ratio deviation identity: for $2 \le d \le n$ and
$\widehat{C}_d(X) > 0$,
$|\widehat{H}_d(X) - H_d(p)| = \frac{d}{d - 1} |\log(\widehat{C}_d(X)^{1/d} / m)|$. -/
theorem abs_birthdayEstimator_sub_renyiEntropy [DecidableEq α] [Fintype α]
    {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (p : PMF α) {X : Fin n → α}
    (hX : 0 < sampleCollisionCount d X) :
    |birthdayEstimator d X - renyiEntropy d p| =
      ((d : ℝ) / ((d : ℝ) - 1)) *
        |Real.log ((sampleCollisionCount d X) ^ (1 / (d : ℝ)) / expectedCollisionRoot n d p)| := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcoef : 0 ≤ (d : ℝ) / ((d : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  rw [birthdayEstimator_sub_renyiEntropy (by omega) hdn p hX, neg_mul, abs_neg, abs_mul,
    abs_of_nonneg hcoef]

/-- Bias-capped Rényi order $d' = \min(d, \lceil 1 + 2 \log k / \varepsilon \rceil)$. -/
def cappedOrder (k d : ℕ) (ε : ℝ) : ℕ :=
  min d ⌈1 + 2 * Real.log (k : ℝ) / ε⌉₊

/-- Definitional unfolding of `cappedOrder k d ε`. -/
lemma cappedOrder_def (k d : ℕ) (ε : ℝ) :
    cappedOrder k d ε = min d ⌈1 + 2 * Real.log (k : ℝ) / ε⌉₊ := by rfl

/-- The capped order never exceeds $d$. -/
lemma cappedOrder_le_left (k d : ℕ) (ε : ℝ) : cappedOrder k d ε ≤ d :=
  Nat.min_le_left _ _

/-- The capped order never exceeds $\lceil 1 + 2 \log k / \varepsilon \rceil$. -/
lemma cappedOrder_le_right (k d : ℕ) (ε : ℝ) :
    cappedOrder k d ε ≤ ⌈1 + 2 * Real.log (k : ℝ) / ε⌉₊ :=
  Nat.min_le_right _ _

/-- For $k \ge 2$, $d \ge 2$, and $\varepsilon > 0$, the capped order satisfies $d' \ge 2$. -/
lemma two_le_cappedOrder {k d : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hd : 2 ≤ d) (hε : 0 < ε) :
    2 ≤ cappedOrder k d ε := by
  rw [cappedOrder_def, le_min_iff]
  refine ⟨hd, ?_⟩
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith)
  have h1 : (1 : ℝ) < 1 + 2 * Real.log (k : ℝ) / ε := by
    have : 0 < 2 * Real.log (k : ℝ) / ε := by positivity
    linarith
  exact Nat.lt_ceil.mpr (by simpa using h1)

/-- At the capped order $d' = \min(d, \lceil 1 + 2 \log k / \varepsilon \rceil)$, the order bias
satisfies $0 \le H_{d'}(p) - H_d(p) \le \varepsilon / 2$ for every distribution on $|\alpha| \le k$
symbols ($k \ge 2$, $d \ge 2$, $\varepsilon > 0$). -/
theorem renyiEntropy_cappedOrder_sub_le_half [Fintype α] {k d : ℕ} {ε : ℝ}
    (hcard : Fintype.card α ≤ k) (hk : 2 ≤ k) (hd : 2 ≤ d) (hε : 0 < ε) (p : PMF α) :
    renyiEntropy (cappedOrder k d ε) p - renyiEntropy d p ≤ ε / 2 := by
  by_cases hcap : d ≤ ⌈1 + 2 * Real.log (k : ℝ) / ε⌉₊
  · have heq : cappedOrder k d ε = d := Nat.min_eq_left hcap
    rw [heq, sub_self]
    linarith
  · push Not at hcap
    have heq : cappedOrder k d ε = ⌈1 + 2 * Real.log (k : ℝ) / ε⌉₊ := Nat.min_eq_right hcap.le
    have hd'2 : 2 ≤ cappedOrder k d ε := two_le_cappedOrder hk hd hε
    have hd'd : cappedOrder k d ε ≤ d := cappedOrder_le_left k d ε
    have hle := renyiEntropy_sub_le_log_div_of_card_le hcard hd'2 hd'd p
    refine hle.trans ?_
    have hceil : 1 + 2 * Real.log (k : ℝ) / ε ≤ (cappedOrder k d ε : ℝ) := by
      rw [heq]
      exact Nat.le_ceil _
    have hd'1 : (0 : ℝ) < (cappedOrder k d ε : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (cappedOrder k d ε : ℝ) := by exact_mod_cast hd'2
      linarith
    rw [div_le_iff₀ hd'1]
    have hmul : 2 * Real.log (k : ℝ) ≤ ε * ((cappedOrder k d ε : ℝ) - 1) := by
      have hdiv : 2 * Real.log (k : ℝ) / ε ≤ (cappedOrder k d ε : ℝ) - 1 := by linarith
      have := (div_le_iff₀ hε).mp hdiv
      linarith
    linarith

/-! ### Section 2.3: Minimax conventions -/

/-- A sample size $n$ is minimax $(\varepsilon, \delta)$-accurate for order-$d$ Rényi entropy over
alphabet size $k$ if there exists a measurable estimator
$\widehat{H} : (\mathrm{Fin}\, n \to \mathrm{Fin}\, k) \to \mathbb{R}$ that achieves additive error
at most $\varepsilon$ with probability at least $1 - \delta$ for every $p \in \mathcal{P}_k$. -/
def IsMinimaxAccurateSampleSize (k d : ℕ) (ε δ : ℝ) (n : ℕ) : Prop :=
  ∃ H_hat : (Fin n → Fin k) → ℝ, Measurable H_hat ∧
    ∀ p : PMF (Fin k), 1 - δ ≤ (sampleMeasure n p).real {X | |H_hat X - renyiEntropy d p| ≤ ε}

/-- Definitional unfolding of `IsMinimaxAccurateSampleSize k d ε δ n`. -/
lemma isMinimaxAccurateSampleSize_def (k d : ℕ) (ε δ : ℝ) (n : ℕ) :
    IsMinimaxAccurateSampleSize k d ε δ n =
      (∃ H_hat : (Fin n → Fin k) → ℝ, Measurable H_hat ∧
        ∀ p : PMF (Fin k),
          1 - δ ≤ (sampleMeasure n p).real {X | |H_hat X - renyiEntropy d p| ≤ ε}) := by rfl

/-- Characterization of `IsMinimaxAccurateSampleSize k d ε δ n`. -/
@[simp, grind =]
lemma isMinimaxAccurateSampleSize_iff (k d : ℕ) (ε δ : ℝ) (n : ℕ) :
    IsMinimaxAccurateSampleSize k d ε δ n ↔
      ∃ H_hat : (Fin n → Fin k) → ℝ, Measurable H_hat ∧
        ∀ p : PMF (Fin k),
          1 - δ ≤ (sampleMeasure n p).real {X | |H_hat X - renyiEntropy d p| ≤ ε} := Iff.rfl

/-- Extended-real (`EReal`-valued) version of `IsMinimaxAccurateSampleSize`, allowing estimators
such as $\widehat{H}_d$ that take the value $+\infty$ (`⊤`) on zero-collision samples while
requiring finite error $\le \varepsilon$ with probability at least $1 - \delta$. -/
def IsMinimaxAccurateSampleSizeEReal (k d : ℕ) (ε δ : ℝ) (n : ℕ) : Prop :=
  ∃ H_hat : (Fin n → Fin k) → EReal, Measurable H_hat ∧
    ∀ p : PMF (Fin k), 1 - δ ≤ (sampleMeasure n p).real
      {X | ∃ y : ℝ, H_hat X = (y : EReal) ∧ |y - renyiEntropy d p| ≤ ε}

/-- Definitional unfolding of `IsMinimaxAccurateSampleSizeEReal k d ε δ n`. -/
lemma isMinimaxAccurateSampleSizeEReal_def (k d : ℕ) (ε δ : ℝ) (n : ℕ) :
    IsMinimaxAccurateSampleSizeEReal k d ε δ n =
      (∃ H_hat : (Fin n → Fin k) → EReal, Measurable H_hat ∧
        ∀ p : PMF (Fin k), 1 - δ ≤ (sampleMeasure n p).real
          {X | ∃ y : ℝ, H_hat X = (y : EReal) ∧ |y - renyiEntropy d p| ≤ ε}) := by rfl

/-- Characterization of `IsMinimaxAccurateSampleSizeEReal k d ε δ n`. -/
@[simp, grind =]
lemma isMinimaxAccurateSampleSizeEReal_iff (k d : ℕ) (ε δ : ℝ) (n : ℕ) :
    IsMinimaxAccurateSampleSizeEReal k d ε δ n ↔
      ∃ H_hat : (Fin n → Fin k) → EReal, Measurable H_hat ∧
        ∀ p : PMF (Fin k), 1 - δ ≤ (sampleMeasure n p).real
          {X | ∃ y : ℝ, H_hat X = (y : EReal) ∧ |y - renyiEntropy d p| ≤ ε} := Iff.rfl

/-- Equivalence between `ℝ`-valued and `EReal`-valued minimax $(\varepsilon, \delta)$-accuracy at
sample size $n$: allowing estimators to return $\pm\infty$ does not reduce the minimax sample
complexity. -/
theorem isMinimaxAccurateSampleSize_iff_ereal (k d : ℕ) (ε δ : ℝ) (n : ℕ) :
    IsMinimaxAccurateSampleSize k d ε δ n ↔ IsMinimaxAccurateSampleSizeEReal k d ε δ n := by
  constructor
  · rintro ⟨H_hat, _, hacc⟩
    refine ⟨fun X ↦ (H_hat X : EReal), Measurable.of_discrete, fun p ↦ ?_⟩
    refine (hacc p).trans (measureReal_mono fun X hX ↦ ?_)
    exact ⟨H_hat X, rfl, hX⟩
  · rintro ⟨H_hat, _, hacc⟩
    refine ⟨fun X ↦ (H_hat X).toReal, Measurable.of_discrete, fun p ↦ ?_⟩
    refine (hacc p).trans (measureReal_mono fun X ⟨y, hy_eq, hy_le⟩ ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    rw [hy_eq, EReal.toReal_coe]
    exact hy_le

/-- Minimax sample complexity $n^*(k, d, \varepsilon, \delta)$, the least sample size $n$ for which
some estimator is $(\varepsilon, \delta)$-accurate on every distribution over $k$ symbols. -/
def minimaxSampleComplexity (k d : ℕ) (ε δ : ℝ) : ℕ :=
  sInf {n : ℕ | IsMinimaxAccurateSampleSize k d ε δ n}

/-- Definitional unfolding of `minimaxSampleComplexity k d ε δ`. -/
lemma minimaxSampleComplexity_def (k d : ℕ) (ε δ : ℝ) :
    minimaxSampleComplexity k d ε δ =
      sInf {n : ℕ | IsMinimaxAccurateSampleSize k d ε δ n} := by rfl

/-- Minimax sample complexity coincides with the infimum over `EReal`-valued estimators. -/
theorem minimaxSampleComplexity_eq_sInf_ereal (k d : ℕ) (ε δ : ℝ) :
    minimaxSampleComplexity k d ε δ =
      sInf {n : ℕ | IsMinimaxAccurateSampleSizeEReal k d ε δ n} := by
  rw [minimaxSampleComplexity_def]
  congr 1
  ext n
  exact isMinimaxAccurateSampleSize_iff_ereal k d ε δ n

/-- Any minimax $(\varepsilon, \delta)$-accurate sample size $n$ upper-bounds
$n^*(k, d, \varepsilon, \delta)$. -/
lemma minimaxSampleComplexity_le {k d n : ℕ} {ε δ : ℝ}
    (hn : IsMinimaxAccurateSampleSize k d ε δ n) :
    minimaxSampleComplexity k d ε δ ≤ n := by
  rw [minimaxSampleComplexity_def]
  exact Nat.sInf_le hn

/-- If at least one minimax accurate sample size exists and every minimax accurate sample size is
at least $m$, then $m \le n^*(k, d, \varepsilon, \delta)$. -/
lemma le_minimaxSampleComplexity {k d m : ℕ} {ε δ : ℝ}
    (hex : ∃ n, IsMinimaxAccurateSampleSize k d ε δ n)
    (h : ∀ n, IsMinimaxAccurateSampleSize k d ε δ n → m ≤ n) :
    m ≤ minimaxSampleComplexity k d ε δ := by
  rw [minimaxSampleComplexity_def]
  exact le_csInf hex h

end Papers.arxiv_2610_28581

end
