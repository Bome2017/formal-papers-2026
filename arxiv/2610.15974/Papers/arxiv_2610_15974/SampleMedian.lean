module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Nonparametric.MedianOfMeans

/-!
# Sample Medians, Order Statistics, and Majority Counting

Formalizes general sample medians (`IsSampleMedian`), the lower sample median
(`lowerSampleMedian`), equivariance and Lipschitz continuity, and majority counting bounds for
`arXiv:2610.15974v1` (Section 2).

## Main declarations

* `Papers.«arxiv-2610.15974».IsSampleMedian`, `Papers.«arxiv-2610.15974».lowerSampleMedian`
* `Papers.«arxiv-2610.15974».isSampleMedian_iff_orderStatistic_le`
* `Papers.«arxiv-2610.15974».abs_lowerSampleMedian_sub_le`,
  `Papers.«arxiv-2610.15974».continuous_lowerSampleMedian`
* `Papers.«arxiv-2610.15974».half_le_card_abs_ge_of_isSampleMedian`,
  `Papers.«arxiv-2610.15974».inf_le_and_le_sup_of_isSampleMedian_of_half_lt_card`,
  `Papers.«arxiv-2610.15974».exists_isSampleMedian_fin_two_sharpness`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 2
(`\label{sec:main}`, `\label{eq:MoM}`).

-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section SampleMedians

/-- A real number `m` is a sample median of `x : Fin K → ℝ` if at least `K / 2` coordinates of `x`
are at most `m` and at least `K / 2` coordinates of `x` are at least `m`. -/
def IsSampleMedian {K : ℕ} (x : Fin K → ℝ) (m : ℝ) : Prop :=
  (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ x k ≤ m).card : ℝ) ∧
    (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ m ≤ x k).card : ℝ)

/-- Definitional equality for `Papers.«arxiv-2610.15974».IsSampleMedian`. -/
lemma isSampleMedian_def {K : ℕ} (x : Fin K → ℝ) (m : ℝ) :
    IsSampleMedian x m =
      ((K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ x k ≤ m).card : ℝ) ∧
        (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ m ≤ x k).card : ℝ)) :=
  rfl

@[simp, grind =]
lemma isSampleMedian_iff {K : ℕ} {x : Fin K → ℝ} {m : ℝ} :
    IsSampleMedian x m ↔
      (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ x k ≤ m).card : ℝ) ∧
        (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ m ≤ x k).card : ℝ) :=
  Iff.rfl

private lemma half_le_natCast_iff (K c : ℕ) : (K : ℝ) / 2 ≤ (c : ℝ) ↔ K ≤ 2 * c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (show (K : ℝ) ≤ (2 * c : ℕ) by push_cast; linarith)
  · have h2 : (K : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast h
    linarith

private lemma half_le_card_le_iff_orderStatistic_le {K : ℕ} [NeZero K] (x : Fin K → ℝ) (m : ℝ) :
    (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ x k ≤ m).card : ℝ) ↔
      TauCeti.orderStatistic ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ x ≤ m := by
  rw [TauCeti.orderStatistic_le_iff, half_le_natCast_iff]
  have hK : 0 < K := NeZero.pos K
  change K ≤ 2 * (Finset.univ.filter fun k ↦ x k ≤ m).card ↔
    (K - 1) / 2 < (Finset.univ.filter fun k ↦ x k ≤ m).card
  omega

private lemma half_le_card_ge_iff_le_orderStatistic {K : ℕ} [NeZero K] (x : Fin K → ℝ) (m : ℝ) :
    (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ m ≤ x k).card : ℝ) ↔
      m ≤ TauCeti.orderStatistic ⟨K / 2, by have := NeZero.pos K; omega⟩ x := by
  conv_rhs => rw [← not_lt, TauCeti.orderStatistic_lt_iff]
  set c_ge := (Finset.univ.filter fun k ↦ m ≤ x k).card
  set c_lt := (Finset.univ.filter fun k ↦ x k < m).card
  have hcompl : c_lt + c_ge = K := by
    have hnot : (Finset.univ.filter fun k ↦ m ≤ x k) =
        Finset.univ.filter fun k ↦ ¬ x k < m := by ext k; simp [not_lt]
    dsimp only [c_ge, c_lt]
    rw [hnot]
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun k : Fin K ↦ x k < m)
  rw [half_le_natCast_iff]
  change K ≤ 2 * c_ge ↔ ¬ K / 2 < c_lt
  omega

/-- On a nonempty finite sample `x : Fin K → ℝ`, `m` is a sample median if and only if `m` lies in
the closed interval between the `⌊(K - 1) / 2⌋`-th and `⌊K / 2⌋`-th order statistics of `x`. -/
theorem isSampleMedian_iff_orderStatistic_le {K : ℕ} [NeZero K] {x : Fin K → ℝ} {m : ℝ} :
    IsSampleMedian x m ↔
      TauCeti.orderStatistic ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ x ≤ m ∧
        m ≤ TauCeti.orderStatistic ⟨K / 2, by have := NeZero.pos K; omega⟩ x := by
  rw [isSampleMedian_iff, half_le_card_le_iff_orderStatistic_le,
    half_le_card_ge_iff_le_orderStatistic]

/-- The lower sample median of a nonempty tuple `x : Fin K → ℝ`, defined as the
`⌊(K - 1) / 2⌋`-th order statistic of `x`. -/
noncomputable def lowerSampleMedian {K : ℕ} [NeZero K] (x : Fin K → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ x

/-- Definitional equality for `Papers.«arxiv-2610.15974».lowerSampleMedian`. -/
lemma lowerSampleMedian_def {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    lowerSampleMedian x =
      TauCeti.orderStatistic ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ x :=
  rfl

private lemma central_orderStatistic_le {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    TauCeti.orderStatistic ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ x ≤
      TauCeti.orderStatistic ⟨K / 2, by have := NeZero.pos K; omega⟩ x := by
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x (by change (K - 1) / 2 ≤ K / 2; omega)

/-- The lower sample median `lowerSampleMedian x` satisfies `IsSampleMedian x`. -/
theorem isSampleMedian_lowerSampleMedian {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    IsSampleMedian x (lowerSampleMedian x) := by
  rw [isSampleMedian_iff_orderStatistic_le, lowerSampleMedian_def]
  exact ⟨le_rfl, central_orderStatistic_le x⟩

/-- The central order-statistic sample median `centralSampleMedian x` satisfies
`IsSampleMedian x`. -/
theorem isSampleMedian_centralSampleMedian {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    IsSampleMedian x (centralSampleMedian x) := by
  rw [isSampleMedian_iff_orderStatistic_le, centralSampleMedian_def]
  have hle := central_orderStatistic_le x
  constructor <;> linarith

/-- Variational characterization of the lower sample median as the infimum of all thresholds `m`
exceeded by at most half the sample:
`lowerSampleMedian x = sInf {m : ℝ | (K : ℝ) / 2 ≤ #{k | x k ≤ m}}`. -/
theorem lowerSampleMedian_eq_sInf {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    lowerSampleMedian x =
      sInf {m : ℝ | (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ x k ≤ m).card : ℝ)} := by
  have hset : {m : ℝ | (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ x k ≤ m).card : ℝ)} =
      Set.Ici (lowerSampleMedian x) := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, lowerSampleMedian_def]
    exact half_le_card_le_iff_orderStatistic_le x m
  rw [hset, csInf_Ici]

/-- On any nonempty finite index set `Fin K`, `lowerSampleMedian` preserves constants. -/
@[simp]
theorem lowerSampleMedian_const {K : ℕ} [NeZero K] (c : ℝ) :
    lowerSampleMedian (fun _ : Fin K ↦ c) = c := by
  rw [lowerSampleMedian_def, TauCeti.orderStatistic_def]

/-- Permuting the coordinates of `x` leaves `lowerSampleMedian x` unchanged. -/
@[simp, grind =]
theorem lowerSampleMedian_comp_perm {K : ℕ} [NeZero K] (x : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    lowerSampleMedian (x ∘ σ) = lowerSampleMedian x := by
  simp [lowerSampleMedian_def]

/-- Coordinatewise monotonicity of `Papers.«arxiv-2610.15974».lowerSampleMedian`. -/
theorem lowerSampleMedian_mono {K : ℕ} [NeZero K] {x y : Fin K → ℝ} (h : ∀ k, x k ≤ y k) :
    lowerSampleMedian x ≤ lowerSampleMedian y := by
  rw [lowerSampleMedian_def, lowerSampleMedian_def, TauCeti.orderStatistic_le_iff]
  set idx : Fin K := ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩
  have hy : (idx : ℕ) < (Finset.univ.filter fun i : Fin K ↦
      y i ≤ TauCeti.orderStatistic idx y).card :=
    (TauCeti.orderStatistic_le_iff idx y (TauCeti.orderStatistic idx y)).mp le_rfl
  exact hy.trans_le <| Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i).trans hi

/-- Positive affine equivariance of `Papers.«arxiv-2610.15974».lowerSampleMedian` under `t ↦ c * t +
d`
for `0 ≤ c`. -/
theorem lowerSampleMedian_affine {K : ℕ} [NeZero K] {c : ℝ} (hc : 0 ≤ c) (d : ℝ) (x : Fin K → ℝ) :
    lowerSampleMedian (fun k ↦ c * x k + d) = c * lowerSampleMedian x + d := by
  have hf : Monotone (fun t : ℝ ↦ c * t + d) := fun _ _ h ↦
    add_le_add (mul_le_mul_of_nonneg_left h hc) le_rfl
  change lowerSampleMedian ((fun t : ℝ ↦ c * t + d) ∘ x) = c * lowerSampleMedian x + d
  rw [lowerSampleMedian_def, lowerSampleMedian_def, TauCeti.orderStatistic_comp_of_monotone _ hf]

/-- Translation equivariance of `Papers.«arxiv-2610.15974».lowerSampleMedian` under coordinatewise
addition of a constant. -/
theorem lowerSampleMedian_add_const {K : ℕ} [NeZero K] (x : Fin K → ℝ) (c : ℝ) :
    lowerSampleMedian (fun k ↦ x k + c) = lowerSampleMedian x + c := by
  simpa using lowerSampleMedian_affine (zero_le_one (α := ℝ)) c x

/-- Translation equivariance of `Papers.«arxiv-2610.15974».lowerSampleMedian` under coordinatewise
subtraction of a constant. -/
theorem lowerSampleMedian_sub_const {K : ℕ} [NeZero K] (x : Fin K → ℝ) (c : ℝ) :
    lowerSampleMedian (fun k ↦ x k - c) = lowerSampleMedian x - c := by
  simpa [sub_eq_add_neg] using lowerSampleMedian_add_const x (-c)

/-- Nonnegative scaling equivariance of `Papers.«arxiv-2610.15974».lowerSampleMedian`. -/
theorem lowerSampleMedian_smul_nonneg {K : ℕ} [NeZero K] {c : ℝ} (hc : 0 ≤ c) (x : Fin K → ℝ) :
    lowerSampleMedian (fun k ↦ c * x k) = c * lowerSampleMedian x := by
  simpa using lowerSampleMedian_affine hc 0 x

/-- Uniform lower bound: if every coordinate of `x` is at least `c`, then so is
`lowerSampleMedian x`. -/
theorem le_lowerSampleMedian_of_forall_le {K : ℕ} [NeZero K] {c : ℝ} {x : Fin K → ℝ}
    (h : ∀ k, c ≤ x k) : c ≤ lowerSampleMedian x := by
  simpa [lowerSampleMedian_const] using lowerSampleMedian_mono h

/-- Uniform upper bound: if every coordinate of `x` is at most `c`, then so is
`lowerSampleMedian x`. -/
theorem lowerSampleMedian_le_of_forall_le {K : ℕ} [NeZero K] {c : ℝ} {x : Fin K → ℝ}
    (h : ∀ k, x k ≤ c) : lowerSampleMedian x ≤ c := by
  simpa [lowerSampleMedian_const] using lowerSampleMedian_mono h

/-- Supremum-norm nonexpansiveness of `Papers.«arxiv-2610.15974».lowerSampleMedian`: if every
coordinate
difference `|x k - y k|` is bounded by `s`, then `|lowerSampleMedian x - lowerSampleMedian y| ≤ s`.
-/
theorem abs_lowerSampleMedian_sub_le {K : ℕ} [NeZero K] {x y : Fin K → ℝ} {s : ℝ}
    (h : ∀ k, |x k - y k| ≤ s) :
    |lowerSampleMedian x - lowerSampleMedian y| ≤ s := by
  have hxy : lowerSampleMedian x ≤ lowerSampleMedian y + s := by
    rw [← lowerSampleMedian_add_const y s]
    exact lowerSampleMedian_mono fun k ↦ by linarith [(abs_le.mp (h k)).2]
  have hyx : lowerSampleMedian y ≤ lowerSampleMedian x + s := by
    rw [← lowerSampleMedian_add_const x s]
    exact lowerSampleMedian_mono fun k ↦ by linarith [(abs_le.mp (h k)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `Papers.«arxiv-2610.15974».lowerSampleMedian` on `Fin K → ℝ`. -/
@[fun_prop]
theorem continuous_lowerSampleMedian {K : ℕ} [NeZero K] :
    Continuous (lowerSampleMedian : (Fin K → ℝ) → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact abs_lowerSampleMedian_sub_le fun k ↦ by
    simpa [Real.dist_eq] using dist_le_pi_dist x y k

/-- Borel measurability of `Papers.«arxiv-2610.15974».lowerSampleMedian` on `Fin K → ℝ`. -/
@[fun_prop]
theorem measurable_lowerSampleMedian {K : ℕ} [NeZero K] :
    Measurable (lowerSampleMedian : (Fin K → ℝ) → ℝ) :=
  TauCeti.measurable_orderStatistic ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩

/-- Majority exceedance counting (non-strict): if `m` is any sample median of `x` and `δ ≤ |m|`,
then at least `K / 2` coordinates satisfy `δ ≤ |x k|`. -/
theorem half_le_card_abs_ge_of_isSampleMedian {K : ℕ} {x : Fin K → ℝ} {m δ : ℝ}
    (hm : IsSampleMedian x m) (hδ : δ ≤ |m|) :
    (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ δ ≤ |x k|).card : ℝ) := by
  rcases le_abs.mp hδ with hpos | hneg
  · refine hm.2.trans (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (hpos.trans hk).trans (le_abs_self (x k))
  · refine hm.1.trans (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (by linarith : δ ≤ -x k).trans (neg_le_abs (x k))

/-- Centered majority exceedance counting (non-strict): if `m` is any sample median of `x` and
`δ ≤ |m - μ₀|`, then at least `K / 2` coordinates satisfy `δ ≤ |x k - μ₀|`. -/
theorem half_le_card_abs_sub_ge_of_isSampleMedian {K : ℕ} {x : Fin K → ℝ} {m μ₀ δ : ℝ}
    (hm : IsSampleMedian x m) (hδ : δ ≤ |m - μ₀|) :
    (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ δ ≤ |x k - μ₀|).card : ℝ) := by
  have hm_sub : IsSampleMedian (fun k ↦ x k - μ₀) (m - μ₀) := by
    rw [isSampleMedian_iff] at hm ⊢
    simpa only [sub_le_sub_iff_right] using hm
  exact half_le_card_abs_ge_of_isSampleMedian hm_sub hδ

/-- Majority exceedance counting (strict): if `m` is any sample median of `x` and `δ < |m|`, then
at least `K / 2` coordinates satisfy `δ < |x k|`. -/
theorem half_le_card_abs_gt_of_isSampleMedian {K : ℕ} {x : Fin K → ℝ} {m δ : ℝ}
    (hm : IsSampleMedian x m) (hδ : δ < |m|) :
    (K : ℝ) / 2 ≤ ((Finset.univ.filter fun k ↦ δ < |x k|).card : ℝ) := by
  rcases lt_abs.mp hδ with hpos | hneg
  · refine hm.2.trans (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (hpos.trans_le hk).trans_le (le_abs_self (x k))
  · refine hm.1.trans (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (by linarith : δ < -x k).trans_le (neg_le_abs (x k))

/-- Contrapositive median bound: if `m` is a sample median of `x` and strictly fewer than `K / 2`
coordinates satisfy `δ < |x k|`, then `|m| ≤ δ`. -/
theorem abs_le_of_isSampleMedian_of_card_abs_gt_lt {K : ℕ} {x : Fin K → ℝ} {m δ : ℝ}
    (hm : IsSampleMedian x m)
    (hcard : ((Finset.univ.filter fun k ↦ δ < |x k|).card : ℝ) < (K : ℝ) / 2) :
    |m| ≤ δ := by
  by_contra hgt
  exact hcard.not_ge (half_le_card_abs_gt_of_isSampleMedian hm (lt_of_not_ge hgt))

/-- Strict-majority subset bracketing: if `m` is a sample median of `x : Fin K → ℝ` and
`S : Finset (Fin K)` contains strictly more than `K / 2` indices, then `m` lies between the
minimum and maximum of `x` over `S`. -/
theorem inf_le_and_le_sup_of_isSampleMedian_of_half_lt_card {K : ℕ} {x : Fin K → ℝ} {m : ℝ}
    {S : Finset (Fin K)} (hm : IsSampleMedian x m) (hS : S.Nonempty)
    (hcard : (K : ℝ) / 2 < (S.card : ℝ)) :
    S.inf' hS x ≤ m ∧ m ≤ S.sup' hS x := by
  constructor
  · by_contra hlt
    push Not at hlt
    let A := Finset.univ.filter fun k : Fin K ↦ x k ≤ m
    have hdisj : Disjoint S A := Finset.disjoint_left.mpr fun k hkS hkA ↦
      (hlt.trans_le (Finset.inf'_le x hkS)).not_ge (Finset.mem_filter.mp hkA).2
    have hunion : S.card + A.card ≤ K := by
      simpa [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] using
        Finset.card_le_univ (S ∪ A)
    have hunion_r : (S.card : ℝ) + (A.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hunion
    linarith [hm.1]
  · by_contra hlt
    push Not at hlt
    let B := Finset.univ.filter fun k : Fin K ↦ m ≤ x k
    have hdisj : Disjoint S B := Finset.disjoint_left.mpr fun k hkS hkB ↦
      ((Finset.le_sup' x hkS).trans_lt hlt).not_ge (Finset.mem_filter.mp hkB).2
    have hunion : S.card + B.card ≤ K := by
      simpa [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] using
        Finset.card_le_univ (S ∪ B)
    have hunion_r : (S.card : ℝ) + (B.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hunion
    linarith [hm.2]

/-- Deterministic $L^1$ bound on any sample median from a strict-majority subset `S`: if
`IsSampleMedian x m` and `(K : ℝ) / 2 < (S.card : ℝ)`, then `|m - a| ≤ ∑ k ∈ S, |x k - a|`. -/
theorem abs_sub_le_sum_of_isSampleMedian_of_half_lt_card {K : ℕ} {x : Fin K → ℝ} {m : ℝ}
    {S : Finset (Fin K)} (hm : IsSampleMedian x m) (hcard : (K : ℝ) / 2 < (S.card : ℝ))
    (a : ℝ) :
    |m - a| ≤ ∑ k ∈ S, |x k - a| := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_le_of_lt (by positivity) hcard
  have hS : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
  obtain ⟨hinf, hsup⟩ := inf_le_and_le_sup_of_isSampleMedian_of_half_lt_card hm hS hcard
  obtain ⟨k₁, hk₁S, hk₁_eq⟩ := Finset.exists_mem_eq_inf' hS x
  obtain ⟨k₂, hk₂S, hk₂_eq⟩ := Finset.exists_mem_eq_sup' hS x
  have hupper : m - a ≤ ∑ k ∈ S, |x k - a| :=
    (by linarith : m - a ≤ x k₂ - a).trans <| (le_abs_self _).trans <|
      Finset.single_le_sum (f := fun k ↦ |x k - a|) (fun _ _ ↦ abs_nonneg _) hk₂S
  have ha_sub : a - m ≤ ∑ k ∈ S, |x k - a| :=
    (by linarith : a - m ≤ -(x k₁ - a)).trans <| (neg_le_abs _).trans <|
      Finset.single_le_sum (f := fun k ↦ |x k - a|) (fun _ _ ↦ abs_nonneg _) hk₁S
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Sharpness of the `K / 2` threshold in majority exceedance counting: for `K = 2` and any
`0 < δ`, the two-element sample `x = ![0, 2 * δ]` has midpoint sample median `δ`, while
`#{k : Fin 2 | δ ≤ |x k|} = 1 = K / 2`. -/
theorem exists_isSampleMedian_fin_two_sharpness {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : Fin 2 → ℝ, x = ![0, 2 * δ] ∧ IsSampleMedian x δ ∧
      ((Finset.univ.filter fun k : Fin 2 ↦ δ ≤ |x k|).card : ℝ) = 1 := by
  let x : Fin 2 → ℝ := ![0, 2 * δ]
  have hmed_eq : centralSampleMedian x = δ := by
    dsimp only [x]; rw [centralSampleMedian_fin_two]; ring
  have hmed : IsSampleMedian x δ := hmed_eq ▸ isSampleMedian_centralSampleMedian x
  have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ δ ≤ |x k|) = {1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases k
    · change δ ≤ |0| ↔ (0 : Fin 2) = 1
      simp [hδ.not_ge]
    · change δ ≤ |2 * δ| ↔ (1 : Fin 2) = 1
      rw [abs_of_pos (by positivity : 0 < 2 * δ)]
      exact ⟨fun _ ↦ rfl, fun _ ↦ by linarith⟩
  exact ⟨x, rfl, hmed, by simp [hfilt]⟩

end SampleMedians

end Papers.arxiv_2610_15974
