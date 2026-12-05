module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Definitions for Fast Nearest Neighbor Search in $\ell_p$ Metrics

This module formalizes the foundational carriers and definitions from `arXiv:2603.21148v1`
under standard Lean axioms:
1. The finite-dimensional normed space $\ell_p^d$ on the canonical Mathlib carrier
   `PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)`.
2. Metric balls $B_{d_{\mathcal{M}}}(x, r) = \{y \in X : d_{\mathcal{M}}(x, y) \le r\}$ restricted
   to a finite dataset $X \subseteq \mathcal{M}$.
3. The $(c, r)$-Approximate Near Neighbor ($(c, r)$-ANN) problem for deterministic and randomized
   query schemes, including success-probability amplification via independent repetitions.
4. $(\beta, r)$-Sparse Neighborhood Covers of a finite metric space and their sparsity
   $\sum_{S \in \mathcal{S}} |S|$.

## Main declarations

* `Papers.arxiv_2603_21148.LpSpace`: canonical carrier for $\ell_p^d$.
* `Papers.arxiv_2603_21148.metricBallIn`: the closed ball $B_{d_{\mathcal{M}}}(x, r) \cap X$.
* `Papers.arxiv_2603_21148.IsDeterministicANN`: deterministic $(c, r)$-ANN query specification.
* `Papers.arxiv_2603_21148.uniformProb`: uniform probability of an event on a finite sample space.
* `Papers.arxiv_2603_21148.IsRandomizedANNWithProb`: randomized $(c, r)$-ANN query specification
  with success probability at least $p_{\mathrm{succ}}$.
* `Papers.arxiv_2603_21148.IsRandomizedANN`: randomized $(c, r)$-ANN query specification with
  success probability at least $2/3$.
* `Papers.arxiv_2603_21148.amplifyQuery`: $m$-fold independent repetition choosing an output in
  $X$ within distance $c r$ of the query point.
* `Papers.arxiv_2603_21148.IsSparseCover`: $(\beta, r)$-sparse neighborhood cover of a finite
  metric space.
* `Papers.arxiv_2603_21148.coverSparsity`: total number of points $\sum_{S \in \mathcal{S}} |S|$.

## Source correspondence

* Definition (`intro.tex:15-31`): `IsDeterministicANN`, `IsRandomizedANNWithProb`,
  `IsRandomizedANN`
* Preliminaries (`preliminaries.tex:2-3`): `LpSpace`, `metricBallIn`
* Definition (`ANN.tex:52-58`): `IsSparseCover`, `coverSparsity`
* Amplification (`ANN.tex:105-106`, `ANN.tex:167-168`): `amplifyQuery`,
  `isRandomizedANNWithProb_amplifyQuery`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_21148

open scoped ENNReal NNReal BigOperators
open Metric Finset

/-! ### 1. Canonical $\ell_p^d$ Carrier and Norm API -/

/-- The finite-dimensional $\ell_p^d$ space $\mathbb{R}^d$ equipped with the $\ell_p$ norm,
represented on the canonical Mathlib carrier `PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)`. -/
abbrev LpSpace (p : ℝ) (d : ℕ) : Type :=
  PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)

/-- For $1 \le p$, `ENNReal.ofReal p` satisfies `Fact (1 ≤ ENNReal.ofReal p)`, activating
Mathlib's `NormedAddCommGroup` and `NormedSpace ℝ` instances on `LpSpace p d`. -/
theorem fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.mpr hp⟩

/-- For $0 < p$, the $\ell_p^d$ norm of $x \in \ell_p^d$ is
$\left(\sum_{i=1}^d |x_i|^p\right)^{1/p}$. -/
theorem lpSpace_norm_eq {p : ℝ} {d : ℕ} (hp : 0 < p) (x : LpSpace p d) :
    ‖x‖ = (∑ i : Fin d, |x i| ^ p) ^ (1 / p) := by
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [hto]; exact hp
  rw [PiLp.norm_eq_sum hpos, hto]
  rfl

/-- For $0 < p$, each term $|x_i|^p$ in the $\ell_p^d$ norm sum is non-negative. -/
theorem lpSpace_sum_rpow_nonneg {p : ℝ} {d : ℕ} (x : LpSpace p d) :
    0 ≤ ∑ i : Fin d, |x i| ^ p :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p

/-- For $0 < p$, the $p$-th power of the $\ell_p^d$ norm of $x \in \ell_p^d$ equals
$\sum_{i=1}^d |x_i|^p$. -/
theorem lpSpace_norm_rpow {p : ℝ} {d : ℕ} (hp : 0 < p) (x : LpSpace p d) :
    ‖x‖ ^ p = ∑ i : Fin d, |x i| ^ p := by
  rw [lpSpace_norm_eq hp, ← Real.rpow_mul (lpSpace_sum_rpow_nonneg x),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For $0 < p$, the $p$-th power of the $\ell_p^d$ distance between $x, y \in \ell_p^d$ equals
$\sum_{i=1}^d |x_i - y_i|^p$. -/
theorem lpSpace_dist_rpow {p : ℝ} {d : ℕ} (hp : 0 < p) (x y : LpSpace p d) :
    dist x y ^ p = ∑ i : Fin d, |x i - y i| ^ p := by
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [hto]; exact hp
  rw [PiLp.dist_eq_sum hpos, hto]
  have hsum : 0 ≤ ∑ i : Fin d, |x i - y i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i - y i)) p
  simp_rw [Real.dist_eq]
  rw [← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- A point $x \in \ell_p^d$ lies in the closed ball $B_{\ell_p}(0, C_0)$ if and only if
$\|x\|_p \le C_0$. -/
theorem lpSpace_mem_closedBall_zero_iff {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (x : LpSpace p d) (C₀ : ℝ) :
    x ∈ Metric.closedBall (0 : LpSpace p d) C₀ ↔ ‖x‖ ≤ C₀ :=
  mem_closedBall_zero_iff

/-! ### 2. Uniform Probability on Finite Sample Spaces and Sparsity -/

/-- The uniform probability of an event $P : \Omega \to \mathrm{Prop}$ on a finite sample space
$\Omega$, defined as $|\{\omega \in \Omega : P(\omega)\}| / |\Omega|$. -/
noncomputable def uniformProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ((@Finset.filter Ω P (Classical.decPred P) Finset.univ).card : ℝ) / (Fintype.card Ω : ℝ)

theorem uniformProb_def {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    uniformProb P =
      ((@Finset.filter Ω P (Classical.decPred P) Finset.univ).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rfl

/-- The uniform probability of any event on a finite sample space is non-negative. -/
theorem uniformProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ uniformProb P := by
  rw [uniformProb_def]
  positivity

/-- The uniform probability of any event on a finite nonempty sample space is at most $1$. -/
theorem uniformProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    uniformProb P ≤ 1 := by
  classical
  rw [uniformProb_def]
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Monotonicity of `uniformProb`: if $P(\omega) \implies Q(\omega)$ for all $\omega \in \Omega$,
then $\Pr[P] \le \Pr[Q]$. -/
theorem uniformProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    uniformProb P ≤ uniformProb Q := by
  classical
  rw [uniformProb_def, uniformProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦ ?_)
  simp only [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.2⟩

/-- Complement identity for `uniformProb`: $\Pr[\neg P] = 1 - \Pr[P]$. -/
theorem uniformProb_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    uniformProb (fun ω ↦ ¬ P ω) = 1 - uniformProb P := by
  rw [uniformProb_def, uniformProb_def]
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let sNot := @Finset.filter Ω (fun ω : Ω ↦ ¬ P ω) (Classical.decPred _) Finset.univ
  let sP := @Finset.filter Ω P (Classical.decPred P) Finset.univ
  have hcard : sNot.card + sP.card = Fintype.card Ω := by
    let _ : DecidablePred P := Classical.decPred P
    have heq : sNot = Finset.univ.filter (fun ω : Ω ↦ ¬ P ω) := by
      ext ω
      simp [sNot]
    rw [heq, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hcard_real : (sNot.card : ℝ) + (sP.card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast hcard
  change (sNot.card : ℝ) / (Fintype.card Ω : ℝ) = 1 - (sP.card : ℝ) / (Fintype.card Ω : ℝ)
  rw [eq_sub_iff_add_eq, ← add_div, hcard_real, div_self hpos]

/-- For $m$ independent draws $\vec{\omega} : \mathrm{Fin}\ m \to \Omega$ from a finite nonempty
sample space $\Omega$, the probability that an event $P$ fails on all $m$ draws equals
$(1 - \Pr[P])^m$. -/
theorem uniformProb_forall_not_pi {Ω : Type*} [Fintype Ω] [Nonempty Ω] (m : ℕ) (P : Ω → Prop) :
    uniformProb (fun ωs : Fin m → Ω ↦ ∀ j : Fin m, ¬ P (ωs j)) =
      (1 - uniformProb P) ^ m := by
  rw [← uniformProb_not, uniformProb_def, uniformProb_def]
  let bad : Finset Ω := @Finset.filter Ω (fun ω : Ω ↦ ¬ P ω) (Classical.decPred _) Finset.univ
  let badPi : Finset (Fin m → Ω) :=
    @Finset.filter (Fin m → Ω) (fun ωs : Fin m → Ω ↦ ∀ j : Fin m, ¬ P (ωs j))
      (Classical.decPred _) Finset.univ
  have hfilter : badPi = Fintype.piFinset (fun _ : Fin m ↦ bad) := by
    ext ωs
    simp [badPi, bad, Fintype.mem_piFinset]
  change (badPi.card : ℝ) / (Fintype.card (Fin m → Ω) : ℝ) =
    ((bad.card : ℝ) / (Fintype.card Ω : ℝ)) ^ m
  rw [hfilter, Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_pow]

/-- Chain rule lower bound on product sample spaces $\Omega_1 \times \Omega_2$:
if $\Pr_{\omega_1}[A(\omega_1)] \ge p_A \ge 0$ and for every $\omega_1$ with $A(\omega_1)$ we have
$\Pr_{\omega_2}[B(\omega_1, \omega_2)] \ge p_B \ge 0$, then
$\Pr_{(\omega_1, \omega_2)}[A(\omega_1) \wedge B(\omega_1, \omega_2)] \ge p_A p_B$. -/
theorem uniformProb_prod_ge_mul {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Nonempty Ω₁]
    [Fintype Ω₂] [Nonempty Ω₂]
    {A : Ω₁ → Prop} {B : Ω₁ → Ω₂ → Prop} {pA pB : ℝ} (hpB0 : 0 ≤ pB)
    (hpA : pA ≤ uniformProb A) (hpB : ∀ ω₁, A ω₁ → pB ≤ uniformProb (B ω₁)) :
    pA * pB ≤ uniformProb (fun ω : Ω₁ × Ω₂ ↦ A ω.1 ∧ B ω.1 ω.2) := by
  classical
  rw [uniformProb_def]
  let sA : Finset Ω₁ := Finset.univ.filter A
  let sB : Ω₁ → Finset Ω₂ := fun ω₁ ↦ Finset.univ.filter (B ω₁)
  let sAB : Finset (Ω₁ × Ω₂) := Finset.univ.filter (fun ω : Ω₁ × Ω₂ ↦ A ω.1 ∧ B ω.1 ω.2)
  have hpos1 : (0 : ℝ) < Fintype.card Ω₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hpos2 : (0 : ℝ) < Fintype.card Ω₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hcardAB : sAB.card = ∑ ω₁ ∈ sA, (sB ω₁).card := by
    have h1 : sAB.card = ∑ ω : Ω₁ × Ω₂, if A ω.1 ∧ B ω.1 ω.2 then 1 else 0 :=
      Finset.card_filter _ _
    have h2 :
        (∑ ω : Ω₁ × Ω₂, if A ω.1 ∧ B ω.1 ω.2 then 1 else 0) =
          ∑ ω₁ : Ω₁, (if A ω₁ then 1 else 0) * ∑ ω₂ : Ω₂, if B ω₁ ω₂ then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
      by_cases hA : A ω₁ <;> by_cases hB : B ω₁ ω₂ <;> simp [hA, hB]
    have h3 :
        (∑ ω₁ : Ω₁, (if A ω₁ then 1 else 0) * ∑ ω₂ : Ω₂, if B ω₁ ω₂ then 1 else 0) =
          ∑ ω₁ ∈ sA, (sB ω₁).card := by
      have hite :
          (fun ω₁ : Ω₁ ↦ (if A ω₁ then 1 else 0) * ∑ ω₂ : Ω₂, if B ω₁ ω₂ then 1 else 0) =
            (fun ω₁ : Ω₁ ↦ if A ω₁ then ∑ ω₂ : Ω₂, if B ω₁ ω₂ then 1 else 0 else 0) := by
        ext ω₁
        by_cases hA : A ω₁ <;> simp [hA]
      rw [hite, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
      exact (Finset.card_filter _ _).symm
    rw [h1, h2, h3]
  have hsumB : (sA.card : ℝ) * (pB * (Fintype.card Ω₂ : ℝ)) ≤ (sAB.card : ℝ) := by
    rw [hcardAB, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω₁ hω₁ ↦ ?_
    have hA1 : A ω₁ := (Finset.mem_filter.mp hω₁).2
    have h1 := hpB ω₁ hA1
    rw [uniformProb_def, le_div_iff₀ hpos2] at h1
    simpa [sB] using h1
  have hA_card : pA * (Fintype.card Ω₁ : ℝ) ≤ (sA.card : ℝ) := by
    have h1 := hpA
    rw [uniformProb_def, le_div_iff₀ hpos1] at h1
    simpa [sA] using h1
  have hmul :
      pA * pB * ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ)) ≤ (sAB.card : ℝ) := by
    calc
      pA * pB * ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ))
          = (pA * (Fintype.card Ω₁ : ℝ)) * (pB * (Fintype.card Ω₂ : ℝ)) := by ring
      _ ≤ (sA.card : ℝ) * (pB * (Fintype.card Ω₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hA_card (mul_nonneg hpB0 hpos2.le)
      _ ≤ (sAB.card : ℝ) := hsumB
  have hcard_eq :
      (@Finset.filter (Ω₁ × Ω₂) (fun ω : Ω₁ × Ω₂ ↦ A ω.1 ∧ B ω.1 ω.2)
        (Classical.decPred _) Finset.univ).card = sAB.card := by
    congr 1
    ext ω
    simp [sAB]
  rw [hcard_eq, Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (mul_pos hpos1 hpos2)]
  exact hmul

/-- The sparsity $\sum_{S \in \mathcal{S}} |S|$ of a collection of clusters $\mathcal{S}$
(`ANN.tex:57`). -/
def coverSparsity {M : Type*} (𝒮 : Finset (Finset M)) : ℕ :=
  ∑ S ∈ 𝒮, S.card

@[simp]
theorem coverSparsity_def {M : Type*} (𝒮 : Finset (Finset M)) :
    coverSparsity 𝒮 = ∑ S ∈ 𝒮, S.card := by
  rfl

/-! ### 3. Metric Balls, $(c, r)$-ANN, and Sparse Covers -/

section MetricSpace

variable {M : Type*} [PseudoMetricSpace M]

/-- The closed ball $B_{d_{\mathcal{M}}}(x, r) \cap X = \{y \in X : d_{\mathcal{M}}(x, y) \le r\}$
in a finite subset $X$ of a metric space $\mathcal{M}$ (`preliminaries.tex:2-3`). -/
noncomputable def metricBallIn (X : Finset M) (x : M) (r : ℝ) : Finset M :=
  @Finset.filter M (fun y ↦ dist x y ≤ r) (Classical.decPred _) X

theorem metricBallIn_def (X : Finset M) (x : M) (r : ℝ) :
    metricBallIn X x r = @Finset.filter M (fun y ↦ dist x y ≤ r) (Classical.decPred _) X := by
  rfl

/-- Membership in `metricBallIn X x r` is equivalent to membership in `X` and `dist x y ≤ r`. -/
@[simp]
theorem mem_metricBallIn_iff {X : Finset M} {x y : M} {r : ℝ} :
    y ∈ metricBallIn X x r ↔ y ∈ X ∧ dist x y ≤ r := by
  simp [metricBallIn_def]

/-- Every ball `metricBallIn X x r` is a subset of `X`. -/
theorem metricBallIn_subset (X : Finset M) (x : M) (r : ℝ) :
    metricBallIn X x r ⊆ X := by
  intro y hy
  exact (mem_metricBallIn_iff.mp hy).1

/-- For $r \ge 0$ and $x \in X$, the center $x$ belongs to `metricBallIn X x r`. -/
theorem self_mem_metricBallIn {X : Finset M} {x : M} {r : ℝ} (hx : x ∈ X) (hr : 0 ≤ r) :
    x ∈ metricBallIn X x r := by
  rw [mem_metricBallIn_iff]
  exact ⟨hx, by simpa using hr⟩

/-- Monotonicity of `metricBallIn` in the radius $r$. -/
theorem metricBallIn_mono {X : Finset M} {x : M} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    metricBallIn X x r₁ ⊆ metricBallIn X x r₂ := by
  intro y hy
  rw [mem_metricBallIn_iff] at hy ⊢
  exact ⟨hy.1, hy.2.trans hr⟩

/-- A query point $q \in \mathcal{M}$ is within distance $r$ of the finite dataset $X$
($d_{\mathcal{M}}(q, X) \le r$, `intro.tex:20-23`) if there exists $x^* \in X$ with
$d_{\mathcal{M}}(x^*, q) \le r$. -/
def HasNearNeighborIn (X : Finset M) (q : M) (r : ℝ) : Prop :=
  ∃ xStar ∈ X, dist xStar q ≤ r

@[simp]
theorem hasNearNeighborIn_iff (X : Finset M) (q : M) (r : ℝ) :
    HasNearNeighborIn X q r ↔ ∃ xStar ∈ X, dist xStar q ≤ r :=
  Iff.rfl

/-- Deterministic $(c, r)$-Approximate Near Neighbor specification (`intro.tex:15-28`):
given $c \ge 1$, $r > 0$, and an $n$-point dataset $X \subseteq \mathcal{M}$, for every query
$q \in \mathcal{M}$ with $d_{\mathcal{M}}(q, X) \le r$, the scheme reports a point
$x = \mathrm{query}(q) \in X$ satisfying $d_{\mathcal{M}}(q, x) \le c r$. -/
def IsDeterministicANN (X : Finset M) (c r : ℝ) (query : M → M) : Prop :=
  1 ≤ c ∧ 0 < r ∧ ∀ q : M, HasNearNeighborIn X q r → query q ∈ X ∧ dist q (query q) ≤ c * r

@[simp]
theorem isDeterministicANN_iff (X : Finset M) (c r : ℝ) (query : M → M) :
    IsDeterministicANN X c r query ↔
      1 ≤ c ∧ 0 < r ∧ ∀ q : M, HasNearNeighborIn X q r → query q ∈ X ∧ dist q (query q) ≤ c * r :=
  Iff.rfl

/-- Randomized $(c, r)$-Approximate Near Neighbor specification with general success probability
threshold $p_{\mathrm{succ}}$ (`intro.tex:15-31`): for every query $q \in \mathcal{M}$ with
$d_{\mathcal{M}}(q, X) \le r$, the reported point $x = \mathrm{query}(\omega, q)$ lies in $X$ and
satisfies $d_{\mathcal{M}}(q, x) \le c r$ with probability at least $p_{\mathrm{succ}}$. -/
def IsRandomizedANNWithProb {Ω : Type*} [Fintype Ω]
    (X : Finset M) (c r pSucc : ℝ) (query : Ω → M → M) : Prop :=
  1 ≤ c ∧ 0 < r ∧ ∀ q : M, HasNearNeighborIn X q r →
    pSucc ≤ uniformProb (fun ω : Ω ↦ query ω q ∈ X ∧ dist q (query ω q) ≤ c * r)

@[simp]
theorem isRandomizedANNWithProb_iff {Ω : Type*} [Fintype Ω]
    (X : Finset M) (c r pSucc : ℝ) (query : Ω → M → M) :
    IsRandomizedANNWithProb X c r pSucc query ↔
      1 ≤ c ∧ 0 < r ∧ ∀ q : M, HasNearNeighborIn X q r →
        pSucc ≤ uniformProb (fun ω : Ω ↦ query ω q ∈ X ∧ dist q (query ω q) ≤ c * r) :=
  Iff.rfl

/-- Randomized $(c, r)$-Approximate Near Neighbor specification (`intro.tex:15-31`):
a randomized $(c, r)$-ANN data structure reports $x \in X$ with $d_{\mathcal{M}}(q, x) \le c r$
with probability at least $2/3$. -/
def IsRandomizedANN {Ω : Type*} [Fintype Ω]
    (X : Finset M) (c r : ℝ) (query : Ω → M → M) : Prop :=
  IsRandomizedANNWithProb X c r (2 / 3) query

@[simp]
theorem isRandomizedANN_iff {Ω : Type*} [Fintype Ω]
    (X : Finset M) (c r : ℝ) (query : Ω → M → M) :
    IsRandomizedANN X c r query ↔ IsRandomizedANNWithProb X c r (2 / 3) query :=
  Iff.rfl

/-- Weakening the approximation factor or success probability preserves
`IsRandomizedANNWithProb`. -/
theorem IsRandomizedANNWithProb.mono {Ω : Type*} [Fintype Ω]
    {X : Finset M} {c₁ c₂ r p₁ p₂ : ℝ} {query : Ω → M → M}
    (h : IsRandomizedANNWithProb X c₁ r p₁ query) (hc : c₁ ≤ c₂) (hp : p₂ ≤ p₁) :
    IsRandomizedANNWithProb X c₂ r p₂ query := by
  refine ⟨h.1.trans hc, h.2.1, fun q hq ↦ hp.trans ((h.2.2 q hq).trans ?_)⟩
  apply uniformProb_mono
  intro ω hω
  exact ⟨hω.1, hω.2.trans (mul_le_mul_of_nonneg_right hc h.2.1.le)⟩

/-- Given a randomized query scheme `query : Ω → M → M` and $m$ independent coin draws
$\vec{\omega} : \mathrm{Fin}\ m \to \Omega$, `amplifyQuery` runs all $m$ repetitions and selects a
candidate $\mathrm{query}(\vec{\omega}(j), q) \in X$ that satisfies the distance threshold
$d_{\mathcal{M}}(q, x) \le c r$ whenever at least one repetition succeeds (`ANN.tex:105-106`,
`ANN.tex:167-168`). -/
noncomputable def amplifyQuery {Ω : Type*} (X : Finset M) (c r : ℝ) (m : ℕ)
    (query : Ω → M → M) (ωs : Fin m → Ω) (q : M) : M :=
  have := Classical.propDecidable
  if h : ∃ j : Fin m, query (ωs j) q ∈ X ∧ dist q (query (ωs j) q) ≤ c * r then
    query (ωs (Classical.choose h)) q
  else if hX : X.Nonempty then
    Classical.choose hX
  else
    q

/-- If at least one repetition $j \in \mathrm{Fin}\ m$ produces a valid $(c, r)$-approximate near
neighbor in $X$, then `amplifyQuery` returns a point in $X$ within distance $c r$ of $q$. -/
theorem amplifyQuery_spec_of_exists {Ω : Type*} {X : Finset M} {c r : ℝ} {m : ℕ}
    (query : Ω → M → M) (ωs : Fin m → Ω) (q : M)
    (h : ∃ j : Fin m, query (ωs j) q ∈ X ∧ dist q (query (ωs j) q) ≤ c * r) :
    amplifyQuery X c r m query ωs q ∈ X ∧ dist q (amplifyQuery X c r m query ωs q) ≤ c * r := by
  classical
  have h_eq : amplifyQuery X c r m query ωs q = query (ωs (Classical.choose h)) q := by
    unfold amplifyQuery
    split_ifs
    rfl
  rw [h_eq]
  exact Classical.choose_spec h

/-- Probability amplification by $m$ independent repetitions (`ANN.tex:105-106`,
`ANN.tex:167-168`): if a randomized $(c, r)$-ANN scheme succeeds with probability at least
$p_{\mathrm{succ}}$ (so fails with probability at most $1 - p_{\mathrm{succ}}$), then running $m$
independent repetitions succeeds with probability at least
$1 - (1 - p_{\mathrm{succ}})^m$. -/
theorem isRandomizedANNWithProb_amplifyQuery {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {X : Finset M} {c r pSucc : ℝ} {query : Ω → M → M} (m : ℕ)
    (h : IsRandomizedANNWithProb X c r pSucc query) :
    IsRandomizedANNWithProb X c r (1 - (1 - pSucc) ^ m) (amplifyQuery X c r m query) := by
  refine ⟨h.1, h.2.1, fun q hq ↦ ?_⟩
  let P : Ω → Prop := fun ω ↦ query ω q ∈ X ∧ dist q (query ω q) ≤ c * r
  let Q : (Fin m → Ω) → Prop :=
    fun ωs ↦ amplifyQuery X c r m query ωs q ∈ X ∧ dist q (amplifyQuery X c r m query ωs q) ≤ c * r
  have hPQ : uniformProb (fun ωs : Fin m → Ω ↦ ∃ j : Fin m, P (ωs j)) ≤ uniformProb Q := by
    apply uniformProb_mono
    intro ωs hωs
    exact amplifyQuery_spec_of_exists query ωs q hωs
  have hex :
      uniformProb (fun ωs : Fin m → Ω ↦ ∃ j : Fin m, P (ωs j)) =
        1 - (1 - uniformProb P) ^ m := by
    have hnot :
        uniformProb (fun ωs : Fin m → Ω ↦ ¬ ∃ j : Fin m, P (ωs j)) =
          (1 - uniformProb P) ^ m := by
      simpa only [not_exists] using uniformProb_forall_not_pi m P
    have h1 := uniformProb_not (fun ωs : Fin m → Ω ↦ ∃ j : Fin m, P (ωs j))
    linarith
  refine le_trans ?_ hPQ
  rw [hex]
  have hP := h.2.2 q hq
  have hP1 : uniformProb P ≤ 1 := uniformProb_le_one P
  have hsub : 1 - uniformProb P ≤ 1 - pSucc := by linarith
  have hnonneg : 0 ≤ 1 - uniformProb P := by linarith
  have hpow : (1 - uniformProb P) ^ m ≤ (1 - pSucc) ^ m :=
    pow_le_pow_left₀ hnonneg hsub m
  linarith

/-- Two independent repetitions amplify success probability from $2/3$ to $8/9 \ge 5/6$
(`ANN.tex:105-106`). -/
theorem isRandomizedANNWithProb_five_sixths_of_amplify_two {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {X : Finset M} {c r : ℝ} {query : Ω → M → M}
    (h : IsRandomizedANN X c r query) :
    IsRandomizedANNWithProb X c r (5 / 6) (amplifyQuery X c r 2 query) := by
  have hamp := isRandomizedANNWithProb_amplifyQuery 2 h
  exact hamp.mono le_rfl (by norm_num)

/-- A $(\beta, r)$-sparse cover of a finite metric space $X \subseteq \mathcal{M}$
(`ANN.tex:52-58`, Awerbuch--Peleg 1990; Awerbuch--Berger--Cowen--Peleg 1998) is a collection of
subsets (clusters) $\mathcal{S} \subseteq 2^X$ such that:
1. Every cluster $S \in \mathcal{S}$ is a subset of $X$,
2. Every cluster $S \in \mathcal{S}$ has diameter at most $\beta r$, and
3. For every $x \in X$, there exists $S \in \mathcal{S}$ such that
   $B_{d_{\mathcal{M}}}(x, r) \cap X \subseteq S$. -/
def IsSparseCover (X : Finset M) (β r : ℝ) (𝒮 : Finset (Finset M)) : Prop :=
  (∀ S ∈ 𝒮, S ⊆ X) ∧
  (∀ S ∈ 𝒮, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ β * r) ∧
  (∀ x ∈ X, ∃ S ∈ 𝒮, metricBallIn X x r ⊆ S)

@[simp]
theorem isSparseCover_iff (X : Finset M) (β r : ℝ) (𝒮 : Finset (Finset M)) :
    IsSparseCover X β r 𝒮 ↔
      (∀ S ∈ 𝒮, S ⊆ X) ∧
      (∀ S ∈ 𝒮, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ β * r) ∧
      (∀ x ∈ X, ∃ S ∈ 𝒮, metricBallIn X x r ⊆ S) :=
  Iff.rfl

/-- If $\mathcal{S}$ is a $(\beta, r)$-sparse cover of $X$ with $r \ge 0$, then every cluster
$S_x \in \mathcal{S}$ covering $B_{d_{\mathcal{M}}}(x, r) \cap X$ for $x \in X$ is nonempty and
contains $x$. -/
theorem IsSparseCover.exists_cluster_mem {X : Finset M} {β r : ℝ} {𝒮 : Finset (Finset M)}
    (h𝒮 : IsSparseCover X β r 𝒮) (hr : 0 ≤ r) {x : M} (hx : x ∈ X) :
    ∃ S ∈ 𝒮, x ∈ S ∧ metricBallIn X x r ⊆ S := by
  obtain ⟨S, hS, hcov⟩ := h𝒮.2.2 x hx
  exact ⟨S, hS, hcov (self_mem_metricBallIn hx hr), hcov⟩

/-- Increasing $\beta$ preserves `IsSparseCover` whenever $r \ge 0$. -/
theorem IsSparseCover.mono_beta {X : Finset M} {β₁ β₂ r : ℝ} {𝒮 : Finset (Finset M)}
    (h𝒮 : IsSparseCover X β₁ r 𝒮) (hβ : β₁ ≤ β₂) (hr : 0 ≤ r) :
    IsSparseCover X β₂ r 𝒮 := by
  refine ⟨h𝒮.1, fun S hS x hx y hy ↦ ?_, h𝒮.2.2⟩
  exact (h𝒮.2.1 S hS x hx y hy).trans (mul_le_mul_of_nonneg_right hβ hr)

end MetricSpace

end Papers.arxiv_2603_21148
