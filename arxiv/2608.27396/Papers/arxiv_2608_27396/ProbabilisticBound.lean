module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, Suraj Kumar Sahoo, "Sharp
   quadratic χ-binding functions for powers of bipartite graphs", arXiv:2608.27396,
   https://arxiv.org/abs/2608.27396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27396.SplitProjectivePlane
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Estimates and Square Lower Bound (Lemma 4.2 and Theorem 4.3)

This module formalizes the product Bernoulli probability space on incidences of $\mathrm{PG}(2, q)$
with parameter $\rho = q^{-1/3}$, together with:

1. **Product Bernoulli engine**: exact and upper-bound probability formulas on `Measure.pi` of
   independent `ProbabilityTheory.bernoulliMeasure` factors for forced coordinates, disjoint
   differing pairs, and disjoint all-equal blocks.
2. **Elementary and asymptotic bounds**: Bernoulli all-equal bound, Stirling-type binomial bound
   $\binom{n}{k} \le (e n / k)^k$, and convergence to $0$ of the three failure-probability bounds.
3. **Lemma 4.2 (`lem:prob-estimates`)**: with probability tending to $1$ as $q \to \infty$,
   $\alpha(\Gamma_q^2[A_q]) \le 13$, $\omega(\Gamma_q^2[A_q]) < 4q$, and
   $\omega(\Gamma_q^2[B_q]) < 4q$.
4. **Theorem 4.3 (`thm:r=2 lower bound`)**: for all sufficiently large prime powers $q$, there
   exists a finite bipartite $C_4$-free graph $\Gamma_q$ with $\Delta(\Gamma_q) \le q + 1$,
   $\chi(\Gamma_q^2) \ge (q^2 + q + 1) / 13$, and $\omega(\Gamma_q^2) \le 4q$.
-/

public section

namespace Papers.arxiv_2608_27396

open MeasureTheory ProbabilityTheory SimpleGraph Filter
open scoped ENNReal BigOperators

/-! ### 1. Bernoulli parameter $\rho = q^{-1/3}$ and product measure -/

section ProbabilitySetup

/-- The Bernoulli parameter $\rho = q^{-1/3}$ for the random incidence labeling on
$\mathrm{PG}(2, q)$. -/
noncomputable def rhoVal (q : ℕ) : ℝ := (q : ℝ) ^ (-(1 : ℝ) / 3)

/-- For $q \ge 1$, $\rho = q^{-1/3} > 0$. -/
theorem rhoVal_pos {q : ℕ} (hq : 1 ≤ q) : 0 < rhoVal q := by
  unfold rhoVal
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _

/-- For $q \ge 1$, $\rho = q^{-1/3} \le 1$. -/
theorem rhoVal_le_one {q : ℕ} (hq : 1 ≤ q) : rhoVal q ≤ 1 := by
  unfold rhoVal
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  calc
    (q : ℝ) ^ (-(1 : ℝ) / 3) ≤ (1 : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq1 (by norm_num)
    _ = 1 := Real.one_rpow _

/-- For $q \ge 8$, $\rho = q^{-1/3} \le 1/2$. -/
theorem rhoVal_le_half {q : ℕ} (hq : 8 ≤ q) : rhoVal q ≤ 1 / 2 := by
  unfold rhoVal
  have hq8 : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h8 : (8 : ℝ) ^ (-(1 : ℝ) / 3) = 1 / 2 := by
    have h8eq : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8eq, ← Real.rpow_mul (by positivity)]
    norm_num
  calc
    (q : ℝ) ^ (-(1 : ℝ) / 3) ≤ (8 : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq8 (by norm_num)
    _ = 1 / 2 := h8

/-- The parameter $\rho = q^{-1/3}$ packaged in `[0, 1]` (totalized to `0` at `q = 0`). -/
noncomputable def rhoParam (q : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨if 1 ≤ q then rhoVal q else 0, by
    split_ifs with h
    · exact ⟨(rhoVal_pos h).le, rhoVal_le_one h⟩
    · exact ⟨le_rfl, zero_le_one⟩⟩

/-- For $q \ge 1$, the underlying real value of `rhoParam q` is `rhoVal q`. -/
@[simp]
theorem rhoParam_val_of_pos {q : ℕ} (hq : 1 ≤ q) : (rhoParam q : ℝ) = rhoVal q := by
  simp [rhoParam, hq]

/-- Product Bernoulli probability measure on `ι → Bool` with independent $\mathrm{Bernoulli}(p)$
coordinates. -/
noncomputable def bernoulliPiMeasure (ι : Type*) [Fintype ι] (p : Set.Icc (0 : ℝ) 1) :
    Measure (ι → Bool) :=
  Measure.pi (fun _ : ι ↦ ProbabilityTheory.bernoulliMeasure true false p)

/-- `bernoulliPiMeasure` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliPiMeasure (ι : Type*) [Fintype ι] (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliPiMeasure ι p) := by
  unfold bernoulliPiMeasure
  infer_instance

/-- The canonical product Bernoulli probability measure on incidence sign assignments
$\xi : \mathrm{PGIncidence}\;K \to \mathrm{Bool}$ with parameter $\rho = |K|^{-1/3}$. -/
noncomputable def splitPGMeasure (K : Type*) [Field K] [Fintype K] :
    Measure (PGIncidence K → Bool) :=
  bernoulliPiMeasure (PGIncidence K) (rhoParam (Fintype.card K))

/-- `splitPGMeasure K` is a probability measure. -/
theorem isProbabilityMeasure_splitPGMeasure (K : Type*) [Field K] [Fintype K] :
    IsProbabilityMeasure (splitPGMeasure K) :=
  isProbabilityMeasure_bernoulliPiMeasure (PGIncidence K) (rhoParam (Fintype.card K))

end ProbabilitySetup

/-! ### 2. Finite product Bernoulli measure engine -/

section ProductBernoulliEngine

/-- Single-coordinate Bernoulli weight: `p` on `true` and `1 - p` on `false`. -/
private def bernWeight (p : Set.Icc (0 : ℝ) 1) (b : Bool) : ℝ :=
  if b then (p : ℝ) else 1 - (p : ℝ)

private theorem bernWeight_nonneg (p : Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ bernWeight p b := by
  cases b
  · simp only [bernWeight, Bool.false_eq_true, ite_false]
    linarith [p.2.2]
  · simp only [bernWeight, ite_true]
    exact p.2.1

private theorem bernoulliMeasure_singleton (p : Set.Icc (0 : ℝ) 1) (b : Bool) :
    ProbabilityTheory.bernoulliMeasure true false p {b} = ENNReal.ofReal (bernWeight p b) := by
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p (MeasurableSet.singleton _)
      (by simp) (by simp)]
    simp only [bernWeight, Bool.false_eq_true, ite_false]
    rw [ENNReal.ofReal_eq_coe_nnreal (by linarith [p.2.2])]
    congr 1
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p (MeasurableSet.singleton _)
      (by simp) (by simp)]
    simp only [bernWeight, ite_true]
    rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]
    congr 1

/-- Exact probability that a finite set of coordinates `F` takes prescribed values `g`. -/
theorem bernoulliPi_forced_coords_real {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) (F : Finset ι) (g : ι → Bool) :
    (bernoulliPiMeasure ι p).real {ω : ι → Bool | ∀ i ∈ F, ω i = g i} =
      ∏ i ∈ F, if g i then (p : ℝ) else 1 - (p : ℝ) := by
  have hset : {ω : ι → Bool | ∀ i ∈ F, ω i = g i} = (F : Set ι).pi (fun i ↦ {g i}) := by
    ext ω
    simp [Set.mem_pi]
  rw [hset, Measure.real, bernoulliPiMeasure, Measure.pi_pi_finset]
  have hprod :
      ∏ i ∈ F, ProbabilityTheory.bernoulliMeasure true false p {g i} =
        ENNReal.ofReal (∏ i ∈ F, bernWeight p (g i)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ bernWeight_nonneg p (g i))]
    exact Finset.prod_congr rfl (fun i _ ↦ bernoulliMeasure_singleton p (g i))
  rw [hprod, ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ ↦ bernWeight_nonneg p (g i)))]
  rfl

/-- Upper bound $(1 - p)^{|F|}$ for a forced-coordinate event when $p \le 1/2$. -/
theorem bernoulliPi_forced_coords_real_le {ι : Type*} [Fintype ι]
    {p : Set.Icc (0 : ℝ) 1} (hp : (p : ℝ) ≤ 1 / 2) (F : Finset ι) (g : ι → Bool) :
    (bernoulliPiMeasure ι p).real {ω : ι → Bool | ∀ i ∈ F, ω i = g i} ≤
      (1 - (p : ℝ)) ^ F.card := by
  rw [bernoulliPi_forced_coords_real]
  calc
    ∏ i ∈ F, (if g i then (p : ℝ) else 1 - (p : ℝ))
        ≤ ∏ _i ∈ F, (1 - (p : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
          · split_ifs
            · exact p.2.1
            · linarith [p.2.2]
          · split_ifs
            · linarith
            · exact le_rfl
    _ = (1 - (p : ℝ)) ^ F.card := by rw [Finset.prod_const]

/-- Exact probability that $m$ pairwise disjoint pairs of independent $\mathrm{Bernoulli}(p)$
coordinates all take unequal values: $(2 p (1 - p))^m$. -/
theorem bernoulliPi_disjoint_pairs_ne_real {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {m : ℕ} (e₁ e₂ : Fin m → ι)
    (h11 : Function.Injective e₁) (h22 : Function.Injective e₂)
    (h12 : ∀ j k, e₁ j ≠ e₂ k) :
    (bernoulliPiMeasure ι p).real {ω : ι → Bool | ∀ j : Fin m, ω (e₁ j) ≠ ω (e₂ j)} =
      (2 * (p : ℝ) * (1 - (p : ℝ))) ^ m := by
  classical
  have : IsProbabilityMeasure (bernoulliPiMeasure ι p) :=
    isProbabilityMeasure_bernoulliPiMeasure ι p
  let A : (Fin m → Bool) → Set (ι → Bool) :=
    fun σ ↦ {ω | ∀ j : Fin m, ω (e₁ j) = σ j ∧ ω (e₂ j) = !(σ j)}
  have hunion : {ω : ι → Bool | ∀ j : Fin m, ω (e₁ j) ≠ ω (e₂ j)} =
      ⋃ σ ∈ (Finset.univ : Finset (Fin m → Bool)), A σ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, A]
    constructor
    · intro h
      refine ⟨fun j ↦ ω (e₁ j), fun j ↦ ⟨rfl, ?_⟩⟩
      have hj := h j
      cases h1 : ω (e₁ j) <;> cases h2 : ω (e₂ j) <;> simp_all
    · rintro ⟨σ, hσ⟩ j
      have ⟨h1, h2⟩ := hσ j
      rw [h1, h2]
      cases σ j <;> decide
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m → Bool))) A := by
    intro σ₁ _ σ₂ _ hneσ
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hneσ
    funext j
    exact (hω₁ j).1.symm.trans (hω₂ j).1
  rw [hunion, MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∀ σ : Fin m → Bool,
      (bernoulliPiMeasure ι p).real (A σ) = ((p : ℝ) * (1 - (p : ℝ))) ^ m := by
    intro σ
    let F₁ : Finset ι := Finset.univ.image e₁
    let F₂ : Finset ι := Finset.univ.image e₂
    have hdisjF : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨k, _, hk⟩
      exact h12 j k hk.symm
    let g : ι → Bool := fun x ↦
      if h : ∃ j : Fin m, e₁ j = x then σ h.choose
      else if h' : ∃ j : Fin m, e₂ j = x then !(σ h'.choose)
      else false
    have hg1 : ∀ j : Fin m, g (e₁ j) = σ j := by
      intro j
      have hex : ∃ k : Fin m, e₁ k = e₁ j := ⟨j, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      congr 1
      exact h11 hex.choose_spec
    have hg2 : ∀ j : Fin m, g (e₂ j) = !(σ j) := by
      intro j
      have hnot : ¬ ∃ k : Fin m, e₁ k = e₂ j := fun ⟨k, hk⟩ ↦ h12 k j hk
      have hex : ∃ k : Fin m, e₂ k = e₂ j := ⟨j, rfl⟩
      simp only [g, hnot, hex, ↓reduceDIte]
      congr 1
      congr 1
      exact h22 hex.choose_spec
    have hAeq : A σ = {ω : ι → Bool | ∀ x ∈ F₁ ∪ F₂, ω x = g x} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Finset.mem_union, F₁, F₂, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · intro h x hx
        rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [hg1]; exact (h j).1
        · rw [hg2]; exact (h j).2
      · intro h j
        refine ⟨?_, ?_⟩
        · have := h (e₁ j) (Or.inl ⟨j, rfl⟩); rwa [hg1] at this
        · have := h (e₂ j) (Or.inr ⟨j, rfl⟩); rwa [hg2] at this
    rw [hAeq, bernoulliPi_forced_coords_real, Finset.prod_union hdisjF,
      Finset.prod_image (fun a _ b _ h ↦ h11 h), Finset.prod_image (fun a _ b _ h ↦ h22 h)]
    simp_rw [hg1, hg2]
    rw [← Finset.prod_mul_distrib]
    have hpair : ∀ j : Fin m,
        (if σ j = true then (p : ℝ) else 1 - (p : ℝ)) *
          (if (!σ j) = true then (p : ℝ) else 1 - (p : ℝ)) =
        (p : ℝ) * (1 - (p : ℝ)) := by
      intro j
      cases σ j <;> simp [mul_comm]
    simp_rw [hpair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  ring

/-- Exact probability that each of a family of pairwise disjoint nonempty coordinate blocks `B j`
($j \in J$) is constant under independent $\mathrm{Bernoulli}(p)$ coordinates. -/
theorem bernoulliPi_disjoint_blocks_all_eq_real {ι κ : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) (J : Finset κ) (B : κ → Finset ι)
    (hne : ∀ j ∈ J, (B j).Nonempty)
    (hdisj : Set.PairwiseDisjoint (J : Set κ) B) :
    (bernoulliPiMeasure ι p).real
        {ω : ι → Bool | ∀ j ∈ J, ∀ a ∈ B j, ∀ b ∈ B j, ω a = ω b} =
      ∏ j ∈ J, ((p : ℝ) ^ (B j).card + (1 - (p : ℝ)) ^ (B j).card) := by
  classical
  have : IsProbabilityMeasure (bernoulliPiMeasure ι p) :=
    isProbabilityMeasure_bernoulliPiMeasure ι p
  let A : (J → Bool) → Set (ι → Bool) :=
    fun σ ↦ {ω | ∀ j : J, ∀ a ∈ B j.1, ω a = σ j}
  have hunion : {ω : ι → Bool | ∀ j ∈ J, ∀ a ∈ B j, ∀ b ∈ B j, ω a = ω b} =
      ⋃ σ ∈ (Finset.univ : Finset (J → Bool)), A σ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, A]
    constructor
    · intro h
      refine ⟨fun j ↦ ω (hne j.1 j.2).choose, fun j a ha ↦ ?_⟩
      exact h j.1 j.2 a ha (hne j.1 j.2).choose (hne j.1 j.2).choose_spec
    · rintro ⟨σ, hσ⟩ j hj a ha b hb
      exact (hσ ⟨j, hj⟩ a ha).trans (hσ ⟨j, hj⟩ b hb).symm
  have hdisjA : Set.PairwiseDisjoint (↑(Finset.univ : Finset (J → Bool))) A := by
    intro σ₁ _ σ₂ _ hneσ
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hneσ
    funext j
    obtain ⟨a, ha⟩ := hne j.1 j.2
    exact (hω₁ j a ha).symm.trans (hω₂ j a ha)
  rw [hunion, MeasureTheory.measureReal_biUnion_finset hdisjA (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∀ σ : J → Bool,
      (bernoulliPiMeasure ι p).real (A σ) =
        ∏ j : J, (if σ j then (p : ℝ) else 1 - (p : ℝ)) ^ (B j.1).card := by
    intro σ
    let g : ι → Bool := fun x ↦
      if h : ∃ j : J, x ∈ B j.1 then σ h.choose else false
    have hg : ∀ (j : J), ∀ a ∈ B j.1, g a = σ j := by
      intro j a ha
      have hex : ∃ k : J, a ∈ B k.1 := ⟨j, ha⟩
      simp only [g, hex, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      by_contra hne'
      exact Finset.disjoint_left.mp (hdisj hex.choose.2 j.2 hne') hex.choose_spec ha
    have hAeq : A σ = {ω : ι → Bool | ∀ x ∈ J.biUnion B, ω x = g x} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Finset.mem_biUnion]
      constructor
      · rintro h x ⟨j, hj, hxj⟩
        rw [hg ⟨j, hj⟩ x hxj]
        exact h ⟨j, hj⟩ x hxj
      · intro h j a ha
        have := h a ⟨j.1, j.2, ha⟩
        rwa [hg j a ha] at this
    rw [hAeq, bernoulliPi_forced_coords_real, Finset.prod_biUnion hdisj]
    rw [← Finset.prod_attach (s := J)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc
      ∏ x ∈ B j.1, (if g x = true then (p : ℝ) else 1 - (p : ℝ))
          = ∏ _x ∈ B j.1, (if σ j = true then (p : ℝ) else 1 - (p : ℝ)) :=
            Finset.prod_congr rfl (fun x hx ↦ by rw [hg j x hx])
      _ = (if σ j = true then (p : ℝ) else 1 - (p : ℝ)) ^ (B j.1).card := Finset.prod_const _
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (j : J) (b : Bool) ↦ (if b then (p : ℝ) else 1 - (p : ℝ)) ^ (B j.1).card)]
  rw [← Finset.prod_attach (s := J)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

end ProductBernoulliEngine

/-! ### 3. Elementary and asymptotic inequalities -/

section AnalyticBounds

/-- For $0 \le p \le 1/2$ and $m \ge 2$, $(1 - p)^m + p^m \le \exp(-p(m - 1))$. -/
theorem bernoulli_all_eq_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) {m : ℕ} (hm : 2 ≤ m) :
    (1 - p) ^ m + p ^ m ≤ Real.exp (-p * ((m : ℝ) - 1)) := by
  have h1mp_nonneg : 0 ≤ 1 - p := by linarith
  have hp_le : p ≤ 1 - p := by linarith
  have hpow : p ^ m ≤ p * (1 - p) ^ (m - 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp_le (m - 1)) hp0
  have hsum : (1 - p) ^ m + p ^ m ≤ (1 - p) ^ (m - 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have hsplit : (1 - p) ^ m = (1 - p) * (1 - p) ^ (m - 1) := by
      conv_lhs => rw [hm_eq, pow_succ']
    linarith
  have hexp1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have hexp_pow : (1 - p) ^ (m - 1) ≤ (Real.exp (-p)) ^ (m - 1) :=
    pow_le_pow_left₀ h1mp_nonneg hexp1 (m - 1)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  calc
    (1 - p) ^ m + p ^ m ≤ (1 - p) ^ (m - 1) := hsum
    _ ≤ (Real.exp (-p)) ^ (m - 1) := hexp_pow
    _ = Real.exp (((m - 1 : ℕ) : ℝ) * (-p)) := (Real.exp_nat_mul (-p) (m - 1)).symm
    _ = Real.exp (-p * ((m : ℝ) - 1)) := by rw [hcast, mul_comm]

/-- Elementary Stirling-type binomial upper bound $\binom{n}{k} \le (e n / k)^k$ for $k \ge 1$. -/
theorem choose_le_exp_mul_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have hpow_exp : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_k] at hpow_exp
  have h1 : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    rwa [le_div_iff₀ hfact_pos]
  have h2 : (n : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
      (Real.exp 1) ^ k * (n : ℝ) ^ k / (k : ℝ) ^ k := by
    rw [le_div_iff₀ (pow_pos hk_pos k)]
    calc
      (n : ℝ) ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ k
          = (n : ℝ) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ k * (Real.exp 1) ^ k :=
            mul_le_mul_of_nonneg_left hpow_exp (pow_nonneg (Nat.cast_nonneg n) k)
      _ = (Real.exp 1) ^ k * (n : ℝ) ^ k := by ring
  calc
    (Nat.choose n k : ℝ) ≤ (Real.exp 1) ^ k * (n : ℝ) ^ k / (k : ℝ) ^ k := h1.trans h2
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
          rw [div_pow, mul_pow]

/-- Algebraic log bound $\log x \le 3 x^{1/3}$ for $x > 0$. -/
private theorem log_le_three_mul_cbrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 3 * x ^ ((1 : ℝ) / 3) := by
  have hy : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ ((1 : ℝ) / 3)) ≤ x ^ ((1 : ℝ) / 3) - 1 :=
    Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx] at h1
  linarith

/-- Part (i) failure-probability upper bound tends to $0$ as $q \to \infty$. -/
theorem part1_bound_tendsto_zero :
    Tendsto (fun q : ℕ ↦
        ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 14 * (2 * rhoVal q) ^ 91)
      atTop (nhds 0) := by
  have hdom : ∀ᶠ q : ℕ in atTop,
      ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 14 * (2 * rhoVal q) ^ 91 ≤
        (3 : ℝ) ^ 14 * (2 : ℝ) ^ 91 / (q : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hN : ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ 3 * (q : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have hN14 : ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 14 ≤ (3 : ℝ) ^ 14 * (q : ℝ) ^ 28 := by
      calc
        ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 14 ≤ (3 * (q : ℝ) ^ 2) ^ 14 :=
          pow_le_pow_left₀ (by positivity) hN 14
        _ = (3 : ℝ) ^ 14 * (q : ℝ) ^ 28 := by ring
    have hrho91 : (2 * rhoVal q) ^ 91 = (2 : ℝ) ^ 91 * (q : ℝ) ^ (-(91 : ℝ) / 3) := by
      rw [mul_pow, rhoVal, ← Real.rpow_natCast ((q : ℝ) ^ (-(1 : ℝ) / 3)) 91,
        ← Real.rpow_mul hq_pos.le]
      norm_num
    have hpow_comb : (q : ℝ) ^ 28 * (q : ℝ) ^ (-(91 : ℝ) / 3) ≤ (q : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (q : ℝ) 28, ← Real.rpow_add hq_pos]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    have hinv : (q : ℝ) ^ (-2 : ℝ) = 1 / (q : ℝ) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq_pos.le,
        Real.rpow_natCast, one_div]
    calc
      ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 14 * (2 * rhoVal q) ^ 91
          ≤ ((3 : ℝ) ^ 14 * (q : ℝ) ^ 28) * ((2 : ℝ) ^ 91 * (q : ℝ) ^ (-(91 : ℝ) / 3)) := by
            rw [← hrho91]
            exact mul_le_mul_of_nonneg_right hN14
              (pow_nonneg (mul_nonneg (by norm_num) (rhoVal_pos hq).le) 91)
      _ = (3 : ℝ) ^ 14 * (2 : ℝ) ^ 91 * ((q : ℝ) ^ 28 * (q : ℝ) ^ (-(91 : ℝ) / 3)) := by ring
      _ ≤ (3 : ℝ) ^ 14 * (2 : ℝ) ^ 91 * (q : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_comb (by positivity)
      _ = (3 : ℝ) ^ 14 * (2 : ℝ) ^ 91 / (q : ℝ) ^ 2 := by rw [hinv]; ring
  have hnonneg : ∀ᶠ q : ℕ in atTop,
      (0 : ℝ) ≤ ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 14 * (2 * rhoVal q) ^ 91 := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    have := (rhoVal_pos hq).le
    positivity
  have hlim : Tendsto (fun q : ℕ ↦ (3 : ℝ) ^ 14 * (2 : ℝ) ^ 91 / (q : ℝ) ^ 2) atTop (nhds 0) := by
    have hsq : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hsq
  exact squeeze_zero' hnonneg hdom hlim

/-- Part (iii) failure-probability upper bound tends to $0$ as $q \to \infty$. -/
theorem part3_bound_tendsto_zero :
    Tendsto (fun q : ℕ ↦
        (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * (2 : ℝ) ^ (4 * q) *
          Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)))
      atTop (nhds 0) := by
  have hdom : ∀ᶠ q : ℕ in atTop,
      (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * (2 : ℝ) ^ (4 * q) *
          Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) ≤
        Real.exp (-(q : ℝ)) := by
    filter_upwards [eventually_ge_atTop 10000] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq10 : (10000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hN : ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have he_le : Real.exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ))
        linarith
      rw [Real.exp_neg] at h1
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        rw [le_inv_comm₀ (by positivity) hpos] at h1
        linarith
      have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith
    have hbase : Real.exp 1 * ((q ^ 2 + q + 1 : ℕ) : ℝ) / ((4 * q : ℕ) : ℝ) * 2 ≤ 4 * (q : ℝ) := by
      have h4q : ((4 * q : ℕ) : ℝ) = 4 * (q : ℝ) := by push_cast; ring
      have he_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have hN_nonneg : 0 ≤ ((q ^ 2 + q + 1 : ℕ) : ℝ) := by positivity
      rw [h4q, mul_comm _ (2 : ℝ), ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have hch : (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * (2 : ℝ) ^ (4 * q) ≤
        (4 * (q : ℝ)) ^ (4 * q) := by
      calc
        (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * (2 : ℝ) ^ (4 * q)
            ≤ (Real.exp 1 * ((q ^ 2 + q + 1 : ℕ) : ℝ) / ((4 * q : ℕ) : ℝ)) ^ (4 * q) *
                (2 : ℝ) ^ (4 * q) :=
              mul_le_mul_of_nonneg_right
                (choose_le_exp_mul_div_pow (q ^ 2 + q + 1) (4 * q) (by omega)) (by positivity)
        _ = (Real.exp 1 * ((q ^ 2 + q + 1 : ℕ) : ℝ) / ((4 * q : ℕ) : ℝ) * 2) ^ (4 * q) :=
              (mul_pow _ _ _).symm
        _ ≤ (4 * (q : ℝ)) ^ (4 * q) := pow_le_pow_left₀ (by positivity) hbase _
    have hpow_exp :
        (4 * (q : ℝ)) ^ (4 * q) = Real.exp ((4 * (q : ℝ)) * Real.log (4 * (q : ℝ))) := by
      have h4q_cast : (4 * (q : ℝ)) = ((4 * q : ℕ) : ℝ) := by push_cast; ring
      rw [h4q_cast, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hlog : Real.log (4 * (q : ℝ)) ≤ 6 * (q : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 := log_le_three_mul_cbrt (x := 4 * (q : ℝ)) (by positivity)
      rw [Real.mul_rpow (by positivity) hq_pos.le] at h1
      have h4cbrt : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
        calc
          (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (8 : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by norm_num
          _ = 2 := by rw [← Real.rpow_mul (by positivity)]; norm_num
      have hqcbrt_nonneg : 0 ≤ (q : ℝ) ^ ((1 : ℝ) / 3) := by positivity
      nlinarith
    have hcbrt_ge : (20 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 3) := by
      have hq_ge : (8000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 8000 ≤ q)
      calc
        (20 : ℝ) = ((20 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = (8000 : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
        _ ≤ (q : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hq_ge (by norm_num)
    have hexp_comb : (4 * (q : ℝ)) * Real.log (4 * (q : ℝ)) + (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) ≤
        -(q : ℝ) := by
      have hsplit : (q : ℝ) ^ ((5 : ℝ) / 3) =
          (q : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 3) * (q : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [mul_assoc, ← Real.rpow_add hq_pos, ← Real.rpow_one_add' hq_pos.le (by norm_num)]
        norm_num
      have hq43_pos : (q : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 3) := by nlinarith
      have h2q53 : 40 * ((q : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2 * (q : ℝ) ^ ((5 : ℝ) / 3) := by
        rw [hsplit]
        nlinarith
      nlinarith
    calc
      (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * (2 : ℝ) ^ (4 * q) *
          Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3))
          ≤ (4 * (q : ℝ)) ^ (4 * q) * Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right hch (by positivity)
      _ = Real.exp ((4 * (q : ℝ)) * Real.log (4 * (q : ℝ)) + (-2 * (q : ℝ) ^ ((5 : ℝ) / 3))) := by
            rw [hpow_exp, ← Real.exp_add]
      _ ≤ Real.exp (-(q : ℝ)) := Real.exp_le_exp.mpr hexp_comb
  have hnonneg : ∀ᶠ q : ℕ in atTop,
      (0 : ℝ) ≤ (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * (2 : ℝ) ^ (4 * q) *
        Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) := by
    filter_upwards with q
    positivity
  have hlim : Tendsto (fun q : ℕ ↦ Real.exp (-(q : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero' hnonneg hdom hlim

/-- Part (ii) failure-probability upper bound tends to $0$ as $q \to \infty$. -/
theorem part2_bound_tendsto_zero :
    Tendsto (fun q : ℕ ↦
        (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)))
      atTop (nhds 0) := by
  have hle : ∀ q : ℕ,
      (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) ≤
        (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * (2 : ℝ) ^ (4 * q) *
          Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) := by
    intro q
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * q) := one_le_pow₀ (by norm_num)
    have hch : (0 : ℝ) ≤ (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) := by positivity
    have hexp : (0 : ℝ) ≤ Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hch]
  exact squeeze_zero (fun q ↦ by positivity) hle part3_bound_tendsto_zero

end AnalyticBounds

/-! ### 4. Probabilistic estimates (Lemma 4.2 / `lem:prob-estimates`) -/

section ProbEstimates

/-- Every independent set in $\Gamma_q^2[A_q]$ is an arc in $\mathrm{PG}(2, q)$: no three
distinct points are collinear. -/
theorem isArc_of_isIndepSet_splitPGSquarePoint {K : Type*} [Field K] (ξ : PGIncidence K → Bool)
    {S : Finset (PGPoint K)} (hS : (splitPGSquarePoint K ξ).IsIndepSet (S : Set (PGPoint K))) :
    IsArc S := by
  rw [isArc_iff]
  intro p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h13 h23 l ⟨hl₁, hl₂, hl₃⟩
  have hne12 : ξ ⟨(p₁, l), hl₁⟩ ≠ ξ ⟨(p₂, l), hl₂⟩ := by
    intro heq
    have hadj : (splitPGSquarePoint K ξ).Adj p₁ p₂ := by
      rw [splitPG_graphPower_two_adj_point_iff_of_ne ξ h12]
      have hl : l = joinLine h12 := eq_joinLine_of_mem h12 hl₁ hl₂
      subst hl
      exact heq
    exact hS hp₁ hp₂ h12 hadj
  have hne13 : ξ ⟨(p₁, l), hl₁⟩ ≠ ξ ⟨(p₃, l), hl₃⟩ := by
    intro heq
    have hadj : (splitPGSquarePoint K ξ).Adj p₁ p₃ := by
      rw [splitPG_graphPower_two_adj_point_iff_of_ne ξ h13]
      have hl : l = joinLine h13 := eq_joinLine_of_mem h13 hl₁ hl₃
      subst hl
      exact heq
    exact hS hp₁ hp₃ h13 hadj
  have hne23 : ξ ⟨(p₂, l), hl₂⟩ ≠ ξ ⟨(p₃, l), hl₃⟩ := by
    intro heq
    have hadj : (splitPGSquarePoint K ξ).Adj p₂ p₃ := by
      rw [splitPG_graphPower_two_adj_point_iff_of_ne ξ h23]
      have hl : l = joinLine h23 := eq_joinLine_of_mem h23 hl₂ hl₃
      subst hl
      exact heq
    exact hS hp₂ hp₃ h23 hadj
  cases h₁ : ξ ⟨(p₁, l), hl₁⟩ <;> cases h₂ : ξ ⟨(p₂, l), hl₂⟩ <;>
    cases h₃ : ξ ⟨(p₃, l), hl₃⟩ <;> simp_all

/-- Fixed 14-point arc independence probability bound:
$\Pr[S \text{ independent in } \Gamma_q^2[A_q]] \le (2 \rho)^{91}$. -/
private theorem prob_arc_14_isIndepSet_le {K : Type*} [Field K] [Fintype K]
    {S : Finset (PGPoint K)} (hcard : S.card = 14) (harc : IsArc S) :
    (splitPGMeasure K).real {ξ | (splitPGSquarePoint K ξ).IsIndepSet (S : Set (PGPoint K))} ≤
      (2 * rhoVal (Fintype.card K)) ^ 91 := by
  classical
  have : IsProbabilityMeasure (splitPGMeasure K) := isProbabilityMeasure_splitPGMeasure K
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have hpairs_card : (S.powersetCard 2).card = 91 := by
    rw [Finset.card_powersetCard, hcard]
    decide
  let eqv : Fin 91 ≃ S.powersetCard 2 := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hpairs_card])).symm
  have hex : ∀ j : Fin 91, ∃ x y : PGPoint K, x ≠ y ∧ (eqv j).1 = {x, y} := fun j ↦
    Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (eqv j).2).2
  let x : Fin 91 → PGPoint K := fun j ↦ (hex j).choose
  let y : Fin 91 → PGPoint K := fun j ↦ (hex j).choose_spec.choose
  have hxy_ne : ∀ j : Fin 91, x j ≠ y j := fun j ↦ (hex j).choose_spec.choose_spec.1
  have hxy_eq : ∀ j : Fin 91, (eqv j).1 = {x j, y j} := fun j ↦ (hex j).choose_spec.choose_spec.2
  have hx_mem : ∀ j : Fin 91, x j ∈ S := fun j ↦
    (Finset.mem_powersetCard.mp (eqv j).2).1 (by rw [hxy_eq j]; simp)
  have hy_mem : ∀ j : Fin 91, y j ∈ S := fun j ↦
    (Finset.mem_powersetCard.mp (eqv j).2).1 (by rw [hxy_eq j]; simp)
  let e₁ : Fin 91 → PGIncidence K := fun j ↦
    ⟨(x j, joinLine (hxy_ne j)), left_mem_joinLine (hxy_ne j)⟩
  let e₂ : Fin 91 → PGIncidence K := fun j ↦
    ⟨(y j, joinLine (hxy_ne j)), right_mem_joinLine (hxy_ne j)⟩
  have hline_inj : ∀ j k : Fin 91, joinLine (hxy_ne j) = joinLine (hxy_ne k) → j = k := by
    intro j k hl
    have hpair := (joinLine_eq_iff_pair_eq_of_isArc harc (hx_mem j) (hy_mem j) (hx_mem k)
      (hy_mem k) (hxy_ne j) (hxy_ne k)).mp hl
    apply eqv.injective
    apply Subtype.ext
    rw [hxy_eq j, hxy_eq k, hpair]
  have he_ne : ∀ j : Fin 91, e₁ j ≠ e₂ j := fun j h ↦
    hxy_ne j (congrArg (fun z : PGIncidence K ↦ z.1.1) h)
  have he1_inj : Function.Injective e₁ := fun j k h ↦
    hline_inj j k (congrArg (fun z : PGIncidence K ↦ z.1.2) h)
  have he2_inj : Function.Injective e₂ := fun j k h ↦
    hline_inj j k (congrArg (fun z : PGIncidence K ↦ z.1.2) h)
  have he12 : ∀ j k : Fin 91, e₁ j ≠ e₂ k := by
    intro j k h
    have hjk : j = k := hline_inj j k (congrArg (fun z : PGIncidence K ↦ z.1.2) h)
    subst hjk
    exact he_ne j h
  have hsub : {ξ | (splitPGSquarePoint K ξ).IsIndepSet (S : Set (PGPoint K))} ⊆
      {ξ : PGIncidence K → Bool | ∀ j : Fin 91, ξ (e₁ j) ≠ ξ (e₂ j)} := by
    intro ξ hξ j heq
    have hadj : (splitPGSquarePoint K ξ).Adj (x j) (y j) :=
      (splitPG_graphPower_two_adj_point_iff_of_ne ξ (hxy_ne j)).mpr heq
    exact hξ (hx_mem j) (hy_mem j) (hxy_ne j) hadj
  have hmeas : (splitPGMeasure K).real
        {ξ | (splitPGSquarePoint K ξ).IsIndepSet (S : Set (PGPoint K))} ≤
      (splitPGMeasure K).real {ξ : PGIncidence K → Bool | ∀ j : Fin 91, ξ (e₁ j) ≠ ξ (e₂ j)} :=
    MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
  rw [splitPGMeasure, bernoulliPi_disjoint_pairs_ne_real _ e₁ e₂ he1_inj he2_inj he12,
    rhoParam_val_of_pos hq] at hmeas
  have h1m : 1 - rhoVal (Fintype.card K) ≤ 1 := by linarith [rhoVal_pos hq]
  have h2r_nonneg : 0 ≤ 2 * rhoVal (Fintype.card K) := by linarith [rhoVal_pos hq]
  have h1m_nonneg : 0 ≤ 1 - rhoVal (Fintype.card K) := by linarith [rhoVal_le_one hq]
  have hle : 2 * rhoVal (Fintype.card K) * (1 - rhoVal (Fintype.card K)) ≤
      2 * rhoVal (Fintype.card K) := by nlinarith
  exact hmeas.trans (pow_le_pow_left₀ (by positivity) hle 91)

/-- Quantitative tail bound on the point-side independence number:
$\Pr[\alpha(\Gamma_q^2[A_q]) > 13] \le N^{14} (2 \rho)^{91}$. -/
theorem prob_indepNum_point_gt_13_le {K : Type*} [Field K] [Fintype K] :
    (splitPGMeasure K).real {ξ | 13 < (splitPGSquarePoint K ξ).indepNum} ≤
      ((Fintype.card K ^ 2 + Fintype.card K + 1 : ℕ) : ℝ) ^ 14 *
        (2 * rhoVal (Fintype.card K)) ^ 91 := by
  classical
  have : IsProbabilityMeasure (splitPGMeasure K) := isProbabilityMeasure_splitPGMeasure K
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  let F14 : Finset (Finset (PGPoint K)) := Finset.univ.powersetCard 14
  have hsub : {ξ : PGIncidence K → Bool | 13 < (splitPGSquarePoint K ξ).indepNum} ⊆
      ⋃ S ∈ F14, {ξ | (splitPGSquarePoint K ξ).IsIndepSet (S : Set (PGPoint K))} := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq] at hξ
    obtain ⟨T, hT_ind, hT_card⟩ := (splitPGSquarePoint K ξ).exists_isNIndepSet_indepNum
    have h14 : 14 ≤ T.card := by omega
    obtain ⟨S, hST, hS14⟩ := Finset.exists_subset_card_eq h14
    rw [Set.mem_iUnion₂]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS14⟩, ?_⟩
    exact Set.Pairwise.mono (Finset.coe_subset.mpr hST) hT_ind
  have hbound :
      (splitPGMeasure K).real {ξ | 13 < (splitPGSquarePoint K ξ).indepNum} ≤
        ∑ S ∈ F14,
          (splitPGMeasure K).real {ξ | (splitPGSquarePoint K ξ).IsIndepSet (S : Set (PGPoint K))} :=
    (MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)).trans
      (MeasureTheory.measureReal_biUnion_finset_le _ _)
  have hterm : ∀ S ∈ F14,
      (splitPGMeasure K).real {ξ | (splitPGSquarePoint K ξ).IsIndepSet (S : Set (PGPoint K))} ≤
        (2 * rhoVal (Fintype.card K)) ^ 91 := by
    intro S hS
    by_cases harc : IsArc S
    · exact prob_arc_14_isIndepSet_le (Finset.mem_powersetCard.mp hS).2 harc
    · have hempty : {ξ | (splitPGSquarePoint K ξ).IsIndepSet (S : Set (PGPoint K))} = ∅ := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hind
        exact harc (isArc_of_isIndepSet_splitPGSquarePoint ξ hind)
      rw [hempty, MeasureTheory.measureReal_empty]
      have := (rhoVal_pos hq).le
      positivity
  have hsum_le := hbound.trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hF14_card : (F14.card : ℝ) ≤ ((Fintype.card K ^ 2 + Fintype.card K + 1 : ℕ) : ℝ) ^ 14 := by
    have h1 : F14.card = Nat.choose (Fintype.card K ^ 2 + Fintype.card K + 1) 14 := by
      rw [Finset.card_powersetCard, Finset.card_univ, card_pgPoint]
    rw [h1]
    have hnat : Nat.choose (Fintype.card K ^ 2 + Fintype.card K + 1) 14 ≤
        (Fintype.card K ^ 2 + Fintype.card K + 1) ^ 14 := by
      calc
        Nat.choose (Fintype.card K ^ 2 + Fintype.card K + 1) 14
            ≤ Nat.factorial 14 * Nat.choose (Fintype.card K ^ 2 + Fintype.card K + 1) 14 :=
              Nat.le_mul_of_pos_left _ (Nat.factorial_pos 14)
        _ = (Fintype.card K ^ 2 + Fintype.card K + 1).descFactorial 14 :=
              (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ (Fintype.card K ^ 2 + Fintype.card K + 1) ^ 14 := Nat.descFactorial_le_pow _ _
    exact_mod_cast hnat
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hF14_card (by
    have := (rhoVal_pos hq).le
    positivity))

/-- Double-counting inequality for incidences of a point subset $S$ of size $4q$:
$\sum_{\ell : |S \cap \ell| \ge 2} (|S \cap \ell| - 1) \ge 2 q^2$. -/
private theorem sum_line_excess_ge {K : Type*} [Field K] [Fintype K]
    {S : Finset (PGPoint K)} (hcard : S.card = 4 * Fintype.card K) :
    2 * Fintype.card K ^ 2 ≤
      ∑ l ∈ (Finset.univ : Finset (PGLine K)).filter
          (fun l ↦ 2 ≤ (S.filter (fun p ↦ p ∈ l)).card),
        ((S.filter (fun p ↦ p ∈ l)).card - 1) := by
  classical
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have hdouble :
      ∑ l : PGLine K, (S.filter (fun p ↦ p ∈ l)).card = S.card * (Fintype.card K + 1) := by
    calc
      ∑ l : PGLine K, (S.filter (fun p ↦ p ∈ l)).card
          = ∑ l : PGLine K, ∑ p ∈ S, if p ∈ l then 1 else 0 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ p ∈ S, ∑ l : PGLine K, if p ∈ l then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ S, (Finset.univ.filter (fun l : PGLine K ↦ p ∈ l)).card := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ _p ∈ S, (Fintype.card K + 1) :=
            Finset.sum_congr rfl fun p _ ↦ card_lines_through_point p
      _ = S.card * (Fintype.card K + 1) := by rw [Finset.sum_const, smul_eq_mul]
  let L2 := (Finset.univ : Finset (PGLine K)).filter (fun l ↦ 2 ≤ (S.filter (fun p ↦ p ∈ l)).card)
  have hsum_add :
      ∑ l : PGLine K, (S.filter (fun p ↦ p ∈ l)).card ≤
        (∑ l ∈ L2, ((S.filter (fun p ↦ p ∈ l)).card - 1)) + Fintype.card (PGLine K) := by
    have hone : Fintype.card (PGLine K) = ∑ _l : PGLine K, 1 := by simp
    rw [hone]
    have hsplit :
        ∑ l ∈ L2, ((S.filter (fun p ↦ p ∈ l)).card - 1) =
          ∑ l : PGLine K, ((S.filter (fun p ↦ p ∈ l)).card - 1) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
      simp only [L2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl
      omega
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    omega
  rw [hdouble, hcard, card_pgLine] at hsum_add
  have hcalc : 2 * Fintype.card K ^ 2 + (Fintype.card K ^ 2 + Fintype.card K + 1) ≤
      4 * Fintype.card K * (Fintype.card K + 1) := by
    have : 1 ≤ Fintype.card K ^ 2 := by nlinarith
    nlinarith
  exact le_trans (by omega) (le_rfl : ∑ l ∈ L2, ((S.filter (fun p ↦ p ∈ l)).card - 1) ≤ _)

/-- Quantitative tail bound on the point-side clique number:
$\Pr[\omega(\Gamma_q^2[A_q]) \ge 4q] \le \binom{N}{4q} e^{-2 q^{5/3}}$ for $q \ge 8$. -/
theorem prob_cliqueNum_point_ge_4q_le {K : Type*} [Field K] [Fintype K]
    (hq8 : 8 ≤ Fintype.card K) :
    (splitPGMeasure K).real {ξ | 4 * Fintype.card K ≤ (splitPGSquarePoint K ξ).cliqueNum} ≤
      (Nat.choose (Fintype.card K ^ 2 + Fintype.card K + 1) (4 * Fintype.card K) : ℝ) *
        Real.exp (-2 * (Fintype.card K : ℝ) ^ ((5 : ℝ) / 3)) := by
  classical
  have : IsProbabilityMeasure (splitPGMeasure K) := isProbabilityMeasure_splitPGMeasure K
  let q := Fintype.card K
  have hq : 1 ≤ q := by omega
  let F4q : Finset (Finset (PGPoint K)) := Finset.univ.powersetCard (4 * q)
  have hsub : {ξ : PGIncidence K → Bool | 4 * q ≤ (splitPGSquarePoint K ξ).cliqueNum} ⊆
      ⋃ S ∈ F4q, {ξ | (splitPGSquarePoint K ξ).IsClique (S : Set (PGPoint K))} := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq] at hξ
    obtain ⟨C, hC_clq, hC_card⟩ := (splitPGSquarePoint K ξ).exists_isNClique_cliqueNum
    obtain ⟨S, hSC, hS4q⟩ := Finset.exists_subset_card_eq (by omega : 4 * q ≤ C.card)
    rw [Set.mem_iUnion₂]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS4q⟩, ?_⟩
    exact hC_clq.subset (Finset.coe_subset.mpr hSC)
  have hbound :
      (splitPGMeasure K).real {ξ | 4 * q ≤ (splitPGSquarePoint K ξ).cliqueNum} ≤
        ∑ S ∈ F4q,
          (splitPGMeasure K).real {ξ | (splitPGSquarePoint K ξ).IsClique (S : Set (PGPoint K))} :=
    (MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)).trans
      (MeasureTheory.measureReal_biUnion_finset_le _ _)
  have hterm : ∀ S ∈ F4q,
      (splitPGMeasure K).real {ξ | (splitPGSquarePoint K ξ).IsClique (S : Set (PGPoint K))} ≤
        Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) := by
    intro S hS
    have hScard : S.card = 4 * q := (Finset.mem_powersetCard.mp hS).2
    let L2 : Finset (PGLine K) :=
      Finset.univ.filter (fun l ↦ 2 ≤ (S.filter (fun p ↦ p ∈ l)).card)
    let B : PGLine K → Finset (PGIncidence K) := fun l ↦
      (S.filter (fun p ↦ p ∈ l)).attach.image
        (fun p ↦ ⟨(p.1, l), (Finset.mem_filter.mp p.2).2⟩)
    have hBcard : ∀ l : PGLine K, (B l).card = (S.filter (fun p ↦ p ∈ l)).card := by
      intro l
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun z : PGIncidence K ↦ z.1.1) hab
    have hBne : ∀ l ∈ L2, (B l).Nonempty := by
      intro l hl
      rw [← Finset.card_pos, hBcard]
      have := (Finset.mem_filter.mp hl).2
      omega
    have hBdisj : Set.PairwiseDisjoint (L2 : Set (PGLine K)) B := by
      intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨b, _, hb⟩
      exact hne (congrArg (fun z : PGIncidence K ↦ z.1.2) hb).symm
    have hsubS : {ξ | (splitPGSquarePoint K ξ).IsClique (S : Set (PGPoint K))} ⊆
        {ξ : PGIncidence K → Bool | ∀ l ∈ L2, ∀ a ∈ B l, ∀ b ∈ B l, ξ a = ξ b} := by
      intro ξ hξ l _ a ha b hb
      rcases Finset.mem_image.mp ha with ⟨pa, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨pb, _, rfl⟩
      by_cases heq : pa.1 = pb.1
      · congr 1
        apply Subtype.ext
        exact Prod.ext heq rfl
      · have hpaS : pa.1 ∈ S := (Finset.mem_filter.mp pa.2).1
        have hpbS : pb.1 ∈ S := (Finset.mem_filter.mp pb.2).1
        have hadj := hξ hpaS hpbS heq
        rw [splitPG_graphPower_two_adj_point_iff_of_ne ξ heq] at hadj
        have hl_eq : l = joinLine heq :=
          eq_joinLine_of_mem heq (Finset.mem_filter.mp pa.2).2 (Finset.mem_filter.mp pb.2).2
        have h1 : (⟨(pa.1, l), (Finset.mem_filter.mp pa.2).2⟩ : PGIncidence K) =
            ⟨(pa.1, joinLine heq), left_mem_joinLine heq⟩ := by
          apply Subtype.ext; exact Prod.ext rfl hl_eq
        have h2 : (⟨(pb.1, l), (Finset.mem_filter.mp pb.2).2⟩ : PGIncidence K) =
            ⟨(pb.1, joinLine heq), right_mem_joinLine heq⟩ := by
          apply Subtype.ext; exact Prod.ext rfl hl_eq
        rw [h1, h2]
        exact hadj
    have hmeas :
        (splitPGMeasure K).real {ξ | (splitPGSquarePoint K ξ).IsClique (S : Set (PGPoint K))} ≤
          ∏ l ∈ L2, ((rhoVal q) ^ (B l).card + (1 - rhoVal q) ^ (B l).card) := by
      have h1 := MeasureTheory.measureReal_mono (μ := splitPGMeasure K) hsubS (measure_ne_top _ _)
      rw [splitPGMeasure, bernoulliPi_disjoint_blocks_all_eq_real _ L2 B hBne hBdisj,
        rhoParam_val_of_pos hq] at h1
      exact h1
    have hprod_le :
        ∏ l ∈ L2, ((rhoVal q) ^ (B l).card + (1 - rhoVal q) ^ (B l).card) ≤
          Real.exp (-rhoVal q * ∑ l ∈ L2, (((B l).card - 1 : ℕ) : ℝ)) := by
      calc
        ∏ l ∈ L2, ((rhoVal q) ^ (B l).card + (1 - rhoVal q) ^ (B l).card)
            ≤ ∏ l ∈ L2, Real.exp (-rhoVal q * (((B l).card - 1 : ℕ) : ℝ)) := by
              refine Finset.prod_le_prod₀ (fun l _ ↦ ?_) (fun l hl ↦ ?_)
              · have := (rhoVal_pos hq).le
                have := rhoVal_le_one hq
                positivity
              · have hm : 2 ≤ (B l).card := by
                  rw [hBcard]
                  exact (Finset.mem_filter.mp hl).2
                rw [add_comm]
                have hsub1 : (((B l).card - 1 : ℕ) : ℝ) = ((B l).card : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ (B l).card), Nat.cast_one]
                rw [hsub1]
                exact bernoulli_all_eq_le (rhoVal_pos hq).le (rhoVal_le_half hq8) hm
        _ = Real.exp (∑ l ∈ L2, (-rhoVal q * (((B l).card - 1 : ℕ) : ℝ))) :=
              (Real.exp_sum _ _).symm
        _ = Real.exp (-rhoVal q * ∑ l ∈ L2, (((B l).card - 1 : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum]
    have hexcess : (2 * (q : ℝ) ^ 2) ≤ ∑ l ∈ L2, (((B l).card - 1 : ℕ) : ℝ) := by
      have hnat := sum_line_excess_ge hScard
      have heq_sum : ∑ l ∈ L2, ((B l).card - 1) =
          ∑ l ∈ L2, ((S.filter (fun p ↦ p ∈ l)).card - 1) :=
        Finset.sum_congr rfl (fun l _ ↦ by rw [hBcard])
      rw [← heq_sum] at hnat
      exact_mod_cast hnat
    have hrho_mul : -rhoVal q * (2 * (q : ℝ) ^ 2) = -2 * (q : ℝ) ^ ((5 : ℝ) / 3) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      unfold rhoVal
      have hsq : (q : ℝ) ^ 2 = (q : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (q : ℝ) 2).symm
      rw [hsq]
      calc
        -((q : ℝ) ^ (-(1 : ℝ) / 3)) * (2 * (q : ℝ) ^ (2 : ℝ))
            = -2 * ((q : ℝ) ^ (-(1 : ℝ) / 3) * (q : ℝ) ^ (2 : ℝ)) := by ring
        _ = -2 * (q : ℝ) ^ (-(1 : ℝ) / 3 + 2) := by rw [← Real.rpow_add hq_pos]
        _ = -2 * (q : ℝ) ^ ((5 : ℝ) / 3) := by norm_num
    have hexp_le :
        Real.exp (-rhoVal q * ∑ l ∈ L2, (((B l).card - 1 : ℕ) : ℝ)) ≤
          Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) := by
      rw [← hrho_mul]
      refine Real.exp_le_exp.mpr ?_
      have hrho_pos := rhoVal_pos hq
      nlinarith
    exact (hmeas.trans hprod_le).trans hexp_le
  have hsum_le := hbound.trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, card_pgPoint]
    at hsum_le
  exact hsum_le

/-- Double-counting inequality for forced incidences of a line subset $L_T$ of size $4q$:
$\sum_{p : t_p \ge 2} t_p \ge 2 q^2$. -/
private theorem card_forced_incidences_ge {K : Type*} [Field K] [Fintype K]
    {LT : Finset (PGLine K)} (hcard : LT.card = 4 * Fintype.card K) :
    2 * Fintype.card K ^ 2 ≤
      (Finset.univ.filter (fun e : PGIncidence K ↦
        e.1.2 ∈ LT ∧ 2 ≤ (LT.filter (fun l ↦ e.1.1 ∈ l)).card)).card := by
  classical
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  let F := Finset.univ.filter (fun e : PGIncidence K ↦
    e.1.2 ∈ LT ∧ 2 ≤ (LT.filter (fun l ↦ e.1.1 ∈ l)).card)
  let P2 := (Finset.univ : Finset (PGPoint K)).filter
    (fun p ↦ 2 ≤ (LT.filter (fun l ↦ p ∈ l)).card)
  have hFcard : F.card = ∑ p ∈ P2, (LT.filter (fun l ↦ p ∈ l)).card := by
    have hfib : F.card = ∑ p : PGPoint K, (F.filter (fun e ↦ e.1.1 = p)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun e : PGIncidence K ↦ e.1.1)
        (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    have hsplit : ∑ p : PGPoint K, (F.filter (fun e ↦ e.1.1 = p)).card =
        ∑ p ∈ P2, (F.filter (fun e ↦ e.1.1 = p)).card := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hpe
      simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [hpe] at he
      exact hp he.2
    rw [hsplit]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.card_bij (fun (e : PGIncidence K) _ ↦ e.1.2) ?_ ?_ ?_
    · intro e he
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨⟨heLT, _⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨heLT, e.2⟩
    · intro e₁ he₁ e₂ he₂ heq
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      apply Subtype.ext
      exact Prod.ext (he₁.2.trans he₂.2.symm) heq
    · intro l hl
      rw [Finset.mem_filter] at hl
      refine ⟨⟨(p, l), hl.2⟩, ?_, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hl.1, hp⟩, trivial⟩
  have hdouble :
      ∑ p : PGPoint K, (LT.filter (fun l ↦ p ∈ l)).card = LT.card * (Fintype.card K + 1) := by
    calc
      ∑ p : PGPoint K, (LT.filter (fun l ↦ p ∈ l)).card
          = ∑ p : PGPoint K, ∑ l ∈ LT, if p ∈ l then 1 else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ l ∈ LT, ∑ p : PGPoint K, if p ∈ l then 1 else 0 := Finset.sum_comm
      _ = ∑ l ∈ LT, (Finset.univ.filter (fun p : PGPoint K ↦ p ∈ l)).card := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ _l ∈ LT, (Fintype.card K + 1) :=
            Finset.sum_congr rfl fun l _ ↦ card_points_on_line l
      _ = LT.card * (Fintype.card K + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hge_excess :
      ∑ p ∈ P2, ((LT.filter (fun l ↦ p ∈ l)).card - 1) ≤ F.card := by
    rw [hFcard]
    exact Finset.sum_le_sum fun p _ ↦ Nat.sub_le _ _
  have hsum_add :
      ∑ p : PGPoint K, (LT.filter (fun l ↦ p ∈ l)).card ≤
        (∑ p ∈ P2, ((LT.filter (fun l ↦ p ∈ l)).card - 1)) + Fintype.card (PGPoint K) := by
    have hone : Fintype.card (PGPoint K) = ∑ _p : PGPoint K, 1 := by simp
    rw [hone]
    have hsplit :
        ∑ p ∈ P2, ((LT.filter (fun l ↦ p ∈ l)).card - 1) =
          ∑ p : PGPoint K, ((LT.filter (fun l ↦ p ∈ l)).card - 1) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
      omega
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    omega
  rw [hdouble, hcard, card_pgPoint] at hsum_add
  have hcalc : 2 * Fintype.card K ^ 2 + (Fintype.card K ^ 2 + Fintype.card K + 1) ≤
      4 * Fintype.card K * (Fintype.card K + 1) := by
    have : 1 ≤ Fintype.card K ^ 2 := by nlinarith
    nlinarith
  exact le_trans (by omega) hge_excess

/-- Quantitative tail bound on the line-side clique number:
$\Pr[\omega(\Gamma_q^2[B_q]) \ge 4q] \le \binom{N}{4q} 2^{4q} e^{-2 q^{5/3}}$ for $q \ge 8$. -/
theorem prob_cliqueNum_line_ge_4q_le {K : Type*} [Field K] [Fintype K]
    (hq8 : 8 ≤ Fintype.card K) :
    (splitPGMeasure K).real {ξ | 4 * Fintype.card K ≤ (splitPGSquareLine K ξ).cliqueNum} ≤
      (Nat.choose (Fintype.card K ^ 2 + Fintype.card K + 1) (4 * Fintype.card K) : ℝ) *
        (2 : ℝ) ^ (4 * Fintype.card K) *
        Real.exp (-2 * (Fintype.card K : ℝ) ^ ((5 : ℝ) / 3)) := by
  classical
  have : IsProbabilityMeasure (splitPGMeasure K) := isProbabilityMeasure_splitPGMeasure K
  let q := Fintype.card K
  have hq : 1 ≤ q := by omega
  let L4q : Finset (Finset (PGLine K)) := Finset.univ.powersetCard (4 * q)
  let signedSet (LT : Finset (PGLine K)) (σ : LT → Bool) : Finset (PGLine K × Bool) :=
    LT.attach.image (fun l ↦ (l.1, σ l))
  have hsub : {ξ : PGIncidence K → Bool | 4 * q ≤ (splitPGSquareLine K ξ).cliqueNum} ⊆
      ⋃ LT ∈ L4q, ⋃ σ : LT → Bool,
        {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))} := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq] at hξ
    obtain ⟨C, hC_clq, hC_card⟩ := (splitPGSquareLine K ξ).exists_isNClique_cliqueNum
    obtain ⟨T, hTC, hT4q⟩ := Finset.exists_subset_card_eq (by omega : 4 * q ≤ C.card)
    have hT_clq : (splitPGSquareLine K ξ).IsClique (T : Set (PGLine K × Bool)) :=
      hC_clq.subset (Finset.coe_subset.mpr hTC)
    have hinj : Set.InjOn Prod.fst (T : Set (PGLine K × Bool)) := by
      rintro ⟨l₁, i₁⟩ h1 ⟨l₂, i₂⟩ h2 heq
      dsimp only at heq
      subst heq
      by_contra hne
      exact not_splitPG_graphPower_two_adj_same_line ξ l₁ i₁ i₂ (hT_clq h1 h2 hne)
    let LT : Finset (PGLine K) := T.image Prod.fst
    have hLT_card : LT.card = 4 * q := by
      rw [Finset.card_image_of_injOn hinj, hT4q]
    have hex_sig : ∀ l : LT, ∃ i : Bool, (l.1, i) ∈ T := by
      intro l
      obtain ⟨⟨l', i⟩, hmem, heq⟩ := Finset.mem_image.mp l.2
      dsimp only at heq
      subst heq
      exact ⟨i, hmem⟩
    let σ : LT → Bool := fun l ↦ (hex_sig l).choose
    have hTeq : signedSet LT σ = T := by
      ext ⟨l, i⟩
      simp only [signedSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Prod.mk.injEq]
      constructor
      · rintro ⟨l', hl', rfl, rfl⟩
        exact (hex_sig ⟨l', hl'⟩).choose_spec
      · intro hmem
        have hlLT : l ∈ LT := Finset.mem_image.mpr ⟨(l, i), hmem, rfl⟩
        refine ⟨l, hlLT, rfl, ?_⟩
        have hmem2 := (hex_sig ⟨l, hlLT⟩).choose_spec
        have := hinj hmem2 hmem rfl
        exact congrArg Prod.snd this
    rw [Set.mem_iUnion₂]
    refine ⟨LT, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hLT_card⟩, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨σ, ?_⟩
    rw [Set.mem_ofPred_eq, hTeq]
    exact hT_clq
  have hterm : ∀ LT ∈ L4q, ∀ σ : LT → Bool,
      (splitPGMeasure K).real
        {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))} ≤
        Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) := by
    intro LT hLT σ
    have hLT_card : LT.card = 4 * q := (Finset.mem_powersetCard.mp hLT).2
    let F : Finset (PGIncidence K) := Finset.univ.filter (fun e : PGIncidence K ↦
      e.1.2 ∈ LT ∧ 2 ≤ (LT.filter (fun l ↦ e.1.1 ∈ l)).card)
    let g : PGIncidence K → Bool := fun e ↦
      if h : e.1.2 ∈ LT then σ ⟨e.1.2, h⟩ else false
    have hsubF :
        {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))} ⊆
          {ξ : PGIncidence K → Bool | ∀ e ∈ F, ξ e = g e} := by
      intro ξ hξ e he
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨hlLT, htp⟩
      obtain ⟨m, hm_mem, hne_ml⟩ : ∃ m ∈ LT.filter (fun l ↦ e.1.1 ∈ l), m ≠ e.1.2 := by
        obtain ⟨a, ha, b, hb, hab⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (LT.filter (fun l ↦ e.1.1 ∈ l)).card)
        by_cases hae : a = e.1.2
        · exact ⟨b, hb, fun h ↦ hab (hae.trans h.symm)⟩
        · exact ⟨a, ha, hae⟩
      have hmLT : m ∈ LT := (Finset.mem_filter.mp hm_mem).1
      have hpm : e.1.1 ∈ m := (Finset.mem_filter.mp hm_mem).2
      have hv1 : (e.1.2, σ ⟨e.1.2, hlLT⟩) ∈ signedSet LT σ :=
        Finset.mem_image.mpr ⟨⟨e.1.2, hlLT⟩, Finset.mem_attach _ _, rfl⟩
      have hv2 : (m, σ ⟨m, hmLT⟩) ∈ signedSet LT σ :=
        Finset.mem_image.mpr ⟨⟨m, hmLT⟩, Finset.mem_attach _ _, rfl⟩
      have hne_v : (e.1.2, σ ⟨e.1.2, hlLT⟩) ≠ (m, σ ⟨m, hmLT⟩) := fun h ↦
        hne_ml (congrArg Prod.fst h).symm
      have hadj := hξ hv1 hv2 hne_v
      rw [splitPG_graphPower_two_adj_line_iff] at hadj
      rcases hadj with ⟨hlm_ne, hforced, _⟩
      have hp_eq : e.1.1 = meetPoint hlm_ne := eq_meetPoint_of_mem hlm_ne e.2 hpm
      have he_eq : e = ⟨(meetPoint hlm_ne, e.1.2), meetPoint_mem_left hlm_ne⟩ := by
        apply Subtype.ext
        exact Prod.ext hp_eq rfl
      simp only [g, hlLT, ↓reduceDIte]
      exact (congrArg ξ he_eq).trans hforced
    have hmeas :
        (splitPGMeasure K).real
          {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))} ≤
          (1 - rhoVal q) ^ F.card := by
      have h1 := MeasureTheory.measureReal_mono (μ := splitPGMeasure K) hsubF (measure_ne_top _ _)
      have h2 := bernoulliPi_forced_coords_real_le
        (p := rhoParam q) (by rw [rhoParam_val_of_pos hq]; exact rhoVal_le_half hq8) F g
      rw [rhoParam_val_of_pos hq] at h2
      exact h1.trans h2
    have hexp1 : (1 - rhoVal q) ^ F.card ≤ Real.exp (-rhoVal q * (F.card : ℝ)) := by
      have h1mp : 0 ≤ 1 - rhoVal q := by linarith [rhoVal_le_one hq]
      have hle1 : 1 - rhoVal q ≤ Real.exp (-rhoVal q) := by
        have := Real.add_one_le_exp (-rhoVal q); linarith
      calc
        (1 - rhoVal q) ^ F.card ≤ (Real.exp (-rhoVal q)) ^ F.card :=
          pow_le_pow_left₀ h1mp hle1 F.card
        _ = Real.exp ((F.card : ℝ) * (-rhoVal q)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-rhoVal q * (F.card : ℝ)) := by ring_nf
    have hFge : (2 * (q : ℝ) ^ 2) ≤ (F.card : ℝ) := by
      exact_mod_cast card_forced_incidences_ge hLT_card
    have hrho_mul : -rhoVal q * (2 * (q : ℝ) ^ 2) = -2 * (q : ℝ) ^ ((5 : ℝ) / 3) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      unfold rhoVal
      have hsq : (q : ℝ) ^ 2 = (q : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (q : ℝ) 2).symm
      rw [hsq]
      calc
        -((q : ℝ) ^ (-(1 : ℝ) / 3)) * (2 * (q : ℝ) ^ (2 : ℝ))
            = -2 * ((q : ℝ) ^ (-(1 : ℝ) / 3) * (q : ℝ) ^ (2 : ℝ)) := by ring
        _ = -2 * (q : ℝ) ^ (-(1 : ℝ) / 3 + 2) := by rw [← Real.rpow_add hq_pos]
        _ = -2 * (q : ℝ) ^ ((5 : ℝ) / 3) := by norm_num
    have hexp2 : Real.exp (-rhoVal q * (F.card : ℝ)) ≤
        Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) := by
      rw [← hrho_mul]
      refine Real.exp_le_exp.mpr ?_
      have := rhoVal_pos hq
      nlinarith
    exact (hmeas.trans hexp1).trans hexp2
  have houter :
      (splitPGMeasure K).real {ξ | 4 * q ≤ (splitPGSquareLine K ξ).cliqueNum} ≤
        ∑ LT ∈ L4q, (splitPGMeasure K).real
          (⋃ σ : LT → Bool,
            {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))}) :=
    (MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)).trans
      (MeasureTheory.measureReal_biUnion_finset_le _ _)
  have hinner : ∀ LT ∈ L4q,
      (splitPGMeasure K).real
        (⋃ σ : LT → Bool,
          {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))}) ≤
        (2 : ℝ) ^ (4 * q) * Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) := by
    intro LT hLT
    have hLT_card : LT.card = 4 * q := (Finset.mem_powersetCard.mp hLT).2
    have heqU : (⋃ σ : LT → Bool,
          {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))}) =
        ⋃ σ ∈ (Finset.univ : Finset (LT → Bool)),
          {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))} := by
      simp
    rw [heqU]
    calc
      (splitPGMeasure K).real
          (⋃ σ ∈ (Finset.univ : Finset (LT → Bool)),
            {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))})
          ≤ ∑ σ : LT → Bool, (splitPGMeasure K).real
              {ξ | (splitPGSquareLine K ξ).IsClique (signedSet LT σ : Set (PGLine K × Bool))} :=
            MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _σ : LT → Bool, Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) :=
            Finset.sum_le_sum (fun σ _ ↦ hterm LT hLT σ)
      _ = (2 : ℝ) ^ (4 * q) * Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_coe, hLT_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hfinal := houter.trans (Finset.sum_le_sum hinner)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, card_pgLine]
    at hfinal
  linarith

/-- With probability tending to $1$ as $|K| \to \infty$, the random split projective-plane graph
$\Gamma_q$ simultaneously satisfies $\alpha(\Gamma_q^2[A_q]) \le 13$,
$\omega(\Gamma_q^2[A_q]) < 4q$, and $\omega(\Gamma_q^2[B_q]) < 4q$. -/
theorem prob_splitPG_good_tendsto_one.{u} :
    ∀ ε : ℝ, 0 < ε →
      ∃ q₀ : ℕ, ∀ (K : Type u) [Field K] [Fintype K], q₀ ≤ Fintype.card K →
        1 - ε ≤ (splitPGMeasure K).real
          {ξ | (splitPGSquarePoint K ξ).indepNum ≤ 13 ∧
            (splitPGSquarePoint K ξ).cliqueNum < 4 * Fintype.card K ∧
            (splitPGSquareLine K ξ).cliqueNum < 4 * Fintype.card K} := by
  intro ε hε
  have hlim : Tendsto (fun q : ℕ ↦
      ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 14 * (2 * rhoVal q) ^ 91 +
      (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) +
      (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * (2 : ℝ) ^ (4 * q) *
        Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3))) atTop (nhds 0) := by
    simpa using (part1_bound_tendsto_zero.add part2_bound_tendsto_zero).add part3_bound_tendsto_zero
  have hev : ∀ᶠ q : ℕ in atTop,
      ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 14 * (2 * rhoVal q) ^ 91 +
      (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) +
      (Nat.choose (q ^ 2 + q + 1) (4 * q) : ℝ) * (2 : ℝ) ^ (4 * q) *
        Real.exp (-2 * (q : ℝ) ^ ((5 : ℝ) / 3)) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨q₁, hq₁⟩ := hev
  refine ⟨max q₁ 8, fun K _ _ hcard ↦ ?_⟩
  have : IsProbabilityMeasure (splitPGMeasure K) := isProbabilityMeasure_splitPGMeasure K
  have hq8 : 8 ≤ Fintype.card K := (le_max_right _ _).trans hcard
  have hq1 : q₁ ≤ Fintype.card K := (le_max_left _ _).trans hcard
  let G := {ξ : PGIncidence K → Bool |
    (splitPGSquarePoint K ξ).indepNum ≤ 13 ∧
    (splitPGSquarePoint K ξ).cliqueNum < 4 * Fintype.card K ∧
    (splitPGSquareLine K ξ).cliqueNum < 4 * Fintype.card K}
  let E₁ := {ξ : PGIncidence K → Bool | 13 < (splitPGSquarePoint K ξ).indepNum}
  let E₂ := {ξ : PGIncidence K → Bool | 4 * Fintype.card K ≤ (splitPGSquarePoint K ξ).cliqueNum}
  let E₃ := {ξ : PGIncidence K → Bool | 4 * Fintype.card K ≤ (splitPGSquareLine K ξ).cliqueNum}
  have hcompl : Gᶜ ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro ξ hξ
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, not_lt] at hξ
    simp only [E₁, E₂, E₃, Set.mem_union, Set.mem_ofPred_eq]
    rcases hξ with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hbad : (splitPGMeasure K).real Gᶜ ≤
      (splitPGMeasure K).real E₁ + (splitPGMeasure K).real E₂ + (splitPGMeasure K).real E₃ := by
    have hm1 : (splitPGMeasure K).real Gᶜ ≤ (splitPGMeasure K).real (E₁ ∪ (E₂ ∪ E₃)) :=
      MeasureTheory.measureReal_mono hcompl (measure_ne_top _ _)
    have hm2 : (splitPGMeasure K).real (E₁ ∪ (E₂ ∪ E₃)) ≤
        (splitPGMeasure K).real E₁ + (splitPGMeasure K).real (E₂ ∪ E₃) :=
      MeasureTheory.measureReal_union_le _ _
    have hm3 : (splitPGMeasure K).real (E₂ ∪ E₃) ≤
        (splitPGMeasure K).real E₂ + (splitPGMeasure K).real E₃ :=
      MeasureTheory.measureReal_union_le _ _
    linarith
  have h1 := prob_indepNum_point_gt_13_le (K := K)
  have h2 := prob_cliqueNum_point_ge_4q_le (K := K) hq8
  have h3 := prob_cliqueNum_line_ge_4q_le (K := K) hq8
  have hbad_lt : (splitPGMeasure K).real Gᶜ < ε := by
    have := hq₁ (Fintype.card K) hq1
    linarith
  have hcompl_eq : (splitPGMeasure K).real Gᶜ = 1 - (splitPGMeasure K).real G := by
    rw [MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  linarith

/-- For all sufficiently large finite fields $K$, there exists a sign assignment $\xi$ such that
$\alpha(\Gamma_q^2[A_q]) \le 13$, $\omega(\Gamma_q^2[A_q]) < 4q$, and
$\omega(\Gamma_q^2[B_q]) < 4q$ simultaneously. -/
theorem exists_good_splitPG_outcome.{u} :
    ∃ q₀ : ℕ, ∀ (K : Type u) [Field K] [Fintype K], q₀ ≤ Fintype.card K →
      ∃ ξ : PGIncidence K → Bool,
        (splitPGSquarePoint K ξ).indepNum ≤ 13 ∧
        (splitPGSquarePoint K ξ).cliqueNum < 4 * Fintype.card K ∧
        (splitPGSquareLine K ξ).cliqueNum < 4 * Fintype.card K := by
  obtain ⟨q₀, hq₀⟩ := prob_splitPG_good_tendsto_one.{u} (1 / 2) (by norm_num)
  refine ⟨q₀, fun K _ _ hcard ↦ ?_⟩
  have hpos : (0 : ℝ) < (splitPGMeasure K).real
      {ξ | (splitPGSquarePoint K ξ).indepNum ≤ 13 ∧
        (splitPGSquarePoint K ξ).cliqueNum < 4 * Fintype.card K ∧
        (splitPGSquareLine K ξ).cliqueNum < 4 * Fintype.card K} := by
    have := hq₀ K hcard
    linarith
  have hne : {ξ : PGIncidence K → Bool |
      (splitPGSquarePoint K ξ).indepNum ≤ 13 ∧
      (splitPGSquarePoint K ξ).cliqueNum < 4 * Fintype.card K ∧
      (splitPGSquareLine K ξ).cliqueNum < 4 * Fintype.card K}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, MeasureTheory.measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  exact hne

end ProbEstimates

/-! ### 5. Existence theorem for squares of bipartite graphs (Theorem 4.3) -/

section SquareLowerBound

/-- Prime-power witness exposing a finite field $K$ of order $q$ and a sign assignment $\xi$ for
$\Gamma_q(\xi)$ satisfying $\alpha(\Gamma_q^2[A_q]) \le 13$, $\omega(\Gamma_q^2[A_q]) < 4q$, and
$\omega(\Gamma_q^2[B_q]) < 4q$. -/
theorem exists_splitPG_witness :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → IsPrimePow q →
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (ξ : PGIncidence K → Bool),
        Fintype.card K = q ∧
        (splitPGSquarePoint K ξ).indepNum ≤ 13 ∧
        (splitPGSquarePoint K ξ).cliqueNum < 4 * q ∧
        (splitPGSquareLine K ξ).cliqueNum < 4 * q := by
  obtain ⟨q₀, hq₀⟩ := exists_good_splitPG_outcome.{0}
  refine ⟨q₀, fun q hq hpp ↦ ?_⟩
  obtain ⟨K, hF, hFin, hDec, hcard⟩ := exists_finite_field_of_isPrimePow hpp
  obtain ⟨ξ, h1, h2, h3⟩ := hq₀ K (by rwa [hcard])
  rw [hcard] at h2 h3
  exact ⟨K, hF, hFin, hDec, ξ, hcard, h1, h2, h3⟩

/-- For all sufficiently large prime powers $q$, there exists a finite bipartite $C_4$-free graph
$\Gamma_q$ with $\Delta(\Gamma_q) \le q + 1$, $\chi(\Gamma_q^2) \ge (q^2 + q + 1) / 13$, and
$\omega(\Gamma_q^2) \le 4q$. -/
theorem exists_bipartite_c4Free_square_lower_bound :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → IsPrimePow q →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧
        (SimpleGraph.cycleGraph 4).Free G ∧
        G.maxDegree ≤ q + 1 ∧
        ((q : ℝ) ^ 2 + q + 1) / 13 ≤ (((G.graphPower 2).chromaticNumber).toNat : ℝ) ∧
        (G.graphPower 2).cliqueNum ≤ 4 * q := by
  obtain ⟨q₀, hq₀⟩ := exists_splitPG_witness
  refine ⟨q₀, fun q hq hpp ↦ ?_⟩
  obtain ⟨K, _, _, _, ξ, hcard, hα, hA, hB⟩ := hq₀ q hq hpp
  refine ⟨SplitPGVert K, inferInstance, inferInstance, splitPG K ξ, inferInstance,
    splitPG_isBipartite K ξ, splitPG_c4Free K ξ, ?_, ?_, ?_⟩
  · simpa [hcard] using splitPG_maxDegree_le ξ
  · simpa [hcard] using splitPG_chromaticNumber_toNat_ge_of_indepNum_le ξ hα
  · rw [← hcard] at hA hB ⊢
    exact splitPG_cliqueNum_le_of_part_cliqueNum_lt ξ hA hB

end SquareLowerBound

end Papers.arxiv_2608_27396
