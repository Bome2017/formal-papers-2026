module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiantan Hong, Rupanshu Soi, Yihong Zhang,
   Alex Aiken, "Rewrite System Showdown: Stochastic Search vs. EqSat", arXiv:2605.19005,
   https://arxiv.org/abs/2605.19005. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.HittingTime
public import CslibFrontier.Probability.MarkovChain.RandomWalk
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Antipodal Hitting Time on the N-Dimensional Hypercube

Supporting Markov-chain analysis for the Section 3.4 Szalinski separation (`main.tex:532-539`)
of Hong, Soi, Zhang, and Aiken, *Rewrite System Showdown: Stochastic Search vs. EqSat*
(`arXiv:2605.19005`).

## Main definitions

- `allFalse`, `allTrue`, `hammingWeight`, `canonicalVec`: hypercube vertex helpers on
  `Fin N → Bool`.
- `hypercubeHittingFormula`: exact closed-form expected hitting time
  `∑ m ∈ Finset.Ico k N, (∑ j ∈ Finset.range (m + 1), choose N j) / choose (N - 1) m` from
  any vertex of Hamming weight `k` to `allTrue N` on `SimpleGraph.hypercubeGraph N`.

## Main results

- `harmonic_eq_zero_of_connected`: discrete maximum principle / harmonic uniqueness on any
  finite connected `SimpleGraph`.
- `hittingTime_randomWalk_real_eq`: real-valued Poisson equation for
  `Cslib.Probability.MarkovChain.hittingTime (randomWalk G)`.
- `hittingTime_hypercube_exact`: exact closed-form expected hitting time for every vertex
  `v : Fin N → Bool` (`N ≥ 1`).
- `hypercubeHittingFormula_pred`: exact hitting time `2 ^ N - 1` from Hamming weight `N - 1`.
- `hypercubeHittingFormula_lower` and `hypercubeHittingFormula_upper`: sharp exponential bounds
  `2 ^ N ≤ hypercubeHittingFormula N 0 ≤ 2 * 2 ^ N` (`N ≥ 2`).
-/

public section

namespace Papers.arxiv_2605_19005

open scoped ENNReal BigOperators

/-! ### Hypercube vertex helpers -/

/-- Constant Boolean vector `(false, …, false)` (`(a, …, a)` in Section 3.4). -/
public def allFalse (N : ℕ) : Fin N → Bool := fun _ ↦ false

/-- Every coordinate of `allFalse N` is `false`. -/
@[simp] public theorem allFalse_apply (N : ℕ) (i : Fin N) : allFalse N i = false := by rfl

/-- Constant Boolean vector `(true, …, true)` (`(b, …, b)` in Section 3.4). -/
public def allTrue (N : ℕ) : Fin N → Bool := fun _ ↦ true

/-- Every coordinate of `allTrue N` is `true`. -/
@[simp] public theorem allTrue_apply (N : ℕ) (i : Fin N) : allTrue N i = true := by rfl

/-- Hamming weight (number of `true` coordinates) of a Boolean vector `v : Fin N → Bool`. -/
public def hammingWeight {N : ℕ} (v : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ v i = true).card

/-- `allFalse N` has Hamming weight `0`. -/
@[simp] public theorem hammingWeight_allFalse (N : ℕ) : hammingWeight (allFalse N) = 0 := by
  simp [hammingWeight, allFalse]

/-- Flipping one coordinate of `allTrue N` gives a vector of Hamming weight `N - 1`. -/
public theorem hammingWeight_update_allTrue (N : ℕ) (i : Fin N) :
    hammingWeight (Function.update (allTrue N) i (!(allTrue N i))) = N - 1 := by
  have hflt : (Finset.univ.filter fun j : Fin N ↦
      Function.update (allTrue N) i (!(allTrue N i)) j = true) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hj : j = i
    · subst hj; simp [allTrue]
    · simp [allTrue, hj]
  rw [hammingWeight, hflt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- Canonical vector of Hamming weight `k` (`true` on `{0, …, k - 1}`, `false` elsewhere). -/
public def canonicalVec (N k : ℕ) : Fin N → Bool :=
  fun i ↦ decide (i.val < k)

/-- `canonicalVec N k` has exact Hamming weight `k` whenever `k ≤ N`. -/
public theorem hammingWeight_canonicalVec {N k : ℕ} (hk : k ≤ N) :
    hammingWeight (canonicalVec N k) = k := by
  have hbij : (Finset.univ.filter fun i : Fin N ↦ canonicalVec N k i = true).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalVec,
        decide_eq_true_eq] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      refine ⟨⟨m, lt_of_lt_of_le hmk hk⟩, ?_, rfl⟩
      simp [canonicalVec, hmk]
  rw [hammingWeight, hbij, Finset.card_range]

/-! ### Discrete maximum principle and Poisson equation for graph random walks -/

/-- **Discrete Maximum Principle / Harmonic Uniqueness**: on any finite connected simple graph `G`,
if `d : V → ℝ` vanishes at `v₀` and satisfies `(G.degree x : ℝ) * d x = ∑ y ∈ G.neighborFinset x,
d y` for all `x ≠ v₀`, then `d x = 0` for every vertex `x`. -/
public theorem harmonic_eq_zero_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v₀ : V) (d : V → ℝ)
    (h0 : d v₀ = 0)
    (hharm : ∀ x, x ≠ v₀ → (G.degree x : ℝ) * d x = ∑ y ∈ G.neighborFinset x, d y) :
    ∀ x, d x = 0 := by
  classical
  have hle_zero : ∀ f : V → ℝ, f v₀ = 0 →
      (∀ x, x ≠ v₀ → (G.degree x : ℝ) * f x = ∑ y ∈ G.neighborFinset x, f y) →
      ∀ x, f x ≤ 0 := by
    intro f hf0 hfh
    let _ : Nonempty V := hG.nonempty
    obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have hwalk : ∀ {u t : V}, G.Walk u t → t = v₀ → (∀ z, f z ≤ f u) → f u = 0 := by
      intro u t p
      induction p with
      | nil => intro ht _; subst ht; exact hf0
      | @cons u w t hadj rest ih =>
        intro ht hmax
        by_cases hu : u = v₀
        · subst hu; exact hf0
        · have hsum_zero : ∑ y ∈ G.neighborFinset u, (f u - f y) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              SimpleGraph.card_neighborFinset_eq_degree, hfh u hu, sub_self]
          have hnonneg : ∀ y ∈ G.neighborFinset u, 0 ≤ f u - f y :=
            fun y _ ↦ sub_nonneg.mpr (hmax y)
          have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
          have hw_eq : f u - f w = 0 :=
            hall w ((SimpleGraph.mem_neighborFinset G u w).mpr hadj)
          have hfuw : f u = f w := sub_eq_zero.mp hw_eq
          have hw_max : ∀ z, f z ≤ f w := fun z ↦ hfuw ▸ hmax z
          rw [hfuw]
          exact ih ht hw_max
    have hfm : f m = 0 := hwalk (hG m v₀).some rfl (fun z ↦ hm_max z (Finset.mem_univ z))
    intro x
    exact (hm_max x (Finset.mem_univ x)).trans_eq hfm
  have hneg : ∀ x, (-d) x ≤ 0 := hle_zero (fun x ↦ -d x) (by simp [h0]) fun x hx ↦ by
    simp only [mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (hharm x hx)
  intro x
  exact le_antisymm (hle_zero d h0 hharm x) (neg_nonpos.mp (hneg x))

/-- Real-valued Poisson equation for `hittingTime (randomWalk G)` on a finite connected graph. -/
public theorem hittingTime_randomWalk_real_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {v₀ x : V} (hx : x ≠ v₀) :
    (G.degree x : ℝ) *
        (Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk G) v₀ x).toReal =
      (G.degree x : ℝ) + ∑ y ∈ G.neighborFinset x,
        (Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk G) v₀ y).toReal := by
  have hdeg_pos : 0 < G.degree x := by
    obtain ⟨p⟩ := hG x v₀
    cases p with
    | nil => exact (hx rfl).elim
    | @cons _ w _ hadj _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G x w).mpr hadj⟩
  have hrec := Cslib.Probability.MarkovChain.hittingTime_eq_of_ne
    (P := Cslib.Probability.MarkovChain.randomWalk G) hx
  have hfin : ∀ y : V,
      Cslib.Probability.MarkovChain.hittingTime
        (Cslib.Probability.MarkovChain.randomWalk G) v₀ y ≠ ⊤ :=
    fun y ↦ Cslib.Probability.MarkovChain.hittingTime_randomWalk_ne_top hG v₀ y
  have hsum_rw :
      ∑ y : V, Cslib.Probability.MarkovChain.randomWalk G x y *
        Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk G) v₀ y =
      ((G.degree x : ℝ≥0∞)⁻¹) * ∑ y ∈ G.neighborFinset x,
        Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk G) v₀ y := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset x))]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Cslib.Probability.MarkovChain.randomWalk_apply_of_adj
        ((SimpleGraph.mem_neighborFinset G x y).mp hy)]
    · intro y _ hy
      rw [Cslib.Probability.MarkovChain.randomWalk_apply_of_not_adj hdeg_pos
        (by simpa [SimpleGraph.mem_neighborFinset] using hy), zero_mul]
  rw [hsum_rw] at hrec
  have hsum_ne_top :
      ∑ y ∈ G.neighborFinset x,
        Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk G) v₀ y ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun y _ ↦ hfin y
  have hterm_ne_top :
      (G.degree x : ℝ≥0∞)⁻¹ *
        ∑ y ∈ G.neighborFinset x,
          Cslib.Probability.MarkovChain.hittingTime
            (Cslib.Probability.MarkovChain.randomWalk G) v₀ y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hdeg_pos.ne')) hsum_ne_top
  have htoReal := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_add ENNReal.one_ne_top hterm_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun y _ ↦ hfin y)] at htoReal
  have hdegR : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
  calc
    (G.degree x : ℝ) *
        (Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk G) v₀ x).toReal
        = (G.degree x : ℝ) * (1 + (G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x,
            (Cslib.Probability.MarkovChain.hittingTime
              (Cslib.Probability.MarkovChain.randomWalk G) v₀ y).toReal) := by
          rw [htoReal]
    _ = (G.degree x : ℝ) + ∑ y ∈ G.neighborFinset x,
          (Cslib.Probability.MarkovChain.hittingTime
            (Cslib.Probability.MarkovChain.randomWalk G) v₀ y).toReal := by
          field_simp [hdegR]

/-- Automorphism invariance of `hittingTime (randomWalk G)` for any graph automorphism fixing
`v₀`. -/
private lemma hittingTime_randomWalk_iso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (φ : G ≃g G) {v₀ : V}
    (hv₀ : φ v₀ = v₀) (x : V) :
    Cslib.Probability.MarkovChain.hittingTime
        (Cslib.Probability.MarkovChain.randomWalk G) v₀ (φ x) =
      Cslib.Probability.MarkovChain.hittingTime
        (Cslib.Probability.MarkovChain.randomWalk G) v₀ x := by
  have hdiff : ∀ z : V,
      (Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk G) v₀ (φ z)).toReal -
      (Cslib.Probability.MarkovChain.hittingTime
          (Cslib.Probability.MarkovChain.randomWalk G) v₀ z).toReal = 0 := by
    refine harmonic_eq_zero_of_connected hG v₀ _ ?_ ?_
    · rw [hv₀, sub_self]
    · intro z hz
      have hφz : φ z ≠ v₀ := fun h ↦ hz (φ.injective (h.trans hv₀.symm))
      have h1 := hittingTime_randomWalk_real_eq hG hφz
      have h2 := hittingTime_randomWalk_real_eq hG hz
      have hdeg : G.degree (φ z) = G.degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ ↦ φ.symm y) ?_ ?_ ?_
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          simpa using φ.symm.map_rel_iff.mpr hy
        · intro y₁ _ y₂ _ heq; exact φ.symm.injective heq
        · intro y hy
          refine ⟨φ y, ?_, φ.symm_apply_apply y⟩
          rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          exact φ.map_rel_iff.mpr hy
      have hsum_iso :
          ∑ y ∈ G.neighborFinset (φ z),
            (Cslib.Probability.MarkovChain.hittingTime
              (Cslib.Probability.MarkovChain.randomWalk G) v₀ y).toReal =
          ∑ y ∈ G.neighborFinset z,
            (Cslib.Probability.MarkovChain.hittingTime
              (Cslib.Probability.MarkovChain.randomWalk G) v₀ (φ y)).toReal := by
        refine Finset.sum_nbij (fun y ↦ φ.symm y) ?_ ?_ ?_ ?_
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          simpa using φ.symm.map_rel_iff.mpr hy
        · intro y₁ _ y₂ _ heq; exact φ.symm.injective heq
        · intro y hy
          refine ⟨φ y, ?_, φ.symm_apply_apply y⟩
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
          exact φ.map_rel_iff.mpr hy
        · intro y _; simp
      rw [hdeg, hsum_iso] at h1
      rw [Finset.sum_sub_distrib, mul_sub, h1, h2]
      ring
  have hreal := sub_eq_zero.mp (hdiff x)
  rw [← ENNReal.ofReal_toReal
      (Cslib.Probability.MarkovChain.hittingTime_randomWalk_ne_top hG v₀ (φ x)),
    ← ENNReal.ofReal_toReal
      (Cslib.Probability.MarkovChain.hittingTime_randomWalk_ne_top hG v₀ x),
    hreal]

/-- Coordinate-permutation symmetry: any two hypercube vertices of equal Hamming weight have
equal expected hitting time to `allTrue N`. -/
private lemma hittingTime_hypercube_eq_of_weight_eq {N : ℕ} {x y : Fin N → Bool}
    (hw : hammingWeight x = hammingWeight y) :
    Cslib.Probability.MarkovChain.hittingTime
      (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N)) (allTrue N) x =
    Cslib.Probability.MarkovChain.hittingTime
      (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N)) (allTrue N) y := by
  let Sx := Finset.univ.filter (fun i : Fin N ↦ x i = true)
  let Sy := Finset.univ.filter (fun i : Fin N ↦ y i = true)
  have hcardT : Fintype.card {i : Fin N // i ∈ Sx} = Fintype.card {i : Fin N // i ∈ Sy} := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hw
  have hcardF : Fintype.card {i : Fin N // i ∉ Sx} = Fintype.card {i : Fin N // i ∉ Sy} := by
    have hx := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin N ↦ x i = true)
    have hy := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin N ↦ y i = true)
    have hcx : Fintype.card {i : Fin N // i ∉ Sx} =
        (Finset.univ.filter fun i : Fin N ↦ ¬ x i = true).card := by
      simp [Fintype.card_subtype, Sx]
    have hcy : Fintype.card {i : Fin N // i ∉ Sy} =
        (Finset.univ.filter fun i : Fin N ↦ ¬ y i = true).card := by
      simp [Fintype.card_subtype, Sy]
    rw [hcx, hcy]
    simp only [hammingWeight] at hw
    omega
  let eT : {i : Fin N // i ∈ Sx} ≃ {i : Fin N // i ∈ Sy} := Fintype.equivOfCardEq hcardT
  let eF : {i : Fin N // i ∉ Sx} ≃ {i : Fin N // i ∉ Sy} := Fintype.equivOfCardEq hcardF
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ Sx)).symm.trans ((Equiv.sumCongr eT eF).trans (Equiv.sumCompl (· ∈ Sy)))
  have hσ_eq : ∀ i : Fin N, y (σ i) = x i := by
    intro i
    by_cases hi : i ∈ Sx
    · have hσi : σ i ∈ Sy := by
        simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
        exact (eT ⟨i, hi⟩).2
      have hx' : x i = true := (Finset.mem_filter.mp hi).2
      have hy' : y (σ i) = true := (Finset.mem_filter.mp hσi).2
      rw [hx', hy']
    · have hσi : σ i ∉ Sy := by
        simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
        exact (eF ⟨i, hi⟩).2
      have hx' : x i = false := by
        have hne : x i ≠ true := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        cases h : x i <;> simp_all
      have hy' : y (σ i) = false := by
        have hne : y (σ i) ≠ true := fun h ↦ hσi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        cases h : y (σ i) <;> simp_all
      rw [hx', hy']
  let φ : SimpleGraph.hypercubeGraph N ≃g SimpleGraph.hypercubeGraph N :=
    SimpleGraph.hammingGraphCongr σ.symm (Equiv.refl Bool)
  have hφ_apply : ∀ v : Fin N → Bool, φ v = fun i ↦ v (σ i) := fun _ ↦ rfl
  have hφ_allTrue : φ (allTrue N) = allTrue N := by
    rw [hφ_apply]; rfl
  have hφ_y : φ y = x := by
    rw [hφ_apply]
    funext i
    exact hσ_eq i
  have hiso := hittingTime_randomWalk_iso (SimpleGraph.connected_hypercubeGraph N) φ hφ_allTrue y
  rw [hφ_y] at hiso
  exact hiso

/-! ### Exact closed-form hypercube hitting time and Θ(2^N) bounds -/

/-- Exact closed-form expected hitting time from any vertex of Hamming weight `k` to `allTrue N`
on the `N`-dimensional hypercube `SimpleGraph.hypercubeGraph N`:
`H(N, k) = ∑ m ∈ Ico k N, (∑ j ∈ range (m + 1), choose N j) / choose (N - 1) m`. -/
public noncomputable def hypercubeHittingFormula (N k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico k N,
    (∑ j ∈ Finset.range (m + 1), (Nat.choose N j : ℝ)) / (Nat.choose (N - 1) m : ℝ)

/-- `hypercubeHittingFormula N k` is always nonnegative. -/
public theorem hypercubeHittingFormula_nonneg (N k : ℕ) : 0 ≤ hypercubeHittingFormula N k := by
  rw [hypercubeHittingFormula]
  exact Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Helper binomial identity: `(m - k) * choose (m + 1) (k + 1) = (m + 1) * choose m (k + 1)`. -/
private lemma sub_mul_choose_succ_eq (m k : ℕ) (hk : k ≤ m) :
    (m - k) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m (k + 1) := by
  by_cases hlt : k < m
  · have h1 : Nat.choose (m + 1) (k + 1) = Nat.choose (m + 1) (m - k) := by
      have : m + 1 - (k + 1) = m - k := by omega
      rw [← this, Nat.choose_symm (by omega)]
    have h2 : Nat.choose m (k + 1) = Nat.choose m (m - k - 1) := by
      have : m - (k + 1) = m - k - 1 := by omega
      rw [← this, Nat.choose_symm (by omega)]
    rw [h1, h2]
    have hm : m - k = (m - k - 1) + 1 := by omega
    rw [hm, mul_comm]
    have hadd := Nat.add_one_mul_choose_eq m (m - k - 1)
    simpa [Nat.add_sub_cancel] using hadd.symm
  · have heq : k = m := by omega
    subst heq
    simp

/-- Elementary binomial lower bound: `m ≤ choose m k` whenever `1 ≤ k ≤ m - 1`. -/
private lemma le_choose_of_one_le_le_pred :
    ∀ (m k : ℕ), 1 ≤ k → k + 1 ≤ m → m ≤ Nat.choose m k
  | 0, _, _, hk => by omega
  | 1, _, _, hk => by omega
  | m + 2, 1, _, _ => by simp
  | m + 2, k + 2, _, hk => by
    by_cases htop : k + 2 = m + 1
    · rw [htop, ← Nat.choose_symm (by omega : m + 1 ≤ m + 2)]
      have hsub : m + 2 - (m + 1) = 1 := by omega
      rw [hsub]
      simp
    · have hrec : Nat.choose (m + 2) (k + 2) =
          Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2) :=
        Nat.choose_succ_succ (m + 1) (k + 1)
      have h1 := le_choose_of_one_le_le_pred (m + 1) (k + 1) (by omega) (by omega)
      have h2 := le_choose_of_one_le_le_pred (m + 1) (k + 2) (by omega) (by omega)
      omega

/-- Telescoping sum over `Finset.Ico k n`. -/
private lemma sum_Ico_sub_succ (f : ℕ → ℝ) :
    ∀ {k n : ℕ}, k ≤ n → f k - f n = ∑ m ∈ Finset.Ico k n, (f m - f (m + 1)) := by
  intro k n hkn
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ n ih =>
    by_cases hle : k ≤ n
    · rw [Finset.sum_Ico_succ_top hle, ← ih hle]
      ring
    · have heq : k = n + 1 := by omega
      subst heq
      simp

/-- **Exact Closed-Form Hypercube Hitting Time**: for all `N ≥ 1` and every `v : Fin N → Bool`,
`hittingTime (randomWalk (hypercubeGraph N)) (allTrue N) v` equals
`ENNReal.ofReal (hypercubeHittingFormula N (hammingWeight v))`. -/
public theorem hittingTime_hypercube_exact {N : ℕ} (hN : 0 < N) (v : Fin N → Bool) :
    Cslib.Probability.MarkovChain.hittingTime
      (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N)) (allTrue N) v =
    ENNReal.ofReal (hypercubeHittingFormula N (hammingWeight v)) := by
  let H : ℕ → ℝ := fun k ↦
    (Cslib.Probability.MarkovChain.hittingTime
      (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N)) (allTrue N)
      (canonicalVec N k)).toReal
  have hH_eq : ∀ u : Fin N → Bool,
      (Cslib.Probability.MarkovChain.hittingTime
        (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N))
        (allTrue N) u).toReal = H (hammingWeight u) := by
    intro u
    have hle : hammingWeight u ≤ N := by
      simpa [hammingWeight] using
        Finset.card_le_univ (Finset.univ.filter fun i : Fin N ↦ u i = true)
    have hwt : hammingWeight u = hammingWeight (canonicalVec N (hammingWeight u)) :=
      (hammingWeight_canonicalVec hle).symm
    exact congrArg ENNReal.toReal (hittingTime_hypercube_eq_of_weight_eq hwt)
  have hHN : H N = 0 := by
    have hcanN : canonicalVec N N = allTrue N := by
      funext i; simp [canonicalVec, allTrue, i.isLt]
    simp [H, hcanN, Cslib.Probability.MarkovChain.hittingTime_self]
  -- Step 1: Recurrence on H k for k < N
  have hrec : ∀ k < N,
      ((N - k : ℕ) : ℝ) * (H k - H (k + 1)) =
        (N : ℝ) + (k : ℝ) * (H (k - 1) - H k) := by
    intro k hk
    let x := canonicalVec N k
    have hx_ne : x ≠ allTrue N := by
      intro h
      have := congrFun h ⟨k, hk⟩
      simp [x, canonicalVec, allTrue] at this
    have hpoiss := hittingTime_randomWalk_real_eq (SimpleGraph.connected_hypercubeGraph N) hx_ne
    rw [SimpleGraph.degree_hypercubeGraph] at hpoiss
    have hnb_bij :
        ∑ y ∈ (SimpleGraph.hypercubeGraph N).neighborFinset x,
          (Cslib.Probability.MarkovChain.hittingTime
            (Cslib.Probability.MarkovChain.randomWalk (SimpleGraph.hypercubeGraph N))
            (allTrue N) y).toReal =
        ∑ i : Fin N, H (hammingWeight (Function.update x i (!x i))) := by
      have hnb : (SimpleGraph.hypercubeGraph N).neighborFinset x =
          Finset.univ.image (fun i : Fin N ↦ Function.update x i (!x i)) := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset,
          SimpleGraph.hypercubeGraph_adj_iff_exists_update_not,
          Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
      rw [hnb, Finset.sum_image]
      · exact Finset.sum_congr rfl fun i _ ↦ hH_eq _
      · intro i _ j _ hij
        by_contra hne
        have hval := congrFun hij i
        simp only [Function.update_self, Function.update_of_ne hne] at hval
        cases hxi : x i <;> simp [hxi] at hval
    have hflip_wt : ∀ i : Fin N,
        hammingWeight (Function.update x i (!x i)) =
          if i.val < k then k - 1 else k + 1 := by
      intro i
      have hwt_x : hammingWeight x = k := hammingWeight_canonicalVec hk.le
      by_cases hi : i.val < k
      · have hxi : x i = true := by simp [x, canonicalVec, hi]
        have hflt : (Finset.univ.filter fun j : Fin N ↦ Function.update x i (!x i) j = true) =
            (Finset.univ.filter fun j : Fin N ↦ x j = true).erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [hji]
        simp only [hi, ↓reduceIte]
        rw [hammingWeight, hflt,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)]
        exact congrArg (· - 1) hwt_x
      · have hxi : x i = false := by simp [x, canonicalVec, hi]
        have hflt : (Finset.univ.filter fun j : Fin N ↦ Function.update x i (!x i) j = true) =
            insert i (Finset.univ.filter fun j : Fin N ↦ x j = true) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [hji]
        have hnotmem : i ∉ Finset.univ.filter (fun j : Fin N ↦ x j = true) := by
          simp [hxi]
        simp only [hi, ↓reduceIte]
        rw [hammingWeight, hflt, Finset.card_insert_of_notMem hnotmem]
        exact congrArg (· + 1) hwt_x
    have hsum_split :
        ∑ i : Fin N, H (hammingWeight (Function.update x i (!x i))) =
          (k : ℝ) * H (k - 1) + ((N - k : ℕ) : ℝ) * H (k + 1) := by
      have hrewrite :
          ∑ i : Fin N, H (hammingWeight (Function.update x i (!x i))) =
          ∑ i : Fin N, (if i.val < k then H (k - 1) else H (k + 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hflip_wt i]
        split_ifs <;> rfl
      rw [hrewrite, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      have hcard_lt : (Finset.univ.filter fun i : Fin N ↦ i.val < k).card = k := by
        simpa [hammingWeight, canonicalVec] using hammingWeight_canonicalVec hk.le
      have hcard_ge : (Finset.univ.filter fun i : Fin N ↦ ¬ i.val < k).card = N - k := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin N ↦ i.val < k)
        simp only [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
        omega
      rw [hcard_lt, hcard_ge]
    rw [hnb_bij, hsum_split] at hpoiss
    have hN_split : (N : ℝ) = (k : ℝ) + ((N - k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le hk.le).symm
    change (N : ℝ) * H k =
      (N : ℝ) + ((k : ℝ) * H (k - 1) + ((N - k : ℕ) : ℝ) * H (k + 1)) at hpoiss
    have hN_mul : (N : ℝ) * H k = (k : ℝ) * H k + ((N - k : ℕ) : ℝ) * H k := by
      rw [hN_split, add_mul]
    linarith
  -- Step 2: Telescoping binomial identity for Δ k = H k - H (k + 1)
  have hdiff : ∀ k < N,
      (Nat.choose (N - 1) k : ℝ) * (H k - H (k + 1)) =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose N j : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := hrec 0 hN
      simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at h0
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hd0 : H 0 - H 1 = 1 := by
        apply mul_left_cancel₀ hNne
        linarith
      simp [hd0]
    | succ k ih =>
      intro hk1
      have hstep := hrec (k + 1) hk1
      have hih := ih (by omega)
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hsub1] at hstep
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      have hNpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hb1 : (((m + 1 - (k + 1) : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ) := by
        have hnat := sub_mul_choose_succ_eq m k (by omega)
        have hm_sub : m + 1 - (k + 1) = m - k := by omega
        rw [hm_sub]
        exact_mod_cast hnat
      have hb2 : (((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
        have hnat : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
          rw [mul_comm]
          exact (Nat.add_one_mul_choose_eq m k).symm
        exact_mod_cast hnat
      have hmul :
          ((m + 1 : ℕ) : ℝ) * ((Nat.choose m (k + 1) : ℝ) * (H (k + 1) - H (k + 2))) =
          ((m + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (k + 1) : ℝ) +
            (Nat.choose m k : ℝ) * (H k - H (k + 1))) := by
        calc
          ((m + 1 : ℕ) : ℝ) * ((Nat.choose m (k + 1) : ℝ) * (H (k + 1) - H (k + 2)))
              = (((m + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ)) * (H (k + 1) - H (k + 2)) := by
                ring
          _ = (((m + 1 - (k + 1) : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) *
                (H (k + 1) - H (k + 2)) := by rw [hb1]
          _ = (Nat.choose (m + 1) (k + 1) : ℝ) *
                (((m + 1 - (k + 1) : ℕ) : ℝ) * (H (k + 1) - H (k + 2))) := by ring
          _ = (Nat.choose (m + 1) (k + 1) : ℝ) *
                (((m + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) * (H k - H (k + 1))) := by
                rw [hstep]
          _ = ((m + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) +
                (((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) * (H k - H (k + 1)) := by
                ring
          _ = ((m + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) +
                (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) * (H k - H (k + 1)) := by rw [hb2]
          _ = ((m + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (k + 1) : ℝ) +
                (Nat.choose m k : ℝ) * (H k - H (k + 1))) := by ring
      have hcancel := mul_left_cancel₀ hNpos hmul
      have hm_sub : m + 1 - 1 = m := by omega
      rw [hm_sub] at hih ⊢
      rw [hcancel, hih, add_comm, ← Finset.sum_range_succ]
  -- Step 3: Telescope H k = ∑ m ∈ Ico k N, (H m - H (m + 1))
  have hH_formula : ∀ k ≤ N, H k = hypercubeHittingFormula N k := by
    intro k hk
    have htele : H k - H N = ∑ m ∈ Finset.Ico k N, (H m - H (m + 1)) :=
      sum_Ico_sub_succ H hk
    rw [hHN, sub_zero] at htele
    rw [htele, hypercubeHittingFormula]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmN : m < N := (Finset.mem_Ico.mp hm).2
    have hch_pos : (0 : ℝ) < (Nat.choose (N - 1) m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact eq_div_of_mul_eq hch_pos.ne' (by rw [mul_comm]; exact hdiff m hmN)
  have hwt_le : hammingWeight v ≤ N := by
    simpa [hammingWeight] using
      Finset.card_le_univ (Finset.univ.filter fun i : Fin N ↦ v i = true)
  rw [← ENNReal.ofReal_toReal
    (Cslib.Probability.MarkovChain.hittingTime_randomWalk_ne_top
      (SimpleGraph.connected_hypercubeGraph N) (allTrue N) v),
    hH_eq v, hH_formula (hammingWeight v) hwt_le]

/-- Exact expected hitting time from any neighbor of `allTrue N` (Hamming weight `N - 1`) is
`2 ^ N - 1` (`N ≥ 1`). -/
public theorem hypercubeHittingFormula_pred {N : ℕ} (hN : 0 < N) :
    hypercubeHittingFormula N (N - 1) = (2 ^ N : ℝ) - 1 := by
  rw [hypercubeHittingFormula]
  have hIco : Finset.Ico (N - 1) N = {N - 1} := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hIco, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, div_one]
  have hsub : N - 1 + 1 = N := by omega
  rw [hsub]
  have hfull : (∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ)) = (2 ^ N : ℝ) := by
    exact_mod_cast Nat.sum_range_choose N
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hfull
  linarith

/-- **Hypercube Exponential Lower Bound (`main.tex:536`)**: for all `N ≥ 2`, the expected
antipodal hitting time on `SimpleGraph.hypercubeGraph N` is at least `2 ^ N`. -/
public theorem hypercubeHittingFormula_lower {N : ℕ} (hN : 2 ≤ N) :
    (2 ^ N : ℝ) ≤ hypercubeHittingFormula N 0 := by
  have hterm_nonneg : ∀ m ∈ Finset.Ico 0 N,
      0 ≤ (∑ j ∈ Finset.range (m + 1), (Nat.choose N j : ℝ)) / (Nat.choose (N - 1) m : ℝ) :=
    fun m _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsub : ({0, N - 1} : Finset ℕ) ⊆ Finset.Ico 0 N := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_Ico]
    rcases hm with rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ ↦ hterm_nonneg m hm)
  rw [Finset.sum_pair (by omega : 0 ≠ N - 1)] at hle
  have h0 : (∑ j ∈ Finset.range 1, (Nat.choose N j : ℝ)) / (Nat.choose (N - 1) 0 : ℝ) = 1 := by
    simp
  have hlast :
      (∑ j ∈ Finset.range (N - 1 + 1), (Nat.choose N j : ℝ)) / (Nat.choose (N - 1) (N - 1) : ℝ) =
        (2 ^ N : ℝ) - 1 := by
    have hpred := hypercubeHittingFormula_pred (by omega : 0 < N)
    rw [hypercubeHittingFormula] at hpred
    have hIco : Finset.Ico (N - 1) N = {N - 1} := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rwa [hIco, Finset.sum_singleton] at hpred
  rw [h0, hlast] at hle
  rw [hypercubeHittingFormula]
  linarith

/-- **Hypercube `O(2^N)` Upper Bound (`main.tex:536`)**: for all `N ≥ 1`, the expected antipodal
hitting time on `SimpleGraph.hypercubeGraph N` is at most `2 * 2 ^ N`. -/
public theorem hypercubeHittingFormula_upper {N : ℕ} (hN : 0 < N) :
    hypercubeHittingFormula N 0 ≤ 2 * (2 ^ N : ℝ) := by
  by_cases h1 : N = 1
  · subst h1
    rw [hypercubeHittingFormula]
    have hIco : Finset.Ico 0 1 = {0} := by decide
    rw [hIco, Finset.sum_singleton]
    norm_num
  · have hN2 : 2 ≤ N := by omega
    rw [hypercubeHittingFormula]
    have hsplit1 : Finset.Ico 0 N = insert 0 (Finset.Ico 1 N) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsplit2 : Finset.Ico 1 N = insert (N - 1) (Finset.Ico 1 (N - 1)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
    have h0 : (∑ j ∈ Finset.range 1, (Nat.choose N j : ℝ)) / (Nat.choose (N - 1) 0 : ℝ) = 1 := by
      simp
    have hlast :
        (∑ j ∈ Finset.range (N - 1 + 1), (Nat.choose N j : ℝ)) / (Nat.choose (N - 1) (N - 1) : ℝ) =
          (2 ^ N : ℝ) - 1 := by
      have hpred := hypercubeHittingFormula_pred hN
      rw [hypercubeHittingFormula] at hpred
      have hIco : Finset.Ico (N - 1) N = {N - 1} := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rwa [hIco, Finset.sum_singleton] at hpred
    have hmid :
        ∑ m ∈ Finset.Ico 1 (N - 1),
          (∑ j ∈ Finset.range (m + 1), (Nat.choose N j : ℝ)) / (Nat.choose (N - 1) m : ℝ) ≤
        (2 ^ N : ℝ) := by
      have hterm : ∀ m ∈ Finset.Ico 1 (N - 1),
          (∑ j ∈ Finset.range (m + 1), (Nat.choose N j : ℝ)) / (Nat.choose (N - 1) m : ℝ) ≤
            (2 ^ N : ℝ) / ((N - 1 : ℕ) : ℝ) := by
        intro m hm
        rw [Finset.mem_Ico] at hm
        have hnum : ∑ j ∈ Finset.range (m + 1), (Nat.choose N j : ℝ) ≤ (2 ^ N : ℝ) := by
          have hsub : Finset.range (m + 1) ⊆ Finset.range (N + 1) :=
            Finset.range_mono (by omega)
          calc
            ∑ j ∈ Finset.range (m + 1), (Nat.choose N j : ℝ)
                ≤ ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
            _ = (2 ^ N : ℝ) := by exact_mod_cast Nat.sum_range_choose N
        have hden : ((N - 1 : ℕ) : ℝ) ≤ (Nat.choose (N - 1) m : ℝ) := by
          exact_mod_cast le_choose_of_one_le_le_pred (N - 1) m hm.1 (by omega)
        have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        exact div_le_div₀ (by positivity) hnum hpos hden
      calc
        ∑ m ∈ Finset.Ico 1 (N - 1),
            (∑ j ∈ Finset.range (m + 1), (Nat.choose N j : ℝ)) / (Nat.choose (N - 1) m : ℝ)
            ≤ ∑ _m ∈ Finset.Ico 1 (N - 1), ((2 ^ N : ℝ) / ((N - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
        _ = (((N - 1) - 1 : ℕ) : ℝ) * ((2 ^ N : ℝ) / ((N - 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ((N - 1 : ℕ) : ℝ) * ((2 ^ N : ℝ) / ((N - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (N - 1) 1) (by positivity)
        _ = (2 ^ N : ℝ) := by
          have hne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hne]
    rw [h0, hlast]
    linarith

end Papers.arxiv_2605_19005

end
