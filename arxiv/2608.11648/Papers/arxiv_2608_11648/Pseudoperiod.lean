module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Chen, "A Quantum/Classical Example
   Oracle Separation for Making Things Up", arXiv:2608.11648, https://arxiv.org/abs/2608.11648.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probably Approximate Simon's (PAS) Functions and Pseudoperiod Bounds

This module formalizes Section 4.1 of `arXiv:2608.11648`:

* **Definition 4.1** (`def:PAS`): `pasFun g a x := g x + g (x + a)` (bitwise XOR).
* **Definition 4.2** (`def:pseudoperiod_factor`): `pseudoperiodProb` and `pseudoperiodFactor`.
* **Definition 4.3** (`def:cardinality_of_the_differential`): quadrilateral faces `quadFace`,
  `quadFaces`, and differential cardinality `diffCardinality g a t`.
* **Lemma 4.2** (`lemma:cardinality_is_stochastic`): exact binomial distribution
  `N(g, a, t) ∼ Bin(2^(n - 2), 2⁻ⁿ)` over a uniformly random `g : {0, 1}^n → {0, 1}^n`,
  both as an explicit PMF identity (`diffCardinality_prob_eq`) and as equality of measures with
  Mathlib's `ProbabilityTheory.binomial` (`diffCardinality_law_eq_binomial`).
* **Lemma 4.1** (`lemma:pseudoperiod_bound`): with probability at least `1 - 2^(-2n)` over a
  uniformly random `g`, every nonzero `a ∈ {0, 1}^n` satisfies
  `ε(f_a, a) ≤ 32 n / (2^n log n) = O(n / (2^n log n))`, yielding the probabilistic existence
  of a good base function (`exists_goodPASBase`) and `ε(f_a, a) ≤ 1 / 2` for all `n ≥ 10`.
-/

public section

namespace Papers.arxiv_2608_11648

open Finset MeasureTheory ProbabilityTheory
open Cslib Cslib.BitString Cslib.Probability
open scoped ENNReal unitInterval

/-! ### PAS Functions and Pseudoperiod Factor (Definitions 4.1–4.2) -/

/-- **Definition 4.1** (`def:PAS`, `main.tex:375-377`): the Probably Approximate Simon's (PAS)
function `f_a(x) = g(x) + g(x + a)` induced by a base function `g : {0, 1}^n → {0, 1}^n` and
shift `a ∈ {0, 1}^n` (with `+` bitwise XOR on `BitString n`). -/
def pasFun {n : ℕ} (g : BitString n → BitString n) (a : BitString n) :
    BitString n → BitString n :=
  fun x ↦ g x + g (x + a)

/-- Pointwise evaluation of `pasFun g a`. -/
theorem pasFun_apply {n : ℕ} (g : BitString n → BitString n) (a x : BitString n) :
    pasFun g a x = g x + g (x + a) := by
  rfl

/-- `pasFun g a` has exact period `a`: `f_a(x + a) = f_a(x)` for all `x`. -/
theorem pasFun_periodic {n : ℕ} (g : BitString n → BitString n) (a x : BitString n) :
    pasFun g a (x + a) = pasFun g a x := by
  dsimp [pasFun]
  rw [Cslib.BitString.add_cancel_right, add_comm]

/-- The quadrilateral differential `Δ_x = g(x) + g(x + a) + g(x + t) + g(x + a + t)`
(`main.tex:391`). -/
def quadSum {n : ℕ} (g : BitString n → BitString n) (a t x : BitString n) : BitString n :=
  g x + g (x + a) + g (x + t) + g (x + a + t)

/-- `u = v` in `BitString n` iff `u + v = 0`. -/
private theorem bitString_eq_iff_add_eq_zero {n : ℕ} (u v : BitString n) :
    u = v ↔ u + v = 0 := by
  constructor
  · rintro rfl; exact Cslib.BitString.add_self u
  · intro h
    calc u = u + (v + v) := by rw [Cslib.BitString.add_self, add_zero]
      _ = (u + v) + v := by rw [add_assoc]
      _ = v := by rw [h, zero_add]

/-- Input `x` admits pseudoperiod `t` for `pasFun g a` iff `quadSum g a t x = 0`
(`main.tex:391`). -/
theorem pasFun_eq_iff_quadSum_zero {n : ℕ} (g : BitString n → BitString n)
    (a t x : BitString n) :
    pasFun g a x = pasFun g a (x + t) ↔ quadSum g a t x = 0 := by
  rw [bitString_eq_iff_add_eq_zero]
  have h1 : x + t + a = x + a + t := by rw [add_assoc, add_comm t a, ← add_assoc]
  have h2 : pasFun g a x + pasFun g a (x + t) = quadSum g a t x := by
    dsimp [pasFun, quadSum]
    rw [h1]
    ac_rfl
  rw [h2]

/-- The collision probability `Pr_{x ∼ U}[f(x) = f(x + t)]` for a shift `t ∈ {0, 1}^n`. -/
noncomputable def pseudoperiodProb {n : ℕ} (f : BitString n → BitString n) (t : BitString n) : ℝ :=
  ((PMF.uniformOfFintype (BitString n)).toOuterMeasure {x | f x = f (x + t)}).toReal

/-- Closed form for `pseudoperiodProb f t` as `# {x | f x = f (x + t)} / 2^n`. -/
theorem pseudoperiodProb_eq_card_div {n : ℕ} (f : BitString n → BitString n) (t : BitString n) :
    pseudoperiodProb f t =
      (#(univ.filter fun x : BitString n ↦ f x = f (x + t)) : ℝ) / (2 : ℝ) ^ n := by
  unfold pseudoperiodProb
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Cslib.BitString.card]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Set.mem_ofPred_eq]

/-- `pseudoperiodProb f t` is nonnegative. -/
theorem pseudoperiodProb_nonneg {n : ℕ} (f : BitString n → BitString n) (t : BitString n) :
    0 ≤ pseudoperiodProb f t :=
  ENNReal.toReal_nonneg

/-- `pseudoperiodProb f t` is at most `1`. -/
theorem pseudoperiodProb_le_one {n : ℕ} (f : BitString n → BitString n) (t : BitString n) :
    pseudoperiodProb f t ≤ 1 := by
  rw [pseudoperiodProb_eq_card_div]
  have hle : #(univ.filter fun x : BitString n ↦ f x = f (x + t)) ≤ 2 ^ n := by
    calc _ ≤ Fintype.card (BitString n) := Finset.card_le_univ _
      _ = 2 ^ n := Cslib.BitString.card
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)

/-- **Definition 4.2** (`def:pseudoperiod_factor`, `main.tex:379-385`): the pseudoperiod factor
`ε(f, a) = max_{t ∈ {0, 1}^n \ {0, a}} Pr_x[f(x) = f(x + t)]` (totalized to `0` when
`{0, 1}^n \ {0, a}` is empty, i.e., `n ≤ 1`). -/
noncomputable def pseudoperiodFactor {n : ℕ} (f : BitString n → BitString n) (a : BitString n) :
    ℝ :=
  let S : Finset (BitString n) := univ.filter fun t ↦ t ≠ 0 ∧ t ≠ a
  if hS : S.Nonempty then S.sup' hS (fun t ↦ pseudoperiodProb f t) else 0

/-- `pseudoperiodFactor f a` is nonnegative. -/
theorem pseudoperiodFactor_nonneg {n : ℕ} (f : BitString n → BitString n) (a : BitString n) :
    0 ≤ pseudoperiodFactor f a := by
  unfold pseudoperiodFactor
  dsimp only
  split_ifs with hS
  · obtain ⟨t, ht⟩ := hS
    exact le_trans (pseudoperiodProb_nonneg f t) (Finset.le_sup' (fun t ↦ pseudoperiodProb f t) ht)
  · exact le_rfl

/-- Every non-trivial shift `t ∉ {0, a}` has `pseudoperiodProb f t ≤ pseudoperiodFactor f a`. -/
theorem pseudoperiodProb_le_pseudoperiodFactor {n : ℕ} (f : BitString n → BitString n)
    {a t : BitString n} (ht0 : t ≠ 0) (hta : t ≠ a) :
    pseudoperiodProb f t ≤ pseudoperiodFactor f a := by
  unfold pseudoperiodFactor
  dsimp only
  have htS : t ∈ univ.filter (fun s : BitString n ↦ s ≠ 0 ∧ s ≠ a) := by
    simp [ht0, hta]
  have hne : (univ.filter fun s : BitString n ↦ s ≠ 0 ∧ s ≠ a).Nonempty := ⟨t, htS⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun s ↦ pseudoperiodProb f s) htS

/-- For any `B ≥ 0`, `pseudoperiodFactor f a ≤ B` iff `pseudoperiodProb f t ≤ B` for every
`t ∉ {0, a}`. -/
theorem pseudoperiodFactor_le_iff {n : ℕ} (f : BitString n → BitString n) (a : BitString n)
    {B : ℝ} (hB : 0 ≤ B) :
    pseudoperiodFactor f a ≤ B ↔ ∀ t : BitString n, t ≠ 0 → t ≠ a → pseudoperiodProb f t ≤ B := by
  constructor
  · intro h t ht0 hta
    exact le_trans (pseudoperiodProb_le_pseudoperiodFactor f ht0 hta) h
  · intro h
    unfold pseudoperiodFactor
    dsimp only
    split_ifs with hS
    · refine Finset.sup'_le hS _ fun t ht ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact h t ht.1 ht.2
    · exact hB

/-! ### Quadrilaterals and Cardinality of the Differential (Definition 4.3) -/

/-- If `a ≠ 0`, `t ≠ 0`, and `t ≠ a` in `BitString n`, then `2 ≤ n`. -/
theorem two_le_of_distinct_nonzero {n : ℕ} {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) : 2 ≤ n := by
  have hcard : ({0, a, t} : Finset (BitString n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hat.symm]
    · simp [ha.symm, ht.symm]
  have hle : 3 ≤ 2 ^ n := by
    calc 3 = ({0, a, t} : Finset (BitString n)).card := hcard.symm
      _ ≤ Fintype.card (BitString n) := Finset.card_le_univ _
      _ = 2 ^ n := Cslib.BitString.card
  by_contra hlt
  have hle1 : n ≤ 1 := by omega
  have hpow : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
  omega

/-- The quadrilateral face `{x, x + a, x + t, x + a + t}` spanned by `a` and `t`
(`main.tex:391`, Figure 1). -/
def quadFace {n : ℕ} (a t x : BitString n) : Finset (BitString n) :=
  {x, x + a, x + t, x + a + t}

/-- The collection of all distinct quadrilateral faces with edges `a` and `t`. -/
def quadFaces {n : ℕ} (a t : BitString n) : Finset (Finset (BitString n)) :=
  univ.image (quadFace a t)

/-- The bitwise XOR sum of `g` across the vertices of a finite subset `F`. -/
def faceSum {n : ℕ} (g : BitString n → BitString n) (F : Finset (BitString n)) : BitString n :=
  ∑ v ∈ F, g v

/-- **Definition 4.3** (`def:cardinality_of_the_differential`, `main.tex:415-420`): the cardinality
of the differential `N(g, a, t)`, counting the number of distinct quadrilateral faces with edges
`a` and `t` on which `g` sums to `0`. -/
def diffCardinality {n : ℕ} (g : BitString n → BitString n) (a t : BitString n) : ℕ :=
  ((quadFaces a t).filter fun F ↦ faceSum g F = 0).card

private theorem quad_vertices_distinct {n : ℕ} {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) (x : BitString n) :
    x ≠ x + a ∧ x ≠ x + t ∧ x ≠ x + a + t ∧
      x + a ≠ x + t ∧ x + a ≠ x + a + t ∧ x + t ≠ x + a + t := by
  have hat_add : a + t ≠ 0 := by
    intro h
    exact hat ((bitString_eq_iff_add_eq_zero a t).mpr h).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg (x + ·) h.symm
    rw [Cslib.BitString.add_cancel_left, Cslib.BitString.add_self] at h'
    exact ha h'
  · intro h; exact ht (by simpa [Cslib.BitString.add_cancel_left] using congrArg (x + ·) h.symm)
  · intro h
    have h' := congrArg (x + ·) h.symm
    rw [add_assoc x a t, Cslib.BitString.add_cancel_left, Cslib.BitString.add_self] at h'
    exact hat_add h'
  · intro h
    have h' := congrArg (x + ·) h
    rw [Cslib.BitString.add_cancel_left, Cslib.BitString.add_cancel_left] at h'
    exact hat h'.symm
  · intro h
    have h' := congrArg ((x + a) + ·) h.symm
    rw [Cslib.BitString.add_cancel_left, Cslib.BitString.add_self] at h'
    exact ht h'
  · intro h
    have h' : x + t = (x + t) + a := by
      simpa [add_assoc, add_comm a t] using h
    have h'' := congrArg ((x + t) + ·) h'.symm
    rw [Cslib.BitString.add_cancel_left, Cslib.BitString.add_self] at h''
    exact ha h''

/-- Every quadrilateral face `{x, x + a, x + t, x + a + t}` has cardinality `4` when
`a ≠ 0`, `t ≠ 0`, `t ≠ a`. -/
theorem card_quadFace {n : ℕ} {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) (x : BitString n) :
    (quadFace a t x).card = 4 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := quad_vertices_distinct ha ht hat x
  unfold quadFace
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

/-- Any vertex `y` of `quadFace a t x` generates the exact same face. -/
theorem quadFace_eq_of_mem {n : ℕ} {a t x y : BitString n} (hy : y ∈ quadFace a t x) :
    quadFace a t y = quadFace a t x := by
  have hcomm : x + t + a = x + a + t := by rw [add_assoc, add_comm t a, ← add_assoc]
  have h1 : x + a + a = x := Cslib.BitString.add_cancel_right x a
  have h2 : x + t + t = x := Cslib.BitString.add_cancel_right x t
  have h3 : x + a + t + a = x + t := by rw [← hcomm, Cslib.BitString.add_cancel_right]
  have h4 : x + a + t + t = x + a := Cslib.BitString.add_cancel_right (x + a) t
  simp only [quadFace, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rfl
  · ext z
    simp only [quadFace, h1, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · ext z
    simp only [quadFace, h2, hcomm, h4, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · ext z
    simp only [quadFace, h3, h4, h2, Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- Every `x` belongs to `quadFace a t x`. -/
theorem mem_quadFace_self {n : ℕ} (a t x : BitString n) : x ∈ quadFace a t x := by
  simp [quadFace]

/-- Distinct faces in `quadFaces a t` are disjoint (`main.tex:391`). -/
theorem quadFaces_pairwiseDisjoint {n : ℕ} (a t : BitString n) :
    (quadFaces a t : Set (Finset (BitString n))).PairwiseDisjoint id := by
  intro F₁ hF₁ F₂ hF₂ hne
  simp only [Finset.mem_coe, quadFaces, Finset.mem_image, Finset.mem_univ, true_and] at hF₁ hF₂
  rcases hF₁ with ⟨x₁, rfl⟩
  rcases hF₂ with ⟨x₂, rfl⟩
  rw [Function.onFun, id_eq, Finset.disjoint_left]
  intro y hy₁ hy₂
  exact hne ((quadFace_eq_of_mem hy₁).symm.trans (quadFace_eq_of_mem hy₂))

/-- The faces in `quadFaces a t` partition `{0, 1}^n`. -/
theorem biUnion_quadFaces {n : ℕ} (a t : BitString n) :
    (quadFaces a t).biUnion id = univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨quadFace a t x, Finset.mem_image_of_mem _ (Finset.mem_univ x), mem_quadFace_self a t x⟩

/-- There are exactly `2 ^ (n - 2)` distinct quadrilateral faces (`main.tex:391`). -/
theorem card_quadFaces {n : ℕ} {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) :
    (quadFaces a t).card = 2 ^ (n - 2) := by
  have hn : 2 ≤ n := two_le_of_distinct_nonzero ha ht hat
  have hsum : (quadFaces a t).card * 4 = 2 ^ n := by
    have hconst : ∑ F ∈ quadFaces a t, F.card = ∑ _F ∈ quadFaces a t, 4 := by
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      simp only [quadFaces, Finset.mem_image, Finset.mem_univ, true_and] at hF
      rcases hF with ⟨x, rfl⟩
      exact card_quadFace ha ht hat x
    calc (quadFaces a t).card * 4
        = ∑ _F ∈ quadFaces a t, 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ F ∈ quadFaces a t, F.card := hconst.symm
      _ = ((quadFaces a t).biUnion id).card :=
          (Finset.card_biUnion (quadFaces_pairwiseDisjoint a t)).symm
      _ = (univ : Finset (BitString n)).card := by rw [biUnion_quadFaces]
      _ = 2 ^ n := Cslib.BitString.card
  have hpow : 2 ^ n = 2 ^ (n - 2) * 4 := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  omega

/-- On a quadrilateral face `quadFace a t x`, `faceSum g` equals `quadSum g a t x`. -/
theorem faceSum_quadFace {n : ℕ} (g : BitString n → BitString n) {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) (x : BitString n) :
    faceSum g (quadFace a t x) = quadSum g a t x := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := quad_vertices_distinct ha ht hat x
  unfold faceSum quadFace quadSum
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ac_rfl
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

/-- The number of inputs `x` with `f_a(x) = f_a(x + t)` is exactly `4 * N(g, a, t)`
(`main.tex:421`). -/
theorem card_pseudoperiod_eq_four_mul_diffCardinality {n : ℕ}
    (g : BitString n → BitString n) {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) :
    #(univ.filter fun x : BitString n ↦ pasFun g a x = pasFun g a (x + t)) =
      4 * diffCardinality g a t := by
  have hset :
      (univ.filter fun x : BitString n ↦ pasFun g a x = pasFun g a (x + t)) =
        ((quadFaces a t).filter fun F ↦ faceSum g F = 0).biUnion id := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
    constructor
    · intro hx
      rw [pasFun_eq_iff_quadSum_zero, ← faceSum_quadFace g ha ht hat x] at hx
      exact ⟨quadFace a t x, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hx⟩,
        mem_quadFace_self a t x⟩
    · rintro ⟨F, ⟨hFmem, hFzero⟩, hxF⟩
      simp only [quadFaces, Finset.mem_image, Finset.mem_univ, true_and] at hFmem
      rcases hFmem with ⟨y, rfl⟩
      have hEq : quadFace a t x = quadFace a t y := quadFace_eq_of_mem hxF
      rw [pasFun_eq_iff_quadSum_zero, ← faceSum_quadFace g ha ht hat x, hEq]
      exact hFzero
  rw [hset, Finset.card_biUnion]
  · have hconst : ∑ F ∈ (quadFaces a t).filter (fun F ↦ faceSum g F = 0), F.card =
        ∑ _F ∈ (quadFaces a t).filter (fun F ↦ faceSum g F = 0), 4 := by
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      have hFmem := (Finset.mem_filter.mp hF).1
      simp only [quadFaces, Finset.mem_image, Finset.mem_univ, true_and] at hFmem
      rcases hFmem with ⟨y, rfl⟩
      exact card_quadFace ha ht hat y
    simp only [id_eq]
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  · exact (quadFaces_pairwiseDisjoint a t).subset (by
      intro F hF; exact (Finset.mem_filter.mp hF).1)

/-- Consequently `pseudoperiodProb (pasFun g a) t = 4 * N(g, a, t) / 2^n`. -/
theorem pseudoperiodProb_pasFun_eq {n : ℕ} (g : BitString n → BitString n) {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) :
    pseudoperiodProb (pasFun g a) t = 4 * (diffCardinality g a t : ℝ) / (2 : ℝ) ^ n := by
  rw [pseudoperiodProb_eq_card_div, card_pseudoperiod_eq_four_mul_diffCardinality g ha ht hat]
  push_cast
  rfl

/-! ### Face-Sum Bijection and Binomial Distribution (Lemma 4.2) -/

/-- A chosen representative vertex `rep F ∈ F` for each face `F ∈ quadFaces a t`. -/
private noncomputable def faceRep {n : ℕ} (a t : BitString n) (F : quadFaces a t) : BitString n :=
  Classical.choose (show F.1.Nonempty by
    have hF := F.2
    simp only [quadFaces, Finset.mem_image, Finset.mem_univ, true_and] at hF
    rcases hF with ⟨x, hx⟩
    exact ⟨x, hx ▸ mem_quadFace_self a t x⟩)

private theorem faceRep_mem {n : ℕ} (a t : BitString n) (F : quadFaces a t) :
    faceRep a t F ∈ F.1 :=
  Classical.choose_spec (show F.1.Nonempty by
    have hF := F.2
    simp only [quadFaces, Finset.mem_image, Finset.mem_univ, true_and] at hF
    rcases hF with ⟨x, hx⟩
    exact ⟨x, hx ▸ mem_quadFace_self a t x⟩)

/-- The remaining vertices of face `F` after removing its representative `faceRep a t F`. -/
private noncomputable def faceRest {n : ℕ} (a t : BitString n) (F : quadFaces a t) :
    Finset (BitString n) :=
  F.1.erase (faceRep a t F)

private theorem faceRest_eval_congr {n : ℕ} {a t : BitString n}
    (h : ∀ F : quadFaces a t, faceRest a t F → BitString n)
    {F₁ F₂ : quadFaces a t} (hF : F₁ = F₂) (x : BitString n)
    (hx₁ : x ∈ faceRest a t F₁) (hx₂ : x ∈ faceRest a t F₂) :
    h F₁ ⟨x, hx₁⟩ = h F₂ ⟨x, hx₂⟩ := by
  subst hF; rfl

private theorem faceSum_rep_congr {n : ℕ} {a t : BitString n}
    (h : ∀ F : quadFaces a t, faceRest a t F → BitString n)
    (s : quadFaces a t → BitString n) {F₁ F₂ : quadFaces a t} (hF : F₁ = F₂) :
    s F₁ + ∑ v : faceRest a t F₁, h F₁ v = s F₂ + ∑ v : faceRest a t F₂, h F₂ v := by
  subst hF; rfl

/-- Key bijection decomposing `g : BitString n → BitString n` into its values on the `3`
non-representative vertices of each quadrilateral face, paired independently with the `2^(n-2)`
face sums `(faceSum g F)_{F ∈ quadFaces a t}`. -/
private noncomputable def equivFaceRestAndSum {n : ℕ} (a t : BitString n) :
    (BitString n → BitString n) ≃
      ((∀ F : quadFaces a t, faceRest a t F → BitString n) ×
        (quadFaces a t → BitString n)) where
  toFun g := (fun F v ↦ g v.1, fun F ↦ faceSum g F.1)
  invFun p x :=
    let F : quadFaces a t := ⟨quadFace a t x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    if hx : x = faceRep a t F then
      p.2 F + ∑ v : faceRest a t F, p.1 F v
    else
      p.1 F ⟨x, Finset.mem_erase.mpr ⟨hx, mem_quadFace_self a t x⟩⟩
  left_inv g := by
    funext x
    dsimp only
    set F : quadFaces a t := ⟨quadFace a t x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    split_ifs with hx
    · have hsum : faceSum g F.1 = g (faceRep a t F) + ∑ v ∈ faceRest a t F, g v := by
        unfold faceSum faceRest
        rw [← Finset.add_sum_erase F.1 g (faceRep_mem a t F)]
      have hsub : (∑ v : faceRest a t F, g v.1) = ∑ v ∈ faceRest a t F, g v :=
        Finset.sum_coe_sort (faceRest a t F) g
      rw [hsum, hsub, Cslib.BitString.add_cancel_right, ← hx]
    · rfl
  right_inv p := by
    rcases p with ⟨h, s⟩
    apply Prod.ext
    · funext F v
      have hv_mem : v.1 ∈ F.1 := Finset.mem_of_mem_erase v.2
      have hv_ne : v.1 ≠ faceRep a t F := (Finset.mem_erase.mp v.2).1
      have hF_eq : (⟨quadFace a t v.1, Finset.mem_image_of_mem _ (Finset.mem_univ v.1)⟩ :
          quadFaces a t) = F := by
        apply Subtype.ext
        have hFmem := F.2
        simp only [quadFaces, Finset.mem_image, Finset.mem_univ, true_and] at hFmem
        rcases hFmem with ⟨y, hy⟩
        rw [← hy] at hv_mem ⊢
        exact quadFace_eq_of_mem hv_mem
      dsimp only
      have hv_ne' :
          v.1 ≠ faceRep a t ⟨quadFace a t v.1,
            Finset.mem_image_of_mem _ (Finset.mem_univ v.1)⟩ := by
        rw [hF_eq]; exact hv_ne
      rw [dite_eq_right hv_ne']
      exact faceRest_eval_congr h hF_eq v.1 _ v.2
    · funext F
      dsimp only [faceSum]
      rw [← Finset.add_sum_erase F.1 _ (faceRep_mem a t F)]
      have hF_rep :
          (⟨quadFace a t (faceRep a t F),
            Finset.mem_image_of_mem _ (Finset.mem_univ (faceRep a t F))⟩ :
            quadFaces a t) = F := by
        apply Subtype.ext
        have hFmem := F.2
        simp only [quadFaces, Finset.mem_image, Finset.mem_univ, true_and] at hFmem
        rcases hFmem with ⟨y, hy⟩
        have hrm : faceRep a t F ∈ F.1 := faceRep_mem a t F
        rw [← hy] at hrm ⊢
        exact quadFace_eq_of_mem hrm
      have hrep_val :
          (if hx : faceRep a t F = faceRep a t
              ⟨quadFace a t (faceRep a t F),
                Finset.mem_image_of_mem _ (Finset.mem_univ (faceRep a t F))⟩ then
            s ⟨quadFace a t (faceRep a t F),
              Finset.mem_image_of_mem _ (Finset.mem_univ (faceRep a t F))⟩ +
              ∑ v : faceRest a t ⟨quadFace a t (faceRep a t F),
                Finset.mem_image_of_mem _ (Finset.mem_univ (faceRep a t F))⟩,
                h _ v
          else
            h ⟨quadFace a t (faceRep a t F),
                Finset.mem_image_of_mem _ (Finset.mem_univ (faceRep a t F))⟩
              ⟨faceRep a t F,
                Finset.mem_erase.mpr ⟨hx, mem_quadFace_self a t (faceRep a t F)⟩⟩) =
          s F + ∑ v : faceRest a t F, h F v := by
        have hcond : faceRep a t F = faceRep a t
            ⟨quadFace a t (faceRep a t F),
              Finset.mem_image_of_mem _ (Finset.mem_univ (faceRep a t F))⟩ := by
          rw [hF_rep]
        rw [dite_eq_left hcond]
        exact faceSum_rep_congr h s hF_rep
      have hrest_sum :
          (∑ x ∈ F.1.erase (faceRep a t F),
            if hx : x = faceRep a t ⟨quadFace a t x,
                Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ then
              s ⟨quadFace a t x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ +
                ∑ v : faceRest a t ⟨quadFace a t x,
                  Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, h _ v
            else h ⟨quadFace a t x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
              ⟨x, Finset.mem_erase.mpr ⟨hx, mem_quadFace_self a t x⟩⟩) =
          ∑ v : faceRest a t F, h F v := by
        change (∑ x ∈ faceRest a t F, _) = _
        rw [← Finset.sum_coe_sort (faceRest a t F)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hv_mem : v.1 ∈ F.1 := Finset.mem_of_mem_erase v.2
        have hv_ne : v.1 ≠ faceRep a t F := (Finset.mem_erase.mp v.2).1
        have hFv : (⟨quadFace a t v.1, Finset.mem_image_of_mem _ (Finset.mem_univ v.1)⟩ :
            quadFaces a t) = F := by
          apply Subtype.ext
          have hFmem := F.2
          simp only [quadFaces, Finset.mem_image, Finset.mem_univ, true_and] at hFmem
          rcases hFmem with ⟨y, hy⟩
          rw [← hy] at hv_mem ⊢
          exact quadFace_eq_of_mem hv_mem
        have hv_ne' :
            v.1 ≠ faceRep a t ⟨quadFace a t v.1,
              Finset.mem_image_of_mem _ (Finset.mem_univ v.1)⟩ := by
          rw [hFv]; exact hv_ne
        rw [dite_eq_right hv_ne']
        exact faceRest_eval_congr h hFv v.1 _ v.2
      change _ + _ = s F
      rw [hrep_val, hrest_sum, Cslib.BitString.add_cancel_right]

/-- Under a uniformly random `g : BitString n → BitString n`, the distribution of
`diffCardinality g a t` equals the distribution of `#{F : quadFaces a t | s F = 0}` under a
uniformly random assignment `s : quadFaces a t → BitString n`. -/
private theorem map_diffCardinality_eq_map_zeros {n : ℕ} (a t : BitString n) :
    (PMF.uniformOfFintype (BitString n → BitString n)).map (fun g ↦ diffCardinality g a t) =
      (PMF.uniformOfFintype (quadFaces a t → BitString n)).map
        (fun s ↦ (univ.filter fun F : quadFaces a t ↦ s F = 0).card) := by
  have hcomp :
      (fun g : BitString n → BitString n ↦ diffCardinality g a t) =
        (fun s : quadFaces a t → BitString n ↦ (univ.filter fun F ↦ s F = 0).card) ∘
          Prod.snd ∘ (equivFaceRestAndSum a t) := by
    funext g
    simp only [Function.comp_apply, diffCardinality, equivFaceRestAndSum]
    change ((quadFaces a t).filter fun F ↦ faceSum g F = 0).card =
      (univ.filter fun F : quadFaces a t ↦ faceSum g F.1 = 0).card
    refine Finset.card_bij (fun F hF ↦ ⟨F, (Finset.mem_filter.mp hF).1⟩) ?_ ?_ ?_
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
      exact hF.2
    · intro F₁ _ F₂ _ h
      exact congrArg Subtype.val h
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
      exact ⟨F.1, Finset.mem_filter.mpr ⟨F.2, hF⟩, Subtype.ext rfl⟩
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  congr 1
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id _

/-- Counting functions `s : ι → BitString n` whose zero-set is a fixed subset `S : Finset ι`. -/
private theorem card_zeroSet_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (S : Finset ι) :
    #(univ.filter fun s : ι → BitString n ↦ univ.filter (fun x ↦ s x = 0) = S) =
      (2 ^ n - 1) ^ (Fintype.card ι - S.card) := by
  let e : {s : ι → BitString n // univ.filter (fun x ↦ s x = 0) = S} ≃
      ({x : ι // x ∉ S} → {y : BitString n // y ≠ 0}) :=
    { toFun := fun s x ↦ ⟨s.1 x.1, by
        intro h0
        have hxS : x.1 ∈ univ.filter (fun z ↦ s.1 z = 0) := by simp [h0]
        rw [s.2] at hxS
        exact x.2 hxS⟩
      invFun := fun f ↦ ⟨fun x ↦ if hx : x ∈ S then 0 else (f ⟨x, hx⟩).1, by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ S
        · simp [hx]
        · simp [hx, (f ⟨x, hx⟩).2]⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        funext x
        dsimp only
        split_ifs with hx
        · rw [← s.2] at hx
          exact (Finset.mem_filter.mp hx).2.symm
        · rfl
      right_inv := fun f ↦ by
        funext x
        apply Subtype.ext
        dsimp only
        rw [dite_eq_right x.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
  have hdom : Fintype.card {x : ι // x ∉ S} = Fintype.card ι - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hcod : Fintype.card {y : BitString n // y ≠ 0} = 2 ^ n - 1 := by
    rw [Fintype.card_subtype,
      show (univ.filter fun y : BitString n ↦ y ≠ 0) = univ.erase 0 by ext y; simp,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Cslib.BitString.card]
  rw [hdom, hcod]

/-- Counting functions `s : ι → BitString n` that vanish at exactly `i` inputs. -/
private theorem card_zeroCount_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n i : ℕ) :
    #(univ.filter fun s : ι → BitString n ↦ (univ.filter fun x ↦ s x = 0).card = i) =
      (Fintype.card ι).choose i * (2 ^ n - 1) ^ (Fintype.card ι - i) := by
  have hbi :
      (univ.filter fun s : ι → BitString n ↦ (univ.filter fun x ↦ s x = 0).card = i) =
        ((univ : Finset ι).powersetCard i).biUnion
          (fun S ↦ univ.filter fun s : ι → BitString n ↦ univ.filter (fun x ↦ s x = 0) = S) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨univ.filter (fun x ↦ s x = 0), h, rfl⟩
    · rintro ⟨S, hS, rfl⟩; exact hS
  rw [hbi, Finset.card_biUnion]
  · have hsum :
        ∑ S ∈ (univ : Finset ι).powersetCard i,
          #(univ.filter fun s : ι → BitString n ↦ univ.filter (fun x ↦ s x = 0) = S) =
        ∑ _S ∈ (univ : Finset ι).powersetCard i,
          (2 ^ n - 1) ^ (Fintype.card ι - i) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [card_zeroSet_eq, (Finset.mem_powersetCard.mp hS).2]
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
  · intro S₁ _ S₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    exact hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)

/-- **Lemma 4.2 (explicit PMF form)** (`lemma:cardinality_is_stochastic`, `main.tex:422-431`):
for fixed `a ≠ 0`, `t ≠ 0`, `t ≠ a` and a uniformly random `g : {0, 1}^n → {0, 1}^n`,
`Pr[N(g, a, t) = i] = (2⁻ⁿ)^i * (1 - 2⁻ⁿ)^(2^(n - 2) - i) * choose (2^(n - 2)) i` for every `i`. -/
theorem diffCardinality_prob_eq {n : ℕ} {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) (i : ℕ) :
    (((PMF.uniformOfFintype (BitString n → BitString n)).map
        (fun g ↦ diffCardinality g a t)) i).toReal =
      (((2 : ℝ) ^ n)⁻¹) ^ i * (1 - ((2 : ℝ) ^ n)⁻¹) ^ (2 ^ (n - 2) - i) *
        ((2 ^ (n - 2)).choose i : ℝ) := by
  classical
  rw [map_diffCardinality_eq_map_zeros a t,
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilter :
      (univ.filter fun s : quadFaces a t → BitString n ↦
          s ∈ (fun s ↦ (univ.filter fun F : quadFaces a t ↦ s F = 0).card) ⁻¹' {i}) =
        univ.filter fun s : quadFaces a t → BitString n ↦
          (univ.filter fun F : quadFaces a t ↦ s F = 0).card = i := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hfilter, card_zeroCount_eq, Fintype.card_fun, Fintype.card_coe,
    card_quadFaces ha ht hat, Cslib.BitString.card]
  set M := 2 ^ (n - 2)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ge : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
  by_cases hi : i ≤ M
  · have hsplit : ((2 : ℝ) ^ n) ^ M = ((2 : ℝ) ^ n) ^ i * ((2 : ℝ) ^ n) ^ (M - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    have h1sub : (1 - ((2 : ℝ) ^ n)⁻¹) = ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      rw [Nat.cast_sub h2n_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
        div_self hpow_pos.ne', one_div]
    rw [h1sub, inv_pow, div_pow]
    push_cast
    rw [hsplit]
    field_simp [hpow_pos.ne']
  · have hch0 : M.choose i = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)
    simp [hch0]

/-- The probability parameter `p = 2⁻ⁿ` as an element of `unitInterval` `[0, 1]`. -/
noncomputable def invTwoPowUnit (n : ℕ) : I :=
  ⟨((2 : ℝ) ^ n)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ n))⟩

/-- **Lemma 4.2 (Mathlib binomial law form)** (`lemma:cardinality_is_stochastic`,
`main.tex:422-431`): for fixed `a ≠ 0`, `t ≠ 0`, `t ≠ a`, the law of `N(g, a, t)` under a
uniformly random `g : {0, 1}^n → {0, 1}^n` is equal to Mathlib's binomial distribution
`ProbabilityTheory.binomial (2 ^ (n - 2)) (invTwoPowUnit n)`. -/
theorem diffCardinality_law_eq_binomial {n : ℕ} {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) :
    ((PMF.uniformOfFintype (BitString n → BitString n)).map
        (fun g ↦ diffCardinality g a t)).toMeasure =
      ProbabilityTheory.binomial (2 ^ (n - 2)) (invTwoPowUnit n) := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    ProbabilityTheory.binomial_singleton]
  have hprob := diffCardinality_prob_eq ha ht hat i
  have hne : ((PMF.uniformOfFintype (BitString n → BitString n)).map
      (fun g ↦ diffCardinality g a t)) i ≠ ⊤ := PMF.apply_ne_top _ i
  rw [← ENNReal.ofReal_toReal hne, hprob]
  congr 1
  simp only [invTwoPowUnit]
  ring

/-! ### Tail Bound and Pseudoperiod Concentration (Lemma 4.1) -/

/-- For a fixed subset `S` of faces, the fraction of assignments `s : ι → BitString n` vanishing on
all of `S` is `(2⁻ⁿ)^(#S)`. -/
private theorem card_vanish_on_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (S : Finset ι) :
    #(univ.filter fun s : ι → BitString n ↦ ∀ x ∈ S, s x = 0) =
      (2 ^ n) ^ (Fintype.card ι - S.card) := by
  let e : {s : ι → BitString n // ∀ x ∈ S, s x = 0} ≃ ({x : ι // x ∉ S} → BitString n) :=
    { toFun := fun s x ↦ s.1 x.1
      invFun := fun f ↦ ⟨fun x ↦ if hx : x ∈ S then 0 else f ⟨x, hx⟩, fun x hx ↦ dite_eq_left hx⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        funext x
        dsimp only
        split_ifs with hx
        · exact (s.2 x hx).symm
        · rfl
      right_inv := fun f ↦ by
        funext x
        dsimp only
        rw [dite_eq_right x.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Cslib.BitString.card,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- Elementary subset-union upper tail bound for `N(g, a, t)`:
for every `k ≥ 1`, `Pr_g[N(g, a, t) ≥ k] ≤ (e / (4 k))^k`. -/
theorem prob_diffCardinality_ge_le {n : ℕ} {a t : BitString n}
    (ha : a ≠ 0) (ht : t ≠ 0) (hat : t ≠ a) {k : ℕ} (hk : 1 ≤ k) :
    ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
        {g | k ≤ diffCardinality g a t}).toReal ≤
      (Real.exp 1 / (4 * (k : ℝ))) ^ k := by
  have hn : 2 ≤ n := two_le_of_distinct_nonzero ha ht hat
  set M := 2 ^ (n - 2)
  -- Transfer the event to `s : quadFaces a t → BitString n` via `map_diffCardinality_eq_map_zeros`.
  have heq_map :
      (PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
          {g | k ≤ diffCardinality g a t} =
        (PMF.uniformOfFintype (quadFaces a t → BitString n)).toOuterMeasure
          {s | k ≤ (univ.filter fun F : quadFaces a t ↦ s F = 0).card} := by
    have h1 :
        (PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
            {g | k ≤ diffCardinality g a t} =
          ((PMF.uniformOfFintype (BitString n → BitString n)).map
            (fun g ↦ diffCardinality g a t)).toOuterMeasure {m | k ≤ m} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    have h2 :
        (PMF.uniformOfFintype (quadFaces a t → BitString n)).toOuterMeasure
            {s | k ≤ (univ.filter fun F : quadFaces a t ↦ s F = 0).card} =
          ((PMF.uniformOfFintype (quadFaces a t → BitString n)).map
            (fun s ↦ (univ.filter fun F : quadFaces a t ↦ s F = 0).card)).toOuterMeasure
            {m | k ≤ m} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [h1, h2, map_diffCardinality_eq_map_zeros a t]
  rw [heq_map, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  -- Cover `{s | k ≤ #{F | s F = 0}}` by subsets `S` of size `k`.
  have hsub :
      (univ.filter fun s : quadFaces a t → BitString n ↦
          s ∈ {s | k ≤ (univ.filter fun F : quadFaces a t ↦ s F = 0).card}) ⊆
        ((univ : Finset (quadFaces a t)).powersetCard k).biUnion
          (fun S ↦ univ.filter fun s : quadFaces a t → BitString n ↦ ∀ F ∈ S, s F = 0) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hs
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, fun F hFS ↦ (Finset.mem_filter.mp (hSsub hFS)).2⟩⟩
  have hcard_le :
      #(univ.filter fun s : quadFaces a t → BitString n ↦
          s ∈ {s | k ≤ (univ.filter fun F : quadFaces a t ↦ s F = 0).card}) ≤
        M.choose k * (2 ^ n) ^ (M - k) := by
    calc _ ≤ #(((univ : Finset (quadFaces a t)).powersetCard k).biUnion
            (fun S ↦ univ.filter fun s : quadFaces a t → BitString n ↦ ∀ F ∈ S, s F = 0)) :=
          Finset.card_le_card hsub
      _ ≤ ∑ S ∈ (univ : Finset (quadFaces a t)).powersetCard k,
            #(univ.filter fun s : quadFaces a t → BitString n ↦ ∀ F ∈ S, s F = 0) :=
          Finset.card_biUnion_le
      _ = ∑ _S ∈ (univ : Finset (quadFaces a t)).powersetCard k,
            (2 ^ n) ^ (M - k) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [card_vanish_on_subset, Fintype.card_coe, card_quadFaces ha ht hat,
            (Finset.mem_powersetCard.mp hS).2]
      _ = M.choose k * (2 ^ n) ^ (M - k) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_coe, card_quadFaces ha ht hat]
  -- If `M < k`, the LHS is `0` and RHS is nonnegative; otherwise divide cleanly by `(2^n)^M`.
  by_cases hkM : k ≤ M
  · have hcomb :
        (#(univ.filter fun s : quadFaces a t → BitString n ↦
            s ∈ {s | k ≤ (univ.filter fun F : quadFaces a t ↦ s F = 0).card}) : ℝ) /
          (Fintype.card (quadFaces a t → BitString n) : ℝ) ≤
        (M.choose k : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ k := by
      have htot : (Fintype.card (quadFaces a t → BitString n) : ℝ) = ((2 : ℝ) ^ n) ^ M := by
        rw [Fintype.card_fun, Fintype.card_coe, card_quadFaces ha ht hat, Cslib.BitString.card]
        push_cast; rfl
      rw [htot]
      have hsplit : ((2 : ℝ) ^ n) ^ M = ((2 : ℝ) ^ n) ^ k * ((2 : ℝ) ^ n) ^ (M - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkM]
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ M := by positivity
      calc _ ≤ ((M.choose k * (2 ^ n) ^ (M - k) : ℕ) : ℝ) / ((2 : ℝ) ^ n) ^ M :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hpos.le
        _ = (M.choose k : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ k := by
            push_cast
            rw [hsplit, inv_pow]
            field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
    have hMdiv : (M : ℝ) / (2 : ℝ) ^ n = (4 : ℝ)⁻¹ := by
      have h2 : (2 : ℝ) ^ n = (M : ℝ) * 4 := by
        have hnat : 2 ^ n = M * 4 := by
          have : n = (n - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          norm_num [M]
        exact_mod_cast hnat
      rw [h2]
      field_simp [show (M : ℝ) ≠ 0 by positivity]
    have hchoose : (M.choose k : ℝ) ≤ (M : ℝ) ^ k / (k.factorial : ℝ) := by
      simpa using (Nat.choose_le_pow_div k M (α := ℝ))
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_bound : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hk_pos.le (k + 1)
      have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
      exact le_trans (Finset.single_le_sum
        (fun i _ ↦ div_nonneg (pow_nonneg hk_pos.le i) (Nat.cast_nonneg _)) hmem) hsum
    have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    calc _ ≤ (M.choose k : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ k := hcomb
      _ ≤ ((M : ℝ) ^ k / (k.factorial : ℝ)) * (((2 : ℝ) ^ n)⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = ((M : ℝ) / (2 : ℝ) ^ n) ^ k / (k.factorial : ℝ) := by
          rw [div_pow, inv_pow]; ring
      _ = (4 : ℝ)⁻¹ ^ k / (k.factorial : ℝ) := by rw [hMdiv]
      _ = (1 / (4 * (k : ℝ))) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
          rw [one_div, mul_inv, mul_pow, mul_div_assoc', mul_assoc ((4 : ℝ)⁻¹ ^ k),
            ← mul_pow, inv_mul_cancel₀ hk_pos.ne', one_pow, mul_one]
      _ ≤ (1 / (4 * (k : ℝ))) ^ k * Real.exp (k : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = (Real.exp 1 / (4 * (k : ℝ))) ^ k := by
          rw [hexp_pow, ← mul_pow, one_div_mul_eq_div]
  · have hch0 : M.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkM)
    rw [hch0, zero_mul] at hcard_le
    have hzero : #(univ.filter fun s : quadFaces a t → BitString n ↦
        s ∈ {s | k ≤ (univ.filter fun F : quadFaces a t ↦ s F = 0).card}) = 0 :=
      Nat.eq_zero_of_le_zero hcard_le
    rw [hzero, Nat.cast_zero, zero_div]
    positivity

/-- The explicit threshold `k(n) = ⌈8 n / log n⌉` used in the union bound of Lemma 4.1. -/
private noncomputable def pseudoperiodThreshold (n : ℕ) : ℕ :=
  Nat.ceil (8 * (n : ℝ) / Real.log n)

/-- Analytic core of Lemma 4.1: for every `n ≥ 2`, with `k = ⌈8 n / log n⌉`,
`(e / (4 k))^k ≤ 2^(-4 n)`. -/
private theorem threshold_tail_le {n : ℕ} (hn : 2 ≤ n) :
    let k := pseudoperiodThreshold n
    (Real.exp 1 / (4 * (k : ℝ))) ^ k ≤ ((2 : ℝ) ^ (4 * n))⁻¹ := by
  intro k
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hk_ge : 8 * (n : ℝ) / Real.log (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
  -- `log n = 2 * log (√n) ≤ 2 * (√n - 1) ≤ 2 * √n`.
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_le_two_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt hn_pos.le] at h1
    linarith
  -- `4 k / e ≥ (16 / e) √n ≥ √n`.
  have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hbase_ge : Real.sqrt (n : ℝ) ≤ 4 * (k : ℝ) / Real.exp 1 := by
    have h1 : 32 * (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) ≤ 4 * (k : ℝ) / Real.exp 1 := by
      have hmul : 32 * (n : ℝ) / Real.log (n : ℝ) ≤ 4 * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hk_ge (by norm_num : (0 : ℝ) ≤ 4)
        linarith [show (4 : ℝ) * (8 * (n : ℝ) / Real.log (n : ℝ)) =
          32 * (n : ℝ) / Real.log (n : ℝ) by ring]
      rw [div_le_div_iff₀ (mul_pos he_pos hlog_pos) he_pos]
      have hmul' := (div_le_iff₀ hlog_pos).mp hmul
      nlinarith
    have h2 : Real.sqrt (n : ℝ) ≤ 32 * (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (mul_pos he_pos hlog_pos)]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc Real.sqrt (n : ℝ) * (Real.exp 1 * Real.log (n : ℝ))
          ≤ Real.sqrt (n : ℝ) * (3 * (2 * Real.sqrt (n : ℝ))) := by
            gcongr
        _ = 6 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 6 * (n : ℝ) := by rw [hsq]
        _ ≤ 32 * (n : ℝ) := by linarith
    exact le_trans h2 h1
  -- Take logs and multiply by `k ≥ 8 n / log n`.
  have hlog_base : Real.log (n : ℝ) / 2 ≤ Real.log (4 * (k : ℝ) / Real.exp 1) := by
    rw [← Real.log_sqrt hn_pos.le]
    exact Real.log_le_log hsqrt_pos hbase_ge
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hprod_ge : (4 * n : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log (4 * (k : ℝ) / Real.exp 1) := by
    calc (4 * n : ℝ) * Real.log 2
        ≤ (4 * n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      _ = (8 * (n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / 2) := by
          field_simp [hlog_pos.ne']
          ring
      _ ≤ (k : ℝ) * Real.log (4 * (k : ℝ) / Real.exp 1) := by
          exact mul_le_mul hk_ge hlog_base (by positivity) hk_pos.le
  -- Exponentiate and invert.
  have hpow_ge : (2 : ℝ) ^ (4 * n) ≤ (4 * (k : ℝ) / Real.exp 1) ^ k := by
    have h2 : (2 : ℝ) ^ (4 * n) = Real.exp ((4 * n : ℝ) * Real.log 2) := by
      have hcast : (4 * n : ℝ) * Real.log 2 = ((4 * n : ℕ) : ℝ) * Real.log 2 := by push_cast; rfl
      rw [hcast, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hr : (4 * (k : ℝ) / Real.exp 1) ^ k =
        Real.exp ((k : ℝ) * Real.log (4 * (k : ℝ) / Real.exp 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [h2, hr]
    exact Real.exp_le_exp.mpr hprod_ge
  have hinv : ((4 * (k : ℝ) / Real.exp 1) ^ k)⁻¹ ≤ ((2 : ℝ) ^ (4 * n))⁻¹ :=
    inv_anti₀ (by positivity) hpow_ge
  rw [← inv_pow, inv_div] at hinv
  exact hinv

/-- The set of "good" base functions `g : {0, 1}^n → {0, 1}^n` for which every nonzero period
`a ∈ {0, 1}^n \ {0}` has pseudoperiod factor at most `32 n / (2^n log n)`. -/
def goodPASBase (n : ℕ) : Set (BitString n → BitString n) :=
  {g | ∀ a : BitString n, a ≠ 0 →
    pseudoperiodFactor (pasFun g a) a ≤ 32 * (n : ℝ) / ((2 : ℝ) ^ n * Real.log n)}

/-- Concrete concentration bound: for every `n ≥ 2`, a uniformly random `g : {0, 1}^n → {0, 1}^n`
belongs to `goodPASBase n` with probability at least `1 - 2^(-2 n)`. -/
theorem prob_goodPASBase_ge {n : ℕ} (hn : 2 ≤ n) :
    1 - ((2 : ℝ) ^ (2 * n))⁻¹ ≤
      ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
        (goodPASBase n)).toReal := by
  classical
  set μ := PMF.uniformOfFintype (BitString n → BitString n)
  set k := pseudoperiodThreshold n
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hk_ge1 : 1 ≤ k := by
    have hpos : (0 : ℝ) < 8 * (n : ℝ) / Real.log (n : ℝ) := by positivity
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hpos))
  -- Define the finite index set of valid pairs `(a, t)` with `a ≠ 0`, `t ≠ 0`, `t ≠ a`.
  let P : Finset (BitString n × BitString n) :=
    univ.filter fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1
  let badFin : Finset (BitString n → BitString n) :=
    P.biUnion fun p ↦ univ.filter fun g ↦ k ≤ diffCardinality g p.1 p.2
  -- Any `g ∉ badFin` lies in `goodPASBase n`.
  have hgood_sub : (univ.filter fun g ↦ g ∉ badFin) ⊆ univ.filter (· ∈ goodPASBase n) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    intro a ha
    rw [pseudoperiodFactor_le_iff _ _ (by positivity)]
    intro t ht0 hta
    have hpP : (a, t) ∈ P := by simp [P, ha, ht0, hta]
    have hlt_k : diffCardinality g a t < k := by
      by_contra hge
      exact hg (Finset.mem_biUnion.mpr
        ⟨(a, t), hpP, Finset.mem_filter.mpr ⟨Finset.mem_univ g, Nat.le_of_not_lt hge⟩⟩)
    have hlt_real : (diffCardinality g a t : ℝ) < 8 * (n : ℝ) / Real.log (n : ℝ) :=
      Nat.lt_ceil.mp hlt_k
    rw [pseudoperiodProb_pasFun_eq g ha ht0 hta]
    calc 4 * (diffCardinality g a t : ℝ) / (2 : ℝ) ^ n
        ≤ 4 * (8 * (n : ℝ) / Real.log (n : ℝ)) / (2 : ℝ) ^ n := by gcongr
      _ = 32 * (n : ℝ) / ((2 : ℝ) ^ n * Real.log (n : ℝ)) := by ring
  -- Union bound on `#badFin / Fintype.card (BitString n → BitString n)`.
  have htot_pos : (0 : ℝ) < (Fintype.card (BitString n → BitString n) : ℝ) := by positivity
  have hbad_le :
      (#badFin : ℝ) / (Fintype.card (BitString n → BitString n) : ℝ) ≤
        ((2 : ℝ) ^ (2 * n))⁻¹ := by
    have hcard_le :
        (#badFin : ℝ) ≤
          ∑ p ∈ P, (#(univ.filter fun g : BitString n → BitString n ↦
            k ≤ diffCardinality g p.1 p.2) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm_le : ∀ p ∈ P,
        (#(univ.filter fun g : BitString n → BitString n ↦
            k ≤ diffCardinality g p.1 p.2) : ℝ) /
          (Fintype.card (BitString n → BitString n) : ℝ) ≤
        ((2 : ℝ) ^ (4 * n))⁻¹ := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hprob := le_trans (prob_diffCardinality_ge_le hp.1 hp.2.1 hp.2.2 hk_ge1)
        (threshold_tail_le hn)
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hprob
      simpa [Set.mem_ofPred_eq] using hprob
    have hPcard : (P.card : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      have hnat : P.card ≤ 2 ^ (2 * n) := by
        calc P.card ≤ Fintype.card (BitString n × BitString n) := Finset.card_le_univ _
          _ = 2 ^ n * 2 ^ n := by rw [Fintype.card_prod, Cslib.BitString.card]
          _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
      exact_mod_cast hnat
    calc (#badFin : ℝ) / (Fintype.card (BitString n → BitString n) : ℝ)
        ≤ (∑ p ∈ P, (#(univ.filter fun g : BitString n → BitString n ↦
            k ≤ diffCardinality g p.1 p.2) : ℝ)) /
            (Fintype.card (BitString n → BitString n) : ℝ) :=
          div_le_div_of_nonneg_right hcard_le htot_pos.le
      _ = ∑ p ∈ P, (#(univ.filter fun g : BitString n → BitString n ↦
            k ≤ diffCardinality g p.1 p.2) : ℝ) /
            (Fintype.card (BitString n → BitString n) : ℝ) := Finset.sum_div ..
      _ ≤ ∑ _p ∈ P, ((2 : ℝ) ^ (4 * n))⁻¹ := Finset.sum_le_sum hterm_le
      _ = (P.card : ℝ) * ((2 : ℝ) ^ (4 * n))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (4 * n))⁻¹ :=
          mul_le_mul_of_nonneg_right hPcard (by positivity)
      _ = ((2 : ℝ) ^ (2 * n))⁻¹ := by
          have h4 : (2 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n) := by
            rw [← pow_add]
            congr 1
            omega
          rw [h4]
          field_simp [show (2 : ℝ) ^ (2 * n) ≠ 0 by positivity]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcompl_card :
      (#(univ.filter fun g ↦ g ∉ badFin) : ℝ) + (#badFin : ℝ) =
        (Fintype.card (BitString n → BitString n) : ℝ) := by
    have hnat := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (BitString n → BitString n))) (fun g ↦ g ∉ badFin)
    have hfilt_in : (univ.filter fun g ↦ ¬g ∉ badFin) = badFin := by
      ext g; simp
    rw [hfilt_in, Finset.card_univ] at hnat
    exact_mod_cast hnat
  have hmono :
      (#(univ.filter fun g ↦ g ∉ badFin) : ℝ) /
        (Fintype.card (BitString n → BitString n) : ℝ) ≤
      (#(univ.filter (· ∈ goodPASBase n)) : ℝ) /
        (Fintype.card (BitString n → BitString n) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hgood_sub) htot_pos.le
  have hcompl_div :
      (#(univ.filter fun g ↦ g ∉ badFin) : ℝ) /
          (Fintype.card (BitString n → BitString n) : ℝ) =
        1 - (#badFin : ℝ) / (Fintype.card (BitString n → BitString n) : ℝ) := by
    field_simp [htot_pos.ne']
    linarith
  linarith

/-- **Lemma 4.1** (`lemma:pseudoperiod_bound`, `main.tex:387-389`): there exists an explicit
universal constant `C > 0` (`C = 32`) such that for every `n ≥ 2`, with probability at least
`1 - 2^(-2n)` (which tends to `1` as `n → ∞`) over a uniformly random `g : {0, 1}^n → {0, 1}^n`,
every nonzero shift `a` satisfies `ε(f_a, a) ≤ C n / (2^n log n)`. -/
theorem pseudoperiod_bound :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, 2 ≤ n →
        1 - ((2 : ℝ) ^ (2 * n))⁻¹ ≤
          ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
            {g | ∀ a : BitString n, a ≠ 0 →
              pseudoperiodFactor (pasFun g a) a ≤
                C * (n : ℝ) / ((2 : ℝ) ^ n * Real.log n)}).toReal) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
            {g | ∀ a : BitString n, a ≠ 0 →
              pseudoperiodFactor (pasFun g a) a ≤
                C * (n : ℝ) / ((2 : ℝ) ^ n * Real.log n)}).toReal)
        Filter.atTop (nhds 1) := by
  refine ⟨32, by norm_num, fun n hn ↦ prob_goodPASBase_ge hn, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ 1 - ((2 : ℝ) ^ (2 * n))⁻¹) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hzero : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (2 * n))⁻¹) Filter.atTop (nhds 0) := by
      have hpow : (fun n : ℕ ↦ ((2 : ℝ) ^ (2 * n))⁻¹) = fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n := by
        funext n
        rw [inv_pow, pow_mul]
        norm_num
      rw [hpow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub hzero
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact prob_goodPASBase_ge hn
  · filter_upwards with n
    classical
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Finset.card_le_univ _)

/-- Probabilistic existence of a good base function `g ∈ goodPASBase n` for every `n ≥ 2`
(`main.tex:470-473`). -/
theorem exists_goodPASBase {n : ℕ} (hn : 2 ≤ n) :
    ∃ g : BitString n → BitString n, g ∈ goodPASBase n := by
  classical
  have hge := prob_goodPASBase_ge hn
  have hpos : 0 < ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
      (goodPASBase n)).toReal := by
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    have hinv : ((2 : ℝ) ^ (2 * n))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    linarith
  by_contra hemp
  push Not at hemp
  have hzero : (goodPASBase n) = ∅ := Set.eq_empty_iff_forall_notMem.mpr hemp
  rw [hzero, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hpos
  simp at hpos

/-- For every `n ≥ 10`, any `g ∈ goodPASBase n` satisfies `ε(f_a, a) ≤ 1 / 2` simultaneously for
all nonzero periods `a ∈ {0, 1}^n \ {0}`. -/
theorem pseudoperiodFactor_le_half_of_goodPASBase {n : ℕ} (hn : 10 ≤ n)
    {g : BitString n → BitString n} (hg : g ∈ goodPASBase n)
    {a : BitString n} (ha : a ≠ 0) :
    pseudoperiodFactor (pasFun g a) a ≤ 1 / 2 := by
  have hle := hg a ha
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    have he2 : Real.exp 2 < 10 := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le he2 hnR))
  have hpow_aux : ∀ m : ℕ, 10 ≤ m → 32 * m ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have hpow_geR : 32 * (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hpow_aux n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  refine le_trans hle ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness for Section 4.1 on `n = 2`, `a = 10`, `t = 01`: there is exactly
`2^(2-2) = 1` quadrilateral face, and the identity function `g(x) = x` satisfies
`quadSum g a t 0 = 0` so `diffCardinality g a t = 1` and `pseudoperiodFactor (pasFun g a) a = 1`. -/
theorem pseudoperiod_nonvacuous_witness :
    let a : BitString 2 := ![true, false]
    let t : BitString 2 := ![false, true]
    a ≠ 0 ∧ t ≠ 0 ∧ t ≠ a ∧
      (quadFaces a t).card = 1 ∧
      diffCardinality (id : BitString 2 → BitString 2) a t = 1 := by
  let a : BitString 2 := ![true, false]
  let t : BitString 2 := ![false, true]
  have ha : a ≠ 0 := fun h ↦ by simpa [a] using congrFun h 0
  have ht : t ≠ 0 := fun h ↦ by simpa [t] using congrFun h 1
  have hat : t ≠ a := fun h ↦ by simpa [a, t] using congrFun h 0
  have hcard : (quadFaces a t).card = 1 := by
    simpa using card_quadFaces ha ht hat
  refine ⟨ha, ht, hat, hcard, ?_⟩
  have hface_zero : faceSum (id : BitString 2 → BitString 2) (quadFace a t 0) = 0 := by
    rw [faceSum_quadFace id ha ht hat 0]
    unfold quadSum
    funext i
    fin_cases i <;> decide
  have hfilt : (quadFaces a t).filter (fun F ↦ faceSum (id : BitString 2 → BitString 2) F = 0) =
      quadFaces a t := by
    rw [Finset.filter_eq_self]
    intro F hF
    have hmem : quadFace a t 0 ∈ quadFaces a t :=
      Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    have hEq : F = quadFace a t 0 := by
      rcases Finset.card_eq_one.mp hcard with ⟨F₀, hF₀⟩
      rw [hF₀, Finset.mem_singleton] at hF hmem
      exact hF.trans hmem.symm
    exact hEq ▸ hface_zero
  unfold diffCardinality
  rw [hfilt, hcard]

end Papers.arxiv_2608_11648
