module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcui Zhao, Lidong Wang, "Shadowing
   property and transitivity of a set-valued map and its inverse limit", arXiv:2607.17325,
   https://arxiv.org/abs/2607.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17325.Defs
public import Papers.arxiv_2607_17325.Examples
public import Mathlib.Topology.UnitInterval

/-!
# Set-Valued Dynamical Systems on the Unit Interval: Source Counterexamples

Compiling counterexamples on the compact unit interval `[0, 1]` equipped with surjective upper
hemicontinuous closed-valued maps demonstrating three sharp limitations in proof steps and auxiliary
claims of `arXiv:2607.17325` under standard Lean axioms:

1. Fixed-start finite chain shadowing fails for general upper hemicontinuous set-valued maps when
   lower hemicontinuity is absent (`errataLemma31Map`, Lemma 3.1 `\label{forth41}`).
2. Uniform metric upper inclusion `G(t) ⊆ B(G(u), δ)` for `dist t u < δ'` with `δ'` independent of
   `u` fails for surjective upper hemicontinuous maps on `[0, 1]` (`exUscMap` and
   `invSetValued exUscMap`, Equation (1) `\label{ex1}` in Proposition 4.3(4)–(5) `\label{prop1}`).
3. Reversing the coordinate-`0` projection of a `δ₁`-chain of the shift on `MahavierLimit F` need
   not yield a `δ`-chain of `F` without lower hemicontinuity (`exUscMap`, proof of Theorem 4.5
   `\label{them5}`).

## Main declarations

- `errataLemma31Map`: upper hemicontinuous surjective map on `[0, 1]` sending `0` to `[0, 1]` and
  `x > 0` to `{x}`, together with `not_fixedStart_finiteChainShadowing_errataLemma31Map`.
- `not_uniform_upper_inclusion_invSetValued_exUscMap`,
  `not_uniform_upper_inclusion_exUscMap`: counterexamples showing that Equation (1)
  fails for surjective upper hemicontinuous maps on `[0, 1]`.
- `not_reversed_mahavierChain_is_deltaChain_exUscMap`: counterexample showing that
  chain reversal in the proof of Theorem 4.5 fails without lower
  hemicontinuity.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2607.17325`):
- Section 3, Lemma 3.1: `errataLemma31Map` and
  `not_fixedStart_finiteChainShadowing_errataLemma31Map`.
- Section 4, Proposition 4.3(4)–(5) (`\label{prop1}`, Equation (1) `\label{ex1}`):
  `not_uniform_upper_inclusion_invSetValued_exUscMap`, `not_uniform_upper_inclusion_exUscMap`.
- Section 4, Theorem 4.5 (`\label{them5}`, proof lines 417–427):
  `not_reversed_mahavierChain_is_deltaChain_exUscMap`.
-/

public section

namespace Papers.arxiv_2607_17325

open Filter Set Topology

/-! ### Auxiliary endpoints and interval helpers -/

section ErrataHelpers

private def errUnitZero : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

private def errUnitOne : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

private lemma err_dist_eq (x y : Set.Icc (0 : ℝ) 1) : dist x y = |x.1 - y.1| :=
  Real.dist_eq x.1 y.1

private lemma err_dist_zero (x : Set.Icc (0 : ℝ) 1) : dist x errUnitZero = x.1 := by
  rw [err_dist_eq, errUnitZero, sub_zero, abs_of_nonneg x.2.1]

private lemma err_dist_one (x : Set.Icc (0 : ℝ) 1) : dist x errUnitOne = 1 - x.1 := by
  rw [err_dist_eq, errUnitOne, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr x.2.2)]

end ErrataHelpers

/-! ### Counterexample to fixed-start finite chain shadowing under upper hemicontinuity -/

section CounterexampleLemma31

/-- Upper hemicontinuous surjective set-valued map on `[0, 1]` sending `0` to `[0, 1]` and
`x > 0` to `{x}`. -/
noncomputable def errataLemma31Map (x : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  if x.1 = 0 then Set.univ else {x}

lemma errataLemma31Map_of_eq_zero {x : Set.Icc (0 : ℝ) 1} (hx : x.1 = 0) :
    errataLemma31Map x = Set.univ :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

lemma errataLemma31Map_of_ne_zero {x : Set.Icc (0 : ℝ) 1} (hx : x.1 ≠ 0) :
    errataLemma31Map x = {x} :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)

/-- `errataLemma31Map` takes nonempty closed values on `[0, 1]`. -/
theorem isNonemptyClosedValued_errataLemma31Map :
    IsNonemptyClosedValued errataLemma31Map := by
  intro x
  by_cases hx : x.1 = 0
  · rw [errataLemma31Map_of_eq_zero hx]
    exact ⟨⟨errUnitZero, mem_univ _⟩, isClosed_univ⟩
  · rw [errataLemma31Map_of_ne_zero hx]
    exact ⟨⟨x, mem_singleton x⟩, isClosed_singleton⟩

/-- The graph of `errataLemma31Map` is closed in `[0, 1] × [0, 1]`. -/
theorem hasClosedGraph_errataLemma31Map : HasClosedGraph errataLemma31Map := by
  rw [hasClosedGraph_iff]
  have heq : {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.2 ∈ errataLemma31Map p.1} =
      {p | p.1.1 = 0} ∪ {p | p.1 = p.2} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_union]
    by_cases hx : x.1 = 0
    · rw [errataLemma31Map_of_eq_zero hx]
      simp [hx]
    · rw [errataLemma31Map_of_ne_zero hx, mem_singleton_iff]
      simp [hx, eq_comm]
  rw [heq]
  exact (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).union
    (isClosed_eq continuous_fst continuous_snd)

/-- `errataLemma31Map` is upper hemicontinuous on `[0, 1]`. -/
theorem upperHemicontinuous_errataLemma31Map : UpperHemicontinuous errataLemma31Map :=
  upperHemicontinuous_of_hasClosedGraph hasClosedGraph_errataLemma31Map

/-- `errataLemma31Map` is surjective onto `[0, 1]`. -/
theorem surjective_errataLemma31Map :
    ∀ y : Set.Icc (0 : ℝ) 1, ∃ x : Set.Icc (0 : ℝ) 1, y ∈ errataLemma31Map x := by
  intro y
  refine ⟨errUnitZero, ?_⟩
  rw [errataLemma31Map_of_eq_zero rfl]
  exact mem_univ y

/-- Fixed-start finite `δ`-chain shadowing fails for `errataLemma31Map`: for `ε = 1 / 2`, `k = 2`,
and every `δ > 0`, the `δ`-chain `(t, 0, 1)` with `0 < t < min (δ / 2) (1 / 4)` has a unique
length-`3` orbit `(t, t, t)` starting at `t`, which lies at distance `1 - t > 3 / 4 > ε` from `1`
at step `2`. -/
theorem not_fixedStart_finiteChainShadowing_errataLemma31Map :
    ¬ (∀ ε > 0, ∀ k ≥ 1, ∃ δ > 0, ∀ x : ℕ → Set.Icc (0 : ℝ) 1,
      IsSetValuedDeltaChain errataLemma31Map δ k x →
        ∃ z : ℕ → Set.Icc (0 : ℝ) 1,
          z 0 = x 0 ∧ IsSetValuedFiniteOrbit errataLemma31Map k z ∧
            ∀ i ≤ k, dist (z i) (x i) < ε) := by
  intro h
  obtain ⟨δ, hδ, hprop⟩ := h (1 / 2) (by norm_num) 2 (by norm_num)
  let s : ℝ := min (δ / 2) (1 / 4)
  have hs : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hs4 : s ≤ 1 / 4 := min_le_right _ _
  let t : Set.Icc (0 : ℝ) 1 := ⟨s, hs.le, by linarith⟩
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun i ↦
    match i with
    | 0 => t
    | 1 => errUnitZero
    | _ => errUnitOne
  have hx_chain : IsSetValuedDeltaChain errataLemma31Map δ 2 x := by
    intro i hi
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · change Metric.infDist errUnitZero (errataLemma31Map t) < δ
      rw [errataLemma31Map_of_ne_zero hs.ne', Metric.infDist_singleton, dist_comm, err_dist_zero]
      exact hsδ
    · change Metric.infDist errUnitOne (errataLemma31Map errUnitZero) < δ
      rw [errataLemma31Map_of_eq_zero rfl, Metric.infDist_zero_of_mem (mem_univ _)]
      exact hδ
  obtain ⟨z, hz0, hz_orb, hz_shad⟩ := hprop x hx_chain
  have hz0_eq : z 0 = t := hz0
  have hz1_eq : z 1 = t := by
    have h1 := hz_orb 0 (by norm_num)
    rw [hz0_eq, errataLemma31Map_of_ne_zero hs.ne', mem_singleton_iff] at h1
    exact h1
  have hz2_eq : z 2 = t := by
    have h2 := hz_orb 1 (by norm_num)
    rw [hz1_eq, errataLemma31Map_of_ne_zero hs.ne', mem_singleton_iff] at h2
    exact h2
  have hbound := hz_shad 2 le_rfl
  change dist (z 2) errUnitOne < 1 / 2 at hbound
  rw [hz2_eq, err_dist_one] at hbound
  change 1 - s < 1 / 2 at hbound
  linarith

end CounterexampleLemma31

/-! ### Counterexamples to uniform metric upper inclusion (Equation (1)) -/

section CounterexampleEquationOne

/-- Counterexample to Equation (1) for `G := invSetValued exUscMap`: taking
`δ = 1 / 2`, for every `δ' > 0` and `0 < t < min (δ' / 2) (1 / 2)`, we have `dist t 0 < δ'` and
`0 ∈ G(t) = {1}`, whereas `Metric.infDist 0 (G 0) = Metric.infDist 0 {1} = 1 > 1 / 2`? Wait:
`G(0) = [0, 1]` and `G(t) = {1}`, so taking `u = t` and `v = 0` gives `dist 0 t < δ'` and
`0 ∈ G(0) = [0, 1]` while `Metric.infDist 0 (G t) = Metric.infDist 0 {1} = 1 ≥ 1 / 2`. -/
theorem not_uniform_upper_inclusion_invSetValued_exUscMap :
    ¬ (∃ δ' > 0, ∀ u t : Set.Icc (0 : ℝ) 1, dist t u < δ' →
      ∀ w ∈ invSetValued exUscMap t, Metric.infDist w (invSetValued exUscMap u) < 1 / 2) := by
  rintro ⟨δ', hδ', hunif⟩
  let s : ℝ := min (δ' / 2) (1 / 2)
  have hs : 0 < s := lt_min (half_pos hδ') (by norm_num)
  have hsδ' : s < δ' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ')
  have hs2 : s ≤ 1 / 2 := min_le_right _ _
  let u : Set.Icc (0 : ℝ) 1 := ⟨s, hs.le, by linarith⟩
  have hdist : dist errUnitZero u < δ' := by
    rw [dist_comm, err_dist_zero]
    exact hsδ'
  have hmem : errUnitZero ∈ invSetValued exUscMap errUnitZero :=
    mem_invSetValued_exUscMap_iff.mpr (Or.inl rfl)
  have hbound := hunif u errUnitZero hdist errUnitZero hmem
  have hGu : invSetValued exUscMap u = {errUnitOne} := by
    ext y
    rw [mem_invSetValued_exUscMap_iff, mem_singleton_iff]
    constructor
    · rintro (hs0 | hy1)
      · change s = 0 at hs0
        linarith
      · exact Subtype.ext hy1
    · rintro rfl
      exact Or.inr rfl
  rw [hGu, Metric.infDist_singleton, err_dist_one] at hbound
  change 1 - (0 : ℝ) < 1 / 2 at hbound
  linarith

/-- Counterexample to Equation (1) for `F := exUscMap`: taking `δ = 1 / 2`, for
every `δ' > 0` and `u = 1 - min (δ' / 2) (1 / 2) < 1`, we have `dist 1 u < δ'` and
`1 ∈ exUscMap 1 = [0, 1]`, whereas `Metric.infDist 1 (exUscMap u) = dist 1 0 = 1 ≥ 1 / 2`. -/
theorem not_uniform_upper_inclusion_exUscMap :
    ¬ (∃ δ' > 0, ∀ u t : Set.Icc (0 : ℝ) 1, dist t u < δ' →
      ∀ w ∈ exUscMap t, Metric.infDist w (exUscMap u) < 1 / 2) := by
  rintro ⟨δ', hδ', hunif⟩
  let s : ℝ := min (δ' / 2) (1 / 2)
  have hs : 0 < s := lt_min (half_pos hδ') (by norm_num)
  have hsδ' : s < δ' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ')
  have hs2 : s ≤ 1 / 2 := min_le_right _ _
  let u : Set.Icc (0 : ℝ) 1 := ⟨1 - s, by linarith, by linarith⟩
  have hu_lt : u.1 < 1 := by
    change 1 - s < 1
    linarith
  have hdist : dist errUnitOne u < δ' := by
    rw [dist_comm, err_dist_one]
    change 1 - (1 - s) < δ'
    linarith
  have hmem : errUnitOne ∈ exUscMap errUnitOne := by
    rw [exUscMap_of_eq_one rfl]
    exact mem_univ _
  have hbound := hunif u errUnitOne hdist errUnitOne hmem
  rw [exUscMap_of_lt hu_lt, Metric.infDist_singleton] at hbound
  have h0eq : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) = errUnitZero := rfl
  rw [h0eq, err_dist_zero] at hbound
  change (1 : ℝ) < 1 / 2 at hbound
  linarith

end CounterexampleEquationOne

/-! ### Counterexample to chain reversal in the proof of Theorem 4.5 -/

section CounterexampleTheorem45Proof

/-- Counterexample to the chain-reversal step in the proof of Theorem 4.5 (`\label{them5}`,
`arxiv.tex` lines 417–427): for `F := exUscMap` and `δ = 1 / 2`, for every `δ₁ > 0` there exists
a `1`-step `δ₁`-chain `(z⁰, z¹)` of `mahavierShift` on `MahavierLimit exUscMap` whose reversed
coordinate-`0` sequence `(z¹₀, z⁰₀)` is not a `(1 / 2)`-chain of `exUscMap`. -/
theorem not_reversed_mahavierChain_is_deltaChain_exUscMap :
    ∀ δ₁ > 0, ∃ z : ℕ → MahavierLimit exUscMap,
      IsSetValuedDeltaChain (fun p ↦ {mahavierShift p}) δ₁ 1 z ∧
        ¬ IsSetValuedDeltaChain exUscMap (1 / 2) 1 (fun j ↦ (z (1 - j)).seq 0) := by
  intro δ₁ hδ₁
  let s : ℝ := min (δ₁ / 2) (1 / 8)
  have hs : 0 < s := lt_min (half_pos hδ₁) (by norm_num)
  have hsδ₁ : s < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hs8 : s ≤ 1 / 8 := min_le_right _ _
  let t : Set.Icc (0 : ℝ) 1 := ⟨1 - s, by linarith, by linarith⟩
  have ht_lt : t.1 < 1 := by
    change 1 - s < 1
    linarith
  let z0 : MahavierLimit exUscMap :=
    { seq := fun _ ↦ errUnitOne
      mem := fun _ ↦ by
        rw [exUscMap_of_eq_one rfl]
        exact mem_univ _ }
  let z1 : MahavierLimit exUscMap :=
    { seq := fun i ↦ if i = 0 then t else errUnitOne
      mem := fun i ↦ by
        have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), exUscMap_of_eq_one rfl]
        exact mem_univ _ }
  let z : ℕ → MahavierLimit exUscMap := fun i ↦ if i = 0 then z0 else z1
  refine ⟨z, fun i hi ↦ ?_, fun hchain ↦ ?_⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    have hz0 : z 0 = z0 := rfl
    have hz1 : z 1 = z1 := rfl
    rw [hz0, hz1, Metric.infDist_singleton, dist_comm]
    have hdist_le : dist (mahavierShift z0) z1 ≤ s := by
      refine ciSup_le fun j ↦ ?_
      cases j with
      | zero =>
        have hseq0 : (mahavierShift z0).seq 0 = errUnitOne := rfl
        have hseq1 : z1.seq 0 = t := rfl
        rw [hseq0, hseq1, Nat.cast_zero, zero_add, div_one, dist_comm, err_dist_one]
        change 1 - (1 - s) ≤ s
        linarith
      | succ j =>
        have hseq0 : (mahavierShift z0).seq (j + 1) = errUnitOne := rfl
        have hseq1 : z1.seq (j + 1) = errUnitOne := by simp [z1]
        rw [hseq0, hseq1, dist_self, zero_div]
        exact hs.le
    exact lt_of_le_of_lt hdist_le hsδ₁
  · have hstep := hchain 0 Nat.zero_lt_one
    have h0 : (fun j ↦ (z (1 - j)).seq 0) 0 = t := rfl
    have h1 : (fun j ↦ (z (1 - j)).seq 0) 1 = errUnitOne := rfl
    rw [h0, h1, exUscMap_of_lt ht_lt, Metric.infDist_singleton] at hstep
    have h0eq : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) = errUnitZero := rfl
    rw [h0eq, err_dist_zero] at hstep
    change (1 : ℝ) < 1 / 2 at hstep
    linarith

end CounterexampleTheorem45Proof

end Papers.arxiv_2607_17325

