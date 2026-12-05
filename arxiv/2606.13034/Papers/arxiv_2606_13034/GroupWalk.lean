module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aastha Kataria, Devansh Desai, Ashwini
   Dalvi, Sagar Korde, Abhijeet Pasi, Irfan N A Siddavatam, Sudhir Ranjan Jain, "A Quantum
   Algorithm for Random Number Generation", arXiv:2606.13034, https://arxiv.org/abs/2606.13034.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.Mixing
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Random Walks on Finite Groups and Mixing Times

This module formalizes the finite-group random walk, $k$-fold convolution, total variation
distance, and mixing-time definitions from Section 1.2.1 of Kataria et al.,
"A Quantum Algorithm for Random Number Generation" (`arXiv:2606.13034`, `main.tex:276-299`),
building directly on `Cslib.Probability.MarkovChain` and `Cslib.Probability.PMF`.

## Main definitions

* `Papers.arxiv_2606_13034.groupConv`: convolution $P * Q$ of probability mass functions on a
  group $G$, satisfying $(P * Q)(g) = \sum_{h \in G} P(g h^{-1}) Q(h)$.
* `Papers.arxiv_2606_13034.convPow`: $k$-fold convolution $T^{*k}$ with $T^{*0} = \delta_1$ and
  $T^{*(k+1)} = T^{*k} * T$.
* `Papers.arxiv_2606_13034.groupWalk`: the right-multiplication Markov chain on $G$ with step
  distribution $T$.

## Main results

* `Papers.arxiv_2606_13034.groupConv_apply`: explicit convolution sum formula (`main.tex:283`).
* `Papers.arxiv_2606_13034.groupWalk_pow_one`: $((P_T)^k)(1) = T^{*k}$.
* `Papers.arxiv_2606_13034.groupWalk_isStationary_uniform`: the uniform distribution is
  stationary for every finite-group random walk.
* `Papers.arxiv_2606_13034.groupWalk_distToStationary_eq`: worst-case total variation distance
  from uniform equals the distance starting from the identity.
* `Papers.arxiv_2606_13034.dist_eq_iSup_finset`: total variation distance equals
  $\max_{A \subseteq G} |P(A) - Q(A)|$ (`main.tex:293`).
* `Papers.arxiv_2606_13034.dist_le_of_one_sub_mul_le`: lower-bound criterion for total variation
  distance used in strong uniform time arguments.
-/

public section

open scoped ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2606_13034

open Cslib.Probability Cslib.Probability.PMF

/-- Convolution of two probability mass functions on a group `G`: drawing `u ~ P` and `h ~ Q`
independently and returning `u * h`, matching `(P * Q)(g) = ∑ h, P(g * h⁻¹) * Q(h)`. -/
noncomputable def groupConv {G : Type*} [Mul G] (P Q : PMF G) : PMF G :=
  P.bind fun u => Q.map fun h => u * h

/-- Explicit sum formula for group convolution (`main.tex:283`). -/
theorem groupConv_apply {G : Type*} [Group G] [Fintype G] (P Q : PMF G) (g : G) :
    groupConv P Q g = ∑ h : G, P (g * h⁻¹) * Q h := by
  classical
  simp only [groupConv, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  have hinner : ∀ u : G, ∑ h : G, (if g = u * h then Q h else 0) = Q (u⁻¹ * g) := by
    intro u
    rw [Finset.sum_eq_single (u⁻¹ * g)]
    · simp
    · intro h _ hne
      have hne' : g ≠ u * h := fun heq => hne (by simp [heq])
      simp [hne']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hinner]
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight g)) _ _ fun u => ?_
  simp

/-- Real-valued convolution sum formula. -/
theorem groupConv_apply_toReal {G : Type*} [Group G] [Fintype G] (P Q : PMF G) (g : G) :
    (groupConv P Q g).toReal = ∑ h : G, (P (g * h⁻¹)).toReal * (Q h).toReal := by
  rw [groupConv_apply, ENNReal.toReal_sum]
  · simp [ENNReal.toReal_mul]
  · intro h _
    exact ENNReal.mul_ne_top (P.apply_ne_top _) (Q.apply_ne_top _)

/-- Iterated `k`-fold convolution `T^{*k}` on a group `G`, with `T^{*0} = δ_1` and
`T^{*(k+1)} = T^{*k} * T`. -/
noncomputable def convPow {G : Type*} [Monoid G] (T : PMF G) : ℕ → PMF G
  | 0 => PMF.pure 1
  | k + 1 => groupConv (convPow T k) T

@[simp]
theorem convPow_zero {G : Type*} [Monoid G] (T : PMF G) : convPow T 0 = PMF.pure 1 := by rfl

@[simp]
theorem convPow_succ {G : Type*} [Monoid G] (T : PMF G) (k : ℕ) :
    convPow T (k + 1) = groupConv (convPow T k) T := by rfl

theorem convPow_one {G : Type*} [Monoid G] (T : PMF G) : convPow T 1 = T := by
  rw [convPow_succ, convPow_zero, groupConv, PMF.pure_bind]
  simp only [one_mul]
  exact PMF.map_id T

/-- The right-multiplication random walk on a group `G` with step distribution `T`
(`main.tex:278-281`). -/
noncomputable def groupWalk {G : Type*} [Mul G] (T : PMF G) : MarkovChain G where
  step g := T.map fun h => g * h

@[simp]
theorem groupWalk_apply {G : Type*} [Mul G] (T : PMF G) (g : G) :
    groupWalk T g = T.map fun h => g * h := by rfl

/-- Left-translation equivariance of `groupConv`. -/
theorem map_mul_left_groupConv {G : Type*} [Semigroup G] (g : G) (P Q : PMF G) :
    (groupConv P Q).map (g * ·) = groupConv (P.map (g * ·)) Q := by
  simp [groupConv, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, mul_assoc]

/-- `k` steps of `groupWalk T` starting from `g` equals left-translation of `T^{*k}` by `g`. -/
theorem groupWalk_pow_apply {G : Type*} [Monoid G] (T : PMF G) (k : ℕ) (g : G) :
    ((groupWalk T) ^ k) g = (convPow T k).map (g * ·) := by
  induction k generalizing g with
  | zero =>
    simp [MarkovChain.one_apply]
  | succ k ih =>
    rw [MarkovChain.pow_succ_apply, ih, convPow_succ, map_mul_left_groupConv]
    simp [groupWalk, groupConv, PMF.bind_map]

/-- `k` steps of `groupWalk T` starting from the identity `1` equals `T^{*k}`. -/
@[simp]
theorem groupWalk_pow_one {G : Type*} [Monoid G] (T : PMF G) (k : ℕ) :
    ((groupWalk T) ^ k) 1 = convPow T k := by
  rw [groupWalk_pow_apply]
  simp only [one_mul]
  exact PMF.map_id _

/-- Left multiplication by `g` preserves the uniform distribution on a finite group. -/
theorem uniformOfFintype_map_mul_left {G : Type*} [Group G] [Fintype G] (g : G) :
    (PMF.uniformOfFintype G).map (g * ·) = PMF.uniformOfFintype G := by
  ext x
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (g⁻¹ * x)]
  · simp
  · intro y _ hne
    have hne' : x ≠ g * y := fun heq => hne (by simp [heq])
    simp [hne']
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The uniform distribution on a finite group `G` is stationary for every random walk
`groupWalk T`. -/
theorem groupWalk_isStationary_uniform {G : Type*} [Group G] [Fintype G] (T : PMF G) :
    (groupWalk T).IsStationary (PMF.uniformOfFintype G) := by
  change (PMF.uniformOfFintype G).bind (groupWalk T) = PMF.uniformOfFintype G
  ext x
  rw [PMF.bind_apply, tsum_fintype]
  have hstep : ∀ g : G, groupWalk T g x = T (g⁻¹ * x) := by
    intro g
    rw [groupWalk_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (g⁻¹ * x)]
    · simp
    · intro h _ hne
      have hne' : x ≠ g * h := fun heq => hne (by simp [heq])
      simp [hne']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hstep, PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  have hsum : ∑ g : G, T (g⁻¹ * x) = 1 := by
    have heq := Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x))
      (fun g => T (g⁻¹ * x)) (fun y => T y) (fun _ => rfl)
    rw [heq, ← tsum_fintype (L := SummationFilter.unconditional _), T.tsum_coe]
  rw [hsum, mul_one]

/-- Starting from any element `g : G`, the distance to uniform after `k` steps of `groupWalk T`
equals the distance starting from `1`. -/
theorem groupWalk_dist_uniform {G : Type*} [Group G] [Fintype G] (T : PMF G) (k : ℕ) (g : G) :
    dist (((groupWalk T) ^ k) g) (PMF.uniformOfFintype G) =
      dist (convPow T k) (PMF.uniformOfFintype G) := by
  rw [groupWalk_pow_apply]
  conv_lhs => rw [← uniformOfFintype_map_mul_left g]
  exact dist_map_of_injective _ _ (mul_right_injective g)

/-- Worst-case total variation distance from uniform equals the distance from the identity. -/
theorem groupWalk_distToStationary_eq {G : Type*} [Group G] [Fintype G] (T : PMF G) (k : ℕ) :
    (groupWalk T).distToStationary (PMF.uniformOfFintype G) k =
      dist (convPow T k) (PMF.uniformOfFintype G) := by
  refine le_antisymm ?_ ?_
  · exact (groupWalk T).distToStationary_le _ (fun g => by rw [groupWalk_dist_uniform]) dist_nonneg
  · simpa [groupWalk_pow_one] using
      (groupWalk T).dist_le_distToStationary (PMF.uniformOfFintype G) k 1

/-- Event-difference characterization of total variation distance (`main.tex:293`):
`dist p q = ⨆ A : Finset α, |p(A) - q(A)|`, attained by `{a | q a < p a}`. -/
theorem dist_eq_iSup_finset {α : Type*} [Fintype α] (p q : PMF α) :
    dist p q =
      ⨆ A : Finset α,
        |(p.toOuterMeasure (A : Set α)).toReal - (q.toOuterMeasure (A : Set α)).toReal| := by
  classical
  have hle : ∀ A : Finset α,
      |(p.toOuterMeasure (A : Set α)).toReal - (q.toOuterMeasure (A : Set α)).toReal| ≤
        dist p q :=
    fun A => abs_toOuterMeasure_toReal_sub_le_dist p q (A : Set α)
  refine le_antisymm ?_ (Real.iSup_le hle dist_nonneg)
  let A₀ : Finset α := Finset.univ.filter fun a => (q a).toReal < (p a).toReal
  have hA₀ : (p.toOuterMeasure (A₀ : Set α)).toReal - (q.toOuterMeasure (A₀ : Set α)).toReal =
      dist p q := by
    rw [dist_eq_sum_filter_lt p q, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (q a).toReal < (p a).toReal <;> simp [A₀, ha]
  calc
    dist p q = |(p.toOuterMeasure (A₀ : Set α)).toReal - (q.toOuterMeasure (A₀ : Set α)).toReal| :=
      by rw [hA₀, abs_of_nonneg dist_nonneg]
    _ ≤ ⨆ A : Finset α,
        |(p.toOuterMeasure (A : Set α)).toReal - (q.toOuterMeasure (A : Set α)).toReal| :=
      le_ciSup (f := fun A : Finset α =>
        |(p.toOuterMeasure (A : Set α)).toReal - (q.toOuterMeasure (A : Set α)).toReal|)
        (Finite.bddAbove_range _) A₀

/-- If `p x ≥ (1 - δ) * q x` pointwise for all `x`, then `dist p q ≤ δ`. -/
theorem dist_le_of_one_sub_mul_le {α : Type*} [Fintype α] (p q : PMF α) {δ : ℝ}
    (h : ∀ x : α, (1 - δ) * (q x).toReal ≤ (p x).toReal) :
    dist p q ≤ δ := by
  classical
  rw [dist_comm, dist_eq_sum_filter_lt]
  have hsum_q : ∑ x : α, (q x).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← q.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun a _ => q.apply_ne_top a]
  calc
    ∑ x ∈ Finset.univ.filter (fun x => (p x).toReal < (q x).toReal), ((q x).toReal - (p x).toReal)
        ≤ ∑ x ∈ Finset.univ.filter (fun x => (p x).toReal < (q x).toReal), δ * (q x).toReal := by
      refine Finset.sum_le_sum fun x _ => ?_
      linarith [h x]
    _ ≤ ∑ x : α, δ * (q x).toReal := by
      have hδ : 0 ≤ δ := by
        by_contra hlt
        push Not at hlt
        have hsum_p : ∑ x : α, (p x).toReal = 1 := by
          rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
            ENNReal.toReal_sum fun a _ => p.apply_ne_top a]
        have h1 : (1 - δ) * (∑ x : α, (q x).toReal) ≤ ∑ x : α, (p x).toReal := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun x _ => h x
        rw [hsum_q, hsum_p] at h1
        linarith
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => mul_nonneg hδ ENNReal.toReal_nonneg
    _ = δ := by rw [← Finset.mul_sum, hsum_q, mul_one]

/-- Non-vacuity witness on the non-abelian finite group `S₃ = Equiv.Perm (Fin 3)`. -/
theorem groupWalk_nonvacuity_S3 :
    let T := PMF.uniformOfFintype (Equiv.Perm (Fin 3))
    (groupWalk T).IsStationary (PMF.uniformOfFintype (Equiv.Perm (Fin 3))) ∧
      (groupWalk T).distToStationary (PMF.uniformOfFintype (Equiv.Perm (Fin 3))) 1 = 0 := by
  refine ⟨groupWalk_isStationary_uniform _, ?_⟩
  rw [groupWalk_distToStationary_eq, convPow_one, dist_self]

end Papers.arxiv_2606_13034
