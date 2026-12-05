module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26599.MetropolisChain

import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Alternating-Cycle Unwinding on Perfect Matchings

This module formalizes the canonical alternating-cycle unwinding route between pairs of perfect
matchings $(J, F) \in \mathcal{P} \times \mathcal{P}$ in the Jerrum–Sinclair–Vigoda (JSV)
Metropolis chain on `MatchingSpace n` (`arXiv:2608.26599v1`, under standard Lean axioms).

Decomposing $J \oplus F$ via the permutation $\sigma_J^{-1} \circ \sigma_F$ (`diffPerm J F`), we
order active alternating cycles by their minimum left vertex (`orbitMin J F`), splice subsets of
cycles via `hybridPerfect`, and unwind one cycle at a time using `canonicalRoute` to build the
simple JSV transition path `perfectRoute J F` from `MatchingSpace.perfect J` to
`MatchingSpace.perfect F` of length at most $2n$. We establish the pathwise Cauchy–Schwarz
inequality and the deletion, addition, and right-hole-fixing slide transition-load reductions used
in the $O(n^4)$ full relaxation-time bound.

## Main declarations

* `diffPerm`, `orbitMin`, `hybridPerm`, `hybridPerfect`: alternating-cycle permutation, orbit
  minimum on `Fin n`, and cycle-spliced permutations/perfect matchings with multiset weight
  conservation and cycle-orbit invariance.
* `disagreeFinset`, `perfectRoute`, `perfectRoute_head?`, `perfectRoute_getLast?`,
  `perfectRoute_isChain`, `perfectRoute_nodup`, `perfectRoute_length_steps_le`,
  `sq_sub_le_perfectRoute_steps`: canonical cycle-by-cycle JSV transition path between perfect
  matchings and its $2n$ pathwise Cauchy–Schwarz bound.
* `mem_perfectRoute_steps_cases`, `sum_perfectRoute_deletion_le`, `sum_perfectRoute_addition_le`,
  `sum_perfectRoute_slide_le`: transition classification and unnormalized load bounds reducing
  perfect-to-perfect routing congestion to partition functions and single-augmenting-path
  `canonicalRoute` slide loads.

## Source correspondence (`main.tex`, `arXiv:2608.26599v1`)

* Metropolis transitions and canonical augmenting-path routing (,
  , lines 943–961, 1024–1040).
* Full relaxation-time input for hole-weight refinement and permanent FPRAS
  (, , lines 209–217, 340–382,
  1183–1272).

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Equiv
open scoped BigOperators symmDiff

namespace Papers.arxiv_2608_26599

variable {n : ℕ}

/-! ### 1. Alternating-Cycle Permutation, Orbit Minimum, and Cycle Splicing -/

/-- Alternating-cycle permutation $\sigma_J^{-1} \circ \sigma_F$ on `Fin n` associated to a pair
of perfect matchings $(J, F)$. -/
def diffPerm (J F : PerfectMatching n) : Equiv.Perm (Fin n) :=
  (perfectMatchingEquivPerm n F).trans (perfectMatchingEquivPerm n J).symm

theorem diffPerm_def (J F : PerfectMatching n) :
    diffPerm J F = (perfectMatchingEquivPerm n F).trans (perfectMatchingEquivPerm n J).symm := by
  rfl

@[simp] theorem diffPerm_apply (J F : PerfectMatching n) (x : Fin n) :
    diffPerm J F x = (perfectMatchingEquivPerm n J).symm (perfectMatchingEquivPerm n F x) := by
  rfl

@[simp] theorem diffPerm_inv (J F : PerfectMatching n) : (diffPerm J F)⁻¹ = diffPerm F J := by
  ext x; rfl

/-- `x` is fixed by `diffPerm J F` if and only if `J` and `F` assign the same right partner to
`x`. -/
theorem diffPerm_eq_self_iff (J F : PerfectMatching n) (x : Fin n) :
    diffPerm J F x = x ↔ perfectMatchingEquivPerm n J x = perfectMatchingEquivPerm n F x := by
  rw [diffPerm_apply, Equiv.symm_apply_eq, eq_comm]

/-- Minimum left vertex in the `(diffPerm J F)`-cycle orbit containing `x`. -/
def orbitMin (J F : PerfectMatching n) (x : Fin n) : Fin n :=
  let := Classical.decPred ((diffPerm J F).SameCycle x)
  (Finset.univ.filter ((diffPerm J F).SameCycle x)).min'
    ⟨x, mem_filter.mpr ⟨mem_univ x, Equiv.Perm.SameCycle.rfl⟩⟩

theorem orbitMin_def (J F : PerfectMatching n) (x : Fin n) :
    orbitMin J F x =
      (let := Classical.decPred ((diffPerm J F).SameCycle x)
       (Finset.univ.filter ((diffPerm J F).SameCycle x)).min'
         ⟨x, mem_filter.mpr ⟨mem_univ x, Equiv.Perm.SameCycle.rfl⟩⟩) := by
  rfl

/-- Every vertex lies in the same `(diffPerm J F)`-cycle as its `orbitMin`. -/
theorem sameCycle_orbitMin (J F : PerfectMatching n) (x : Fin n) :
    (diffPerm J F).SameCycle x (orbitMin J F x) := by
  rw [orbitMin_def]
  let := Classical.decPred ((diffPerm J F).SameCycle x)
  exact (mem_filter.mp (min'_mem _ ⟨x, mem_filter.mpr ⟨mem_univ x, .rfl⟩⟩)).2

private theorem orbitMin_le_of_sameCycle {J F : PerfectMatching n} {x y : Fin n}
    (h : (diffPerm J F).SameCycle x y) : orbitMin J F x ≤ y := by
  rw [orbitMin_def]
  let := Classical.decPred ((diffPerm J F).SameCycle x)
  exact min'_le _ y (mem_filter.mpr ⟨mem_univ y, h⟩)

/-- The orbit minimum of `x` is at most `x`. -/
theorem orbitMin_le (J F : PerfectMatching n) (x : Fin n) : orbitMin J F x ≤ x :=
  orbitMin_le_of_sameCycle Equiv.Perm.SameCycle.rfl

/-- Vertices in the same `(diffPerm J F)`-cycle share the same `orbitMin`. -/
theorem orbitMin_eq_of_sameCycle {J F : PerfectMatching n} {x y : Fin n}
    (h : (diffPerm J F).SameCycle x y) : orbitMin J F x = orbitMin J F y :=
  le_antisymm
    (orbitMin_le_of_sameCycle (h.trans (sameCycle_orbitMin J F y)))
    (orbitMin_le_of_sameCycle (h.symm.trans (sameCycle_orbitMin J F x)))

@[simp] theorem orbitMin_idem (J F : PerfectMatching n) (x : Fin n) :
    orbitMin J F (orbitMin J F x) = orbitMin J F x :=
  orbitMin_eq_of_sameCycle (sameCycle_orbitMin J F x).symm

/-- Cycle-spliced permutation agreeing with $\sigma_F$ on `p`-orbits of `diffPerm J F` and with
$\sigma_J$ on `¬ p`-orbits. -/
def hybridPerm (J F : PerfectMatching n) (p : Fin n → Prop)
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y)) : Equiv.Perm (Fin n) :=
  let := Classical.decPred p
  Equiv.ofBijective
    (fun x ↦ if p x then perfectMatchingEquivPerm n F x else perfectMatchingEquivPerm n J x)
    (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
      by_cases hx : p x <;> by_cases hy : p y <;> simp only [hx, hy, ↓reduceIte] at hxy
      · exact (perfectMatchingEquivPerm n F).injective hxy
      · exact absurd ((hp x y ⟨1, by simp [diffPerm_apply, hxy]⟩).mp hx) hy
      · exact absurd ((hp y x ⟨1, by simp [diffPerm_apply, hxy.symm]⟩).mp hy) hx
      · exact (perfectMatchingEquivPerm n J).injective hxy)

theorem hybridPerm_def (J F : PerfectMatching n) (p : Fin n → Prop)
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y)) :
    hybridPerm J F p hp =
      (let := Classical.decPred p
       Equiv.ofBijective
         (fun x ↦ if p x then perfectMatchingEquivPerm n F x else perfectMatchingEquivPerm n J x)
         (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
           by_cases hx : p x <;> by_cases hy : p y <;> simp only [hx, hy, ↓reduceIte] at hxy
           · exact (perfectMatchingEquivPerm n F).injective hxy
           · exact absurd ((hp x y ⟨1, by simp [diffPerm_apply, hxy]⟩).mp hx) hy
           · exact absurd ((hp y x ⟨1, by simp [diffPerm_apply, hxy.symm]⟩).mp hy) hx
           · exact (perfectMatchingEquivPerm n J).injective hxy)) := by
  rfl

theorem hybridPerm_apply_of_pos {J F : PerfectMatching n} {p : Fin n → Prop}
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y)) {x : Fin n} (hx : p x) :
    hybridPerm J F p hp x = perfectMatchingEquivPerm n F x := by
  rw [hybridPerm_def]; let := Classical.decPred p; simp [hx]

theorem hybridPerm_apply_of_neg {J F : PerfectMatching n} {p : Fin n → Prop}
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y)) {x : Fin n} (hx : ¬ p x) :
    hybridPerm J F p hp x = perfectMatchingEquivPerm n J x := by
  rw [hybridPerm_def]; let := Classical.decPred p; simp [hx]

/-- Cycle-spliced perfect matching agreeing with `F` on `p`-orbits of `diffPerm J F` and with `J`
outside `p`-orbits. -/
def hybridPerfect (J F : PerfectMatching n) (p : Fin n → Prop)
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y)) : PerfectMatching n :=
  (perfectMatchingEquivPerm n).symm (hybridPerm J F p hp)

theorem hybridPerfect_def (J F : PerfectMatching n) (p : Fin n → Prop)
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y)) :
    hybridPerfect J F p hp = (perfectMatchingEquivPerm n).symm (hybridPerm J F p hp) := by
  rfl

@[simp] theorem perfectMatchingEquivPerm_hybridPerfect (J F : PerfectMatching n) (p : Fin n → Prop)
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y)) :
    perfectMatchingEquivPerm n (hybridPerfect J F p hp) = hybridPerm J F p hp :=
  (perfectMatchingEquivPerm n).apply_symm_apply _

private theorem mem_hybridPerfect_iff {J F : PerfectMatching n} {p : Fin n → Prop}
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y)) (e : Fin n × Fin n) :
    e ∈ (hybridPerfect J F p hp).1 ↔ (p e.1 ∧ e ∈ F.1) ∨ (¬ p e.1 ∧ e ∈ J.1) := by
  rcases e with ⟨x, z⟩
  rw [mem_iff_perfectMatchingEquivPerm_eq, mem_iff_perfectMatchingEquivPerm_eq,
    mem_iff_perfectMatchingEquivPerm_eq, perfectMatchingEquivPerm_hybridPerfect]
  by_cases hx : p x
  · simp [hx, hybridPerm_apply_of_pos hp hx]
  · simp [hx, hybridPerm_apply_of_neg hp hx]

private theorem finset_count_val {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    Multiset.count x s.val = if x ∈ s then 1 else 0 := by
  by_cases hx : x ∈ s
  · simp [hx, Multiset.count_eq_one_of_mem s.nodup hx]
  · simp [hx]

/-- Complementary cycle splices conserve the multiset union of edges of `J` and `F`. -/
theorem hybridPerfect_val_add (J F : PerfectMatching n) (p : Fin n → Prop)
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y))
    (hp_not : ∀ x y, (diffPerm J F).SameCycle x y → (¬ p x ↔ ¬ p y) :=
      fun x y h ↦ not_congr (hp x y h)) :
    (hybridPerfect J F p hp).1.val + (hybridPerfect J F (fun x ↦ ¬ p x) hp_not).1.val =
      J.1.val + F.1.val := by
  classical
  ext e; simp only [Multiset.count_add, finset_count_val, mem_hybridPerfect_iff]
  by_cases hp1 : p e.1 <;> by_cases hJ : e ∈ J.1 <;> by_cases hF : e ∈ F.1 <;> simp [hp1, hJ, hF]

/-- Complementary cycle splices preserve the product of matching weights $\lambda(J)\lambda(F)$. -/
theorem matchingWeight_hybridPerfect_mul (lam : Matrix (Fin n) (Fin n) ℝ)
    (J F : PerfectMatching n) (p : Fin n → Prop)
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y))
    (hp_not : ∀ x y, (diffPerm J F).SameCycle x y → (¬ p x ↔ ¬ p y) :=
      fun x y h ↦ not_congr (hp x y h)) :
    matchingWeight lam (hybridPerfect J F p hp).1 *
        matchingWeight lam (hybridPerfect J F (fun x ↦ ¬ p x) hp_not).1 =
      matchingWeight lam J.1 * matchingWeight lam F.1 :=
  matchingWeight_mul_eq_of_val_add lam (hybridPerfect_val_add J F p hp hp_not)

private theorem diffPerm_hybridPerfect_of_pos {J F : PerfectMatching n} {p : Fin n → Prop}
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y))
    (hp_not : ∀ x y, (diffPerm J F).SameCycle x y → (¬ p x ↔ ¬ p y)) {x : Fin n} (hx : p x) :
    diffPerm (hybridPerfect J F p hp) (hybridPerfect J F (fun y ↦ ¬ p y) hp_not) x =
      (diffPerm J F)⁻¹ x := by
  have hpw : p ((diffPerm J F)⁻¹ x) := (hp x _ ⟨-1, by simp⟩).mp hx
  apply (perfectMatchingEquivPerm n (hybridPerfect J F p hp)).injective
  rw [diffPerm_apply, Equiv.apply_symm_apply, perfectMatchingEquivPerm_hybridPerfect,
    perfectMatchingEquivPerm_hybridPerfect, hybridPerm_apply_of_neg hp_not (not_not.mpr hx),
    hybridPerm_apply_of_pos hp hpw, diffPerm_inv, diffPerm_apply, Equiv.apply_symm_apply]

private theorem diffPerm_hybridPerfect_of_neg {J F : PerfectMatching n} {p : Fin n → Prop}
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y))
    (hp_not : ∀ x y, (diffPerm J F).SameCycle x y → (¬ p x ↔ ¬ p y)) {x : Fin n} (hx : ¬ p x) :
    diffPerm (hybridPerfect J F p hp) (hybridPerfect J F (fun y ↦ ¬ p y) hp_not) x =
      diffPerm J F x := by
  have hpw : ¬ p (diffPerm J F x) := fun h ↦ hx ((hp x _ ⟨1, by simp⟩).mpr h)
  apply (perfectMatchingEquivPerm n (hybridPerfect J F p hp)).injective
  rw [diffPerm_apply, Equiv.apply_symm_apply, perfectMatchingEquivPerm_hybridPerfect,
    perfectMatchingEquivPerm_hybridPerfect, hybridPerm_apply_of_pos hp_not hx,
    hybridPerm_apply_of_neg hp hpw, diffPerm_apply, Equiv.apply_symm_apply]

private theorem pow_diffPerm_hybridPerfect_of_pos {J F : PerfectMatching n} {p : Fin n → Prop}
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y))
    (hp_not : ∀ x y, (diffPerm J F).SameCycle x y → (¬ p x ↔ ¬ p y)) {x : Fin n} (hx : p x) :
    ∀ m : ℕ,
      ((diffPerm (hybridPerfect J F p hp) (hybridPerfect J F (fun y ↦ ¬ p y) hp_not)) ^ m) x =
        ((diffPerm J F)⁻¹ ^ m) x
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_diffPerm_hybridPerfect_of_pos hp hp_not hx m]
    have hsc : (diffPerm J F).SameCycle x (((diffPerm J F)⁻¹ ^ m) x) :=
      Equiv.Perm.sameCycle_inv.mp (Equiv.Perm.sameCycle_pow_right.mpr .rfl)
    rw [diffPerm_hybridPerfect_of_pos hp hp_not ((hp x _ hsc).mp hx), ← Equiv.Perm.mul_apply,
      ← pow_succ']

private theorem pow_diffPerm_hybridPerfect_of_neg {J F : PerfectMatching n} {p : Fin n → Prop}
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y))
    (hp_not : ∀ x y, (diffPerm J F).SameCycle x y → (¬ p x ↔ ¬ p y)) {x : Fin n} (hx : ¬ p x) :
    ∀ m : ℕ,
      ((diffPerm (hybridPerfect J F p hp) (hybridPerfect J F (fun y ↦ ¬ p y) hp_not)) ^ m) x =
        ((diffPerm J F) ^ m) x
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_diffPerm_hybridPerfect_of_neg hp hp_not hx m]
    have hsc : (diffPerm J F).SameCycle x (((diffPerm J F) ^ m) x) :=
      Equiv.Perm.sameCycle_pow_right.mpr .rfl
    rw [diffPerm_hybridPerfect_of_neg hp hp_not (fun h ↦ hx ((hp x _ hsc).mpr h)),
      ← Equiv.Perm.mul_apply, ← pow_succ']

private theorem sameCycle_iff_exists_nat_pow (g : Equiv.Perm (Fin n)) (x y : Fin n) :
    g.SameCycle x y ↔ ∃ m : ℕ, (g ^ m) x = y :=
  ⟨fun h ↦ h.exists_nat_pow_eq, fun ⟨m, hm⟩ ↦ ⟨m, by simpa using hm⟩⟩

/-- Complementary cycle splices preserve the cycle-equivalence relation of `diffPerm`. -/
theorem sameCycle_diffPerm_hybridPerfect_iff (J F : PerfectMatching n) (p : Fin n → Prop)
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y))
    (hp_not : ∀ x y, (diffPerm J F).SameCycle x y → (¬ p x ↔ ¬ p y) :=
      fun x y h ↦ not_congr (hp x y h)) (x y : Fin n) :
    (diffPerm (hybridPerfect J F p hp) (hybridPerfect J F (fun z ↦ ¬ p z) hp_not)).SameCycle x y ↔
      (diffPerm J F).SameCycle x y := by
  by_cases hx : p x
  · rw [← Equiv.Perm.sameCycle_inv (f := diffPerm J F), sameCycle_iff_exists_nat_pow,
      sameCycle_iff_exists_nat_pow]
    exact exists_congr fun m ↦ by rw [pow_diffPerm_hybridPerfect_of_pos hp hp_not hx m]
  · rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    exact exists_congr fun m ↦ by rw [pow_diffPerm_hybridPerfect_of_neg hp hp_not hx m]

/-- Complementary cycle splices preserve `orbitMin` pointwise. -/
theorem orbitMin_hybridPerfect (J F : PerfectMatching n) (p : Fin n → Prop)
    (hp : ∀ x y, (diffPerm J F).SameCycle x y → (p x ↔ p y))
    (hp_not : ∀ x y, (diffPerm J F).SameCycle x y → (¬ p x ↔ ¬ p y) :=
      fun x y h ↦ not_congr (hp x y h)) :
    orbitMin (hybridPerfect J F p hp) (hybridPerfect J F (fun z ↦ ¬ p z) hp_not) =
      orbitMin J F := by
  ext1 x; refine le_antisymm ?_ ?_
  · exact orbitMin_le_of_sameCycle
      ((sameCycle_diffPerm_hybridPerfect_iff J F p hp hp_not x _).mpr (sameCycle_orbitMin J F x))
  · exact orbitMin_le_of_sameCycle
      ((sameCycle_diffPerm_hybridPerfect_iff J F p hp hp_not x _).mp (sameCycle_orbitMin _ _ x))

private def orbitSlice (q : Fin n → Prop) (J F : PerfectMatching n) : PerfectMatching n :=
  hybridPerfect J F (fun x ↦ q (orbitMin J F x))
    (fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy])

private theorem orbitSlice_apply_of_pos {q : Fin n → Prop} {J F : PerfectMatching n} {x : Fin n}
    (hx : q (orbitMin J F x)) :
    perfectMatchingEquivPerm n (orbitSlice q J F) x = perfectMatchingEquivPerm n F x := by
  have hp : ∀ a b, (diffPerm J F).SameCycle a b →
      (q (orbitMin J F a) ↔ q (orbitMin J F b)) :=
    fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy]
  change perfectMatchingEquivPerm n (hybridPerfect J F (fun a ↦ q (orbitMin J F a)) hp) x = _
  rw [perfectMatchingEquivPerm_hybridPerfect, hybridPerm_apply_of_pos hp hx]

private theorem orbitSlice_apply_of_neg {q : Fin n → Prop} {J F : PerfectMatching n} {x : Fin n}
    (hx : ¬ q (orbitMin J F x)) :
    perfectMatchingEquivPerm n (orbitSlice q J F) x = perfectMatchingEquivPerm n J x := by
  have hp : ∀ a b, (diffPerm J F).SameCycle a b →
      (q (orbitMin J F a) ↔ q (orbitMin J F b)) :=
    fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy]
  change perfectMatchingEquivPerm n (hybridPerfect J F (fun a ↦ q (orbitMin J F a)) hp) x = _
  rw [perfectMatchingEquivPerm_hybridPerfect, hybridPerm_apply_of_neg hp hx]

private theorem matchingWeight_orbitSlice_mul (lam : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → Prop) (J F : PerfectMatching n) :
    matchingWeight lam (orbitSlice q J F).1 *
        matchingWeight lam (orbitSlice (fun m ↦ ¬ q m) J F).1 =
      matchingWeight lam J.1 * matchingWeight lam F.1 :=
  matchingWeight_hybridPerfect_mul lam J F (fun x ↦ q (orbitMin J F x))
    (fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy])
    (fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy])

private theorem orbitSlice_inj {q₁ q₂ : Fin n → Prop} {J₁ F₁ J₂ F₂ : PerfectMatching n}
    (hq : q₁ = q₂)
    (hpos : orbitSlice q₁ J₁ F₁ = orbitSlice q₂ J₂ F₂)
    (hneg : orbitSlice (fun m ↦ ¬ q₁ m) J₁ F₁ = orbitSlice (fun m ↦ ¬ q₂ m) J₂ F₂) :
    J₁ = J₂ ∧ F₁ = F₂ := by
  subst hq
  have horb_eq : orbitMin J₁ F₁ = orbitMin J₂ F₂ := by
    have h₁ := orbitMin_hybridPerfect J₁ F₁ (fun x ↦ q₁ (orbitMin J₁ F₁ x))
      (fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy])
      (fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy])
    have h₂ := orbitMin_hybridPerfect J₂ F₂ (fun x ↦ q₁ (orbitMin J₂ F₂ x))
      (fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy])
      (fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy])
    exact h₁.symm.trans ((congrArg₂ orbitMin hpos hneg).trans h₂)
  refine ⟨(perfectMatchingEquivPerm n).injective (Equiv.ext fun x ↦ ?_),
    (perfectMatchingEquivPerm n).injective (Equiv.ext fun x ↦ ?_)⟩
  · by_cases hx : q₁ (orbitMin J₂ F₂ x)
    · have hx₁ : q₁ (orbitMin J₁ F₁ x) := horb_eq ▸ hx
      have heq := congrArg (fun M ↦ perfectMatchingEquivPerm n M x) hneg
      rwa [orbitSlice_apply_of_neg (not_not.mpr hx₁),
        orbitSlice_apply_of_neg (not_not.mpr hx)] at heq
    · have hx₁ : ¬ q₁ (orbitMin J₁ F₁ x) := horb_eq ▸ hx
      have heq := congrArg (fun M ↦ perfectMatchingEquivPerm n M x) hpos
      rwa [orbitSlice_apply_of_neg hx₁, orbitSlice_apply_of_neg hx] at heq
  · by_cases hx : q₁ (orbitMin J₂ F₂ x)
    · have hx₁ : q₁ (orbitMin J₁ F₁ x) := horb_eq ▸ hx
      have heq := congrArg (fun M ↦ perfectMatchingEquivPerm n M x) hpos
      rwa [orbitSlice_apply_of_pos hx₁, orbitSlice_apply_of_pos hx] at heq
    · have hx₁ : ¬ q₁ (orbitMin J₁ F₁ x) := horb_eq ▸ hx
      have heq := congrArg (fun M ↦ perfectMatchingEquivPerm n M x) hneg
      rwa [orbitSlice_apply_of_pos hx₁, orbitSlice_apply_of_pos hx] at heq

/-! ### 2. Single-Cycle Unwinding via `canonicalRoute` -/

private abbrev eraseLeft (H : PerfectMatching n) (u : Fin n) :
    NearPerfectMatching n u (H.partnerLeft u) :=
  H.eraseEdge (H.partnerLeft_mem u)

private theorem altWalkLeft_eraseLeft (H F : PerfectMatching n) (u : Fin n) :
    ∀ {m : ℕ}, m ≤ altPathLen (eraseLeft H u) F →
      altWalkLeft (eraseLeft H u) F m = ((diffPerm H F) ^ m) u
  | 0, _ => by simp
  | m + 1, hm => by
    set I := eraseLeft H u
    have hm_lt : m < altPathLen I F := Nat.lt_of_succ_le hm
    have hne : altWalkRight I F m ≠ H.partnerLeft u := altWalkRight_ne_z_of_lt I F hm_lt
    rw [altWalkLeft_succ_of_ne I F hne]
    have hmemI : (H.partnerRight (altWalkRight I F m), altWalkRight I F m) ∈ I.1 := by
      dsimp only [I]; rw [H.eraseEdge_edges]
      exact mem_erase.mpr ⟨fun h ↦ hne (Prod.mk.inj h).2, H.partnerRight_mem _⟩
    rw [I.partnerRight_eq_of_mem hmemI, altWalkRight_def,
      altWalkLeft_eraseLeft H F u hm_lt.le, pow_succ', Equiv.Perm.mul_apply, diffPerm_apply]
    exact H.partnerRight_eq_of_mem (perfectMatchingEquivPerm_symm_apply_mem H _)

private theorem pow_succ_altPathLen_eraseLeft (H F : PerfectMatching n) (u : Fin n) :
    ((diffPerm H F) ^ (altPathLen (eraseLeft H u) F + 1)) u = u := by
  have h := congrArg (perfectMatchingEquivPerm n H).symm
    (altWalkRight_altPathLen (eraseLeft H u) F)
  rw [altWalkRight_def, altWalkLeft_eraseLeft H F u le_rfl] at h
  have hrhs : (perfectMatchingEquivPerm n H).symm (H.partnerLeft u) = u := by
    rw [Equiv.symm_apply_eq, perfectMatchingEquivPerm_apply_eq]
  rwa [hrhs, ← diffPerm_apply, ← Equiv.Perm.mul_apply, ← pow_succ'] at h

private theorem one_le_altPathLen_eraseLeft {H F : PerfectMatching n} {u : Fin n}
    (hne : perfectMatchingEquivPerm n H u ≠ perfectMatchingEquivPerm n F u) :
    1 ≤ altPathLen (eraseLeft H u) F := by
  by_contra hlt
  have h0 : altPathLen (eraseLeft H u) F = 0 := by omega
  have hz := altWalkRight_altPathLen (eraseLeft H u) F
  rw [h0, altWalkRight_def, altWalkLeft_zero, ← perfectMatchingEquivPerm_apply_eq] at hz
  exact hne hz.symm

private theorem exists_altWalkLeft_eraseLeft_iff_sameCycle (H F : PerfectMatching n)
    (u y : Fin n) :
    (∃ m ≤ altPathLen (eraseLeft H u) F, altWalkLeft (eraseLeft H u) F m = y) ↔
      (diffPerm H F).SameCycle u y := by
  refine ⟨fun ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ altWalkLeft_eraseLeft H F u hm ▸
    Equiv.Perm.sameCycle_pow_right.mpr .rfl, fun hsc ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hsc.exists_nat_pow_eq
  set k := altPathLen (eraseLeft H u) F
  have hper : ∀ q : ℕ, ((diffPerm H F) ^ ((k + 1) * q)) u = u := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply]
      have hk := pow_succ_altPathLen_eraseLeft H F u
      change ((diffPerm H F) ^ (k + 1)) (((diffPerm H F) ^ ((k + 1) * q)) u) = u
      rw [ih, hk]
  have hmod : i % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt i (Nat.succ_pos k))
  refine ⟨i % (k + 1), hmod, ?_⟩
  rw [altWalkLeft_eraseLeft H F u hmod]
  conv_rhs => rw [← Nat.mod_add_div i (k + 1), pow_add, Equiv.Perm.mul_apply, hper]

private theorem couplePerfect_eraseLeft_eq_hybridPerfect (H F : PerfectMatching n) (u : Fin n) :
    couplePerfect (eraseLeft H u) F =
      hybridPerfect H F ((diffPerm H F).SameCycle u)
        (fun _ _ hxy ↦ ⟨fun h ↦ h.trans hxy, fun h ↦ h.trans hxy.symm⟩) := by
  set I := eraseLeft H u
  have hp : ∀ x y, (diffPerm H F).SameCycle x y →
      ((diffPerm H F).SameCycle u x ↔ (diffPerm H F).SameCycle u y) :=
    fun _ _ hxy ↦ ⟨fun h ↦ h.trans hxy, fun h ↦ h.trans hxy.symm⟩
  apply (perfectMatchingEquivPerm n).injective; ext1 x
  rw [perfectMatchingEquivPerm_hybridPerfect]
  by_cases hsc : (diffPerm H F).SameCycle u x
  · rw [hybridPerm_apply_of_pos hp hsc]
    obtain ⟨m, hm, hm_eq⟩ := (exists_altWalkLeft_eraseLeft_iff_sameCycle H F u x).mpr hsc
    rw [← mem_iff_perfectMatchingEquivPerm_eq, couplePerfect_edges, I_symmDiff_altPathEdges,
      ← hm_eq]
    refine mem_union_right _ ?_
    rw [altPathFEdges_def]
    exact mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_succ_of_le hm),
      Prod.ext rfl (by rw [altWalkRight_def])⟩
  · rw [hybridPerm_apply_of_neg hp hsc]
    rw [← mem_iff_perfectMatchingEquivPerm_eq, couplePerfect_edges, I_symmDiff_altPathEdges]
    refine mem_union_left _ (mem_sdiff.mpr ⟨?_, ?_⟩)
    · have hxu : x ≠ u := fun h ↦ hsc (h ▸ .rfl)
      dsimp only [I]; rw [H.eraseEdge_edges]
      exact mem_erase.mpr ⟨fun h ↦ hxu (Prod.mk.inj h).1, perfectMatchingEquivPerm_apply_mem H x⟩
    · intro hmem; rw [altPathIEdges_def] at hmem
      obtain ⟨m, hm, heq⟩ := mem_image.mp hmem
      exact hsc ((exists_altWalkLeft_eraseLeft_iff_sameCycle H F u x).mp
        ⟨m + 1, Nat.succ_le_of_lt (mem_range.mp hm), (Prod.mk.inj heq).1⟩)

/-- Left vertices where two perfect matchings `H` and `F` assign distinct right partners. -/
def disagreeFinset (H F : PerfectMatching n) : Finset (Fin n) :=
  Finset.univ.filter (fun x ↦ perfectMatchingEquivPerm n H x ≠ perfectMatchingEquivPerm n F x)

theorem disagreeFinset_def (H F : PerfectMatching n) :
    disagreeFinset H F =
      Finset.univ.filter
        (fun x ↦ perfectMatchingEquivPerm n H x ≠ perfectMatchingEquivPerm n F x) := by
  rfl

@[simp] theorem mem_disagreeFinset_iff {H F : PerfectMatching n} {x : Fin n} :
    x ∈ disagreeFinset H F ↔ perfectMatchingEquivPerm n H x ≠ perfectMatchingEquivPerm n F x := by
  simp [disagreeFinset]

/-- Distinct perfect matchings disagree on at least one left vertex. -/
theorem disagreeFinset_nonempty_of_ne {H F : PerfectMatching n} (h : H ≠ F) :
    (disagreeFinset H F).Nonempty := by
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  refine h ((perfectMatchingEquivPerm n).injective (Equiv.ext fun x ↦ ?_))
  by_contra hne; exact notMem_empty x (hemp ▸ mem_disagreeFinset_iff.mpr hne)

private abbrev minDisagree (H F : PerfectMatching n) (h : H ≠ F) : Fin n :=
  (disagreeFinset H F).min' (disagreeFinset_nonempty_of_ne h)

private theorem mem_disagreeFinset_of_sameCycle {H F : PerfectMatching n} {x y : Fin n}
    (hx : x ∈ disagreeFinset H F) (hsc : (diffPerm H F).SameCycle x y) :
    y ∈ disagreeFinset H F := by
  rw [mem_disagreeFinset_iff] at hx ⊢
  intro hy
  exact hx ((diffPerm_eq_self_iff H F x).mp
    (hsc.apply_eq_self_iff.mpr ((diffPerm_eq_self_iff H F y).mpr hy)))

private theorem orbitMin_minDisagree {H F : PerfectMatching n} (h : H ≠ F) :
    orbitMin H F (minDisagree H F h) = minDisagree H F h :=
  le_antisymm (orbitMin_le H F _)
    (min'_le _ _ (mem_disagreeFinset_of_sameCycle (min'_mem _ _) (sameCycle_orbitMin H F _)))

private def activeOrbitMins (J F : PerfectMatching n) : Finset (Fin n) :=
  Finset.univ.filter (fun u ↦
    orbitMin J F u = u ∧ perfectMatchingEquivPerm n J u ≠ perfectMatchingEquivPerm n F u)

private theorem mem_activeOrbitMins_iff {J F : PerfectMatching n} {u : Fin n} :
    u ∈ activeOrbitMins J F ↔
      orbitMin J F u = u ∧ perfectMatchingEquivPerm n J u ≠ perfectMatchingEquivPerm n F u := by
  simp [activeOrbitMins]

@[simp] private theorem activeOrbitMins_self (F : PerfectMatching n) :
    activeOrbitMins F F = ∅ := by
  ext u; simp [activeOrbitMins]

private theorem minDisagree_mem_activeOrbitMins {J F : PerfectMatching n} (h : J ≠ F) :
    minDisagree J F h ∈ activeOrbitMins J F :=
  mem_activeOrbitMins_iff.mpr ⟨orbitMin_minDisagree h, mem_disagreeFinset_iff.mp (min'_mem _ _)⟩

private theorem partnerLeft_orbitSlice_lt_self {J F : PerfectMatching n} {u : Fin n}
    (hu : orbitMin J F u = u) :
    (orbitSlice (· < u) J F).partnerLeft u = J.partnerLeft u := by
  rw [← perfectMatchingEquivPerm_apply_eq, ← perfectMatchingEquivPerm_apply_eq]
  exact orbitSlice_apply_of_neg (by rw [hu]; exact lt_irrefl u)

private theorem orbitSlice_lt_minDisagree {J F : PerfectMatching n} (h : J ≠ F) :
    orbitSlice (· < minDisagree J F h) J F = J := by
  apply (perfectMatchingEquivPerm n).injective; ext1 x
  by_cases hx : orbitMin J F x < minDisagree J F h
  · rw [orbitSlice_apply_of_pos hx]; by_contra hne
    exact not_le_of_gt hx (min'_le _ _
      (mem_disagreeFinset_of_sameCycle (mem_disagreeFinset_iff.mpr (Ne.symm hne))
        (sameCycle_orbitMin J F x)))
  · rw [orbitSlice_apply_of_neg hx]

private theorem couplePerfect_minDisagree_eq_orbitSlice_le {J F : PerfectMatching n} (h : J ≠ F) :
    couplePerfect (eraseLeft J (minDisagree J F h)) F =
      orbitSlice (· ≤ minDisagree J F h) J F := by
  set u₁ := minDisagree J F h
  rw [couplePerfect_eraseLeft_eq_hybridPerfect]
  apply (perfectMatchingEquivPerm n).injective; ext1 x
  rw [perfectMatchingEquivPerm_hybridPerfect]
  by_cases hsc : (diffPerm J F).SameCycle u₁ x
  · have hle : orbitMin J F x ≤ u₁ := by
      rw [← orbitMin_eq_of_sameCycle hsc, orbitMin_minDisagree h]
    rw [hybridPerm_apply_of_pos _ hsc, orbitSlice_apply_of_pos hle]
  · rw [hybridPerm_apply_of_neg _ hsc]
    have hne_orb : orbitMin J F x ≠ u₁ := fun heq ↦ hsc (heq ▸ (sameCycle_orbitMin J F x).symm)
    by_cases hle : orbitMin J F x ≤ u₁
    · rw [orbitSlice_apply_of_pos hle]; by_contra hne
      exact not_le_of_gt (lt_of_le_of_ne hle hne_orb) (min'_le _ _
        (mem_disagreeFinset_of_sameCycle (mem_disagreeFinset_iff.mpr hne)
          (sameCycle_orbitMin J F x)))
    · rw [orbitSlice_apply_of_neg hle]

private theorem diffPerm_couplePerfect_of_not_sameCycle {H F : PerfectMatching n} {u x : Fin n}
    (hsc : ¬ (diffPerm H F).SameCycle u x) :
    diffPerm (couplePerfect (eraseLeft H u) F) F x = diffPerm H F x := by
  rw [couplePerfect_eraseLeft_eq_hybridPerfect]
  have hp : ∀ a b, (diffPerm H F).SameCycle a b →
      ((diffPerm H F).SameCycle u a ↔ (diffPerm H F).SameCycle u b) :=
    fun _ _ hxy ↦ ⟨fun h ↦ h.trans hxy, fun h ↦ h.trans hxy.symm⟩
  have hsc' : ¬ (diffPerm H F).SameCycle u (diffPerm H F x) :=
    fun h ↦ hsc (Equiv.Perm.sameCycle_apply_right.mp h)
  apply (perfectMatchingEquivPerm n (hybridPerfect H F _ hp)).injective
  rw [diffPerm_apply, Equiv.apply_symm_apply, perfectMatchingEquivPerm_hybridPerfect,
    hybridPerm_apply_of_neg hp hsc', diffPerm_apply, Equiv.apply_symm_apply]

private theorem pow_diffPerm_couplePerfect_of_not_sameCycle {H F : PerfectMatching n}
    {u x : Fin n} (hsc : ¬ (diffPerm H F).SameCycle u x) :
    ∀ m : ℕ, ((diffPerm (couplePerfect (eraseLeft H u) F) F) ^ m) x = ((diffPerm H F) ^ m) x
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_diffPerm_couplePerfect_of_not_sameCycle hsc m,
      diffPerm_couplePerfect_of_not_sameCycle (fun h ↦ hsc (Equiv.Perm.sameCycle_pow_right.mp h)),
      ← Equiv.Perm.mul_apply, ← pow_succ']

private theorem orbitMin_couplePerfect_of_not_sameCycle {H F : PerfectMatching n} {u x : Fin n}
    (hsc : ¬ (diffPerm H F).SameCycle u x) :
    orbitMin (couplePerfect (eraseLeft H u) F) F x = orbitMin H F x := by
  have hsc_iff : ∀ y, (diffPerm (couplePerfect (eraseLeft H u) F) F).SameCycle x y ↔
      (diffPerm H F).SameCycle x y := fun y ↦ by
    rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    exact exists_congr fun m ↦ by rw [pow_diffPerm_couplePerfect_of_not_sameCycle hsc m]
  exact le_antisymm (orbitMin_le_of_sameCycle ((hsc_iff _).mpr (sameCycle_orbitMin H F x)))
    (orbitMin_le_of_sameCycle ((hsc_iff _).mp (sameCycle_orbitMin _ F x)))

private theorem disagreeFinset_couplePerfect_sdiff {H F : PerfectMatching n} {u : Fin n} :
    disagreeFinset (couplePerfect (eraseLeft H u) F) F =
      disagreeFinset H F \
        (Finset.range (altPathLen (eraseLeft H u) F + 1)).image
          (altWalkLeft (eraseLeft H u) F) := by
  have hp : ∀ a b, (diffPerm H F).SameCycle a b →
      ((diffPerm H F).SameCycle u a ↔ (diffPerm H F).SameCycle u b) :=
    fun _ _ hxy ↦ ⟨fun h ↦ h.trans hxy, fun h ↦ h.trans hxy.symm⟩
  ext x; simp only [mem_sdiff, mem_disagreeFinset_iff, mem_image, mem_range, Nat.lt_succ_iff]
  rw [exists_altWalkLeft_eraseLeft_iff_sameCycle, couplePerfect_eraseLeft_eq_hybridPerfect,
    perfectMatchingEquivPerm_hybridPerfect]
  by_cases hsc : (diffPerm H F).SameCycle u x
  · simp [hsc, hybridPerm_apply_of_pos hp hsc]
  · simp [hsc, hybridPerm_apply_of_neg hp hsc]

private theorem card_disagreeFinset_couplePerfect_add {H F : PerfectMatching n} {u : Fin n}
    (hu : u ∈ disagreeFinset H F) :
    (disagreeFinset (couplePerfect (eraseLeft H u) F) F).card +
        (altPathLen (eraseLeft H u) F + 1) =
      (disagreeFinset H F).card := by
  set I := eraseLeft H u
  set cyc := (Finset.range (altPathLen I F + 1)).image (altWalkLeft I F)
  have hsub : cyc ⊆ disagreeFinset H F := fun x hx ↦ by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
    exact mem_disagreeFinset_of_sameCycle hu ((exists_altWalkLeft_eraseLeft_iff_sameCycle H F u
      _).mp ⟨m, Nat.lt_succ_iff.mp (mem_range.mp hm), rfl⟩)
  have hcard : cyc.card = altPathLen I F + 1 := by
    rw [card_image_of_injOn, card_range]
    exact fun _ hi _ hj heq ↦ altWalkLeft_injOn I F (Nat.lt_succ_iff.mp (mem_range.mp hi))
      (Nat.lt_succ_iff.mp (mem_range.mp hj)) heq
  rw [disagreeFinset_couplePerfect_sdiff, card_sdiff_of_subset hsub, ← hcard]
  exact Nat.sub_add_cancel (card_le_card hsub)

private theorem card_disagreeFinset_couplePerfect_lt {J F : PerfectMatching n} (h : J ≠ F) :
    (disagreeFinset (couplePerfect (eraseLeft J (minDisagree J F h)) F) F).card <
      (disagreeFinset J F).card := by
  have hadd := card_disagreeFinset_couplePerfect_add (u := minDisagree J F h)
    (min'_mem (disagreeFinset J F) (disagreeFinset_nonempty_of_ne h))
  omega

private theorem activeOrbitMins_couplePerfect {J F : PerfectMatching n} (h : J ≠ F) :
    activeOrbitMins (couplePerfect (eraseLeft J (minDisagree J F h)) F) F =
      (activeOrbitMins J F).erase (minDisagree J F h) := by
  set u₁ := minDisagree J F h
  set J' := couplePerfect (eraseLeft J u₁) F
  have hp : ∀ a b, (diffPerm J F).SameCycle a b →
      ((diffPerm J F).SameCycle u₁ a ↔ (diffPerm J F).SameCycle u₁ b) :=
    fun _ _ hxy ↦ ⟨fun h ↦ h.trans hxy, fun h ↦ h.trans hxy.symm⟩
  ext u; simp only [mem_activeOrbitMins_iff, mem_erase]
  by_cases hsc : (diffPerm J F).SameCycle u₁ u
  · have hJ'u : perfectMatchingEquivPerm n J' u = perfectMatchingEquivPerm n F u := by
      dsimp only [J']
      rw [couplePerfect_eraseLeft_eq_hybridPerfect, perfectMatchingEquivPerm_hybridPerfect,
        hybridPerm_apply_of_pos hp hsc]
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hJ'u hne, fun ⟨hne_u, horb, _⟩ ↦
      absurd (horb.symm.trans ((orbitMin_eq_of_sameCycle hsc.symm).trans
        (orbitMin_minDisagree h))) hne_u⟩
  · have hJ'u : perfectMatchingEquivPerm n J' u = perfectMatchingEquivPerm n J u := by
      dsimp only [J']
      rw [couplePerfect_eraseLeft_eq_hybridPerfect, perfectMatchingEquivPerm_hybridPerfect,
        hybridPerm_apply_of_neg hp hsc]
    have horb : orbitMin J' F u = orbitMin J F u := orbitMin_couplePerfect_of_not_sameCycle hsc
    have hne_u : u ≠ u₁ := fun heq ↦ hsc (heq ▸ .rfl)
    simp [hJ'u, horb, hne_u]

private theorem orbitSlice_lt_couplePerfect_eq {J F : PerfectMatching n} (h : J ≠ F) {u : Fin n}
    (hu : u ∈ activeOrbitMins (couplePerfect (eraseLeft J (minDisagree J F h)) F) F) :
    orbitSlice (· < u) (couplePerfect (eraseLeft J (minDisagree J F h)) F) F =
      orbitSlice (· < u) J F := by
  set u₁ := minDisagree J F h
  set J' := couplePerfect (eraseLeft J u₁) F
  have hu' : u ∈ (activeOrbitMins J F).erase u₁ := by
    rwa [← activeOrbitMins_couplePerfect h]
  have hu'_ne := mem_erase.mp hu'
  have hu'_mem := mem_activeOrbitMins_iff.mp hu'_ne.2
  have hu₁_lt : u₁ < u :=
    lt_of_le_of_ne (min'_le _ _ (mem_disagreeFinset_iff.mpr hu'_mem.2)) hu'_ne.1.symm
  have hJ'_eq : J' = orbitSlice (· ≤ u₁) J F := couplePerfect_minDisagree_eq_orbitSlice_le h
  apply (perfectMatchingEquivPerm n).injective; ext1 x
  by_cases hle : orbitMin J F x ≤ u₁
  · rw [orbitSlice_apply_of_pos (q := (· < u)) (lt_of_le_of_lt hle hu₁_lt)]
    have hJ'x : perfectMatchingEquivPerm n J' x = perfectMatchingEquivPerm n F x := by
      rw [hJ'_eq]; exact orbitSlice_apply_of_pos hle
    by_cases hlt' : orbitMin J' F x < u
    · exact orbitSlice_apply_of_pos hlt'
    · rw [orbitSlice_apply_of_neg hlt', hJ'x]
  · have hsc : ¬ (diffPerm J F).SameCycle u₁ x := fun hsc ↦
      hle (by rw [← orbitMin_eq_of_sameCycle hsc, orbitMin_minDisagree h])
    have horb : orbitMin J' F x = orbitMin J F x := orbitMin_couplePerfect_of_not_sameCycle hsc
    have hJ'x : perfectMatchingEquivPerm n J' x = perfectMatchingEquivPerm n J x := by
      rw [hJ'_eq]; exact orbitSlice_apply_of_neg hle
    by_cases hlt : orbitMin J F x < u
    · rw [orbitSlice_apply_of_pos (q := (· < u)) (horb ▸ hlt),
        orbitSlice_apply_of_pos (q := (· < u)) hlt]
    · rw [orbitSlice_apply_of_neg (q := (· < u)) (horb ▸ hlt),
        orbitSlice_apply_of_neg (q := (· < u)) hlt, hJ'x]

private theorem diffPerm_orbitSlice_lt_on_cycle {J F : PerfectMatching n} {u x : Fin n}
    (hu : u ∈ activeOrbitMins J F) (hsc : (diffPerm J F).SameCycle u x) :
    diffPerm (orbitSlice (· < u) J F) F x = diffPerm J F x := by
  have horb_u := (mem_activeOrbitMins_iff.mp hu).1
  have hsc' : (diffPerm J F).SameCycle u (diffPerm J F x) :=
    Equiv.Perm.sameCycle_apply_right.mpr hsc
  have hnot : ¬ orbitMin J F (diffPerm J F x) < u := by
    rw [← orbitMin_eq_of_sameCycle hsc', horb_u]; exact lt_irrefl u
  apply (perfectMatchingEquivPerm n (orbitSlice (· < u) J F)).injective
  rw [diffPerm_apply, Equiv.apply_symm_apply, orbitSlice_apply_of_neg hnot, diffPerm_apply,
    Equiv.apply_symm_apply]

private theorem sameCycle_orbitSlice_lt_iff {J F : PerfectMatching n} {u : Fin n}
    (hu : u ∈ activeOrbitMins J F) (y : Fin n) :
    (diffPerm (orbitSlice (· < u) J F) F).SameCycle u y ↔ (diffPerm J F).SameCycle u y := by
  have hp_pow : ∀ m : ℕ,
      ((diffPerm (orbitSlice (· < u) J F) F) ^ m) u = ((diffPerm J F) ^ m) u := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih,
        diffPerm_orbitSlice_lt_on_cycle hu (Equiv.Perm.sameCycle_pow_right.mpr .rfl),
        ← Equiv.Perm.mul_apply, ← pow_succ']
  rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
  exact exists_congr fun m ↦ by rw [hp_pow m]

private theorem couplePerfect_orbitSlice_lt_eq_le {J F : PerfectMatching n} {u : Fin n}
    (hu : u ∈ activeOrbitMins J F) :
    couplePerfect (eraseLeft (orbitSlice (· < u) J F) u) F = orbitSlice (· ≤ u) J F := by
  have horb_u := (mem_activeOrbitMins_iff.mp hu).1
  have hp_sc : ∀ a b, (diffPerm (orbitSlice (· < u) J F) F).SameCycle a b →
      ((diffPerm (orbitSlice (· < u) J F) F).SameCycle u a ↔
        (diffPerm (orbitSlice (· < u) J F) F).SameCycle u b) :=
    fun _ _ hxy ↦ ⟨fun h ↦ h.trans hxy, fun h ↦ h.trans hxy.symm⟩
  rw [couplePerfect_eraseLeft_eq_hybridPerfect]
  apply (perfectMatchingEquivPerm n).injective; ext1 x
  rw [perfectMatchingEquivPerm_hybridPerfect]
  by_cases hsc : (diffPerm (orbitSlice (· < u) J F) F).SameCycle u x
  · have hle : orbitMin J F x ≤ u := by
      rw [← orbitMin_eq_of_sameCycle ((sameCycle_orbitSlice_lt_iff hu x).mp hsc), horb_u]
    rw [hybridPerm_apply_of_pos hp_sc hsc, orbitSlice_apply_of_pos hle]
  · rw [hybridPerm_apply_of_neg hp_sc hsc]
    have hscJF : ¬ (diffPerm J F).SameCycle u x :=
      fun h ↦ hsc ((sameCycle_orbitSlice_lt_iff hu x).mpr h)
    have hne_u : orbitMin J F x ≠ u := fun heq ↦
      hscJF (heq ▸ (sameCycle_orbitMin J F x).symm)
    by_cases hlt : orbitMin J F x < u
    · rw [orbitSlice_apply_of_pos (q := (· < u)) hlt,
        orbitSlice_apply_of_pos (q := (· ≤ u)) hlt.le]
    · have hnle : ¬ orbitMin J F x ≤ u := fun hle ↦ hlt (lt_of_le_of_ne hle hne_u)
      rw [orbitSlice_apply_of_neg (q := (· < u)) hlt,
        orbitSlice_apply_of_neg (q := (· ≤ u)) hnle]

/-! ### 3. Full Cycle-by-Cycle Route `perfectRoute` and Pathwise Cauchy–Schwarz -/

/-- Canonical JSV transition path from `MatchingSpace.perfect J` to `MatchingSpace.perfect F`,
unwinding the alternating cycles of $J \oplus F$ in increasing order of minimum left vertex via
`canonicalRoute`. -/
def perfectRoute (J F : PerfectMatching n) : List (MatchingSpace n) :=
  if h : J = F then
    [MatchingSpace.perfect J]
  else
    let u₁ := (disagreeFinset J F).min' (disagreeFinset_nonempty_of_ne h)
    let I := J.eraseEdge (J.partnerLeft_mem u₁)
    MatchingSpace.perfect J ::
      ((canonicalRoute I F).dropLast ++ perfectRoute (couplePerfect I F) F)
termination_by (disagreeFinset J F).card
decreasing_by exact card_disagreeFinset_couplePerfect_lt h

theorem perfectRoute_def (J F : PerfectMatching n) :
    perfectRoute J F =
      if h : J = F then
        [MatchingSpace.perfect J]
      else
        let u₁ := (disagreeFinset J F).min' (disagreeFinset_nonempty_of_ne h)
        let I := J.eraseEdge (J.partnerLeft_mem u₁)
        MatchingSpace.perfect J ::
          ((canonicalRoute I F).dropLast ++ perfectRoute (couplePerfect I F) F) := by
  rw [perfectRoute]

@[simp] theorem perfectRoute_self (F : PerfectMatching n) :
    perfectRoute F F = [MatchingSpace.perfect F] := by
  rw [perfectRoute_def]; simp

private theorem perfectRoute_of_ne {J F : PerfectMatching n} (h : J ≠ F) :
    perfectRoute J F =
      MatchingSpace.perfect J ::
        ((canonicalRoute (eraseLeft J (minDisagree J F h)) F).dropLast ++
          perfectRoute (couplePerfect (eraseLeft J (minDisagree J F h)) F) F) := by
  conv_lhs => rw [perfectRoute_def]
  simp [h, eraseLeft, minDisagree]

/-- `perfectRoute J F` starts at `MatchingSpace.perfect J`. -/
@[simp] theorem perfectRoute_head? (J F : PerfectMatching n) :
    (perfectRoute J F).head? = some (MatchingSpace.perfect J) := by
  by_cases h : J = F
  · subst h; simp
  · rw [perfectRoute_of_ne h]; rfl

/-- `perfectRoute J F` ends at `MatchingSpace.perfect F`. -/
@[simp] theorem perfectRoute_getLast? (J F : PerfectMatching n) :
    (perfectRoute J F).getLast? = some (MatchingSpace.perfect F) := by
  by_cases h : J = F
  · subst h; simp
  · have hlt := card_disagreeFinset_couplePerfect_lt h
    have hne : perfectRoute (couplePerfect (eraseLeft J (minDisagree J F h)) F) F ≠ [] := by
      intro hemp
      have hh := perfectRoute_head? (couplePerfect (eraseLeft J (minDisagree J F h)) F) F
      simp [hemp] at hh
    rw [perfectRoute_of_ne h,
      List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hne),
      List.getLast?_append_of_ne_nil _ hne]
    exact perfectRoute_getLast? (couplePerfect (eraseLeft J (minDisagree J F h)) F) F
termination_by (disagreeFinset J F).card

private theorem dropLast_canonicalRoute {u z : Fin n} (I : NearPerfectMatching n u z)
    (F : PerfectMatching n) :
    (canonicalRoute I F).dropLast =
      (List.finRange (altPathLen I F + 1)).map
        fun i ↦ MatchingSpace.nearPerfect (routeStep I F i) := by
  rw [canonicalRoute_def, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
  simp

private theorem zip_tail_dropLast_append {α : Type*} :
    ∀ (l₁ l₂ : List α) (x : α),
      l₁.getLast? = some x → l₂.head? = some x →
      (l₁.dropLast ++ l₂).zip (l₁.dropLast ++ l₂).tail =
        l₁.zip l₁.tail ++ l₂.zip l₂.tail
  | [], _, _, h₁, _ => by simp at h₁
  | [_], _, _, _, _ => by simp [List.dropLast]
  | a :: b :: t, l₂, x, h₁, h₂ => by
    have h₁' : (b :: t).getLast? = some x := by simpa using h₁
    have ih := zip_tail_dropLast_append (b :: t) l₂ x h₁' h₂
    have hhead : ((b :: t).dropLast ++ l₂).head? = some b := by
      rcases t with _ | ⟨c, t'⟩
      · simp only [List.getLast?_singleton, Option.some.injEq] at h₁'
        subst h₁'; simpa [List.dropLast] using h₂
      · simp
    cases hbt : (b :: t).dropLast ++ l₂ with
    | nil => simp [hbt] at hhead
    | cons hd tl =>
      rw [hbt] at ih hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [List.tail_cons] at ih
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t), List.cons_append, hbt,
        List.tail_cons, List.zip_cons_cons, ih, ← hhead]
      simp [List.zip_cons_cons]

private theorem zip_tail_perfectRoute_of_ne {J F : PerfectMatching n} (h : J ≠ F) :
    (perfectRoute J F).zip (perfectRoute J F).tail =
      (MatchingSpace.perfect J, MatchingSpace.nearPerfect (eraseLeft J (minDisagree J F h))) ::
        ((canonicalRoute (eraseLeft J (minDisagree J F h)) F).zip
            (canonicalRoute (eraseLeft J (minDisagree J F h)) F).tail ++
          (perfectRoute (couplePerfect (eraseLeft J (minDisagree J F h)) F) F).zip
            (perfectRoute (couplePerfect (eraseLeft J (minDisagree J F h)) F) F).tail) := by
  set I := eraseLeft J (minDisagree J F h)
  have hc_ne : canonicalRoute I F ≠ [] := by
    intro hc; have hh := canonicalRoute_head? I F; simp [hc] at hh
  have hl₁_last : (MatchingSpace.perfect J :: canonicalRoute I F).getLast? =
      some (MatchingSpace.perfect (couplePerfect I F)) := by
    rw [List.getLast?_cons_of_ne_nil hc_ne, canonicalRoute_getLast?]
  have hpath : perfectRoute J F =
      (MatchingSpace.perfect J :: canonicalRoute I F).dropLast ++
        perfectRoute (couplePerfect I F) F := by
    rw [perfectRoute_of_ne h, List.dropLast_cons_of_ne_nil hc_ne, List.cons_append]
  rw [hpath, zip_tail_dropLast_append _ _ _ hl₁_last (perfectRoute_head? _ F)]
  rcases hcr : canonicalRoute I F with _ | ⟨hd, tl⟩
  · exact absurd hcr hc_ne
  · have hhd : hd = MatchingSpace.nearPerfect I := by
      have hh := canonicalRoute_head? I F
      rw [hcr, List.head?_cons, Option.some.injEq] at hh
      exact hh
    subst hhd; simp [List.tail_cons, List.zip_cons_cons]

private theorem isChain_iff_forall_zip_tail {α : Type*} {R : α → α → Prop} :
    ∀ l : List α, l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    rw [List.isChain_cons_cons, isChain_iff_forall_zip_tail (b :: t)]; simp [Prod.forall]

/-- Every directed transition along `perfectRoute J F` is either an edge deletion
(`IsAdditionMove β α`), an edge addition (`IsAdditionMove α β`), or a right-hole-fixing slide
(`IsRightFixedSlideMove α β`). -/
theorem mem_perfectRoute_steps_cases {J F : PerfectMatching n} {α β : MatchingSpace n}
    (h : (α, β) ∈ (perfectRoute J F).zip (perfectRoute J F).tail) :
    IsAdditionMove β α ∨ IsAdditionMove α β ∨ IsRightFixedSlideMove α β := by
  by_cases hJF : J = F
  · subst hJF; simp at h
  · have hlt := card_disagreeFinset_couplePerfect_lt hJF
    rw [zip_tail_perfectRoute_of_ne hJF, List.mem_cons, List.mem_append] at h
    set I := eraseLeft J (minDisagree J F hJF)
    rcases h with heq | hcr | hrec
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Or.inl ((isAdditionMove_def _ _).mpr ⟨_, _, I, rfl, by simp [I, eraseLeft]⟩)
    · rcases (mem_zip_tail_canonicalRoute_iff I F α β).mp hcr with
        ⟨m, hm, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (routeStep_slide I F hm))
      · exact Or.inr (Or.inl (routeStep_last_addition I F))
    · exact mem_perfectRoute_steps_cases hrec
termination_by (disagreeFinset J F).card

/-- Consecutive states along `perfectRoute J F` are adjacent in the JSV Metropolis chain. -/
theorem perfectRoute_isChain (J F : PerfectMatching n) :
    (perfectRoute J F).IsChain IsJSVAdjacent := by
  rw [isChain_iff_forall_zip_tail]
  rintro ⟨α, β⟩ hmem; dsimp only; rw [isJSVAdjacent_def]
  rcases mem_perfectRoute_steps_cases hmem with hdel | hadd | hsl
  · exact Or.inr (Or.inl hdel)
  · exact Or.inl hadd
  · exact Or.inr (Or.inr (Or.inl hsl))

private theorem length_steps_perfectRoute_le_two_mul_disagree (J F : PerfectMatching n) :
    ((perfectRoute J F).zip (perfectRoute J F).tail).length ≤
      2 * (disagreeFinset J F).card := by
  by_cases h : J = F
  · subst h; simp
  · rw [zip_tail_perfectRoute_of_ne h, List.length_cons, List.length_append,
      length_zip_tail_canonicalRoute]
    have hlt := card_disagreeFinset_couplePerfect_lt h
    have ih := length_steps_perfectRoute_le_two_mul_disagree
      (couplePerfect (eraseLeft J (minDisagree J F h)) F) F
    have hcard := card_disagreeFinset_couplePerfect_add (u := minDisagree J F h)
      (min'_mem (disagreeFinset J F) (disagreeFinset_nonempty_of_ne h))
    have hk := one_le_altPathLen_eraseLeft (u := minDisagree J F h)
      (mem_disagreeFinset_iff.mp (min'_mem (disagreeFinset J F) (disagreeFinset_nonempty_of_ne h)))
    omega
termination_by (disagreeFinset J F).card

/-- The total number of directed transitions in `perfectRoute J F` is at most $2n$. -/
theorem perfectRoute_length_steps_le (J F : PerfectMatching n) :
    ((perfectRoute J F).zip (perfectRoute J F).tail).length ≤ 2 * n :=
  (length_steps_perfectRoute_le_two_mul_disagree J F).trans
    (Nat.mul_le_mul_left 2 ((card_le_univ _).trans_eq (Fintype.card_fin n)))

private theorem card_inter_lt_couplePerfect_eraseLeft {H F : PerfectMatching n} {u : Fin n}
    (hu : u ∈ disagreeFinset H F) :
    (H.1 ∩ F.1).card < ((couplePerfect (eraseLeft H u) F).1 ∩ F.1).card := by
  set I := eraseLeft H u
  let e₀ : Fin n × Fin n := (u, altWalkRight I F 0)
  have he₀_altF : e₀ ∈ altPathFEdges I F := by
    rw [altPathFEdges_def]; exact mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos _), by simp [e₀]⟩
  have he₀_F : e₀ ∈ F.1 := altPathFEdges_subset_F I F he₀_altF
  have huzF : (u, H.partnerLeft u) ∉ F.1 := fun hF ↦
    mem_disagreeFinset_iff.mp hu
      (by rw [perfectMatchingEquivPerm_apply_eq, (mem_iff_perfectMatchingEquivPerm_eq F _ _).mp hF])
  have he₀_not_HF : e₀ ∉ H.1 ∩ F.1 := fun hmem ↦
    huzF (H.isMatching.eq_of_fst_eq (mem_inter.mp hmem).1 (H.partnerLeft_mem u) rfl ▸ he₀_F)
  have hsub : insert e₀ (H.1 ∩ F.1) ⊆ (couplePerfect I F).1 ∩ F.1 := fun e he ↦ by
    rcases mem_insert.mp he with rfl | heHF
    · refine mem_inter.mpr ⟨?_, he₀_F⟩; rw [couplePerfect_edges, I_symmDiff_altPathEdges]
      exact mem_union_right _ he₀_altF
    · obtain ⟨heH, heF⟩ := mem_inter.mp heHF
      refine mem_inter.mpr ⟨?_, heF⟩; rw [couplePerfect_edges, I_symmDiff_altPathEdges]
      exact mem_union_left _ (mem_sdiff.mpr ⟨by
        dsimp only [I, eraseLeft]; rw [H.eraseEdge_edges]
        exact mem_erase.mpr ⟨fun h ↦ huzF (h ▸ heF), heH⟩,
        Finset.disjoint_right.mp (disjoint_altPathIEdges_F I F) heF⟩)
  exact (lt_of_lt_of_eq (Nat.lt_succ_self _) (card_insert_of_notMem he₀_not_HF).symm).trans_le
    (card_le_card hsub)

private theorem card_inter_le_of_perfect_mem_perfectRoute {H F M : PerfectMatching n}
    (hmem : MatchingSpace.perfect M ∈ perfectRoute H F) :
    (H.1 ∩ F.1).card ≤ (M.1 ∩ F.1).card := by
  by_cases h : H = F
  · subst h; simp only [perfectRoute_self, List.mem_singleton, MatchingSpace.perfect_inj] at hmem
    subst hmem; exact le_rfl
  · have hlt := card_disagreeFinset_couplePerfect_lt h
    rw [perfectRoute_of_ne h, List.mem_cons, List.mem_append, dropLast_canonicalRoute] at hmem
    rcases hmem with heq | hcr | hrec
    · obtain rfl := MatchingSpace.perfect_inj.mp heq; exact le_rfl
    · obtain ⟨_, _, hne⟩ := List.mem_map.mp hcr
      exact absurd hne (MatchingSpace.nearPerfect_ne_perfect _ _)
    · exact (card_inter_lt_couplePerfect_eraseLeft (min'_mem _ _)).le.trans
        (card_inter_le_of_perfect_mem_perfectRoute hrec)
termination_by (disagreeFinset H F).card

private theorem leftHole_mem_disagree_of_nearPerfect_mem_perfectRoute {H F : PerfectMatching n}
    {v z : Fin n} {M : NearPerfectMatching n v z}
    (hmem : MatchingSpace.nearPerfect M ∈ perfectRoute H F) :
    v ∈ disagreeFinset H F := by
  by_cases h : H = F
  · subst h; simp only [perfectRoute_self, List.mem_singleton] at hmem
    exact absurd hmem (MatchingSpace.nearPerfect_ne_perfect _ _)
  · have hlt := card_disagreeFinset_couplePerfect_lt h
    rw [perfectRoute_of_ne h, List.mem_cons, List.mem_append, dropLast_canonicalRoute] at hmem
    rcases hmem with heq | hcr | hrec
    · exact absurd heq (MatchingSpace.nearPerfect_ne_perfect _ _)
    · obtain ⟨i, _, hi_eq⟩ := List.mem_map.mp hcr
      obtain ⟨hv, _⟩ := MatchingSpace.nearPerfect_eq_holes hi_eq; subst hv
      exact mem_disagreeFinset_of_sameCycle (min'_mem _ _)
        ((exists_altWalkLeft_eraseLeft_iff_sameCycle H F _ _).mp
          ⟨i.1, Nat.lt_succ_iff.mp i.2, rfl⟩)
    · have hv' := leftHole_mem_disagree_of_nearPerfect_mem_perfectRoute hrec
      rw [disagreeFinset_couplePerfect_sdiff] at hv'
      exact (mem_sdiff.mp hv').1
termination_by (disagreeFinset H F).card

/-- `perfectRoute J F` visits no state more than once. -/
theorem perfectRoute_nodup (J F : PerfectMatching n) : (perfectRoute J F).Nodup := by
  by_cases h : J = F
  · subst h; simp
  · have hlt := card_disagreeFinset_couplePerfect_lt h
    set I := eraseLeft J (minDisagree J F h)
    rw [perfectRoute_of_ne h, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ⟨(canonicalRoute_nodup I F).sublist (List.dropLast_sublist _),
      perfectRoute_nodup (couplePerfect I F) F, ?_⟩⟩
    · rw [List.mem_append, dropLast_canonicalRoute]
      rintro (hcr | hrec)
      · obtain ⟨_, _, hne⟩ := List.mem_map.mp hcr
        exact MatchingSpace.nearPerfect_ne_perfect _ _ hne
      · exact Nat.lt_irrefl _ ((card_inter_lt_couplePerfect_eraseLeft (min'_mem _ _)).trans_le
          (card_inter_le_of_perfect_mem_perfectRoute hrec))
    · intro s₁ hs₁ s₂ hs₂ heq; subst heq
      rw [dropLast_canonicalRoute] at hs₁; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs₁
      have hv := leftHole_mem_disagree_of_nearPerfect_mem_perfectRoute hs₂
      rw [disagreeFinset_couplePerfect_sdiff] at hv
      exact (mem_sdiff.mp hv).2 (mem_image.mpr ⟨i.1, mem_range.mpr i.2, rfl⟩)
termination_by (disagreeFinset J F).card

private theorem nodup_zip_tail {α : Type*} :
    ∀ {l : List α}, l.Nodup → (l.zip l.tail).Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.tail_cons, List.zip_cons_cons, List.nodup_cons]
    exact ⟨fun hmem ↦ hnd.1 (List.of_mem_zip hmem).1, nodup_zip_tail hnd.2⟩

private theorem list_telescope_zip_tail {S : Type*} (f : S → ℝ) :
    ∀ {l : List S} {x y : S}, l.head? = some x → l.getLast? = some y →
      f x - f y = ((l.zip l.tail).map (fun p ↦ f p.1 - f p.2)).sum
  | [], _, _, hx, _ => by simp at hx
  | [a], x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hx; subst hy; simp
  | a :: b :: t, x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
    have ih := list_telescope_zip_tail f (l := b :: t) rfl (by simpa using hy)
    dsimp only [List.tail_cons] at ih
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]; linarith

private theorem list_sum_sq_le_length_mul_sum_sq :
    ∀ ds : List ℝ, ds.sum ^ 2 ≤ (ds.length : ℝ) * (ds.map (· ^ 2)).sum
  | [] => by simp
  | d :: t => by
    have ih := list_sum_sq_le_length_mul_sum_sq t
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    rcases t with _ | ⟨b, rest⟩
    · simp
    · have hlen_pos : (0 : ℝ) < ((b :: rest).length : ℝ) := Nat.cast_pos.mpr (by simp)
      set L : ℝ := ((b :: rest).length : ℝ)
      set S₁ : ℝ := (b :: rest).sum; set S₂ : ℝ := ((b :: rest).map (· ^ 2)).sum
      have hdiff : 0 ≤ L * ((L + 1) * (d ^ 2 + S₂) - (d + S₁) ^ 2) := by
        rw [show L * ((L + 1) * (d ^ 2 + S₂) - (d + S₁) ^ 2) =
          (L * d - S₁) ^ 2 + (L + 1) * (L * S₂ - S₁ ^ 2) by ring]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
      nlinarith

/-- Pathwise Cauchy–Schwarz inequality along `perfectRoute J F`, bounding the squared difference
between perfect matchings by $2n$ times the sum of squared step differences. -/
theorem sq_sub_le_perfectRoute_steps (J F : PerfectMatching n) (f : MatchingSpace n → ℝ) :
    (f (MatchingSpace.perfect J) - f (MatchingSpace.perfect F)) ^ 2 ≤
      (2 * (n : ℝ)) *
        ∑ step ∈ ((perfectRoute J F).zip (perfectRoute J F).tail).toFinset,
          (f step.1 - f step.2) ^ 2 := by
  classical
  set steps := (perfectRoute J F).zip (perfectRoute J F).tail
  have htel := list_telescope_zip_tail f (perfectRoute_head? J F) (perfectRoute_getLast? J F)
  have hcs := list_sum_sq_le_length_mul_sum_sq (steps.map (fun p ↦ f p.1 - f p.2))
  rw [← htel, List.length_map, List.map_map] at hcs
  simp only [Function.comp_def] at hcs
  rw [← List.sum_toFinset _ (nodup_zip_tail (perfectRoute_nodup J F))] at hcs
  have hlen : (steps.length : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast perfectRoute_length_steps_le J F
  exact hcs.trans (mul_le_mul_of_nonneg_right hlen (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-! ### 4. Transition-Load Reductions for Deletion, Addition, and Slide Steps -/

private theorem mem_zip_tail_perfectRoute_iff (J F : PerfectMatching n)
    (α β : MatchingSpace n) :
    (α, β) ∈ (perfectRoute J F).zip (perfectRoute J F).tail ↔
      ∃ u ∈ activeOrbitMins J F,
        (α = MatchingSpace.perfect (orbitSlice (· < u) J F) ∧
          β = MatchingSpace.nearPerfect (eraseLeft (orbitSlice (· < u) J F) u)) ∨
        (α, β) ∈ (canonicalRoute (eraseLeft (orbitSlice (· < u) J F) u) F).zip
          (canonicalRoute (eraseLeft (orbitSlice (· < u) J F) u) F).tail := by
  by_cases h : J = F
  · subst h; simp
  · have hlt := card_disagreeFinset_couplePerfect_lt h
    set u₁ := minDisagree J F h
    set J' := couplePerfect (eraseLeft J u₁) F
    rw [zip_tail_perfectRoute_of_ne h, List.mem_cons, List.mem_append,
      mem_zip_tail_perfectRoute_iff J' F α β]
    have hu₁_mem : u₁ ∈ activeOrbitMins J F := minDisagree_mem_activeOrbitMins h
    have hact : activeOrbitMins J' F = (activeOrbitMins J F).erase u₁ :=
      activeOrbitMins_couplePerfect h
    have hpref₁ : orbitSlice (· < u₁) J F = J := orbitSlice_lt_minDisagree h
    constructor
    · rintro (heq | hcr | ⟨u, hu, hstep⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨u₁, hu₁_mem, Or.inl ⟨by rw [hpref₁], by rw [hpref₁]⟩⟩
      · exact ⟨u₁, hu₁_mem, Or.inr (by rw [hpref₁]; exact hcr)⟩
      · rw [orbitSlice_lt_couplePerfect_eq h hu] at hstep
        exact ⟨u, mem_of_mem_erase (hact ▸ hu), hstep⟩
    · rintro ⟨u, hu, hstep⟩
      by_cases hu₁ : u = u₁
      · subst hu₁; rw [hpref₁] at hstep
        exact hstep.elim (fun ⟨hα, hβ⟩ ↦ Or.inl (Prod.ext hα hβ)) (Or.inr ∘ Or.inl)
      · have hu' : u ∈ activeOrbitMins J' F := hact.symm ▸ mem_erase.mpr ⟨hu₁, hu⟩
        exact Or.inr (Or.inr ⟨u, hu', by rw [orbitSlice_lt_couplePerfect_eq h hu']; exact hstep⟩)
termination_by (disagreeFinset J F).card

/-- Unnormalized transition-load bound for an edge-deletion step
`(MatchingSpace.perfect H₀, MatchingSpace.nearPerfect I₀)` along `perfectRoute`. -/
theorem sum_perfectRoute_deletion_le {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) (H₀ : PerfectMatching n) {u₀ z₀ : Fin n}
    (I₀ : NearPerfectMatching n u₀ z₀) :
    ∑ p ∈ univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
        (MatchingSpace.perfect H₀, MatchingSpace.nearPerfect I₀) ∈
          (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail),
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1 ≤
    matchingWeight lam H₀.1 * perfectPartFn lam := by
  set S : Finset (PerfectMatching n × PerfectMatching n) :=
    univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
      (MatchingSpace.perfect H₀, MatchingSpace.nearPerfect I₀) ∈
        (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail)
  let φ (p : PerfectMatching n × PerfectMatching n) : PerfectMatching n :=
    orbitSlice (fun m ↦ ¬ m < u₀) p.1 p.2
  have hH₀ : ∀ p ∈ S, orbitSlice (· < u₀) p.1 p.2 = H₀ := by
    intro ⟨J, F⟩ hp
    obtain ⟨u, _, hstep⟩ :=
      (mem_zip_tail_perfectRoute_iff J F _ _).mp (mem_filter.mp hp).2
    rcases hstep with ⟨hα, hβ⟩ | hcr
    · obtain ⟨rfl, _⟩ := MatchingSpace.nearPerfect_eq_holes hβ
      exact (MatchingSpace.perfect_inj.mp hα).symm
    · rcases (mem_zip_tail_canonicalRoute_iff _ F _ _).mp hcr with
        ⟨_, _, hα, _⟩ | ⟨hα, _⟩ <;>
        exact absurd hα (MatchingSpace.perfect_ne_nearPerfect _ _)
  have hinj : Set.InjOn φ ↑S := fun ⟨J₁, F₁⟩ hp₁ ⟨J₂, F₂⟩ hp₂ hφ ↦ by
    obtain ⟨rfl, rfl⟩ := orbitSlice_inj rfl ((hH₀ _ hp₁).trans (hH₀ _ hp₂).symm) hφ; rfl
  have hwt : ∀ p ∈ S,
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1 =
        matchingWeight lam H₀.1 * matchingWeight lam (φ p).1 := fun p hp ↦ by
    rw [← matchingWeight_orbitSlice_mul lam (· < u₀) p.1 p.2, hH₀ p hp]
  calc ∑ p ∈ S, matchingWeight lam p.1.1 * matchingWeight lam p.2.1
      = matchingWeight lam H₀.1 * ∑ p ∈ S, matchingWeight lam (φ p).1 := by
        rw [sum_congr rfl hwt, ← mul_sum]
    _ = matchingWeight lam H₀.1 * ∑ K ∈ S.image φ, matchingWeight lam K.1 := by
        rw [sum_image hinj]
    _ ≤ matchingWeight lam H₀.1 * ∑ K : PerfectMatching n, matchingWeight lam K.1 :=
        mul_le_mul_of_nonneg_left
          (sum_le_univ_sum_of_nonneg fun K ↦ matchingWeight_nonneg hlam K.1)
          (matchingWeight_nonneg hlam H₀.1)
    _ = matchingWeight lam H₀.1 * perfectPartFn lam := by rw [perfectPartFn_def]

/-- Unnormalized transition-load bound for an edge-addition step
`(MatchingSpace.nearPerfect I₀, MatchingSpace.perfect H₁)` along `perfectRoute`. -/
theorem sum_perfectRoute_addition_le {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) {u₀ z₀ : Fin n} (I₀ : NearPerfectMatching n u₀ z₀)
    (H₁ : PerfectMatching n) :
    ∑ p ∈ univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
        (MatchingSpace.nearPerfect I₀, MatchingSpace.perfect H₁) ∈
          (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail),
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1 ≤
    matchingWeight lam H₁.1 * perfectPartFn lam := by
  set S : Finset (PerfectMatching n × PerfectMatching n) :=
    univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
      (MatchingSpace.nearPerfect I₀, MatchingSpace.perfect H₁) ∈
        (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail)
  let φ (p : PerfectMatching n × PerfectMatching n) : PerfectMatching n :=
    orbitSlice (fun m ↦ ¬ m ≤ p.1.partnerRight z₀) p.1 p.2
  have hspec : ∀ p ∈ S,
      orbitSlice (· ≤ p.1.partnerRight z₀) p.1 p.2 = H₁ ∧
        (φ p).partnerRight z₀ = p.1.partnerRight z₀ := by
    intro ⟨J, F⟩ hp
    obtain ⟨u, hu, hstep⟩ :=
      (mem_zip_tail_perfectRoute_iff J F _ _).mp (mem_filter.mp hp).2
    rcases hstep with ⟨hα, _⟩ | hcr
    · exact absurd hα (MatchingSpace.nearPerfect_ne_perfect _ _)
    · rcases (mem_zip_tail_canonicalRoute_iff _ F _ _).mp hcr with ⟨_, _, _, hβ⟩ | ⟨hα, hβ⟩
      · exact absurd hβ (MatchingSpace.perfect_ne_nearPerfect _ _)
      · obtain ⟨_, hz⟩ := MatchingSpace.nearPerfect_eq_holes hα
        rw [partnerLeft_orbitSlice_lt_self (mem_activeOrbitMins_iff.mp hu).1] at hz
        have hu_eq : J.partnerRight z₀ = u := by rw [hz]; exact J.partnerRight_partnerLeft u
        have hH₁ : orbitSlice (· ≤ u) J F = H₁ := by
          rw [← couplePerfect_orbitSlice_lt_eq_le hu]
          exact (MatchingSpace.perfect_inj.mp hβ).symm
        refine ⟨hu_eq.symm ▸ hH₁, ?_⟩
        dsimp only [φ]; rw [hu_eq]
        apply PerfectMatching.partnerRight_eq_of_mem
        have hp_not : ∀ a b, (diffPerm J F).SameCycle a b →
            (¬ orbitMin J F a ≤ u ↔ ¬ orbitMin J F b ≤ u) :=
          fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy]
        rw [mem_iff_perfectMatchingEquivPerm_eq, orbitSlice,
          perfectMatchingEquivPerm_hybridPerfect,
          hybridPerm_apply_of_neg hp_not (not_not.mpr (orbitMin_le J F u)),
          perfectMatchingEquivPerm_apply_eq, hz]
  have hinj : Set.InjOn φ ↑S := fun ⟨J₁, F₁⟩ hp₁ ⟨J₂, F₂⟩ hp₂ hφ ↦ by
    obtain ⟨hH₁_1, hu₁⟩ := hspec (J₁, F₁) hp₁
    obtain ⟨hH₁_2, hu₂⟩ := hspec (J₂, F₂) hp₂
    have hu_eq : J₁.partnerRight z₀ = J₂.partnerRight z₀ := by
      dsimp only at hu₁ hu₂; rw [← hu₁, ← hu₂, hφ]
    obtain ⟨rfl, rfl⟩ := orbitSlice_inj (congrArg (fun u m ↦ m ≤ u) hu_eq)
      (hH₁_1.trans hH₁_2.symm) hφ
    rfl
  have hwt : ∀ p ∈ S,
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1 =
        matchingWeight lam H₁.1 * matchingWeight lam (φ p).1 := fun p hp ↦ by
    rw [← matchingWeight_orbitSlice_mul lam (· ≤ p.1.partnerRight z₀) p.1 p.2, (hspec p hp).1]
  calc ∑ p ∈ S, matchingWeight lam p.1.1 * matchingWeight lam p.2.1
      = matchingWeight lam H₁.1 * ∑ p ∈ S, matchingWeight lam (φ p).1 := by
        rw [sum_congr rfl hwt, ← mul_sum]
    _ = matchingWeight lam H₁.1 * ∑ K ∈ S.image φ, matchingWeight lam K.1 := by
        rw [sum_image hinj]
    _ ≤ matchingWeight lam H₁.1 * ∑ K : PerfectMatching n, matchingWeight lam K.1 :=
        mul_le_mul_of_nonneg_left
          (sum_le_univ_sum_of_nonneg fun K ↦ matchingWeight_nonneg hlam K.1)
          (matchingWeight_nonneg hlam H₁.1)
    _ = matchingWeight lam H₁.1 * perfectPartFn lam := by rw [perfectPartFn_def]

private theorem canonicalRoute_eq_of_agree_on_walk {u z : Fin n}
    (I : NearPerfectMatching n u z) (F K : PerfectMatching n)
    (hagree : ∀ m ≤ altPathLen I F,
      perfectMatchingEquivPerm n K (altWalkLeft I F m) =
        perfectMatchingEquivPerm n F (altWalkLeft I F m)) :
    canonicalRoute I K = canonicalRoute I F := by
  have hwalkL : ∀ m ≤ altPathLen I F, altWalkLeft I K m = altWalkLeft I F m := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ altPathLen I F := Nat.le_of_succ_le hm
      have hR : altWalkRight I K m = altWalkRight I F m := by
        rw [altWalkRight_def, ih hm', hagree m hm', ← altWalkRight_def]
      have hne : altWalkRight I F m ≠ z := altWalkRight_ne_z_of_lt I F (Nat.lt_of_succ_le hm)
      rw [altWalkLeft_succ_of_ne I K (hR ▸ hne), altWalkLeft_succ_of_ne I F hne]
      exact NearPerfectMatching.partnerRight_eq_of_mem I
        (by rw [hR]; exact I.partnerRight_mem hne)
  have hwalkR : ∀ m ≤ altPathLen I F, altWalkRight I K m = altWalkRight I F m := fun m hm ↦ by
    rw [altWalkRight_def, hwalkL m hm, hagree m hm, ← altWalkRight_def]
  have hlen : altPathLen I K = altPathLen I F := by
    refine le_antisymm ?_ ?_
    · by_contra hlt; push Not at hlt
      exact altWalkRight_ne_z_of_lt I K hlt
        ((hwalkR _ le_rfl).trans (altWalkRight_altPathLen I F))
    · by_contra hlt; push Not at hlt
      exact altWalkRight_ne_z_of_lt I F hlt
        ((hwalkR _ hlt.le).symm.trans (altWalkRight_altPathLen I K))
  have hrem : ∀ m ≤ altPathLen I F, routeRemovedIEdges I K m = routeRemovedIEdges I F m :=
    fun m hm ↦ by
      rw [routeRemovedIEdges_def, routeRemovedIEdges_def]
      refine Finset.image_congr fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      rw [hwalkL (j + 1) (by omega), hwalkR j (by omega)]
  have hadd : ∀ m ≤ altPathLen I F, routeAddedFEdges I K m = routeAddedFEdges I F m :=
    fun m hm ↦ by
      rw [routeAddedFEdges_def, routeAddedFEdges_def]
      refine Finset.image_congr fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      rw [hwalkL j (by omega), hwalkR j (by omega)]
  have hcpl : couplePerfect I K = couplePerfect I F := by
    apply PerfectMatching.ext
    rw [couplePerfect_edges, couplePerfect_edges, I_symmDiff_altPathEdges,
      I_symmDiff_altPathEdges, ← routeRemovedIEdges_altPathLen, ← routeRemovedIEdges_altPathLen,
      hlen, hrem _ le_rfl]
    congr 1; rw [altPathFEdges_def, altPathFEdges_def, hlen]
    refine Finset.image_congr fun j hj ↦ ?_
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [hwalkL j hj', hwalkR j hj']
  apply List.ext_getElem (by simp [hlen])
  intro i hi₁ hi₂
  simp only [canonicalRoute_length] at hi₁ hi₂
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi₂) with hilt | hieq
  · have hilt' : i ≤ altPathLen I F := Nat.lt_succ_iff.mp hilt
    rw [canonicalRoute_getElem_of_le I K (hlen ▸ hilt'),
      canonicalRoute_getElem_of_le I F hilt']
    apply MatchingSpace.edges_injective
    simp only [MatchingSpace.edges_nearPerfect, routeStep_edges]
    rw [hrem i hilt', hadd i hilt']
  · subst hieq
    have hiK : altPathLen I F + 1 = altPathLen I K + 1 := by omega
    rw [canonicalRoute_getElem_last I F]
    have hlastK := canonicalRoute_getElem_last I K
    simpa [hiK, hcpl] using hlastK

private theorem canonicalRoute_congr_right {u z z' : Fin n}
    {I : NearPerfectMatching n u z} {I' : NearPerfectMatching n u z'}
    (hz : z = z') (hI : I.1 = I'.1) (F : PerfectMatching n) :
    canonicalRoute I F = canonicalRoute I' F := by
  subst hz; obtain rfl : I = I' := NearPerfectMatching.ext hI; rfl

/-- Unnormalized transition-load bound for a right-hole-fixing slide step `IsRightFixedSlideMove`
from `α = MatchingSpace.nearPerfect M₁` (`M₁ : NearPerfectMatching n v z₁`) to `β`, reducing the
perfect-route load over $\mathcal{P} \times \mathcal{P}$ to single-cycle `canonicalRoute` loads
summed over the initial left hole $u_1 \in \mathrm{Fin}\,n$. -/
theorem sum_perfectRoute_slide_le {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) {v z₁ : Fin n} (M₁ : NearPerfectMatching n v z₁)
    {α β : MatchingSpace n} (hα : α = MatchingSpace.nearPerfect M₁)
    (hslide : IsRightFixedSlideMove α β) :
    ∑ p ∈ univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
        (α, β) ∈ (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail),
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1 ≤
    ∑ u₁ : Fin n, lam u₁ z₁ *
      ∑ q ∈ univ.filter (fun q : NearPerfectMatching n u₁ z₁ × PerfectMatching n ↦
          (α, β) ∈ (canonicalRoute q.1 q.2).zip (canonicalRoute q.1 q.2).tail),
        matchingWeight lam q.1.1 * matchingWeight lam q.2.1 := by
  obtain ⟨_, _, _, _, _, M₂, _, _, _, hβ⟩ := (isRightFixedSlideMove_def α β).mp hslide
  set S : Finset (PerfectMatching n × PerfectMatching n) :=
    univ.filter (fun p : PerfectMatching n × PerfectMatching n ↦
      (α, β) ∈ (perfectRoute p.1 p.2).zip (perfectRoute p.1 p.2).tail)
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := univ)
    (g := fun p : PerfectMatching n × PerfectMatching n ↦ orbitMin p.1 p.2 v)
    (fun _ _ ↦ mem_univ _)]
  refine sum_le_sum fun u₁ _ ↦ ?_
  set S_u := S.filter (fun p : PerfectMatching n × PerfectMatching n ↦ orbitMin p.1 p.2 v = u₁)
  set T_u : Finset (NearPerfectMatching n u₁ z₁ × PerfectMatching n) :=
    univ.filter (fun q : NearPerfectMatching n u₁ z₁ × PerfectMatching n ↦
      (α, β) ∈ (canonicalRoute q.1 q.2).zip (canonicalRoute q.1 q.2).tail)
  let K_del (J F : PerfectMatching n) : PerfectMatching n :=
    orbitSlice (fun m ↦ ¬ m < u₁) J F
  have hfib : ∀ p ∈ S_u,
      u₁ ∈ activeOrbitMins p.1 p.2 ∧
        (orbitSlice (· < u₁) p.1 p.2).partnerLeft u₁ = z₁ ∧
        (α, β) ∈ (canonicalRoute (eraseLeft (orbitSlice (· < u₁) p.1 p.2) u₁) p.2).zip
          (canonicalRoute (eraseLeft (orbitSlice (· < u₁) p.1 p.2) u₁) p.2).tail := by
    intro ⟨J, F⟩ hp
    obtain ⟨hpS, horb_v⟩ := mem_filter.mp hp
    dsimp only at horb_v
    obtain ⟨u, hu, hstep⟩ :=
      (mem_zip_tail_perfectRoute_iff J F α β).mp (mem_filter.mp hpS).2
    rcases hstep with ⟨hα', _⟩ | hcr
    · rw [hα] at hα'; exact absurd hα' (MatchingSpace.nearPerfect_ne_perfect _ _)
    · rcases (mem_zip_tail_canonicalRoute_iff _ F α β).mp hcr with ⟨m, hm, hα', _⟩ | ⟨_, hβ'⟩
      · rw [hα] at hα'
        obtain ⟨hv_eq, hz_eq⟩ := MatchingSpace.nearPerfect_eq_holes hα'
        have hsc_JF : (diffPerm J F).SameCycle u v :=
          (sameCycle_orbitSlice_lt_iff hu v).mp
            ((exists_altWalkLeft_eraseLeft_iff_sameCycle _ F u v).mp ⟨m, hm.le, hv_eq.symm⟩)
        have hu_eq : u = u₁ := by
          rw [← horb_v, ← orbitMin_eq_of_sameCycle hsc_JF, (mem_activeOrbitMins_iff.mp hu).1]
        subst hu_eq; exact ⟨hu, hz_eq.symm, hcr⟩
      · rw [hβ] at hβ'; exact absurd hβ' (MatchingSpace.nearPerfect_ne_perfect _ _)
  have hmem_edge : ∀ p : {p // p ∈ S_u}, (u₁, z₁) ∈ (orbitSlice (· < u₁) p.1.1 p.1.2).1 := by
    intro p; rw [← (hfib p.1 p.2).2.1]; exact PerfectMatching.partnerLeft_mem _ u₁
  let ψ (p : {p // p ∈ S_u}) : NearPerfectMatching n u₁ z₁ × PerfectMatching n :=
    ((orbitSlice (· < u₁) p.1.1 p.1.2).eraseEdge (hmem_edge p), K_del p.1.1 p.1.2)
  have hψ_mem : ∀ p : {p // p ∈ S_u}, ψ p ∈ T_u := fun p ↦ by
    obtain ⟨hu, hz, hcr⟩ := hfib p.1 p.2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    set I_cur := (orbitSlice (· < u₁) p.1.1 p.1.2).eraseEdge (hmem_edge p)
    have hcr' : canonicalRoute (eraseLeft (orbitSlice (· < u₁) p.1.1 p.1.2) u₁) p.1.2 =
        canonicalRoute I_cur p.1.2 :=
      canonicalRoute_congr_right hz (by simp [eraseLeft, I_cur, hz]) p.1.2
    have hagree : ∀ m ≤ altPathLen I_cur p.1.2,
        perfectMatchingEquivPerm n (K_del p.1.1 p.1.2) (altWalkLeft I_cur p.1.2 m) =
          perfectMatchingEquivPerm n p.1.2 (altWalkLeft I_cur p.1.2 m) := fun m hm ↦ by
      have hm1 : m ≤ altPathLen (eraseLeft (orbitSlice (· < u₁) p.1.1 p.1.2) u₁) p.1.2 := by
        have hl := congrArg List.length hcr'; simp only [canonicalRoute_length] at hl; omega
      have hI_eq : altWalkLeft I_cur p.1.2 m =
          altWalkLeft (eraseLeft (orbitSlice (· < u₁) p.1.1 p.1.2) u₁) p.1.2 m := by
        have hget := congrArg (fun l ↦ l[m]?) hcr'
        rw [List.getElem?_eq_getElem (by rw [canonicalRoute_length]; omega),
          List.getElem?_eq_getElem (by rw [canonicalRoute_length]; omega),
          Option.some.injEq, canonicalRoute_getElem_of_le _ _ hm1,
          canonicalRoute_getElem_of_le _ _ hm] at hget
        exact (MatchingSpace.nearPerfect_eq_holes hget).1.symm
      have hsc_JF : (diffPerm p.1.1 p.1.2).SameCycle u₁ (altWalkLeft I_cur p.1.2 m) :=
        (sameCycle_orbitSlice_lt_iff hu _).mp (hI_eq ▸
          (exists_altWalkLeft_eraseLeft_iff_sameCycle _ _ u₁ _).mp ⟨m, hm1, rfl⟩)
      have hnot_lt : ¬ orbitMin p.1.1 p.1.2 (altWalkLeft I_cur p.1.2 m) < u₁ := by
        rw [← orbitMin_eq_of_sameCycle hsc_JF, (mem_activeOrbitMins_iff.mp hu).1]
        exact lt_irrefl u₁
      have hp_not : ∀ a b, (diffPerm p.1.1 p.1.2).SameCycle a b →
          (¬ orbitMin p.1.1 p.1.2 a < u₁ ↔ ¬ orbitMin p.1.1 p.1.2 b < u₁) :=
        fun _ _ hxy ↦ by rw [orbitMin_eq_of_sameCycle hxy]
      dsimp only [K_del, orbitSlice]
      rw [perfectMatchingEquivPerm_hybridPerfect, hybridPerm_apply_of_pos hp_not hnot_lt]
    rw [canonicalRoute_eq_of_agree_on_walk I_cur p.1.2 (K_del p.1.1 p.1.2) hagree, ← hcr']
    exact hcr
  have hψ_inj : Function.Injective ψ := fun ⟨⟨J₁, F₁⟩, _⟩ ⟨⟨J₂, F₂⟩, _⟩ hψ ↦ by
    obtain ⟨hI, hK⟩ := Prod.mk.inj hψ
    have hH : orbitSlice (· < u₁) J₁ F₁ = orbitSlice (· < u₁) J₂ F₂ := by
      simpa using congrArg NearPerfectMatching.insertHole hI
    obtain ⟨rfl, rfl⟩ := orbitSlice_inj rfl hH hK; rfl
  have hwt : ∀ p : {p // p ∈ S_u},
      matchingWeight lam p.1.1.1 * matchingWeight lam p.1.2.1 =
        lam u₁ z₁ * (matchingWeight lam (ψ p).1.1 * matchingWeight lam (ψ p).2.1) := fun p ↦ by
    rw [← mul_assoc, PerfectMatching.matchingWeight_eraseEdge lam _ (hmem_edge p),
      ← matchingWeight_orbitSlice_mul lam (· < u₁) p.1.1 p.1.2]
  calc ∑ p ∈ S_u, matchingWeight lam p.1.1 * matchingWeight lam p.2.1
      = lam u₁ z₁ * ∑ p ∈ S_u.attach,
          matchingWeight lam (ψ p).1.1 * matchingWeight lam (ψ p).2.1 := by
        rw [← sum_attach S_u, sum_congr rfl fun p _ ↦ hwt p, ← mul_sum]
    _ = lam u₁ z₁ * ∑ q ∈ S_u.attach.image ψ,
          matchingWeight lam q.1.1 * matchingWeight lam q.2.1 := by rw [sum_image hψ_inj.injOn]
    _ ≤ lam u₁ z₁ * ∑ q ∈ T_u, matchingWeight lam q.1.1 * matchingWeight lam q.2.1 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg
            (fun _ hq ↦ by obtain ⟨p, _, rfl⟩ := mem_image.mp hq; exact hψ_mem p)
            (fun q _ _ ↦ mul_nonneg (matchingWeight_nonneg hlam q.1.1)
              (matchingWeight_nonneg hlam q.2.1)))
          (hlam u₁ z₁)

end Papers.arxiv_2608_26599
