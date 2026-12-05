module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Ingrosso,
   "A Note on Additive Diameter", arXiv:2609.06023 (v1), https://arxiv.org/abs/2609.06023v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric-Group Off-Diagonal Averaging and Greedy Covering

This module formalizes the combinatorial averaging argument for the diagonal action of the
symmetric group $\mathrm{Sym}(n)$ on the set $\Omega = \{(i, j) \in \{1, \dots, n\}^2 : i \neq j\}$
of off-diagonal matrix index pairs, together with the resulting greedy covering iteration and
quantitative cardinality bounds for unions of permuted off-diagonal subsets.

## Main declarations

* `offDiagPairs`: the finite set $\Omega$ of off-diagonal pairs `(i, j)` in `Fin n × Fin n` with
  `i ≠ j`, together with `offDiagPairs_def`, `mem_offDiagPairs_iff`, `card_offDiagPairs`,
  `offDiagPairs_nonempty_iff`, and `card_offDiagPairs_pos`.
* `permMapOffDiagPairs`: the diagonal action $\sigma S = \{(\sigma(i), \sigma(j)) : (i, j) \in S\}$
  of `σ : Equiv.Perm (Fin n)` on `S : Finset (Fin n × Fin n)`, together with
  `permMapOffDiagPairs_def`, `mem_permMapOffDiagPairs_iff`, `mem_permMapOffDiagPairs_iff_exists`,
  `card_permMapOffDiagPairs`, `permMapOffDiagPairs_one`, `permMapOffDiagPairs_mul`, and
  `permMapOffDiagPairs_subset_offDiagPairs`.
* `card_filter_perm_apply_eq_of_mem_offDiagPairs`: for `2 ≤ n` and off-diagonal pairs `(i, j)`
  and `(a, b)`, exactly `(n - 2)!` permutations send `i ↦ a` and `j ↦ b`.
* `sum_card_inter_permMapOffDiagPairs`: the double-counting identity
  $\sum_{\sigma \in S_n} |R \cap \sigma S| = |R| \cdot |S| \cdot (n - 2)!$.
* `exists_mul_card_inter_permMapOffDiagPairs_ge` and
  `exists_card_inter_permMapOffDiagPairs_ge_div`: division-free and real-division forms of the
  symmetric-group off-diagonal averaging inequality $|R \cap \sigma S| \geq |R| |S| / M$.
* `exists_compl_biUnion_permMapOffDiagPairs_card_le`: greedy covering bound producing `r`
  permutations whose union of translates leaves at most $M (1 - |S| / M)^r$ uncovered
  off-diagonal pairs.
* `eighty_two_le_of_nine_div_sq_lt`, `mul_lt_card_div_card_offDiagPairs`,
  `one_le_ceil_four_div_and_eight_mul_le`, `one_sub_card_div_card_offDiagPairs_pow_lt`, and
  `exists_biUnion_permMapOffDiagPairs_card_gt_three_quarters`: quantitative covering estimates
  showing that $r = \lceil 4 / \varepsilon \rceil$ permuted copies cover strictly more than
  $\frac{3}{4} n^2 + \frac{n}{2}$ off-diagonal positions when $0 < \varepsilon < 1 / 3$,
  $n > 9 / \varepsilon^2$, and $|S| > \varepsilon n^2 - (n - 1)$.

## Source correspondence

* Section 3, `\label{lem:averaging}`: `offDiagPairs`, `permMapOffDiagPairs`,
  `card_filter_perm_apply_eq_of_mem_offDiagPairs`, `sum_card_inter_permMapOffDiagPairs`,
  `exists_mul_card_inter_permMapOffDiagPairs_ge`,
  `exists_card_inter_permMapOffDiagPairs_ge_div`.
* Section 3, combinatorial covering core of `\label{prop:corrected53}`:
  `exists_compl_biUnion_permMapOffDiagPairs_card_le`, `eighty_two_le_of_nine_div_sq_lt`,
  `mul_lt_card_div_card_offDiagPairs`, `one_le_ceil_four_div_and_eight_mul_le`,
  `one_sub_card_div_card_offDiagPairs_pow_lt`,
  `exists_biUnion_permMapOffDiagPairs_card_gt_three_quarters`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_06023

section OffDiagPairs

/-- The finite set of off-diagonal index pairs `(i, j)` in `Fin n × Fin n` with `i ≠ j`. -/
def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Explicit filter unfolding of `offDiagPairs`. -/
theorem offDiagPairs_def (n : ℕ) :
    offDiagPairs n = Finset.univ.filter fun p ↦ p.1 ≠ p.2 := by
  rfl

/-- A pair `p` belongs to `offDiagPairs n` if and only if its coordinates are distinct. -/
@[simp, grind =]
theorem mem_offDiagPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ offDiagPairs n ↔ p.1 ≠ p.2 := by
  simp [offDiagPairs]

/-- The number of off-diagonal index pairs in `Fin n × Fin n` is `n * (n - 1)`. -/
@[simp]
theorem card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = n * (n - 1) := by
  have heq : offDiagPairs n = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp [offDiagPairs]
  rw [heq, Finset.offDiag_card]
  simp only [Finset.card_univ, Fintype.card_fin]
  rcases n with _ | n
  · simp
  · simp [Nat.mul_succ]

/-- The off-diagonal index set in `Fin n × Fin n` is nonempty if and only if `2 ≤ n`. -/
theorem offDiagPairs_nonempty_iff {n : ℕ} : (offDiagPairs n).Nonempty ↔ 2 ≤ n := by
  rw [← Finset.card_pos, card_offDiagPairs]
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [Nat.succ_mul]

/-- For `2 ≤ n`, there is at least one off-diagonal index pair in `Fin n × Fin n`. -/
theorem card_offDiagPairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (offDiagPairs n).card :=
  Finset.card_pos.mpr (offDiagPairs_nonempty_iff.mpr hn)

end OffDiagPairs

section PermAction

/-- The diagonal action of a permutation `σ : Equiv.Perm (Fin n)` on a finite set of index pairs,
sending `(i, j)` to `(σ i, σ j)`. -/
def permMapOffDiagPairs {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  S.map ⟨Prod.map σ σ, σ.injective.prodMap σ.injective⟩

/-- Explicit `Finset.map` unfolding of `permMapOffDiagPairs`. -/
theorem permMapOffDiagPairs_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) :
    permMapOffDiagPairs σ S = S.map ⟨Prod.map σ σ, σ.injective.prodMap σ.injective⟩ := by
  rfl

/-- A pair `p` belongs to `permMapOffDiagPairs σ S` if and only if
`(σ.symm p.1, σ.symm p.2) ∈ S`. -/
@[simp, grind =]
theorem mem_permMapOffDiagPairs_iff {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} {p : Fin n × Fin n} :
    p ∈ permMapOffDiagPairs σ S ↔ (σ.symm p.1, σ.symm p.2) ∈ S := by
  rcases p with ⟨p₁, p₂⟩
  simp only [permMapOffDiagPairs, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists,
    Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    simpa using hab
  · intro hp
    exact ⟨σ.symm p₁, σ.symm p₂, hp, σ.apply_symm_apply p₁, σ.apply_symm_apply p₂⟩

/-- Membership in `permMapOffDiagPairs σ S` expressed as an explicit existential over `S`. -/
theorem mem_permMapOffDiagPairs_iff_exists {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} {p : Fin n × Fin n} :
    p ∈ permMapOffDiagPairs σ S ↔ ∃ q ∈ S, (σ q.1, σ q.2) = p := by
  simp [permMapOffDiagPairs]

/-- The diagonal permutation action preserves the cardinality of any finite set of index pairs. -/
@[simp]
theorem card_permMapOffDiagPairs {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) :
    (permMapOffDiagPairs σ S).card = S.card :=
  Finset.card_map _

/-- The identity permutation acts trivially on finite sets of index pairs. -/
@[simp]
theorem permMapOffDiagPairs_one {n : ℕ} (S : Finset (Fin n × Fin n)) :
    permMapOffDiagPairs (1 : Equiv.Perm (Fin n)) S = S := by
  ext p
  simp [Equiv.Perm.one_def]

/-- The diagonal action on index pairs satisfies
`permMapOffDiagPairs (σ * τ) S = permMapOffDiagPairs σ (permMapOffDiagPairs τ S)`. -/
theorem permMapOffDiagPairs_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) :
    permMapOffDiagPairs (σ * τ) S = permMapOffDiagPairs σ (permMapOffDiagPairs τ S) := by
  ext p
  simp [Equiv.Perm.mul_def]

/-- Permuting an off-diagonal subset `S ⊆ offDiagPairs n` preserves off-diagonality. -/
theorem permMapOffDiagPairs_subset_offDiagPairs {n : ℕ} (σ : Equiv.Perm (Fin n))
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ offDiagPairs n) :
    permMapOffDiagPairs σ S ⊆ offDiagPairs n := by
  intro p hp
  rw [mem_permMapOffDiagPairs_iff] at hp
  have hp' : σ.symm p.1 ≠ σ.symm p.2 := mem_offDiagPairs_iff.mp (hS hp)
  rw [mem_offDiagPairs_iff]
  intro heq
  exact hp' (congrArg σ.symm heq)

private lemma exists_perm_apply_eq_of_ne {n : ℕ} {i j a b : Fin n}
    (hij : i ≠ j) (hab : a ≠ b) :
    ∃ τ : Equiv.Perm (Fin n), τ i = a ∧ τ j = b := by
  classical
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i a
  have hτ₁i : τ₁ i = a := Equiv.swap_apply_left i a
  have hja : τ₁ j ≠ a := by
    intro hEq
    exact hij (τ₁.injective (hτ₁i.trans hEq.symm))
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ j) b
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, hτ₁i, τ₂]
    exact Equiv.swap_apply_of_ne_of_ne hja.symm hab
  · simp only [Equiv.Perm.mul_apply, τ₂]
    exact Equiv.swap_apply_left (τ₁ j) b

private lemma card_filter_apply_eq_congr {n : ℕ} {i j a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a ∧ σ j = b).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = c ∧ σ j = d).card := by
  obtain ⟨τ, hτa, hτb⟩ := exists_perm_apply_eq_of_ne hab hcd
  refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ.1, hσ.2]
    exact ⟨hτa, hτb⟩
  · intro σ₁ _ σ₂ _ hEq
    exact mul_left_cancel hEq
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨τ⁻¹ * σ, ?_, mul_inv_cancel_left τ σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
      Equiv.Perm.coe_inv]
    rw [hσ.1, hσ.2, ← hτa, ← hτb, τ.symm_apply_apply, τ.symm_apply_apply]
    exact ⟨rfl, rfl⟩

/-- Given two off-diagonal pairs `(i, j)` and `(a, b)` in `Fin n × Fin n` with `2 ≤ n`,
exactly `(n - 2)!` permutations of `Fin n` send `i` to `a` and `j` to `b`. -/
theorem card_filter_perm_apply_eq_of_mem_offDiagPairs {n : ℕ} (hn : 2 ≤ n)
    {i j a b : Fin n} (hij : (i, j) ∈ offDiagPairs n)
    (hab : (a, b) ∈ offDiagPairs n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a ∧ σ j = b).card =
      (n - 2).factorial := by
  have hij' : i ≠ j := mem_offDiagPairs_iff.mp hij
  have hab' : a ≠ b := mem_offDiagPairs_iff.mp hab
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (σ i, σ j) ∈ offDiagPairs n := by
    intro σ _
    exact mem_offDiagPairs_iff.mpr (σ.injective.ne hij')
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Prod.ext_iff] at hpart
  have hconst : ∀ p ∈ offDiagPairs n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = p.1 ∧ σ j = p.2).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a ∧ σ j = b).card := by
    intro p hp
    exact card_filter_apply_eq_congr (mem_offDiagPairs_iff.mp hp) hab'
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_offDiagPairs]
    at hpart
  rcases n with _ | _ | k
  · omega
  · omega
  · simp only [Nat.add_sub_cancel] at hpart ⊢
    have hfac : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.mul_assoc]
    rw [hfac] at hpart
    have hpos : 0 < (k + 2) * (k + 1) := by positivity
    exact (Nat.eq_of_mul_eq_mul_left hpos hpart).symm

/-- Double-counting identity for the symmetric-group action on off-diagonal pairs:
summing `(R ∩ permMapOffDiagPairs σ S).card` over all permutations `σ` yields
`R.card * S.card * (n - 2).factorial`. -/
theorem sum_card_inter_permMapOffDiagPairs {n : ℕ} (hn : 2 ≤ n)
    {R S : Finset (Fin n × Fin n)} (hR : R ⊆ offDiagPairs n)
    (hS : S ⊆ offDiagPairs n) :
    (∑ σ : Equiv.Perm (Fin n), (R ∩ permMapOffDiagPairs σ S).card) =
      R.card * S.card * (n - 2).factorial := by
  have hinter : ∀ σ : Equiv.Perm (Fin n),
      (R ∩ permMapOffDiagPairs σ S).card =
        ∑ x ∈ R, ∑ y ∈ S, if σ y.1 = x.1 ∧ σ y.2 = x.2 then 1 else 0 := by
    intro σ
    have hfilter : R ∩ permMapOffDiagPairs σ S = R.filter (· ∈ permMapOffDiagPairs σ S) := by
      ext x
      simp
    rw [hfilter, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hiff : ∀ y : Fin n × Fin n,
        (σ y.1 = x.1 ∧ σ y.2 = x.2) ↔ y = (σ.symm x.1, σ.symm x.2) := by
      intro ⟨y₁, y₂⟩
      simp only [Prod.mk.injEq, ← Equiv.eq_symm_apply]
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    simp [mem_permMapOffDiagPairs_iff]
  simp_rw [hinter]
  rw [Finset.sum_comm]
  have hswap :
      (∑ x ∈ R, ∑ σ : Equiv.Perm (Fin n), ∑ y ∈ S,
          if σ y.1 = x.1 ∧ σ y.2 = x.2 then 1 else 0) =
        ∑ x ∈ R, ∑ y ∈ S,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ y.1 = x.1 ∧ σ y.2 = x.2).card := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.card_filter]
  rw [hswap]
  have hinner :
      ∀ x ∈ R,
        (∑ y ∈ S,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ y.1 = x.1 ∧ σ y.2 = x.2).card) =
          S.card * (n - 2).factorial := by
    intro x hx
    have hconst : ∀ y ∈ S,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ y.1 = x.1 ∧ σ y.2 = x.2).card =
          (n - 2).factorial := fun y hy ↦
      card_filter_perm_apply_eq_of_mem_offDiagPairs hn (hS hy) (hR hx)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.mul_assoc]

/-- Division-free symmetric-group averaging over off-diagonal index pairs: for any subsets
`R, S ⊆ offDiagPairs n`, some permutation `σ` satisfies
`R.card * S.card ≤ (offDiagPairs n).card * (R ∩ permMapOffDiagPairs σ S).card`. -/
theorem exists_mul_card_inter_permMapOffDiagPairs_ge {n : ℕ}
    {R S : Finset (Fin n × Fin n)} (hR : R ⊆ offDiagPairs n)
    (hS : S ⊆ offDiagPairs n) :
    ∃ σ : Equiv.Perm (Fin n),
      R.card * S.card ≤ (offDiagPairs n).card * (R ∩ permMapOffDiagPairs σ S).card := by
  rcases lt_or_ge n 2 with hn | hn
  · have hemp : offDiagPairs n = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, offDiagPairs_nonempty_iff]
      omega
    rw [hemp, Finset.subset_empty] at hR
    exact ⟨1, by simp [hR]⟩
  · by_contra! hlt
    have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ 1⟩
    have hsum_lt :
        (∑ σ : Equiv.Perm (Fin n),
            (offDiagPairs n).card * (R ∩ permMapOffDiagPairs σ S).card) <
          ∑ _σ : Equiv.Perm (Fin n), R.card * S.card :=
      Finset.sum_lt_sum_of_nonempty hne fun σ _ ↦ hlt σ
    rw [← Finset.mul_sum, sum_card_inter_permMapOffDiagPairs hn hR hS, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
      card_offDiagPairs] at hsum_lt
    rcases n with _ | _ | k
    · omega
    · omega
    · simp only [Nat.add_sub_cancel] at hsum_lt
      have hfac : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
        rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.mul_assoc]
      rw [hfac] at hsum_lt
      have heq :
          (k + 2) * (k + 1) * (R.card * S.card * k.factorial) =
            (k + 2) * (k + 1) * k.factorial * (R.card * S.card) := by ring
      exact (lt_irrefl _ (heq ▸ hsum_lt))

/-- Symmetric-group averaging over off-diagonal index pairs: for `2 ≤ n` and any subsets
`R, S ⊆ offDiagPairs n`, some permutation `σ` satisfies
`(R.card * S.card) / (offDiagPairs n).card ≤ (R ∩ permMapOffDiagPairs σ S).card`. -/
theorem exists_card_inter_permMapOffDiagPairs_ge_div {n : ℕ} (hn : 2 ≤ n)
    {R S : Finset (Fin n × Fin n)} (hR : R ⊆ offDiagPairs n)
    (hS : S ⊆ offDiagPairs n) :
    ∃ σ : Equiv.Perm (Fin n),
      ((R.card : ℝ) * (S.card : ℝ)) / ((offDiagPairs n).card : ℝ) ≤
        ((R ∩ permMapOffDiagPairs σ S).card : ℝ) := by
  obtain ⟨σ, hσ⟩ := exists_mul_card_inter_permMapOffDiagPairs_ge hR hS
  refine ⟨σ, ?_⟩
  have hM : (0 : ℝ) < ((offDiagPairs n).card : ℝ) :=
    Nat.cast_pos.mpr (card_offDiagPairs_pos hn)
  rw [div_le_iff₀ hM, mul_comm ((R ∩ permMapOffDiagPairs σ S).card : ℝ)]
  exact_mod_cast hσ

/-- Greedy covering iteration on `offDiagPairs n`: for `2 ≤ n`, any subset
`S ⊆ offDiagPairs n`, and any `r : ℕ`, there exist `r` permutations whose union of
translates of `S` leaves at most `M * (1 - S.card / M) ^ r` off-diagonal pairs uncovered,
where `M = (offDiagPairs n).card`. -/
theorem exists_compl_biUnion_permMapOffDiagPairs_card_le {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ offDiagPairs n) (r : ℕ) :
    ∃ σ : Fin r → Equiv.Perm (Fin n),
      ((offDiagPairs n \ Finset.univ.biUnion (fun j ↦ permMapOffDiagPairs (σ j) S)).card : ℝ) ≤
        ((offDiagPairs n).card : ℝ) *
          (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) ^ r := by
  have hM : (0 : ℝ) < ((offDiagPairs n).card : ℝ) :=
    Nat.cast_pos.mpr (card_offDiagPairs_pos hn)
  have hα_le : (S.card : ℝ) / ((offDiagPairs n).card : ℝ) ≤ 1 := by
    rw [div_le_one hM]
    exact_mod_cast Finset.card_le_card hS
  induction r with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ r ih =>
    obtain ⟨σ, hσ⟩ := ih
    let U : Finset (Fin n × Fin n) := Finset.univ.biUnion fun j ↦ permMapOffDiagPairs (σ j) S
    let R : Finset (Fin n × Fin n) := offDiagPairs n \ U
    obtain ⟨τ, hτ⟩ := exists_card_inter_permMapOffDiagPairs_ge_div hn Finset.sdiff_subset hS
    let σ' : Fin (r + 1) → Equiv.Perm (Fin n) := Fin.cases τ (fun j ↦ σ j)
    refine ⟨σ', ?_⟩
    have hset :
        offDiagPairs n \
            Finset.univ.biUnion (fun j ↦ permMapOffDiagPairs (σ' j) S) =
          R \ permMapOffDiagPairs τ S := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Fin.exists_fin_succ, R, U, σ', Fin.cases_zero, Fin.cases_succ]
      tauto
    rw [hset]
    have hsdiff_nat :
        (R \ permMapOffDiagPairs τ S).card + (R ∩ permMapOffDiagPairs τ S).card = R.card :=
      Finset.card_sdiff_add_card_inter R (permMapOffDiagPairs τ S)
    have hsdiff :
        ((R \ permMapOffDiagPairs τ S).card : ℝ) =
          (R.card : ℝ) - ((R ∩ permMapOffDiagPairs τ S).card : ℝ) := by
      have hcast :
          ((R \ permMapOffDiagPairs τ S).card : ℝ) + ((R ∩ permMapOffDiagPairs τ S).card : ℝ) =
            (R.card : ℝ) := by exact_mod_cast hsdiff_nat
      exact eq_sub_of_add_eq hcast
    have hstep1 :
        ((R \ permMapOffDiagPairs τ S).card : ℝ) ≤
          (R.card : ℝ) * (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) := by
      calc
        ((R \ permMapOffDiagPairs τ S).card : ℝ)
            = (R.card : ℝ) - ((R ∩ permMapOffDiagPairs τ S).card : ℝ) := hsdiff
        _ ≤ (R.card : ℝ) -
              ((R.card : ℝ) * (S.card : ℝ)) / ((offDiagPairs n).card : ℝ) :=
          sub_le_sub_left hτ (R.card : ℝ)
        _ = (R.card : ℝ) * (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) := by ring
    have hstep2 :
        (R.card : ℝ) * (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) ≤
          ((offDiagPairs n).card : ℝ) *
            (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) ^ r *
            (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) :=
      mul_le_mul_of_nonneg_right hσ (sub_nonneg.mpr hα_le)
    calc
      ((R \ permMapOffDiagPairs τ S).card : ℝ)
          ≤ ((offDiagPairs n).card : ℝ) *
              (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) ^ r *
              (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) :=
        hstep1.trans hstep2
      _ = ((offDiagPairs n).card : ℝ) *
            (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) ^ (r + 1) := by
        rw [pow_succ, mul_assoc]

end PermAction

section QuantitativeCovering

private lemma one_add_mul_le_pow_of_nonneg {a : ℝ} (ha : 0 ≤ a) (r : ℕ) :
    1 + (r : ℝ) * a ≤ (1 + a) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 + (r : ℝ) * a) * (1 + a) ≤ (1 + a) ^ r * (1 + a) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (r : ℝ) * a ^ 2 := by positivity
    nlinarith

/-- If `0 < ε < 1 / 3` and `9 / ε ^ 2 < n`, then `82 ≤ n`. -/
theorem eighty_two_le_of_nine_div_sq_lt {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) (hn : 9 / ε ^ 2 < (n : ℝ)) :
    82 ≤ n := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hn_pos : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have h9 : 9 < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ hε2_pos).mp hn
  have hε2_lt : ε ^ 2 < 1 / 9 := by nlinarith
  have h81 : (81 : ℝ) < (n : ℝ) := by nlinarith
  have h81_nat : 81 < n := by exact_mod_cast h81
  omega

/-- Under `0 < ε < 1 / 3`, `9 / ε ^ 2 < n`, and `ε * n ^ 2 - (n - 1) < S.card`, the off-diagonal
density `S.card / (offDiagPairs n).card` exceeds `(26 / 27) * ε`. -/
theorem mul_lt_card_div_card_offDiagPairs {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) (hn : 9 / ε ^ 2 < (n : ℝ))
    {S : Finset (Fin n × Fin n)}
    (hScard : ε * (n : ℝ) ^ 2 - ((n : ℝ) - 1) < (S.card : ℝ)) :
    (26 : ℝ) / 27 * ε < (S.card : ℝ) / ((offDiagPairs n).card : ℝ) := by
  have hn82 : 82 ≤ n := eighty_two_le_of_nine_div_sq_lt hε0 hε3 hn
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hM_eq : ((offDiagPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [card_offDiagPairs, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  have hM_pos : 0 < ((offDiagPairs n).card : ℝ) :=
    Nat.cast_pos.mpr (card_offDiagPairs_pos hn2)
  rw [lt_div_iff₀ hM_pos, hM_eq]
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hn_pos : 0 < (n : ℝ) := by positivity
  have h9 : 9 < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ hε2_pos).mp hn
  have h27 : 27 < ε * (n : ℝ) := by nlinarith
  have h27n : 27 * (n : ℝ) < ε * (n : ℝ) ^ 2 := by nlinarith
  have hεn_pos : 0 < ε * (n : ℝ) := by positivity
  nlinarith

/-- For `0 < ε`, the step count `r = ⌈4 / ε⌉₊` satisfies `1 ≤ r` and `8 * r ≤ 32 / ε + 8`. -/
theorem one_le_ceil_four_div_and_eight_mul_le {ε : ℝ} (hε0 : 0 < ε) :
    1 ≤ ⌈(4 : ℝ) / ε⌉₊ ∧ ((8 * ⌈(4 : ℝ) / ε⌉₊ : ℕ) : ℝ) ≤ 32 / ε + 8 := by
  have hdiv_pos : (0 : ℝ) < 4 / ε := by positivity
  refine ⟨Nat.ceil_pos.mpr hdiv_pos, ?_⟩
  have hlt : (⌈(4 : ℝ) / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one hdiv_pos.le
  have hring : 8 * ((4 : ℝ) / ε + 1) = 32 / ε + 8 := by ring
  push_cast
  linarith

/-- Under `0 < ε < 1 / 3`, `9 / ε ^ 2 < n`, `S ⊆ offDiagPairs n`, and
`ε * n ^ 2 - (n - 1) < S.card`, the uncovered proportion factor after `r = ⌈4 / ε⌉₊` greedy steps
satisfies `(1 - S.card / (offDiagPairs n).card) ^ r < 2 / 9`. -/
theorem one_sub_card_div_card_offDiagPairs_pow_lt {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) (hn : 9 / ε ^ 2 < (n : ℝ))
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ offDiagPairs n)
    (hScard : ε * (n : ℝ) ^ 2 - ((n : ℝ) - 1) < (S.card : ℝ)) :
    (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) ^ ⌈(4 : ℝ) / ε⌉₊ < (2 : ℝ) / 9 := by
  set α : ℝ := (S.card : ℝ) / ((offDiagPairs n).card : ℝ)
  set r : ℕ := ⌈(4 : ℝ) / ε⌉₊
  have hn82 : 82 ≤ n := eighty_two_le_of_nine_div_sq_lt hε0 hε3 hn
  have hM_pos : 0 < ((offDiagPairs n).card : ℝ) :=
    Nat.cast_pos.mpr (card_offDiagPairs_pos (by omega))
  have hα_gt : (26 : ℝ) / 27 * ε < α :=
    mul_lt_card_div_card_offDiagPairs hε0 hε3 hn hScard
  have hα_pos : 0 < α := lt_trans (by positivity) hα_gt
  have hα_le : α ≤ 1 := by
    rw [div_le_one hM_pos]
    exact_mod_cast Finset.card_le_card hS
  have hr_ge : (4 : ℝ) / ε ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
  have hrα : (104 : ℝ) / 27 < (r : ℝ) * α := by
    have h1 : (4 : ℝ) / ε * ((26 : ℝ) / 27 * ε) ≤ (r : ℝ) * ((26 : ℝ) / 27 * ε) :=
      mul_le_mul_of_nonneg_right hr_ge (by positivity)
    have h2 : (r : ℝ) * ((26 : ℝ) / 27 * ε) < (r : ℝ) * α :=
      mul_lt_mul_of_pos_left hα_gt hr_pos
    have h3 : (4 : ℝ) / ε * ((26 : ℝ) / 27 * ε) = 104 / 27 := by
      field_simp [hε0.ne']
      ring
    linarith
  have hbern : 1 + (r : ℝ) * α ≤ (1 + α) ^ r := one_add_mul_le_pow_of_nonneg hα_pos.le r
  have hprod_le : (1 - α) ^ r * (1 + (r : ℝ) * α) ≤ 1 := by
    calc
      (1 - α) ^ r * (1 + (r : ℝ) * α)
          ≤ (1 - α) ^ r * (1 + α) ^ r :=
        mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) r)
      _ = ((1 - α) * (1 + α)) ^ r := (mul_pow (1 - α) (1 + α) r).symm
      _ = (1 - α ^ 2) ^ r := by ring_nf
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  by_contra! hge
  have hgt : 1 < (1 - α) ^ r * (1 + (r : ℝ) * α) := by nlinarith
  linarith

/-- If `0 < ε < 1 / 3`, `9 / ε ^ 2 < n`, `S ⊆ offDiagPairs n`, and
`ε * n ^ 2 - (n - 1) < S.card`, then for `r = ⌈4 / ε⌉₊` one has `1 ≤ r`, `8 * r ≤ 32 / ε + 8`,
and there exist `r` permutations whose union of translates of `S` lies in `offDiagPairs n`
and has cardinality strictly greater than `3 * n ^ 2 / 4 + n / 2`. -/
theorem exists_biUnion_permMapOffDiagPairs_card_gt_three_quarters {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) (hn : 9 / ε ^ 2 < (n : ℝ))
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ offDiagPairs n)
    (hScard : ε * (n : ℝ) ^ 2 - ((n : ℝ) - 1) < (S.card : ℝ)) :
    let r := ⌈(4 : ℝ) / ε⌉₊
    1 ≤ r ∧ ((8 * r : ℕ) : ℝ) ≤ 32 / ε + 8 ∧
      ∃ σ : Fin r → Equiv.Perm (Fin n),
        Finset.univ.biUnion (fun j ↦ permMapOffDiagPairs (σ j) S) ⊆ offDiagPairs n ∧
          (3 : ℝ) * (n : ℝ) ^ 2 / 4 + (n : ℝ) / 2 <
            ((Finset.univ.biUnion (fun j ↦ permMapOffDiagPairs (σ j) S)).card : ℝ) := by
  intro r
  obtain ⟨hr1, hr8⟩ := one_le_ceil_four_div_and_eight_mul_le hε0
  refine ⟨hr1, hr8, ?_⟩
  have hn82 : 82 ≤ n := eighty_two_le_of_nine_div_sq_lt hε0 hε3 hn
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨σ, hσ⟩ := exists_compl_biUnion_permMapOffDiagPairs_card_le hn2 hS r
  have hsub :
      Finset.univ.biUnion (fun j ↦ permMapOffDiagPairs (σ j) S) ⊆ offDiagPairs n :=
    Finset.biUnion_subset.mpr fun j _ ↦ permMapOffDiagPairs_subset_offDiagPairs (σ j) hS
  refine ⟨σ, hsub, ?_⟩
  set U : Finset (Fin n × Fin n) := Finset.univ.biUnion fun j ↦ permMapOffDiagPairs (σ j) S
  have hcard_add_nat :
      (offDiagPairs n \ U).card + U.card = (offDiagPairs n).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hcard_add :
      ((offDiagPairs n \ U).card : ℝ) + (U.card : ℝ) =
        ((offDiagPairs n).card : ℝ) := by
    exact_mod_cast hcard_add_nat
  have hM_pos : 0 < ((offDiagPairs n).card : ℝ) :=
    Nat.cast_pos.mpr (card_offDiagPairs_pos hn2)
  have hpow :
      (1 - (S.card : ℝ) / ((offDiagPairs n).card : ℝ)) ^ r < (2 : ℝ) / 9 :=
    one_sub_card_div_card_offDiagPairs_pow_lt hε0 hε3 hn hS hScard
  have hcompl_lt :
      ((offDiagPairs n \ U).card : ℝ) < ((offDiagPairs n).card : ℝ) * (2 / 9) :=
    lt_of_le_of_lt hσ (mul_lt_mul_of_pos_left hpow hM_pos)
  have hM_eq : ((offDiagPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [card_offDiagPairs, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  have hn82_real : (82 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn82
  nlinarith

end QuantitativeCovering

end Papers.arxiv_2609_06023
