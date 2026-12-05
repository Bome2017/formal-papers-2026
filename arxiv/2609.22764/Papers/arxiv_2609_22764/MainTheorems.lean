module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Gong, Yuan Lu, Yong Yang, Michael
   Ruofan Zeng, "On Intersections of System Normalizers", arXiv:2609.22764,
   https://arxiv.org/abs/2609.22764v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22764.FrattiniQuotient
public import Papers.arxiv_2609_22764.SystemNormalizerIntersection

/-!
# Main Theorems and Unboundedness Corollaries for $G_{m,q}$

This module formalizes the main theorems and closing remark of Ting Gong, Yuan Lu, Yong Yang, and
Michael Ruofan Zeng, *"On Intersections of System Normalizers"* (`arXiv:2609.22764`):

1. **Order of the hypercenter of the Frattini quotient (`card_hypercenter_quotient_frattini`)
   and the $m = 1$ specialization (`rem_m1`)**:
   For every odd prime power $q$ and $m \ge 1$, $|Z_\infty(G_{m,q}/\Phi(G_{m,q}))| = q^m$.
   When $m = 1$, $G_{1,q}$ has order $2q^3$, $q^2$ system normalizers, minimum intersection count
   $2$, $|\Phi(G_{1,q})| = q$, and $|Z_\infty(G_{1,q}/\Phi(G_{1,q}))| = q$.
2. **Main structural theorem (`paperGroup_thm_A`, `thm_A`)**:
   For every odd prime power $q$ and every integer $m \ge 1$, $G_{m,q}$ is a finite metabelian
   group of order $2q^{2m+1}$ with $Z_\infty(G_{m,q}) = 1$, $|\Phi(G_{m,q})| = q$, minimum
   system-normalizer intersection count $m + 1$ for $G_{m,q}$, and minimum intersection count $2$
   for $G_{m,q}/\Phi(G_{m,q})$.
3. **Unboundedness corollaries (`cor_unbounded_fixed_frattini_card`, `cor_unbounded_solvable`,
   `cor_unbounded_function_of_frattini_card`, `cor_unbounded`)**:
   For every odd prime power $q$, no bound exists on the minimum number of system normalizers
   whose intersection equals the hypercenter among finite metabelian groups $G$ with
   $|\Phi(G)| = q$; consequently no absolute bound exists for finite solvable groups, and no bound
   can depend solely on $|\Phi(G)|$.
4. **Concrete non-degenerate witnesses (`witness_paperGroup_three_one`,
   `witness_paperGroup_three_two`)**:
   Explicit verification on $G_{1,3}$ (order $54$, $9$ system normalizers, minimum count $2$) and
   $G_{2,3}$ (order $486$, $27$ system normalizers, minimum count $3$).

## Main declarations

- `card_hypercenter_quotient_frattini_field`, `card_hypercenter_quotient_frattini`, `rem_m1`
- `paperGroup_thm_A`, `thm_A`
- `cor_unbounded_fixed_frattini_card`, `cor_unbounded_solvable`,
  `cor_unbounded_function_of_frattini_card`, `cor_unbounded`
- `witness_paperGroup_three_one`, `witness_paperGroup_three_two`

## Source correspondence

- `On_Intersections_of_System_Normalizers_2_.tex`:
  - Section 1, `\label{thm:A}` (lines 56–63) and Section 3.2 (lines 308–310):
    `paperGroup_thm_A`, `thm_A`.
  - Section 1, `\label{cor:unbounded}` (lines 65–67) and Section 3.2 (lines 312–314):
    `cor_unbounded_fixed_frattini_card`, `cor_unbounded_solvable`,
    `cor_unbounded_function_of_frattini_card`, `cor_unbounded`.
  - Section 3.2, `\label{rem:m1}` (lines 304–306):
    `card_hypercenter_quotient_frattini_field`, `card_hypercenter_quotient_frattini`, `rem_m1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_22764

open PaperLib

/-! ### 1. Hypercenter of the Frattini quotient and the $m = 1$ case -/

section MainResults

/-- For any finite field $F$ with $2 \ne 0$ and any $m \ge 1$, the hypercenter of the Frattini
quotient `ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m)` has cardinality $|F|^m$. -/
theorem card_hypercenter_quotient_frattini_field (F : Type*) [Field F] [Finite F] {m : ℕ}
    (hm : 1 ≤ m) (h2 : (2 : F) ≠ 0) :
    Nat.card (Subgroup.hypercenter (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m))) =
      (Nat.card F) ^ m := by
  have hfrat : frattini (ShearAffineGroup F m) = LSub F m := (prop_frattini F hm h2).1
  let e : (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m)) ≃*
      (ShearAffineGroup F m ⧸ LSub F m) := QuotientGroup.quotientMulEquivOfEq hfrat
  have hmap :
      (Subgroup.hypercenter (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m))).map
        (e : (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m)) →*
          (ShearAffineGroup F m ⧸ LSub F m)) =
      Subgroup.hypercenter (ShearAffineGroup F m ⧸ LSub F m) :=
    Subgroup.map_hypercenter_mulEquiv e
  have hcard_map :
      Nat.card ((Subgroup.hypercenter (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m))).map
        (e : (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m)) →*
          (ShearAffineGroup F m ⧸ LSub F m))) =
        Nat.card (Subgroup.hypercenter (ShearAffineGroup F m ⧸ frattini (ShearAffineGroup F m))) :=
    Nat.card_congr (e.subgroupMap _).symm.toEquiv
  rw [← hcard_map, hmap]
  exact (prop_quotient F hm h2).2.1

/-- For every odd prime power $q$ and $m \ge 1$, the hypercenter of `PaperGroup q m hq` modulo its
Frattini subgroup has cardinality $q^m$. -/
theorem card_hypercenter_quotient_frattini {q m : ℕ} (hq : IsPrimePow q) (hodd : Odd q)
    (hm : 1 ≤ m) :
    Nat.card (Subgroup.hypercenter (PaperGroup q m hq ⧸ frattini (PaperGroup q m hq))) =
      q ^ m := by
  have h := card_hypercenter_quotient_frattini_field (PrimePowField q hq) hm
    (two_ne_zero_primePowField hq hodd)
  rwa [card_primePowField hq] at h

/-- When $m = 1$ and $q$ is an odd prime power, `PaperGroup q 1 hq` has order $2q^3$, $q^2$
system normalizers, minimum system-normalizer intersection count $2$, $|\Phi(G_{1,q})| = q$, and
$|Z_\infty(G_{1,q} / \Phi(G_{1,q}))| = q$. -/
theorem rem_m1 {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q) :
    Nat.card (PaperGroup q 1 hq) = 2 * q ^ 3 ∧
    Nat.card { D : Subgroup (PaperGroup q 1 hq) // D.IsSystemNormalizer } = q ^ 2 ∧
    Group.minSystemNormalizerInterCount (PaperGroup q 1 hq) = 2 ∧
    Nat.card (frattini (PaperGroup q 1 hq)) = q ∧
    Nat.card (Subgroup.hypercenter (PaperGroup q 1 hq ⧸ frattini (PaperGroup q 1 hq))) = q := by
  obtain ⟨_, hcard, _, _, hsys_card⟩ := lem_affine_primePow (m := 1) hq hodd
  have hmin := prop_minimum_primePow (m := 1) hq hodd le_rfl
  obtain ⟨_, hfrat_card, _⟩ := prop_frattini_primePow (m := 1) hq hodd le_rfl
  have hhyperQ := card_hypercenter_quotient_frattini (m := 1) hq hodd le_rfl
  rw [pow_one] at hhyperQ
  exact ⟨hcard, hsys_card, hmin, hfrat_card, hhyperQ⟩

/-! ### 2. Main structural properties of $G_{m,q}$ -/

/-- For every odd prime power $q$ and every integer $m \ge 1$, the constructed group
`PaperGroup q m hq` is finite and metabelian of order $2q^{2m+1}$ with $Z_\infty(G_{m,q}) = \bot$,
$|\Phi(G_{m,q})| = q$, minimum system-normalizer intersection count $m + 1$ in $G_{m,q}$, and
minimum intersection count $2$ in $G_{m,q} / \Phi(G_{m,q})$. -/
theorem paperGroup_thm_A {q m : ℕ} (hq : IsPrimePow q) (hodd : Odd q) (hm : 1 ≤ m) :
    Group.IsMetabelian (PaperGroup q m hq) ∧
    Nat.card (PaperGroup q m hq) = 2 * q ^ (2 * m + 1) ∧
    Subgroup.hypercenter (PaperGroup q m hq) = ⊥ ∧
    Nat.card (frattini (PaperGroup q m hq)) = q ∧
    Group.minSystemNormalizerInterCount (PaperGroup q m hq) = m + 1 ∧
    Group.minSystemNormalizerInterCount (PaperGroup q m hq ⧸ frattini (PaperGroup q m hq)) = 2 := by
  obtain ⟨hmet, hcard, hhyper, _, _⟩ := lem_affine_primePow (m := m) hq hodd
  obtain ⟨_, hfrat, _⟩ := prop_frattini_primePow hq hodd hm
  have hmin := prop_minimum_primePow hq hodd hm
  obtain ⟨_, _, hminQ⟩ := prop_quotient_primePow hq hodd hm
  exact ⟨hmet, hcard, hhyper, hfrat, hmin, hminQ⟩

/-- For every odd prime power $q$ and every integer $m \ge 1$, there exists a finite metabelian
group $G$ such that $|G| = 2q^{2m+1}$, $Z_\infty(G) = 1$, $|\Phi(G)| = q$, the least number of
system normalizers whose intersection equals the hypercenter is $m + 1$, and for $G / \Phi(G)$
the least number is $2$. -/
theorem thm_A :
    ∀ q m : ℕ, IsPrimePow q → Odd q → 1 ≤ m →
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        Group.IsMetabelian G ∧
        Nat.card G = 2 * q ^ (2 * m + 1) ∧
        Subgroup.hypercenter G = ⊥ ∧
        Nat.card (frattini G) = q ∧
        Group.minSystemNormalizerInterCount G = m + 1 ∧
        Group.minSystemNormalizerInterCount (G ⧸ frattini G) = 2 := by
  intro q m hq hodd hm
  exact ⟨PaperGroup q m hq, inferInstance, inferInstance, paperGroup_thm_A hq hodd hm⟩

/-! ### 3. Unboundedness results -/

/-- For every odd prime power $q$, there is no upper bound on the minimum number of system
normalizers needed to intersect in the hypercenter among finite metabelian groups $G$ with
$|\Phi(G)| = q$. -/
theorem cor_unbounded_fixed_frattini_card :
    ∀ q : ℕ, IsPrimePow q → Odd q → ∀ N : ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        Group.IsMetabelian G ∧
        Nat.card (frattini G) = q ∧
        N < Group.minSystemNormalizerInterCount G := by
  intro q hq hodd N
  have hm : 1 ≤ N + 1 := Nat.le_add_left 1 N
  obtain ⟨G, hGrp, hFin, hmet, _, _, hfrat, hmin, _⟩ := thm_A q (N + 1) hq hodd hm
  refine ⟨G, hGrp, hFin, hmet, hfrat, ?_⟩
  omega

/-- There is no absolute upper bound on the minimum number of system normalizers needed to
intersect in the hypercenter among finite solvable groups. -/
theorem cor_unbounded_solvable :
    ∀ N : ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        Group.IsSolvable G ∧
        N < Group.minSystemNormalizerInterCount G := by
  intro N
  have h3pp : IsPrimePow 3 := Nat.prime_three.isPrimePow
  have h3odd : Odd 3 := by decide
  obtain ⟨G, hGrp, hFin, hmet, _, hlt⟩ := cor_unbounded_fixed_frattini_card 3 h3pp h3odd N
  exact ⟨G, hGrp, hFin, inferInstance, hlt⟩

/-- For any function $B : \mathbb{N} \to \mathbb{N}$ and any odd prime power $q$, there exists a
finite metabelian (hence solvable) group $G$ with $|\Phi(G)| = q$ whose minimum system-normalizer
intersection count exceeds $B(|\Phi(G)|)$. -/
theorem cor_unbounded_function_of_frattini_card :
    ∀ (B : ℕ → ℕ) (q : ℕ), IsPrimePow q → Odd q →
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        Group.IsMetabelian G ∧
        Group.IsSolvable G ∧
        Nat.card (frattini G) = q ∧
        B (Nat.card (frattini G)) < Group.minSystemNormalizerInterCount G := by
  intro B q hq hodd
  obtain ⟨G, hGrp, hFin, hmet, hfrat, hlt⟩ := cor_unbounded_fixed_frattini_card q hq hodd (B q)
  refine ⟨G, hGrp, hFin, hmet, inferInstance, hfrat, ?_⟩
  rwa [hfrat]

/-- Combined unboundedness theorem establishing (1) unboundedness for finite metabelian groups $G$
with fixed Frattini order $|\Phi(G)| = q$ for every odd prime power $q$, (2) absence of an
absolute bound for finite solvable groups, and (3) impossibility of bounding the count by any
function of $|\Phi(G)|$ alone. -/
theorem cor_unbounded :
    (∀ q : ℕ, IsPrimePow q → Odd q → ∀ N : ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        Group.IsMetabelian G ∧
        Nat.card (frattini G) = q ∧
        N < Group.minSystemNormalizerInterCount G) ∧
    (∀ N : ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        Group.IsSolvable G ∧
        N < Group.minSystemNormalizerInterCount G) ∧
    (∀ B : ℕ → ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        Group.IsSolvable G ∧
        B (Nat.card (frattini G)) < Group.minSystemNormalizerInterCount G) := by
  refine ⟨cor_unbounded_fixed_frattini_card, cor_unbounded_solvable, fun B ↦ ?_⟩
  have h3pp : IsPrimePow 3 := Nat.prime_three.isPrimePow
  have h3odd : Odd 3 := by decide
  obtain ⟨G, hGrp, hFin, _, hsolv, _, hlt⟩ :=
    cor_unbounded_function_of_frattini_card B 3 h3pp h3odd
  exact ⟨G, hGrp, hFin, hsolv, hlt⟩

end MainResults

/-! ### 4. Concrete non-degenerate intended-domain witnesses -/

section Witnesses

/-- Concrete witness for $q = 3, m = 1$: $G_{1,3}$ is a finite metabelian (and solvable) group
of order $54$ with trivial center and hypercenter, $9$ system normalizers, minimum intersection
count $2$, Frattini subgroup of order $3$, Frattini quotient minimum count $2$, and
$|Z_\infty(G_{1,3} / \Phi(G_{1,3}))| = 3$. -/
theorem witness_paperGroup_three_one :
    let G := PaperGroup 3 1 Nat.prime_three.isPrimePow
    Group.IsMetabelian G ∧
    Group.IsSolvable G ∧
    Nat.card G = 54 ∧
    Subgroup.center G = ⊥ ∧
    Subgroup.hypercenter G = ⊥ ∧
    Nat.card { D : Subgroup G // D.IsSystemNormalizer } = 9 ∧
    Group.minSystemNormalizerInterCount G = 2 ∧
    Nat.card (frattini G) = 3 ∧
    Group.minSystemNormalizerInterCount (G ⧸ frattini G) = 2 ∧
    Nat.card (Subgroup.hypercenter (G ⧸ frattini G)) = 3 := by
  have h3pp : IsPrimePow 3 := Nat.prime_three.isPrimePow
  have h3odd : Odd 3 := by decide
  obtain ⟨hcard, hsys, hmin, hfrat, hhyperQ⟩ := rem_m1 h3pp h3odd
  obtain ⟨hmet, _, hhyper, _, _, hminQ⟩ := paperGroup_thm_A h3pp h3odd le_rfl
  have hZ := center_shearAffineGroup_eq_bot (PrimePowField 3 h3pp) 1
    (two_ne_zero_primePowField h3pp h3odd)
  refine ⟨hmet, inferInstance, ?_, hZ, hhyper, ?_, hmin, hfrat, hminQ, hhyperQ⟩
  · simpa using hcard
  · simpa using hsys

/-- Concrete witness for $q = 3, m = 2$: $G_{2,3}$ is a finite metabelian (and solvable) group
of order $486$ with trivial center and hypercenter, $27$ system normalizers, minimum intersection
count $3$, Frattini subgroup of order $3$, Frattini quotient minimum count $2$, and
$|Z_\infty(G_{2,3} / \Phi(G_{2,3}))| = 9$. -/
theorem witness_paperGroup_three_two :
    let G := PaperGroup 3 2 Nat.prime_three.isPrimePow
    Group.IsMetabelian G ∧
    Group.IsSolvable G ∧
    Nat.card G = 486 ∧
    Subgroup.center G = ⊥ ∧
    Subgroup.hypercenter G = ⊥ ∧
    Nat.card { D : Subgroup G // D.IsSystemNormalizer } = 27 ∧
    Group.minSystemNormalizerInterCount G = 3 ∧
    Nat.card (frattini G) = 3 ∧
    Group.minSystemNormalizerInterCount (G ⧸ frattini G) = 2 ∧
    Nat.card (Subgroup.hypercenter (G ⧸ frattini G)) = 9 := by
  have h3pp : IsPrimePow 3 := Nat.prime_three.isPrimePow
  have h3odd : Odd 3 := by decide
  have hm : (1 : ℕ) ≤ 2 := by decide
  obtain ⟨hmet, hcard, hhyper, hfrat, hmin, hminQ⟩ := paperGroup_thm_A h3pp h3odd hm
  obtain ⟨_, _, _, _, hsys⟩ := lem_affine_primePow (m := 2) h3pp h3odd
  have hhyperQ := card_hypercenter_quotient_frattini (m := 2) h3pp h3odd hm
  have hZ := center_shearAffineGroup_eq_bot (PrimePowField 3 h3pp) 2
    (two_ne_zero_primePowField h3pp h3odd)
  refine ⟨hmet, inferInstance, ?_, hZ, hhyper, ?_, hmin, hfrat, hminQ, ?_⟩
  · simpa using hcard
  · simpa using hsys
  · simpa using hhyperQ

end Witnesses

end Papers.arxiv_2609_22764
