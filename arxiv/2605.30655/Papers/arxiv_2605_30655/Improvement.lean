module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gabriel Gutierrez Alva, Jorge Luis
   Neira Riveros, "Distance-k Domination Number in Triangular Matchstick Graphs",
   arXiv:2605.30655, https://arxiv.org/abs/2605.30655. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30655.Defs

/-!
# Improved Domination Upper Bound for $k = 1$ in $T_d$

Formalizes Section 3 of
*Distance-$k$ Domination Number in Triangular Matchstick Graphs*, establishing for every
$d = 7q + \beta$ with $q \ge 1$ and $0 \le \beta \le 6$ the three-phase construction:

1. **Phase I**: Extending the periodic pattern $P_{2,1}$ over $T_{7q+\beta}$ gives
   `phaseOneDomFinset q β` of cardinality
   $(7q^2 + (2\beta + 9)q + 2\beta - 2 + 2 a_\beta) / 2$, proving `dominationNumber_le_phaseOne`.
2. **Phase II**: Translating $T_d$ by $(4, 4)$ parallel to $\ell_z$ gives
   `phaseTwoShiftedFinset q β` of cardinality
   $(7q^2 + (2\beta + 9)q) / 2 + b_\beta$, proving `dominationNumber_le_phaseTwo`.
3. **Phase III**: Local corner replacements inside $T_{7+\beta}^L$ and $T_{7+\beta}^U$ yield
   `phaseThreeShiftedFinset q β` of cardinality $(7q^2 + (2\beta + 9)q + 2\beta - 2) / 2$,
   proving `dominationNumber_triangularGridGraph_improved_bound` and
   `dominationNumber_triangularGridGraph_improved_bound_real`.

All results are verified under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- `sections/intro.tex`: `\label{teorema:upperbound_k1}`.
- `sections/3_improvement/improvement.tex`: Phases I, II, III.
-/

public section

namespace Papers.arxiv_2605_30655

open Combinatorics.Grid

/-! ### 1. Congruence and Box Counting Helpers for $P_{2,1}$ -/

/-- Congruence characterization of `domPattern 1`: $(a, b) \in P_{2,1}$ iff $7 \mid a - 3b$. -/
lemma mem_domPattern_one_iff {p : ℤ × ℤ} :
    p ∈ domPattern 1 ↔ (p.1 - 3 * p.2) % 7 = 0 := by
  rw [mem_domPattern_iff_dvd, domRadiusSize_one, Int.dvd_iff_emod_eq_zero]
  have hlin : ((1 : ℕ) : ℤ) * p.1 - (2 * ((1 : ℕ) : ℤ) + 1) * p.2 = p.1 - 3 * p.2 := by
    push_cast; ring
  rw [hlin]
  norm_cast

private def boxDomSet (c : ℤ) (d : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (c - 1) (c + (d : ℤ) + 1)) ×ˢ (Finset.Icc (c - 1) (c + (d : ℤ) + 1))).filter
    fun p ↦ -1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (d : ℤ) + 1 ∧ (p.1 - 3 * p.2) % 7 = 0

private lemma mem_boxDomSet {c : ℤ} {d : ℕ} {p : ℤ × ℤ} :
    p ∈ boxDomSet c d ↔
      p ∈ domPattern 1 ∧
        c - 1 ≤ p.1 ∧ p.1 ≤ c + (d : ℤ) + 1 ∧
        c - 1 ≤ p.2 ∧ p.2 ≤ c + (d : ℤ) + 1 ∧
        -1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (d : ℤ) + 1 := by
  simp only [boxDomSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    mem_domPattern_one_iff]
  tauto

private lemma card_filter_mod_seven_seven (L k : ℤ) :
    ((Finset.Icc L (L + 6)).filter fun a : ℤ ↦ (a - k) % 7 = 0).card = 1 := by
  let a₀ : ℤ := L + (k - L) % 7
  have hmod_ge : 0 ≤ (k - L) % 7 := Int.emod_nonneg _ (by decide)
  have hmod_lt : (k - L) % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  have hdiv : 7 * ((k - L) / 7) + (k - L) % 7 = k - L := Int.mul_ediv_add_emod (k - L) 7
  refine Finset.card_eq_one.mpr ⟨a₀, ?_⟩
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨haL, haR⟩, hmod⟩
    have ha₀_mod : (a₀ - k) % 7 = 0 := by
      have heq : a₀ - k = -(7 * ((k - L) / 7)) := by dsimp only [a₀]; linarith
      rw [heq]; omega
    omega
  · rintro rfl
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have heq : a₀ - k = -(7 * ((k - L) / 7)) := by dsimp only [a₀]; linarith
    rw [heq]; omega

private lemma card_filter_mod_seven (L R k : ℤ) :
    ((Finset.Icc L R).filter fun a : ℤ ↦ (a - k) % 7 = 0).card =
      ((R - k) / 7 + 1 - (L - k + 6) / 7).toNat := by
  let lo : ℤ := (L - k + 6) / 7
  let hi : ℤ := (R - k) / 7
  have hlo : 7 * lo + (L - k + 6) % 7 = L - k + 6 := Int.mul_ediv_add_emod (L - k + 6) 7
  have hlo_ge : 0 ≤ (L - k + 6) % 7 := Int.emod_nonneg _ (by decide)
  have hlo_lt : (L - k + 6) % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  have hhi : 7 * hi + (R - k) % 7 = R - k := Int.mul_ediv_add_emod (R - k) 7
  have hhi_ge : 0 ≤ (R - k) % 7 := Int.emod_nonneg _ (by decide)
  have hhi_lt : (R - k) % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  let f : ℤ ↪ ℤ := ⟨fun m ↦ 7 * m + k, fun m₁ m₂ h ↦ by dsimp only at h; omega⟩
  have hf : ∀ m : ℤ, f m = 7 * m + k := fun _ ↦ rfl
  have heq : (Finset.Icc L R).filter (fun a : ℤ ↦ (a - k) % 7 = 0) =
      (Finset.Icc lo hi).map f := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, hf]
    constructor
    · rintro ⟨⟨haL, haR⟩, hmod⟩
      refine ⟨(a - k) / 7, ?_, ?_⟩
      · have ha : 7 * ((a - k) / 7) + (a - k) % 7 = a - k := Int.mul_ediv_add_emod (a - k) 7
        omega
      · have ha : 7 * ((a - k) / 7) + (a - k) % 7 = a - k := Int.mul_ediv_add_emod (a - k) 7
        omega
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      omega
  rw [heq, Finset.card_map, Int.card_Icc]

private lemma card_boxDomSet_eq_sum (c : ℤ) (d : ℕ) :
    (boxDomSet c d).card =
      ∑ b ∈ Finset.Icc (c - 1) (c + (d : ℤ) + 1),
        ((min (c + (d : ℤ) + 1) (b + (d : ℤ) + 1) - 3 * b) / 7 + 1 -
          (max (c - 1) (b - 1) - 3 * b + 6) / 7).toNat := by
  let fiber : ℤ → Finset (ℤ × ℤ) := fun b ↦
    ((Finset.Icc (max (c - 1) (b - 1)) (min (c + (d : ℤ) + 1) (b + (d : ℤ) + 1))).filter
      fun a : ℤ ↦ (a - 3 * b) % 7 = 0).map ⟨fun a ↦ (a, b), fun a₁ a₂ h ↦ (Prod.ext_iff.mp h).1⟩
  have hbi : boxDomSet c d = (Finset.Icc (c - 1) (c + (d : ℤ) + 1)).biUnion fiber := by
    ext ⟨a, b⟩
    simp only [mem_boxDomSet, mem_domPattern_one_iff, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_map, Finset.mem_filter, fiber]
    constructor
    · rintro ⟨hmod, ha1, ha2, hb1, hb2, hd1, hd2⟩
      refine ⟨b, ⟨hb1, hb2⟩, a, ⟨⟨?_, ?_⟩, hmod⟩, rfl⟩ <;> omega
    · rintro ⟨b', ⟨hb1, hb2⟩, a', ⟨⟨ha1, ha2⟩, hmod⟩, hab⟩
      have hab' := Prod.mk.injEq a' b' a b |>.mp hab
      rcases hab' with ⟨rfl, rfl⟩
      exact ⟨hmod, by omega, by omega, hb1, hb2, by omega, by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (c - 1) (c + (d : ℤ) + 1) : Set ℤ) fiber := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hp1 hp2
    simp only [Finset.mem_map, Finset.mem_filter, fiber] at hp1 hp2
    rcases hp1 with ⟨a₁, _, h1⟩
    rcases hp2 with ⟨a₂, _, h2⟩
    have hb1 := (Prod.mk.injEq a₁ b₁ a b |>.mp h1).2
    have hb2 := (Prod.mk.injEq a₂ b₂ a b |>.mp h2).2
    exact hne (hb1.trans hb2.symm)
  rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [fiber]
  rw [Finset.card_map, card_filter_mod_seven]

private def sliceTopBox (r : Fin 7) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) 8) ×ˢ (Finset.Icc (1 : ℤ) 8)).filter
    fun uv ↦ uv.2 - 1 ≤ uv.1 ∧ (2 ≤ uv.1 ∨ 2 ≤ uv.2) ∧
      (uv.1 - 3 * uv.2 - 2 * (r : ℤ)) % 7 = 0

private lemma card_sliceTopBox (r : Fin 7) : (sliceTopBox r).card = 6 := by
  fin_cases r <;> decide

private lemma card_boxDomSet_add_seven (c : ℤ) {d : ℕ} (hd : 6 ≤ d) :
    (boxDomSet c (d + 7)).card = (boxDomSet c d).card + d + 8 := by
  have hsub : boxDomSet c d ⊆ boxDomSet c (d + 7) := by
    intro p hp
    rw [mem_boxDomSet] at hp ⊢
    rcases hp with ⟨hmod, ha1, ha2, hb1, hb2, hd1, hd2⟩
    refine ⟨hmod, ha1, ?_, hb1, ?_, hd1, ?_⟩ <;> omega
  let diff : Finset (ℤ × ℤ) := boxDomSet c (d + 7) \ boxDomSet c d
  let part1 : Finset (ℤ × ℤ) := diff.filter fun p ↦ p.2 = c - 1
  let part2 : Finset (ℤ × ℤ) := diff.filter fun p ↦ c ≤ p.2 ∧ p.2 ≤ c + (d : ℤ)
  let part3 : Finset (ℤ × ℤ) := diff.filter fun p ↦ c + (d : ℤ) + 1 ≤ p.2
  have hsplit : diff = part1 ∪ part2 ∪ part3 := by
    ext p
    simp only [part1, part2, part3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hp_box : p ∈ boxDomSet c (d + 7) := (Finset.mem_sdiff.mp hp).1
      have hpb : c - 1 ≤ p.2 := (mem_boxDomSet.mp hp_box).2.2.2.1
      rcases (by omega : p.2 = c - 1 ∨ (c ≤ p.2 ∧ p.2 ≤ c + (d : ℤ)) ∨
          c + (d : ℤ) + 1 ≤ p.2) with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint part1 part2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [part1, part2, Finset.mem_filter] at hp1 hp2
    omega
  have hd123 : Disjoint (part1 ∪ part2) part3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [part1, part2, part3, Finset.mem_union, Finset.mem_filter] at hp12 hp3
    omega
  have hp1_eq : part1 =
      ((Finset.Icc (c + (d : ℤ) + 1) (c + (d : ℤ) + 1 + 6)).filter
        fun a : ℤ ↦ (a - 3 * (c - 1)) % 7 = 0).map
        ⟨fun a ↦ (a, c - 1), fun a₁ a₂ h ↦ (Prod.ext_iff.mp h).1⟩ := by
    ext ⟨a, b⟩
    simp only [part1, diff, Finset.mem_filter, Finset.mem_sdiff, mem_boxDomSet,
      mem_domPattern_one_iff, Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hmod, ha1, ha2, hb1, hb2, hd1, hd2⟩, hnot⟩, rfl⟩
      refine ⟨a, ⟨⟨?_, ?_⟩, hmod⟩, rfl⟩ <;> omega
    · rintro ⟨a', ⟨⟨ha1, ha2⟩, hmod⟩, hab⟩
      rcases (Prod.mk.injEq a' (c - 1) a b |>.mp hab) with ⟨rfl, rfl⟩
      refine ⟨⟨⟨hmod, by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩, rfl⟩
      omega
  have hcard1 : part1.card = 1 := by
    rw [hp1_eq, Finset.card_map, card_filter_mod_seven_seven]
  let fiber2 : ℤ → Finset (ℤ × ℤ) := fun b ↦
    ((Finset.Icc (c + (d : ℤ) + 2) (c + (d : ℤ) + 2 + 6)).filter
      fun a : ℤ ↦ (a - 3 * b) % 7 = 0).map
      ⟨fun a ↦ (a, b), fun a₁ a₂ h ↦ (Prod.ext_iff.mp h).1⟩
  have hp2_eq : part2 = (Finset.Icc c (c + (d : ℤ))).biUnion fiber2 := by
    ext ⟨a, b⟩
    simp only [part2, diff, Finset.mem_filter, Finset.mem_sdiff, mem_boxDomSet,
      mem_domPattern_one_iff, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, fiber2]
    constructor
    · rintro ⟨⟨⟨hmod, ha1, ha2, hb1, hb2, hd1, hd2⟩, hnot⟩, hbc1, hbc2⟩
      refine ⟨b, ⟨hbc1, hbc2⟩, a, ⟨⟨?_, ?_⟩, hmod⟩, rfl⟩ <;> omega
    · rintro ⟨b', ⟨hbc1, hbc2⟩, a', ⟨⟨ha1, ha2⟩, hmod⟩, hab⟩
      rcases (Prod.mk.injEq a' b' a b |>.mp hab) with ⟨rfl, rfl⟩
      refine ⟨⟨⟨hmod, by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩,
        hbc1, hbc2⟩
      omega
  have hdisj2 : Set.PairwiseDisjoint (Finset.Icc c (c + (d : ℤ)) : Set ℤ) fiber2 := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_map, Finset.mem_filter, fiber2] at h1 h2
    rcases h1 with ⟨a₁, _, e1⟩
    rcases h2 with ⟨a₂, _, e2⟩
    have hb1 := (Prod.mk.injEq a₁ b₁ a b |>.mp e1).2
    have hb2 := (Prod.mk.injEq a₂ b₂ a b |>.mp e2).2
    exact hne (hb1.trans hb2.symm)
  have hcard2 : part2.card = d + 1 := by
    rw [hp2_eq, Finset.card_biUnion hdisj2]
    have hsum : ∑ b ∈ Finset.Icc c (c + (d : ℤ)), (fiber2 b).card =
        ∑ _b ∈ Finset.Icc c (c + (d : ℤ)), 1 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [fiber2]
      rw [Finset.card_map, card_filter_mod_seven_seven]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
    omega
  let r : Fin 7 := ⟨((c + (d : ℤ)) % 7).toNat, by omega⟩
  have hr_eq : (r : ℤ) = (c + (d : ℤ)) % 7 := by
    have hnonneg : 0 ≤ (c + (d : ℤ)) % 7 := Int.emod_nonneg _ (by decide)
    dsimp only [r]
    omega
  have hqmod : 7 * ((c + (d : ℤ)) / 7) + (r : ℤ) = c + (d : ℤ) := by
    rw [hr_eq]; exact Int.mul_ediv_add_emod (c + (d : ℤ)) 7
  have hp3_eq : part3 = (sliceTopBox r).map
      ⟨fun uv ↦ (c + (d : ℤ) + uv.1, c + (d : ℤ) + uv.2),
        fun x y h ↦ by rw [Prod.mk.injEq] at h; ext <;> omega⟩ := by
    ext ⟨a, b⟩
    simp only [part3, diff, Finset.mem_filter, Finset.mem_sdiff, mem_boxDomSet,
      mem_domPattern_one_iff, sliceTopBox, Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hmod, ha1, ha2, hb1, hb2, hd1, hd2⟩, hnot⟩, hb3⟩
      refine ⟨(a - (c + (d : ℤ)), b - (c + (d : ℤ))), ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩,
        ?_⟩
      · omega
      · omega
      · omega
      · omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only
        have heq : a - (c + (d : ℤ)) - 3 * (b - (c + (d : ℤ))) - 2 * (r : ℤ) =
            (a - 3 * b) + 7 * (2 * ((c + (d : ℤ)) / 7)) := by linarith
        rw [heq]
        omega
      · exact Prod.ext
          (by change c + (d : ℤ) + (a - (c + (d : ℤ))) = a; omega)
          (by change c + (d : ℤ) + (b - (c + (d : ℤ))) = b; omega)
    · rintro ⟨⟨u, v⟩, ⟨⟨⟨hu0, hu8⟩, ⟨hv1, hv8⟩⟩, huv, h2, hmod⟩, hab⟩
      rcases (Prod.mk.injEq (c + (d : ℤ) + u) (c + (d : ℤ) + v) a b |>.mp hab) with ⟨rfl, rfl⟩
      have hmod' : (c + (d : ℤ) + u - 3 * (c + (d : ℤ) + v)) % 7 = 0 := by
        have heq : c + (d : ℤ) + u - 3 * (c + (d : ℤ) + v) =
            (u - 3 * v - 2 * (r : ℤ)) - 7 * (2 * ((c + (d : ℤ)) / 7)) := by linarith
        rw [heq]
        omega
      refine ⟨⟨⟨hmod', by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩, by omega⟩
      omega
  have hcard3 : part3.card = 6 := by
    rw [hp3_eq, Finset.card_map, card_sliceTopBox]
  have hdiff_card : diff.card = d + 8 := by
    rw [hsplit, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      hcard1, hcard2, hcard3]
    omega
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  change diff.card + (boxDomSet c d).card = (boxDomSet c (d + 7)).card at hadd
  omega

private lemma two_dvd_quad (q β : ℕ) : 2 ∣ 7 * q ^ 2 + (2 * β + 9) * q := by
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨7 * (2 * k ^ 2) + (2 * β + 9) * k, ?_⟩; ring
  · refine ⟨7 * (2 * k ^ 2 + 2 * k + 1) + (2 * β + 9) * k + β + 1, ?_⟩; ring

private lemma card_boxDomSet_rec (c : ℤ) (q β : ℕ) (hq : 1 ≤ q) :
    (boxDomSet c (7 * q + β)).card + (8 + β) =
      (boxDomSet c (7 + β)).card + (7 * q ^ 2 + (2 * β + 9) * q) / 2 := by
  induction q, hq using Nat.le_induction with
  | base =>
    have heq : 7 * 1 + β = 7 + β := by ring
    rw [heq]
    omega
  | succ q hq ih =>
    have hd : 6 ≤ 7 * q + β := by omega
    have hstep := card_boxDomSet_add_seven c hd
    have heq_mul : 7 * (q + 1) + β = 7 * q + β + 7 := by ring
    have heq_quad : 7 * (q + 1) ^ 2 + (2 * β + 9) * (q + 1) =
        (7 * q ^ 2 + (2 * β + 9) * q) + 2 * (7 * q + β + 8) := by ring
    rw [heq_mul, hstep, heq_quad, Nat.add_mul_div_left _ _ (by decide)]
    omega

/-! ### 2. Phase I: Initial Extension from $T_{7q}$ to $T_{7q+\beta}$ -/

/-- The Phase I additive constant $a_\beta$ (`improvement.tex:78-84`). -/
def phaseOnePenalty (β : ℕ) : ℕ :=
  if β = 1 ∨ β = 3 then 1 else if β = 6 then 3 else 2

/-- Definitional unfolding of `phaseOnePenalty`. -/
lemma phaseOnePenalty_def (β : ℕ) :
    phaseOnePenalty β = if β = 1 ∨ β = 3 then 1 else if β = 6 then 3 else 2 := by rfl

@[simp] lemma phaseOnePenalty_zero : phaseOnePenalty 0 = 2 := by rfl
@[simp] lemma phaseOnePenalty_one : phaseOnePenalty 1 = 1 := by rfl
@[simp] lemma phaseOnePenalty_two : phaseOnePenalty 2 = 2 := by rfl
@[simp] lemma phaseOnePenalty_three : phaseOnePenalty 3 = 1 := by rfl
@[simp] lemma phaseOnePenalty_four : phaseOnePenalty 4 = 2 := by rfl
@[simp] lemma phaseOnePenalty_five : phaseOnePenalty 5 = 2 := by rfl
@[simp] lemma phaseOnePenalty_six : phaseOnePenalty 6 = 3 := by rfl

/-- The Phase I dominating subset of `domPattern 1` covering $T_{7q+\beta}$ within distance $1$.
-/
def phaseOneDomFinset (q β : ℕ) : Finset (ℤ × ℤ) := boxDomSet 0 (7 * q + β)

/-- Definitional characterization of `phaseOneDomFinset`. -/
lemma phaseOneDomFinset_def (q β : ℕ) :
    phaseOneDomFinset q β =
      ((Finset.Icc (-1 : ℤ) (((7 * q + β : ℕ) : ℤ) + 1)) ×ˢ
        (Finset.Icc (-1 : ℤ) (((7 * q + β : ℕ) : ℤ) + 1))).filter
        fun p ↦ -1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ ((7 * q + β : ℕ) : ℤ) + 1 ∧
          (p.1 - 3 * p.2) % 7 = 0 := by
  simp only [phaseOneDomFinset, boxDomSet, zero_sub, zero_add]

/-- Membership equivalence for `phaseOneDomFinset`. -/
lemma mem_phaseOneDomFinset {q β : ℕ} {p : ℤ × ℤ} :
    p ∈ phaseOneDomFinset q β ↔
      p ∈ domPattern 1 ∧
        -1 ≤ p.1 ∧ p.1 ≤ ((7 * q + β : ℕ) : ℤ) + 1 ∧
        -1 ≤ p.2 ∧ p.2 ≤ ((7 * q + β : ℕ) : ℤ) + 1 ∧
        -1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ ((7 * q + β : ℕ) : ℤ) + 1 := by
  rw [phaseOneDomFinset, mem_boxDomSet]
  norm_num

/-- A point of `domPattern 1` lies in `phaseOneDomFinset q β` iff it lies within hexagonal
distance $1$ of some vertex of $T_{7q+\beta}$. -/
theorem mem_phaseOneDomFinset_iff_exists {q β : ℕ} {p : ℤ × ℤ} :
    p ∈ phaseOneDomFinset q β ↔
      p ∈ domPattern 1 ∧
        ∃ u : TriangularVertex (7 * q + β), triangularDist (toLat u) p ≤ 1 := by
  rw [mem_phaseOneDomFinset]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ha1, ha2, hb1, hb2, hd1, hd2⟩
    refine ⟨projToTriangularVertex (7 * q + β) p, ?_⟩
    rw [triangularDist_comm, triangularDist_def, toLat_projToTriangularVertex, Prod.mk_sub_mk,
      triangularNorm_mk]
    omega
  · rintro ⟨u, hdist⟩
    have hu := u.sum_le
    rw [triangularDist_def, toLat_def, Prod.mk_sub_mk, triangularNorm_mk] at hdist
    omega

/-- Every vertex of $T_{7q+\beta}$ is covered within distance $1$ by `phaseOneDomFinset q β`. -/
theorem phaseOne_covers (q β : ℕ) (u : TriangularVertex (7 * q + β)) :
    ∃ p ∈ phaseOneDomFinset q β, triangularDist (toLat u) p ≤ 1 := by
  obtain ⟨p, hp, hdist⟩ := exists_mem_domPattern_triangularDist_le 1 (toLat u)
  exact ⟨p, mem_phaseOneDomFinset_iff_exists.mpr ⟨hp, u, hdist⟩, hdist⟩

private lemma card_phaseOne_base (β : ℕ) (hβ : β ≤ 6) :
    (boxDomSet 0 (7 + β)).card = 7 + 2 * β + phaseOnePenalty β := by
  rw [card_boxDomSet_eq_sum]
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact cardinality of the Phase I dominating set (`improvement.tex:74`). -/
theorem card_phaseOneDomFinset (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    (phaseOneDomFinset q β).card =
      (7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2 + 2 * phaseOnePenalty β) / 2 := by
  have hrec := card_boxDomSet_rec 0 q β hq
  rw [card_phaseOne_base β hβ] at hrec
  change (phaseOneDomFinset q β).card + (8 + β) =
    7 + 2 * β + phaseOnePenalty β + (7 * q ^ 2 + (2 * β + 9) * q) / 2 at hrec
  obtain ⟨m, hm⟩ := two_dvd_quad q β
  have hge : 16 ≤ 7 * q ^ 2 + (2 * β + 9) * q := by nlinarith
  have hm_ge : 8 ≤ m := by omega
  have heq_num : 7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2 + 2 * phaseOnePenalty β =
      2 * (m + β - 1 + phaseOnePenalty β) := by omega
  rw [heq_num, Nat.mul_div_right _ (by decide)]
  omega

/-- Phase I upper bound on $\gamma(T_{7q+\beta})$ (`improvement.tex:74`). -/
theorem dominationNumber_le_phaseOne (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    (triangularGridGraph (7 * q + β)).dominationNumber ≤
      (7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2 + 2 * phaseOnePenalty β) / 2 := by
  rw [← SimpleGraph.distDomNum_one]
  exact (distDomNum_triangularGridGraph_le_card_of_cover _ (phaseOne_covers q β)).trans_eq
    (card_phaseOneDomFinset q β hq hβ)

/-- Real-valued form of the Phase I upper bound (`improvement.tex:74`). -/
theorem dominationNumber_le_phaseOne_real (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    ((triangularGridGraph (7 * q + β)).dominationNumber : ℝ) ≤
      3.5 * (q : ℝ) ^ 2 + ((β : ℝ) + 4.5) * (q : ℝ) + (β : ℝ) - 1 +
        (phaseOnePenalty β : ℝ) := by
  have hnat := dominationNumber_le_phaseOne q β hq hβ
  obtain ⟨m, hm⟩ := two_dvd_quad q β
  have hge : 16 ≤ 7 * q ^ 2 + (2 * β + 9) * q := by nlinarith
  have hm_ge : 8 ≤ m := by omega
  have heq : (7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2 + 2 * phaseOnePenalty β) / 2 =
      m + β - 1 + phaseOnePenalty β := by
    have h1 : 7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2 + 2 * phaseOnePenalty β =
        2 * (m + β - 1 + phaseOnePenalty β) := by omega
    rw [h1, Nat.mul_div_right _ (by decide)]
  rw [heq] at hnat
  have hcast : ((triangularGridGraph (7 * q + β)).dominationNumber : ℝ) ≤
      ((m + β - 1 + phaseOnePenalty β : ℕ) : ℝ) := by exact_mod_cast hnat
  have hm_real : (2 : ℝ) * (m : ℝ) = 7 * (q : ℝ) ^ 2 + (2 * (β : ℝ) + 9) * (q : ℝ) := by
    exact_mod_cast hm.symm
  have hsub_cast : ((m + β - 1 + phaseOnePenalty β : ℕ) : ℝ) =
      (m : ℝ) + (β : ℝ) - 1 + (phaseOnePenalty β : ℝ) := by
    have hle : 1 ≤ m + β := by omega
    rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_add]
    push_cast
    ring
  linarith

/-! ### 3. Phase II: Translation by $(4, 4)$ Parallel to $\ell_z$ -/

/-- The Phase II additive constant $b_\beta$ (`improvement.tex:105-113`). -/
def phaseTwoPenalty (β : ℕ) : ℕ :=
  match β with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 6
  | _ => 7

/-- Definitional unfolding of `phaseTwoPenalty`. -/
lemma phaseTwoPenalty_def (β : ℕ) :
    phaseTwoPenalty β =
      match β with
      | 0 => 1
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 3
      | 5 => 6
      | _ => 7 := by rfl

@[simp] lemma phaseTwoPenalty_zero : phaseTwoPenalty 0 = 1 := by rfl
@[simp] lemma phaseTwoPenalty_one : phaseTwoPenalty 1 = 1 := by rfl
@[simp] lemma phaseTwoPenalty_two : phaseTwoPenalty 2 = 2 := by rfl
@[simp] lemma phaseTwoPenalty_three : phaseTwoPenalty 3 = 3 := by rfl
@[simp] lemma phaseTwoPenalty_four : phaseTwoPenalty 4 = 3 := by rfl
@[simp] lemma phaseTwoPenalty_five : phaseTwoPenalty 5 = 6 := by rfl
@[simp] lemma phaseTwoPenalty_six : phaseTwoPenalty 6 = 7 := by rfl

/-- The Phase II dominating subset of `domPattern 1` covering the translated triangle
$T_{7q+\beta} + (4, 4)$ within distance $1$. -/
def phaseTwoShiftedFinset (q β : ℕ) : Finset (ℤ × ℤ) := boxDomSet 4 (7 * q + β)

/-- Definitional characterization of `phaseTwoShiftedFinset`. -/
lemma phaseTwoShiftedFinset_def (q β : ℕ) :
    phaseTwoShiftedFinset q β =
      ((Finset.Icc (3 : ℤ) (((7 * q + β : ℕ) : ℤ) + 5)) ×ˢ
        (Finset.Icc (3 : ℤ) (((7 * q + β : ℕ) : ℤ) + 5))).filter
        fun p ↦ -1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ ((7 * q + β : ℕ) : ℤ) + 1 ∧
          (p.1 - 3 * p.2) % 7 = 0 := by
  simp only [phaseTwoShiftedFinset, boxDomSet]
  have h3 : (4 : ℤ) - 1 = 3 := by ring
  have h5 : (4 : ℤ) + ((7 * q + β : ℕ) : ℤ) + 1 = ((7 * q + β : ℕ) : ℤ) + 5 := by ring
  rw [h3, h5]

/-- Membership equivalence for `phaseTwoShiftedFinset`. -/
lemma mem_phaseTwoShiftedFinset {q β : ℕ} {p : ℤ × ℤ} :
    p ∈ phaseTwoShiftedFinset q β ↔
      p ∈ domPattern 1 ∧
        3 ≤ p.1 ∧ p.1 ≤ ((7 * q + β : ℕ) : ℤ) + 5 ∧
        3 ≤ p.2 ∧ p.2 ≤ ((7 * q + β : ℕ) : ℤ) + 5 ∧
        -1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ ((7 * q + β : ℕ) : ℤ) + 1 := by
  rw [phaseTwoShiftedFinset, mem_boxDomSet]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Every translated vertex `toLat u + (4, 4)` of $T_{7q+\beta}$ is covered within distance $1$ by
`phaseTwoShiftedFinset q β`. -/
theorem phaseTwoShiftedFinset_covers (q β : ℕ) (u : TriangularVertex (7 * q + β)) :
    ∃ p ∈ phaseTwoShiftedFinset q β, triangularDist (toLat u + (4, 4)) p ≤ 1 := by
  obtain ⟨p, hp, hdist⟩ := exists_mem_domPattern_triangularDist_le 1 (toLat u + (4, 4))
  refine ⟨p, ?_, hdist⟩
  have hu := u.sum_le
  rw [mem_phaseTwoShiftedFinset]
  rw [triangularDist_def, toLat_def, Prod.mk_add_mk, Prod.mk_sub_mk, triangularNorm_mk] at hdist
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma card_phaseTwo_base (β : ℕ) (hβ : β ≤ 6) :
    (boxDomSet 4 (7 + β)).card = 8 + β + phaseTwoPenalty β := by
  rw [card_boxDomSet_eq_sum]
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact cardinality of the Phase II dominating set (`improvement.tex:101`). -/
theorem card_phaseTwoShiftedFinset (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    (phaseTwoShiftedFinset q β).card =
      (7 * q ^ 2 + (2 * β + 9) * q) / 2 + phaseTwoPenalty β := by
  have hrec := card_boxDomSet_rec 4 q β hq
  rw [card_phaseTwo_base β hβ] at hrec
  change (phaseTwoShiftedFinset q β).card + (8 + β) =
    8 + β + phaseTwoPenalty β + (7 * q ^ 2 + (2 * β + 9) * q) / 2 at hrec
  omega

private lemma dominationNumber_le_card_of_shifted_cover (d : ℕ) (t : ℤ × ℤ)
    (S : Finset (ℤ × ℤ))
    (hcov : ∀ u : TriangularVertex d, ∃ p ∈ S, triangularDist (toLat u + t) p ≤ 1) :
    (triangularGridGraph d).dominationNumber ≤ S.card := by
  let S' : Finset (ℤ × ℤ) := S.map ⟨fun p ↦ p - t, sub_left_injective⟩
  have hcard : S'.card = S.card := Finset.card_map _
  rw [← hcard, ← SimpleGraph.distDomNum_one]
  refine distDomNum_triangularGridGraph_le_card_of_cover S' fun u ↦ ?_
  obtain ⟨p, hp, hdist⟩ := hcov u
  refine ⟨p - t, Finset.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
  rw [← triangularDist_add_right (toLat u) (p - t) t, sub_add_cancel]
  exact hdist

/-- Phase II upper bound on $\gamma(T_{7q+\beta})$ (`improvement.tex:101`). -/
theorem dominationNumber_le_phaseTwo (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    (triangularGridGraph (7 * q + β)).dominationNumber ≤
      (7 * q ^ 2 + (2 * β + 9) * q) / 2 + phaseTwoPenalty β := by
  refine (dominationNumber_le_card_of_shifted_cover (7 * q + β) (4, 4)
    (phaseTwoShiftedFinset q β) (phaseTwoShiftedFinset_covers q β)).trans_eq ?_
  exact card_phaseTwoShiftedFinset q β hq hβ

/-- Real-valued form of the Phase II upper bound (`improvement.tex:101`). -/
theorem dominationNumber_le_phaseTwo_real (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    ((triangularGridGraph (7 * q + β)).dominationNumber : ℝ) ≤
      3.5 * (q : ℝ) ^ 2 + ((β : ℝ) + 4.5) * (q : ℝ) + (phaseTwoPenalty β : ℝ) := by
  have hnat := dominationNumber_le_phaseTwo q β hq hβ
  obtain ⟨m, hm⟩ := two_dvd_quad q β
  have hm_div : (7 * q ^ 2 + (2 * β + 9) * q) / 2 = m := by
    rw [hm, Nat.mul_div_right _ (by decide)]
  rw [hm_div] at hnat
  have hcast : ((triangularGridGraph (7 * q + β)).dominationNumber : ℝ) ≤
      ((m + phaseTwoPenalty β : ℕ) : ℝ) := by exact_mod_cast hnat
  have hm_real : (2 : ℝ) * (m : ℝ) = 7 * (q : ℝ) ^ 2 + (2 * (β : ℝ) + 9) * (q : ℝ) := by
    exact_mod_cast hm.symm
  push_cast at hcast
  linarith

/-! ### 4. Phase III: Local Corner Optimization and Main Theorem -/

/-- The shifted lower corner $L = (d + 4, 4)$ of $T_d + (4, 4)$ at $\ell_x \cap \ell_y$. -/
def cornerL (q β : ℕ) : ℤ × ℤ := (((7 * q + β : ℕ) : ℤ) + 4, 4)

/-- Definitional unfolding of `cornerL`. -/
lemma cornerL_def (q β : ℕ) : cornerL q β = (((7 * q + β : ℕ) : ℤ) + 4, 4) := by rfl

/-- The shifted upper corner $U = (d + 4, d + 4)$ of $T_d + (4, 4)$ at $\ell_y \cap \ell_z$. -/
def cornerU (q β : ℕ) : ℤ × ℤ := (((7 * q + β : ℕ) : ℤ) + 4, ((7 * q + β : ℕ) : ℤ) + 4)

/-- Definitional unfolding of `cornerU`. -/
lemma cornerU_def (q β : ℕ) :
    cornerU q β = (((7 * q + β : ℕ) : ℤ) + 4, ((7 * q + β : ℕ) : ℤ) + 4) := by rfl

/-- Translate a finite offset list `l` by a corner point `c` as a `Finset (ℤ × ℤ)`. -/
def cornerShiftFinset (c : ℤ × ℤ) (l : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  l.toFinset.map ⟨fun δ ↦ c + δ, add_right_injective c⟩

/-- Definitional unfolding of `cornerShiftFinset`. -/
lemma cornerShiftFinset_def (c : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    cornerShiftFinset c l = l.toFinset.map ⟨fun δ ↦ c + δ, add_right_injective c⟩ := by rfl

/-- Membership characterization for `cornerShiftFinset`. -/
lemma mem_cornerShiftFinset {c : ℤ × ℤ} {l : List (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ cornerShiftFinset c l ↔ ∃ δ ∈ l, c + δ = p := by
  simp [cornerShiftFinset_def]

/-- Offsets removed near the lower corner $L$ inside $T_{7+\beta}^L$. -/
def cornerRemL (β : ℕ) : List (ℤ × ℤ) :=
  match β with
  | 0 => [(-2, -1), (0, 2), (1, 0)]
  | 1 => [(-3, -1), (-1, 2), (1, 5), (0, 0)]
  | 5 => [(-1, 1), (0, 6), (1, 4), (0, -1), (-7, -1), (-4, 0), (-2, 3)]
  | 6 => [(-1, -1), (1, 2)]
  | _ => []

/-- Definitional unfolding of `cornerRemL`. -/
lemma cornerRemL_def (β : ℕ) :
    cornerRemL β =
      match β with
      | 0 => [(-2, -1), (0, 2), (1, 0)]
      | 1 => [(-3, -1), (-1, 2), (1, 5), (0, 0)]
      | 5 => [(-1, 1), (0, 6), (1, 4), (0, -1), (-7, -1), (-4, 0), (-2, 3)]
      | 6 => [(-1, -1), (1, 2)]
      | _ => [] := by rfl

/-- Replacement offsets added near the lower corner $L$ inside $T_{7+\beta}^L$. -/
def cornerRepL (β : ℕ) : List (ℤ × ℤ) :=
  match β with
  | 0 => [(-1, 0), (0, 2)]
  | 1 => [(-2, 1), (0, 1), (0, 4)]
  | 5 => [(-6, 0), (-3, 1), (-2, 3), (-1, 0), (0, 3), (0, 6)]
  | 6 => [(0, 1)]
  | _ => []

/-- Definitional unfolding of `cornerRepL`. -/
lemma cornerRepL_def (β : ℕ) :
    cornerRepL β =
      match β with
      | 0 => [(-1, 0), (0, 2)]
      | 1 => [(-2, 1), (0, 1), (0, 4)]
      | 5 => [(-6, 0), (-3, 1), (-2, 3), (-1, 0), (0, 3), (0, 6)]
      | 6 => [(0, 1)]
      | _ => [] := by rfl

/-- Offsets removed near the upper corner $U$ inside $T_{7+\beta}^U$. -/
def cornerRemU (β : ℕ) : List (ℤ × ℤ) :=
  match β with
  | 0 => [(1, 0), (-2, -1)]
  | 2 => [(-3, -5), (-1, -2), (0, -4), (1, 1), (1, -6), (-6, -6), (-4, -3)]
  | 3 => [(-2, -3), (0, 0), (1, -2), (-5, -4)]
  | 5 => [(0, 1), (1, -1)]
  | 6 => [(-5, -6), (-3, -3), (-2, -5), (-1, 0), (0, -2), (-1, -7), (1, -4), (-8, -7)]
  | _ => []

/-- Definitional unfolding of `cornerRemU`. -/
lemma cornerRemU_def (β : ℕ) :
    cornerRemU β =
      match β with
      | 0 => [(1, 0), (-2, -1)]
      | 2 => [(-3, -5), (-1, -2), (0, -4), (1, 1), (1, -6), (-6, -6), (-4, -3)]
      | 3 => [(-2, -3), (0, 0), (1, -2), (-5, -4)]
      | 5 => [(0, 1), (1, -1)]
      | 6 => [(-5, -6), (-3, -3), (-2, -5), (-1, 0), (0, -2), (-1, -7), (1, -4), (-8, -7)]
      | _ => [] := by rfl

/-- Replacement offsets added near the upper corner $U$ inside $T_{7+\beta}^U$. -/
def cornerRepU (β : ℕ) : List (ℤ × ℤ) :=
  match β with
  | 0 => [(-1, -1)]
  | 2 => [(-6, -6), (-3, -5), (-3, -3), (-1, -4), (0, -6), (0, -1)]
  | 3 => [(-4, -4), (-1, -3), (-1, -1)]
  | 5 => [(0, -1)]
  | 6 => [(-7, -7), (-4, -6), (-4, -4), (-1, -7), (-1, -5), (-1, -3), (-1, -1)]
  | _ => []

/-- Definitional unfolding of `cornerRepU`. -/
lemma cornerRepU_def (β : ℕ) :
    cornerRepU β =
      match β with
      | 0 => [(-1, -1)]
      | 2 => [(-6, -6), (-3, -5), (-3, -3), (-1, -4), (0, -6), (0, -1)]
      | 3 => [(-4, -4), (-1, -3), (-1, -1)]
      | 5 => [(0, -1)]
      | 6 => [(-7, -7), (-4, -6), (-4, -4), (-1, -7), (-1, -5), (-1, -3), (-1, -1)]
      | _ => [] := by rfl

/-- The Phase III shifted dominating set covering $T_{7q+\beta} + (4, 4)$ after local corner
replacements in $T_{7+\beta}^L$ and $T_{7+\beta}^U$. -/
def phaseThreeShiftedFinset (q β : ℕ) : Finset (ℤ × ℤ) :=
  ((phaseTwoShiftedFinset q β \ cornerShiftFinset (cornerL q β) (cornerRemL β)) \
    cornerShiftFinset (cornerU q β) (cornerRemU β)) ∪
    cornerShiftFinset (cornerL q β) (cornerRepL β) ∪
    cornerShiftFinset (cornerU q β) (cornerRepU β)

/-- Definitional unfolding of `phaseThreeShiftedFinset`. -/
lemma phaseThreeShiftedFinset_def (q β : ℕ) :
    phaseThreeShiftedFinset q β =
      ((phaseTwoShiftedFinset q β \ cornerShiftFinset (cornerL q β) (cornerRemL β)) \
        cornerShiftFinset (cornerU q β) (cornerRemU β)) ∪
        cornerShiftFinset (cornerL q β) (cornerRepL β) ∪
        cornerShiftFinset (cornerU q β) (cornerRepU β) := by rfl

private lemma cornerRemL_valid (β : ℕ) (hβ : β ≤ 6) :
    (cornerRemL β).Nodup ∧
      ∀ δ ∈ cornerRemL β,
        -(7 + (β : ℤ)) - 1 ≤ δ.1 ∧ δ.1 ≤ 1 ∧
        -1 ≤ δ.2 ∧ δ.2 ≤ (7 + (β : ℤ)) + 1 ∧
        -(7 + (β : ℤ)) - 1 ≤ δ.1 - δ.2 ∧ δ.1 - δ.2 ≤ 1 ∧
        ((β : ℤ) + 4 + δ.1 - 3 * (4 + δ.2)) % 7 = 0 := by
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cornerRemU_valid (β : ℕ) (hβ : β ≤ 6) :
    (cornerRemU β).Nodup ∧
      ∀ δ ∈ cornerRemU β,
        -(7 + (β : ℤ)) - 1 ≤ δ.1 ∧ δ.1 ≤ 1 ∧
        -(7 + (β : ℤ)) - 1 ≤ δ.2 ∧ δ.2 ≤ 1 ∧
        -1 ≤ δ.1 - δ.2 ∧ δ.1 - δ.2 ≤ (7 + (β : ℤ)) + 1 ∧
        (-2 * (β : ℤ) - 8 + δ.1 - 3 * δ.2) % 7 = 0 := by
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cornerRepL_valid (β : ℕ) (hβ : β ≤ 6) :
    (cornerRepL β).Nodup ∧
      ∀ δ ∈ cornerRepL β,
        δ ∈ cornerRemL β ∨
        ¬ (δ.1 ≤ 1 ∧ -1 ≤ δ.2 ∧ δ.1 - δ.2 ≤ 1 ∧
            ((β : ℤ) + 4 + δ.1 - 3 * (4 + δ.2)) % 7 = 0) := by
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cornerRepU_valid (β : ℕ) (hβ : β ≤ 6) :
    (cornerRepU β).Nodup ∧
      ∀ δ ∈ cornerRepU β,
        δ ∈ cornerRemU β ∨
        ¬ (δ.1 ≤ 1 ∧ δ.2 ≤ 1 ∧ -1 ≤ δ.1 - δ.2 ∧
            (-2 * (β : ℤ) - 8 + δ.1 - 3 * δ.2) % 7 = 0) := by
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma corner_rem_disj_aux (β : ℕ) (hβ : β ≤ 6) :
    (∀ δ₁ ∈ cornerRemL β, ∀ δ₂ ∈ cornerRemU β, δ₁.2 - δ₂.2 < 7 + (β : ℤ)) ∧
      (∀ δ₁ ∈ cornerRepL β, ∀ δ₂ ∈ cornerRepU β, δ₁.2 - δ₂.2 < 7 + (β : ℤ)) := by
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cornerRemL_covered_by_cornerRepL (β : ℕ) (hβ : β ≤ 6) :
    ∀ δ ∈ cornerRemL β, ∀ w ∈ triangularBall δ 1,
      w.1 ≤ 0 → 0 ≤ w.2 → ∃ δ' ∈ cornerRepL β, triangularDist w δ' ≤ 1 := by
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cornerRemU_covered_by_cornerRepU (β : ℕ) (hβ : β ≤ 6) :
    ∀ δ ∈ cornerRemU β, ∀ w ∈ triangularBall δ 1,
      w.1 ≤ 0 → w.2 ≤ 0 → w.2 ≤ w.1 → ∃ δ' ∈ cornerRepU β, triangularDist w δ' ≤ 1 := by
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cornerRemL_subset_phaseTwo (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    cornerShiftFinset (cornerL q β) (cornerRemL β) ⊆ phaseTwoShiftedFinset q β := by
  intro p hp
  rw [mem_cornerShiftFinset] at hp
  rcases hp with ⟨δ, hδ, rfl⟩
  have hval := (cornerRemL_valid β hβ).2 δ hδ
  have hd : 7 + (β : ℤ) ≤ ((7 * q + β : ℕ) : ℤ) := by omega
  rw [mem_phaseTwoShiftedFinset, mem_domPattern_one_iff, cornerL_def, Prod.mk_add_mk]
  refine ⟨?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  dsimp only
  have heq : ((7 * q + β : ℕ) : ℤ) + 4 + δ.1 - 3 * (4 + δ.2) =
      ((β : ℤ) + 4 + δ.1 - 3 * (4 + δ.2)) + 7 * (q : ℤ) := by push_cast; ring
  rw [heq]
  omega

private lemma cornerRemU_subset_phaseTwo (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    cornerShiftFinset (cornerU q β) (cornerRemU β) ⊆ phaseTwoShiftedFinset q β := by
  intro p hp
  rw [mem_cornerShiftFinset] at hp
  rcases hp with ⟨δ, hδ, rfl⟩
  have hval := (cornerRemU_valid β hβ).2 δ hδ
  have hd : 7 + (β : ℤ) ≤ ((7 * q + β : ℕ) : ℤ) := by omega
  rw [mem_phaseTwoShiftedFinset, mem_domPattern_one_iff, cornerU_def, Prod.mk_add_mk]
  refine ⟨?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  dsimp only
  have heq : ((7 * q + β : ℕ) : ℤ) + 4 + δ.1 - 3 * (((7 * q + β : ℕ) : ℤ) + 4 + δ.2) =
      (-2 * (β : ℤ) - 8 + δ.1 - 3 * δ.2) - 7 * (2 * (q : ℤ)) := by push_cast; ring
  rw [heq]
  omega

private lemma disjoint_cornerShiftFinset_LU (q β : ℕ) (hq : 1 ≤ q)
    {l₁ l₂ : List (ℤ × ℤ)}
    (hsep : ∀ δ₁ ∈ l₁, ∀ δ₂ ∈ l₂, δ₁.2 - δ₂.2 < 7 + (β : ℤ)) :
    Disjoint (cornerShiftFinset (cornerL q β) l₁) (cornerShiftFinset (cornerU q β) l₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_cornerShiftFinset] at hp1 hp2
  rcases hp1 with ⟨δ₁, hδ₁, rfl⟩
  rcases hp2 with ⟨δ₂, hδ₂, hp2⟩
  have hsep_pair := hsep δ₁ hδ₁ δ₂ hδ₂
  have hy := congrArg Prod.snd hp2
  rw [cornerL_def, cornerU_def] at hy
  simp only [Prod.snd_add] at hy
  omega

private lemma disjoint_repL_rem (q β : ℕ) (hβ : β ≤ 6) :
    Disjoint (cornerShiftFinset (cornerL q β) (cornerRepL β))
      ((phaseTwoShiftedFinset q β \ cornerShiftFinset (cornerL q β) (cornerRemL β)) \
        cornerShiftFinset (cornerU q β) (cornerRemU β)) := by
  rw [Finset.disjoint_left]
  intro p hpRep hpRest
  rw [mem_cornerShiftFinset] at hpRep
  rcases hpRep with ⟨δ, hδ, rfl⟩
  simp only [Finset.mem_sdiff, mem_phaseTwoShiftedFinset, mem_domPattern_one_iff,
    mem_cornerShiftFinset, cornerL_def, Prod.fst_add, Prod.snd_add] at hpRest
  rcases hpRest with ⟨⟨⟨hmod, _, ha2, hb1, _, _, hd2⟩, hnotL⟩, _⟩
  rcases (cornerRepL_valid β hβ).2 δ hδ with hIn | hFail
  · exact hnotL ⟨δ, hIn, rfl⟩
  · apply hFail
    refine ⟨by omega, by omega, by omega, ?_⟩
    have heq : ((β : ℤ) + 4 + δ.1 - 3 * (4 + δ.2)) =
        (((7 * q + β : ℕ) : ℤ) + 4 + δ.1 - 3 * (4 + δ.2)) - 7 * (q : ℤ) := by push_cast; ring
    rw [heq]
    omega

private lemma disjoint_repU_rem (q β : ℕ) (hβ : β ≤ 6) :
    Disjoint (cornerShiftFinset (cornerU q β) (cornerRepU β))
      ((phaseTwoShiftedFinset q β \ cornerShiftFinset (cornerL q β) (cornerRemL β)) \
        cornerShiftFinset (cornerU q β) (cornerRemU β)) := by
  rw [Finset.disjoint_left]
  intro p hpRep hpRest
  rw [mem_cornerShiftFinset] at hpRep
  rcases hpRep with ⟨δ, hδ, rfl⟩
  simp only [Finset.mem_sdiff, mem_phaseTwoShiftedFinset, mem_domPattern_one_iff,
    mem_cornerShiftFinset, cornerU_def, Prod.fst_add, Prod.snd_add] at hpRest
  rcases hpRest with ⟨⟨⟨hmod, _, ha2, _, hb2, hd1, _⟩, _⟩, hnotU⟩
  rcases (cornerRepU_valid β hβ).2 δ hδ with hIn | hFail
  · exact hnotU ⟨δ, hIn, rfl⟩
  · apply hFail
    refine ⟨by omega, by omega, by omega, ?_⟩
    have heq : (-2 * (β : ℤ) - 8 + δ.1 - 3 * δ.2) =
        (((7 * q + β : ℕ) : ℤ) + 4 + δ.1 - 3 * (((7 * q + β : ℕ) : ℤ) + 4 + δ.2)) +
          7 * (2 * (q : ℤ)) := by push_cast; ring
    rw [heq]
    omega

/-- Every translated vertex `toLat u + (4, 4)` of $T_{7q+\beta}$ is covered within distance $1$ by
`phaseThreeShiftedFinset q β`. -/
theorem phaseThreeShiftedFinset_covers (q β : ℕ) (hβ : β ≤ 6)
    (u : TriangularVertex (7 * q + β)) :
    ∃ p ∈ phaseThreeShiftedFinset q β, triangularDist (toLat u + (4, 4)) p ≤ 1 := by
  obtain ⟨p, hp2, hdist⟩ := phaseTwoShiftedFinset_covers q β u
  have hu := u.sum_le
  by_cases hpL : p ∈ cornerShiftFinset (cornerL q β) (cornerRemL β)
  · rw [mem_cornerShiftFinset] at hpL
    rcases hpL with ⟨δ, hδ, rfl⟩
    let w : ℤ × ℤ := (toLat u + (4, 4)) - cornerL q β
    have hw_dist : triangularDist w δ ≤ 1 := by
      dsimp only [w]
      rw [← triangularDist_add_left (cornerL q β) ((toLat u + (4, 4)) - cornerL q β) δ]
      simpa [add_sub_cancel] using hdist
    have hw_ball : w ∈ triangularBall δ 1 := by
      rw [mem_triangularBall, triangularDist_comm]
      exact hw_dist
    have hw1 : w.1 ≤ 0 := by
      simp only [w, cornerL_def, toLat_def, Prod.fst_sub, Prod.fst_add]
      omega
    have hw2 : 0 ≤ w.2 := by
      simp only [w, cornerL_def, toLat_def, Prod.snd_sub, Prod.snd_add]
      omega
    obtain ⟨δ', hδ', hdist'⟩ := cornerRemL_covered_by_cornerRepL β hβ δ hδ w hw_ball hw1 hw2
    refine ⟨cornerL q β + δ', ?_, ?_⟩
    · rw [phaseThreeShiftedFinset_def]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_cornerShiftFinset.mpr ⟨δ', hδ', rfl⟩))
    · rw [← triangularDist_add_left (cornerL q β) w δ'] at hdist'
      simpa [w, add_sub_cancel] using hdist'
  · by_cases hpU : p ∈ cornerShiftFinset (cornerU q β) (cornerRemU β)
    · rw [mem_cornerShiftFinset] at hpU
      rcases hpU with ⟨δ, hδ, rfl⟩
      let w : ℤ × ℤ := (toLat u + (4, 4)) - cornerU q β
      have hw_dist : triangularDist w δ ≤ 1 := by
        dsimp only [w]
        rw [← triangularDist_add_left (cornerU q β) ((toLat u + (4, 4)) - cornerU q β) δ]
        simpa [add_sub_cancel] using hdist
      have hw_ball : w ∈ triangularBall δ 1 := by
        rw [mem_triangularBall, triangularDist_comm]
        exact hw_dist
      have hw1 : w.1 ≤ 0 := by
        simp only [w, cornerU_def, toLat_def, Prod.fst_sub, Prod.fst_add]
        omega
      have hw2 : w.2 ≤ 0 := by
        simp only [w, cornerU_def, toLat_def, Prod.snd_sub, Prod.snd_add]
        omega
      have hw21 : w.2 ≤ w.1 := by
        simp only [w, cornerU_def, toLat_def, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add]
        omega
      obtain ⟨δ', hδ', hdist'⟩ :=
        cornerRemU_covered_by_cornerRepU β hβ δ hδ w hw_ball hw1 hw2 hw21
      refine ⟨cornerU q β + δ', ?_, ?_⟩
      · rw [phaseThreeShiftedFinset_def]
        exact Finset.mem_union_right _ (mem_cornerShiftFinset.mpr ⟨δ', hδ', rfl⟩)
      · rw [← triangularDist_add_left (cornerU q β) w δ'] at hdist'
        simpa [w, add_sub_cancel] using hdist'
    · refine ⟨p, ?_, hdist⟩
      rw [phaseThreeShiftedFinset_def]
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp2, hpL⟩, hpU⟩))

private lemma card_cornerShiftFinset_of_nodup (c : ℤ × ℤ) {l : List (ℤ × ℤ)} (hl : l.Nodup) :
    (cornerShiftFinset c l).card = l.length := by
  rw [cornerShiftFinset_def, Finset.card_map, List.toFinset_card_of_nodup hl]

private lemma phaseThree_penalty_balance (β : ℕ) (hβ : β ≤ 6) :
    phaseTwoPenalty β + (cornerRepL β).length + (cornerRepU β).length + 1 =
      (cornerRemL β).length + (cornerRemU β).length + β := by
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 ∨ β = 5 ∨ β = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact cardinality of the Phase III dominating set (`improvement.tex:177`). -/
theorem card_phaseThreeShiftedFinset (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    (phaseThreeShiftedFinset q β).card =
      (7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2) / 2 := by
  let remL := cornerShiftFinset (cornerL q β) (cornerRemL β)
  let remU := cornerShiftFinset (cornerU q β) (cornerRemU β)
  let repL := cornerShiftFinset (cornerL q β) (cornerRepL β)
  let repU := cornerShiftFinset (cornerU q β) (cornerRepU β)
  have hsubL : remL ⊆ phaseTwoShiftedFinset q β := cornerRemL_subset_phaseTwo q β hq hβ
  have hsubU : remU ⊆ phaseTwoShiftedFinset q β := cornerRemU_subset_phaseTwo q β hq hβ
  have hdisj_rem : Disjoint remL remU :=
    disjoint_cornerShiftFinset_LU q β hq (corner_rem_disj_aux β hβ).1
  have hdisj_rep : Disjoint repL repU :=
    disjoint_cornerShiftFinset_LU q β hq (corner_rem_disj_aux β hβ).2
  have hdisj_L : Disjoint repL ((phaseTwoShiftedFinset q β \ remL) \ remU) :=
    disjoint_repL_rem q β hβ
  have hdisj_U : Disjoint repU ((phaseTwoShiftedFinset q β \ remL) \ remU) :=
    disjoint_repU_rem q β hβ
  have hsubU' : remU ⊆ phaseTwoShiftedFinset q β \ remL := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hsubU hx, Finset.disjoint_right.mp hdisj_rem hx⟩
  have hcard_rest : ((phaseTwoShiftedFinset q β \ remL) \ remU).card +
      (remL.card + remU.card) = (phaseTwoShiftedFinset q β).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsubU'
    have h2 := Finset.card_sdiff_add_card_eq_card hsubL
    omega
  have hcard3 : (phaseThreeShiftedFinset q β).card =
      ((phaseTwoShiftedFinset q β \ remL) \ remU).card + repL.card + repU.card := by
    rw [phaseThreeShiftedFinset_def]
    change (((phaseTwoShiftedFinset q β \ remL) \ remU) ∪ repL ∪ repU).card = _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hdisj_U.symm, hdisj_rep⟩), Finset.card_union_of_disjoint hdisj_L.symm]
  have hcremL : remL.card = (cornerRemL β).length :=
    card_cornerShiftFinset_of_nodup _ (cornerRemL_valid β hβ).1
  have hcremU : remU.card = (cornerRemU β).length :=
    card_cornerShiftFinset_of_nodup _ (cornerRemU_valid β hβ).1
  have hcrepL : repL.card = (cornerRepL β).length :=
    card_cornerShiftFinset_of_nodup _ (cornerRepL_valid β hβ).1
  have hcrepU : repU.card = (cornerRepU β).length :=
    card_cornerShiftFinset_of_nodup _ (cornerRepU_valid β hβ).1
  have hcard2 := card_phaseTwoShiftedFinset q β hq hβ
  have hbal := phaseThree_penalty_balance β hβ
  obtain ⟨m, hm⟩ := two_dvd_quad q β
  have hge : 16 ≤ 7 * q ^ 2 + (2 * β + 9) * q := by nlinarith
  have hm_ge : 8 ≤ m := by omega
  have hm_div : (7 * q ^ 2 + (2 * β + 9) * q) / 2 = m := by
    rw [hm, Nat.mul_div_right _ (by decide)]
  have hnum_div : (7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2) / 2 = m + β - 1 := by
    have heq : 7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2 = 2 * (m + β - 1) := by omega
    rw [heq, Nat.mul_div_right _ (by decide)]
  rw [hm_div] at hcard2
  rw [hnum_div]
  omega

/-- **Improved upper bound for $\gamma(T_d)$** (`intro.tex:98-103`, integer form): for $d = 7q +
\beta$ with $q \ge 1$ and
$0 \le \beta \le 6$, $\gamma(T_d) \le (7q^2 + (2\beta + 9)q + 2\beta - 2) / 2$. -/
theorem dominationNumber_triangularGridGraph_improved_bound (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    (triangularGridGraph (7 * q + β)).dominationNumber ≤
      (7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2) / 2 := by
  refine (dominationNumber_le_card_of_shifted_cover (7 * q + β) (4, 4)
    (phaseThreeShiftedFinset q β) (phaseThreeShiftedFinset_covers q β hβ)).trans_eq ?_
  exact card_phaseThreeShiftedFinset q β hq hβ

/-- **Improved upper bound for $\gamma(T_d)$** (`intro.tex:101`, `improvement.tex:177`,
real form): for $d = 7q + \beta$ with $q \ge 1$ and $0 \le \beta \le 6$,
$\gamma(T_d) \le 3.5 q^2 + (\beta + 4.5) q + \beta - 1$. -/
theorem dominationNumber_triangularGridGraph_improved_bound_real
    (q β : ℕ) (hq : 1 ≤ q) (hβ : β ≤ 6) :
    ((triangularGridGraph (7 * q + β)).dominationNumber : ℝ) ≤
      3.5 * (q : ℝ) ^ 2 + ((β : ℝ) + 4.5) * (q : ℝ) + (β : ℝ) - 1 := by
  have hnat := dominationNumber_triangularGridGraph_improved_bound q β hq hβ
  obtain ⟨m, hm⟩ := two_dvd_quad q β
  have hge : 16 ≤ 7 * q ^ 2 + (2 * β + 9) * q := by nlinarith
  have hm_ge : 8 ≤ m := by omega
  have hnum_div : (7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2) / 2 = m + β - 1 := by
    have heq : 7 * q ^ 2 + (2 * β + 9) * q + 2 * β - 2 = 2 * (m + β - 1) := by omega
    rw [heq, Nat.mul_div_right _ (by decide)]
  rw [hnum_div] at hnat
  have hcast : ((triangularGridGraph (7 * q + β)).dominationNumber : ℝ) ≤
      ((m + β - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hm_real : (2 : ℝ) * (m : ℝ) = 7 * (q : ℝ) ^ 2 + (2 * (β : ℝ) + 9) * (q : ℝ) := by
    exact_mod_cast hm.symm
  have hsub_cast : ((m + β - 1 : ℕ) : ℝ) = (m : ℝ) + (β : ℝ) - 1 := by
    have hle : 1 ≤ m + β := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
    push_cast
    ring
  linarith

end Papers.arxiv_2605_30655
