module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, Neetu, "Exact and Asymptotic
   Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups", arXiv:2602.09073 (v1),
   https://arxiv.org/abs/2602.09073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09073.Defs
public import Papers.arxiv_2602_09073.PreliminariesMod2n
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Boundary Subset Bounds of Size $2n$ in $\mathrm{Dic}_{4n}$ (Section 5, Theorems 1.8 and 1.9)

This module formalizes Section 5 (`Proof of Theorems 1.7 and 1.9`, `Main.tex:689-778`),
Theorem 1.8 (`\label{Theorem1.7}`, `Main.tex:263-283`), and Theorem 1.9 (`\label{Theorem 1.9}`,
`Main.tex:284-300`) of Mandal and Neetu (`arXiv:2602.09073v1`), establishing lower and upper
bounds on the numbers of MSTD, MDTS, and balanced subsets of cardinality $2n$ in
$\mathrm{Dic}_{4n}$ for $n \ge 6$.

## Main declarations

* `Papers.arxiv_2602_09073.rotArc_mul_rotArc`, `Papers.arxiv_2602_09073.rotArc_div_rotArc`,
  `Papers.arxiv_2602_09073.reflOfExponents_mul_reflOfExponents`,
  `Papers.arxiv_2602_09073.reflOfExponents_div_reflOfExponents`,
  `Papers.arxiv_2602_09073.rotArc_div_reflOfExponents_union_symm`: coset block decompositions
  for $A = R_r \cup S b$ (`Main.tex:694-712`, `\eqref{thm-eq-1}`).
* `Papers.arxiv_2602_09073.familyMulDominantCount_halfGroupArcType_ge`,
  `Papers.arxiv_2602_09073.familyMulDominantCount_halfGroupArcType_le`: Claim 1
  (`Main.tex:713-731`) and Theorem 1.8 MSTD bounds on `halfGroupArcType n`.
* `Papers.arxiv_2602_09073.familyDivDominantCount_halfGroupArcType_ge_of_even`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_halfGroupArcType_eq_zero_of_odd`: Claim 2
  (`Main.tex:732-747`) and Theorem 1.8 MDTS bounds on `halfGroupArcType n`.
* `Papers.arxiv_2602_09073.familyMulDivBalancedCount_halfGroupArcType_ge_of_even`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_halfGroupArcType_ge_of_odd`: Claim 3
  (`Main.tex:748-773`) and Theorem 1.8 balanced bounds on `halfGroupArcType n`.
* `Papers.arxiv_2602_09073.mulDominantCardCount_two_mul_ge`,
  `Papers.arxiv_2602_09073.divDominantCardCount_two_mul_ge_of_even`,
  `Papers.arxiv_2602_09073.divDominantCardCount_two_mul_ge_of_odd`,
  `Papers.arxiv_2602_09073.mulDivBalancedCardCount_two_mul_ge_of_even`,
  `Papers.arxiv_2602_09073.mulDivBalancedCardCount_two_mul_ge_of_odd`: Theorem 1.9
  (`\label{Theorem 1.9}`, `Main.tex:284-300`), giving lower bounds on
  $\mathrm{S}_{\mathrm{Dic}_{4n}}(2n)$, $\mathrm{D}_{\mathrm{Dic}_{4n}}(2n)$, and
  $\mathrm{B}_{\mathrm{Dic}_{4n}}(2n)$ for $n \ge 6$.
* `Papers.arxiv_2602_09073.claim3_step2_overlap_counterexample`: counterexample to the
  disjointness/avoidance step in the proof of Section 5, Claim 3 (`Main.tex:762`,
  `arXiv:2602.09073v1`).

## Source correspondence

Corresponds to `Main.tex` (v1):
* Section 5 (`\label{section-5}`, `Main.tex:689-778`): coset block decompositions and Claims 1–3.
* Theorem 1.8 (`\label{Theorem1.7}`, `Main.tex:263-283`): `halfGroupArcType` bounds.
* Theorem 1.9 (`\label{Theorem 1.9}`, `Main.tex:284-300`): global size-$2n$ lower bounds.

## Formalization notes

See `Papers/arxiv_2602_09073/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2602_09073.claim3_step2_overlap_counterexample` for a repairable proof-step
collision in Section 5, Claim 3 (`Main.tex:762`, `arXiv:2602.09073v1`).
-/

public section

namespace Papers.arxiv_2602_09073

open scoped Finset Pointwise

/-! ### 1. Coset Block Decompositions of $A = R_r \cup S b$ (`Main.tex:694-712`) -/

private theorem zmod_two_mul_neZero (n : ℕ) [NeZero n] : NeZero (2 * n) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos Nat.two_pos (NeZero.pos n))⟩

/-- Product block $R_r + R_r = \mathcal{R}_{2r} \setminus \{a^{2r + 2n - 1}\}$
(`Main.tex:696`). -/
theorem rotArc_mul_rotArc (n r : ℕ) [NeZero n] :
    rotArc n r * rotArc n r =
      (rotCoset n r).erase (rot n ((2 * r + 2 * n - 1 : ℕ) : ZMod (2 * n))) := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have h2n : NeZero (2 * n) := zmod_two_mul_neZero n
  rw [rotArc_def, rotCoset_def]
  ext g
  simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_range, Finset.mem_erase]
  constructor
  · rintro ⟨_, ⟨t1, ht1, rfl⟩, _, ⟨t2, ht2, rfl⟩, rfl⟩
    rw [rot_mul_rot]
    have hcast : ((r + t1 : ℕ) : ZMod (2 * n)) + ((r + t2 : ℕ) : ZMod (2 * n)) =
        ((2 * r + (t1 + t2) : ℕ) : ZMod (2 * n)) := by push_cast; ring
    refine ⟨?_, ⟨t1 + t2, by omega, by rw [hcast]⟩⟩
    rw [hcast, ne_eq, rot_inj]
    intro heq
    have hsub : ((t1 + t2 : ℕ) : ZMod (2 * n)) = ((2 * n - 1 : ℕ) : ZMod (2 * n)) := by
      have h1 := congrArg (· - ((2 * r : ℕ) : ZMod (2 * n))) heq
      have h2 : 2 * r + 2 * n - 1 = 2 * r + (2 * n - 1) := by omega
      rw [h2, Nat.cast_add, Nat.cast_add] at h1
      simpa using h1
    have hval := congrArg ZMod.val hsub
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  · rintro ⟨hne, ⟨t, ht, rfl⟩⟩
    have ht_lt : t < 2 * n - 1 := by
      by_contra hge
      have hteq : t = 2 * n - 1 := by omega
      apply hne; subst hteq; congr 2; omega
    obtain ⟨t1, ht1, t2, ht2, rfl⟩ : ∃ t1 < n, ∃ t2 < n, t = t1 + t2 := by
      by_cases htn : t < n
      · exact ⟨t, htn, 0, by omega, by omega⟩
      · exact ⟨n - 1, by omega, t - (n - 1), by omega, by omega⟩
    refine ⟨rot n ((r + t1 : ℕ) : ZMod (2 * n)), ⟨t1, ht1, rfl⟩,
      rot n ((r + t2 : ℕ) : ZMod (2 * n)), ⟨t2, ht2, rfl⟩, ?_⟩
    rw [rot_mul_rot]; congr 1; push_cast; ring

/-- Quotient block $R_r - R_r = \mathcal{R}_0 \setminus \{a^n\}$ (`Main.tex:696`). -/
theorem rotArc_div_rotArc (n r : ℕ) [NeZero n] :
    rotArc n r / rotArc n r = (rotCoset n 0).erase (rot n (n : ZMod (2 * n))) := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have h2n : NeZero (2 * n) := zmod_two_mul_neZero n
  rw [rotArc_def, rotCoset_def]
  ext g
  simp only [Finset.mem_div, Finset.mem_image, Finset.mem_range, Finset.mem_erase]
  constructor
  · rintro ⟨_, ⟨t1, ht1, rfl⟩, _, ⟨t2, ht2, rfl⟩, rfl⟩
    rw [rot_div_rot]
    have hdiff : ((r + t1 : ℕ) : ZMod (2 * n)) - ((r + t2 : ℕ) : ZMod (2 * n)) =
        (t1 : ZMod (2 * n)) - (t2 : ZMod (2 * n)) := by push_cast; ring
    refine ⟨?_, ⟨(((t1 : ZMod (2 * n)) - (t2 : ZMod (2 * n))).val), ZMod.val_lt _, ?_⟩⟩
    · rw [hdiff, ne_eq, rot_inj]
      intro heq
      by_cases hle : t2 ≤ t1
      · have hsub : ((t1 - t2 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) := by
          rw [Nat.cast_sub hle, heq]
        have hval := congrArg ZMod.val hsub
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        omega
      · have hsub : ((2 * n + t1 - t2 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, heq]
        have hval := congrArg ZMod.val hsub
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        omega
    · congr 1; push_cast; rw [zero_add, ZMod.natCast_zmod_val]; ring
  · rintro ⟨hne, ⟨t, ht, rfl⟩⟩
    have ht_ne : t ≠ n := by intro hteq; subst hteq; exact hne (by simp)
    by_cases htn : t < n
    · refine ⟨rot n ((r + t : ℕ) : ZMod (2 * n)), ⟨t, htn, rfl⟩,
        rot n ((r + 0 : ℕ) : ZMod (2 * n)), ⟨0, by omega, rfl⟩, ?_⟩
      rw [rot_div_rot]; congr 1; push_cast; ring
    · refine ⟨rot n ((r + 0 : ℕ) : ZMod (2 * n)), ⟨0, by omega, rfl⟩,
        rot n ((r + (2 * n - t) : ℕ) : ZMod (2 * n)), ⟨2 * n - t, by omega, rfl⟩, ?_⟩
      rw [rot_div_rot]; congr 1
      have h2n_eq : ((2 * n : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) * 2 := by push_cast; ring
      have hcast : ((r + 0 : ℕ) : ZMod (2 * n)) - ((r + (2 * n - t) : ℕ) : ZMod (2 * n)) =
          ((2 * 0 + t : ℕ) : ZMod (2 * n)) - ((2 * n : ℕ) : ZMod (2 * n)) := by
        push_cast; rw [Nat.cast_sub (by omega), h2n_eq]; ring
      rw [hcast, ZMod.natCast_self, sub_zero]

/-- Product block $Sb + Sb = \{a^{i_j - i_k + n} : i_j, i_k \in \mathcal{S}\}$
(`Main.tex:705`). -/
theorem reflOfExponents_mul_reflOfExponents (n : ℕ) (S : Finset (ZMod (2 * n))) :
    reflOfExponents n S * reflOfExponents n S =
      (S - S).image fun d ↦ rot n (d + (n : ZMod (2 * n))) := by
  rw [reflOfExponents_def]
  ext g
  simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_sub]
  exact ⟨by rintro ⟨_, ⟨s1, hs1, rfl⟩, _, ⟨s2, hs2, rfl⟩, rfl⟩
            rw [refl_mul_refl]; exact ⟨s1 - s2, ⟨s1, hs1, s2, hs2, rfl⟩, rfl⟩,
    by rintro ⟨d, ⟨s1, hs1, s2, hs2, rfl⟩, rfl⟩
       exact ⟨refl n s1, ⟨s1, hs1, rfl⟩, refl n s2, ⟨s2, hs2, rfl⟩, refl_mul_refl n s1 s2⟩⟩

/-- Quotient block $Sb - Sb = \{a^{i_j - i_k} : i_j, i_k \in \mathcal{S}\}$
(`Main.tex:707`). -/
theorem reflOfExponents_div_reflOfExponents (n : ℕ) (S : Finset (ZMod (2 * n))) :
    reflOfExponents n S / reflOfExponents n S = (S - S).image (rot n) := by
  rw [reflOfExponents_def]
  ext g
  simp only [Finset.mem_div, Finset.mem_image, Finset.mem_sub]
  exact ⟨by rintro ⟨_, ⟨s1, hs1, rfl⟩, _, ⟨s2, hs2, rfl⟩, rfl⟩
            rw [refl_div_refl]; exact ⟨s1 - s2, ⟨s1, hs1, s2, hs2, rfl⟩, rfl⟩,
    by rintro ⟨d, ⟨s1, hs1, s2, hs2, rfl⟩, rfl⟩
       exact ⟨refl n s1, ⟨s1, hs1, rfl⟩, refl n s2, ⟨s2, hs2, rfl⟩, refl_div_refl n s1 s2⟩⟩

private theorem rotArc_mul_reflOfExponents_eq (n r : ℕ) (S : Finset (ZMod (2 * n))) :
    rotArc n r * reflOfExponents n S =
      ((Finset.range n) ×ˢ S).image fun p ↦
        refl n (((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2) := by
  rw [rotArc_def, reflOfExponents_def]
  ext g
  simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
    rw [rot_mul_refl]; refine ⟨(t, s), ⟨ht, hs⟩, ?_⟩; congr 1; push_cast; ring
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ⟨rot n ((r + t : ℕ) : ZMod (2 * n)), ⟨t, ht, rfl⟩, refl n s, ⟨s, hs, rfl⟩, ?_⟩
    rw [rot_mul_refl]; congr 1; push_cast; ring

private theorem reflOfExponents_mul_rotArc_eq (n r : ℕ) (S : Finset (ZMod (2 * n))) :
    reflOfExponents n S * rotArc n r =
      (S ×ˢ (Finset.range n)).image fun p ↦
        refl n (p.1 - ((r + p.2 : ℕ) : ZMod (2 * n))) := by
  rw [rotArc_def, reflOfExponents_def]
  ext g
  simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
            rw [refl_mul_rot]; exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩,
    by rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
       exact ⟨refl n s, ⟨s, hs, rfl⟩, rot n ((r + t : ℕ) : ZMod (2 * n)), ⟨t, ht, rfl⟩,
         refl_mul_rot n s _⟩⟩

private theorem rotArc_div_reflOfExponents_eq (n r : ℕ) (S : Finset (ZMod (2 * n))) :
    rotArc n r / reflOfExponents n S =
      ((Finset.range n) ×ˢ S).image fun p ↦
        refl n (((r + p.1 : ℕ) : ZMod (2 * n)) + p.2 + (n : ZMod (2 * n))) := by
  rw [rotArc_def, reflOfExponents_def]
  ext g
  simp only [Finset.mem_div, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
            rw [rot_div_refl]; exact ⟨(t, s), ⟨ht, hs⟩, rfl⟩,
    by rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
       exact ⟨rot n ((r + t : ℕ) : ZMod (2 * n)), ⟨t, ht, rfl⟩, refl n s, ⟨s, hs, rfl⟩,
         rot_div_refl n _ s⟩⟩

private theorem reflOfExponents_div_rotArc_eq (n r : ℕ) (S : Finset (ZMod (2 * n))) :
    reflOfExponents n S / rotArc n r =
      (S ×ˢ (Finset.range n)).image fun p ↦
        refl n (p.1 + ((r + p.2 : ℕ) : ZMod (2 * n))) := by
  rw [rotArc_def, reflOfExponents_def]
  ext g
  simp only [Finset.mem_div, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
            rw [refl_div_rot]; exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩,
    by rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
       exact ⟨refl n s, ⟨s, hs, rfl⟩, rot n ((r + t : ℕ) : ZMod (2 * n)), ⟨t, ht, rfl⟩,
         refl_div_rot n s _⟩⟩

/-- Mixed quotient coset identity $(R_r - Sb) \cup (Sb - R_r) = \mathcal{F}_{2n} = \mathcal{F}_0$
(`Main.tex:710-712`, `\eqref{thm-eq-1}`). -/
theorem rotArc_div_reflOfExponents_union_symm (n r : ℕ) [NeZero n]
    {S : Finset (ZMod (2 * n))} (hS : S.Nonempty) :
    (rotArc n r / reflOfExponents n S) ∪ (reflOfExponents n S / rotArc n r) = reflCoset n 0 := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have h2n : NeZero (2 * n) := zmod_two_mul_neZero n
  obtain ⟨s0, hs0⟩ := hS
  ext g
  simp only [Finset.mem_union, rotArc_div_reflOfExponents_eq, reflOfExponents_div_rotArc_eq,
    mem_reflCoset_iff, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    let d : ZMod (2 * n) := i - ((r : ℕ) : ZMod (2 * n)) - s0
    have hd_cast : (d.val : ZMod (2 * n)) = d := ZMod.natCast_zmod_val d
    have hd_lt : d.val < 2 * n := ZMod.val_lt d
    by_cases hlt : d.val < n
    · right; refine ⟨(s0, d.val), ⟨hs0, hlt⟩, ?_⟩
      dsimp only; congr 1; rw [Nat.cast_add, hd_cast]; dsimp only [d]; ring
    · left; refine ⟨(d.val - n, s0), ⟨by omega, hs0⟩, ?_⟩
      dsimp only; congr 1
      have hsub : ((d.val - n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) = d := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), hd_cast]
      calc
        ((r + (d.val - n) : ℕ) : ZMod (2 * n)) + s0 + (n : ZMod (2 * n))
          = ((r : ℕ) : ZMod (2 * n)) + s0 +
              (((d.val - n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n))) := by push_cast; ring
        _ = ((r : ℕ) : ZMod (2 * n)) + s0 + d := by rw [hsub]
        _ = i := by dsimp only [d]; ring

private theorem rot_part_mul_eq (n r : ℕ) [NeZero n] (S : Finset (ZMod (2 * n))) :
    (rotArc n r * rotArc n r) ∪ (reflOfExponents n S * reflOfExponents n S) =
      if ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) ∈ S - S then rotCoset n 0
      else (rotCoset n 0).erase (rot n ((2 * r + 2 * n - 1 : ℕ) : ZMod (2 * n))) := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have h_exp : ((2 * r + 2 * n - 1 : ℕ) : ZMod (2 * n)) =
      ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) := by
    have hnat : 2 * r + 2 * n - 1 = (2 * r + n - 1) + n := by omega
    rw [hnat, Nat.cast_add]
  rw [rotArc_mul_rotArc, rotCoset_eq_rotCoset_zero n r, reflOfExponents_mul_reflOfExponents]
  let target := rot n ((2 * r + 2 * n - 1 : ℕ) : ZMod (2 * n))
  have hsub_coset : ((S - S).image fun d ↦ rot n (d + (n : ZMod (2 * n)))) ⊆ rotCoset n 0 := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨d, _, rfl⟩; exact mem_rotCoset_iff.mpr ⟨_, rfl⟩
  split_ifs with hmem
  · have ht_mem : target ∈ (S - S).image fun d ↦ rot n (d + (n : ZMod (2 * n))) :=
      Finset.mem_image.mpr ⟨_, hmem, by dsimp only [target]; rw [h_exp]⟩
    ext g; simp only [Finset.mem_union, Finset.mem_erase]
    refine ⟨by rintro (⟨_, hg⟩ | hg); exacts [hg, hsub_coset hg], fun hg ↦ ?_⟩
    by_cases hgt : g = target
    · right; rw [hgt]; exact ht_mem
    · exact Or.inl ⟨hgt, hg⟩
  · have ht_not : target ∉ (S - S).image fun d ↦ rot n (d + (n : ZMod (2 * n))) := by
      intro hin; rcases Finset.mem_image.mp hin with ⟨d, hd, heq⟩
      dsimp only [target] at heq; rw [h_exp, rot_inj] at heq; exact hmem (add_right_cancel heq ▸ hd)
    ext g; simp only [Finset.mem_union, Finset.mem_erase]
    exact ⟨by rintro (⟨hne, hg⟩ | hg); exacts [⟨hne, hg⟩,
        ⟨fun hgt ↦ by dsimp only [target] at ht_not; rw [← hgt] at ht_not; exact ht_not hg,
          hsub_coset hg⟩],
      fun ⟨hne, hg⟩ ↦ Or.inl ⟨hne, hg⟩⟩

private theorem rot_part_div_eq (n r : ℕ) [NeZero n] (S : Finset (ZMod (2 * n))) :
    (rotArc n r / rotArc n r) ∪ (reflOfExponents n S / reflOfExponents n S) =
      if (n : ZMod (2 * n)) ∈ S - S then rotCoset n 0
      else (rotCoset n 0).erase (rot n (n : ZMod (2 * n))) := by
  rw [rotArc_div_rotArc, reflOfExponents_div_reflOfExponents]
  let target := rot n (n : ZMod (2 * n))
  have hsub_coset : (S - S).image (rot n) ⊆ rotCoset n 0 := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨d, _, rfl⟩; exact mem_rotCoset_iff.mpr ⟨_, rfl⟩
  split_ifs with hmem
  · have ht_mem : target ∈ (S - S).image (rot n) := Finset.mem_image.mpr ⟨_, hmem, rfl⟩
    ext g; simp only [Finset.mem_union, Finset.mem_erase]
    refine ⟨by rintro (⟨_, hg⟩ | hg); exacts [hg, hsub_coset hg], fun hg ↦ ?_⟩
    by_cases hgt : g = target
    · right; rw [hgt]; exact ht_mem
    · exact Or.inl ⟨hgt, hg⟩
  · have ht_not : target ∉ (S - S).image (rot n) := by
      intro hin; rcases Finset.mem_image.mp hin with ⟨d, hd, heq⟩
      rw [rot_inj] at heq; exact hmem (heq ▸ hd)
    ext g; simp only [Finset.mem_union, Finset.mem_erase]
    exact ⟨by rintro (⟨hne, hg⟩ | hg); exacts [⟨hne, hg⟩,
        ⟨fun hgt ↦ by dsimp only [target] at ht_not; rw [← hgt] at ht_not; exact ht_not hg,
          hsub_coset hg⟩],
      fun ⟨hne, hg⟩ ↦ Or.inl ⟨hne, hg⟩⟩

private theorem card_rot_part_mul (n r : ℕ) [NeZero n] (S : Finset (ZMod (2 * n))) :
    #((rotArc n r * rotArc n r) ∪ (reflOfExponents n S * reflOfExponents n S)) =
      if ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) ∈ S - S then 2 * n else 2 * n - 1 := by
  rw [rot_part_mul_eq]; split_ifs
  · exact card_rotCoset n 0
  · rw [Finset.card_erase_of_mem (mem_rotCoset_iff.mpr ⟨_, rfl⟩), card_rotCoset]

private theorem card_rot_part_div (n r : ℕ) [NeZero n] (S : Finset (ZMod (2 * n))) :
    #((rotArc n r / rotArc n r) ∪ (reflOfExponents n S / reflOfExponents n S)) =
      if (n : ZMod (2 * n)) ∈ S - S then 2 * n else 2 * n - 1 := by
  rw [rot_part_div_eq]; split_ifs
  · exact card_rotCoset n 0
  · rw [Finset.card_erase_of_mem (mem_rotCoset_iff.mpr ⟨_, rfl⟩), card_rotCoset]

private theorem card_boundary_mul_self (n r : ℕ) [NeZero n] (S : Finset (ZMod (2 * n))) :
    #((rotArc n r ∪ reflOfExponents n S) * (rotArc n r ∪ reflOfExponents n S)) =
      #((rotArc n r * rotArc n r) ∪ (reflOfExponents n S * reflOfExponents n S)) +
        #((rotArc n r * reflOfExponents n S) ∪ (reflOfExponents n S * rotArc n r)) := by
  let R := rotArc n r; let B := reflOfExponents n S
  have hdecomp : (R ∪ B) * (R ∪ B) = ((R * R) ∪ (B * B)) ∪ ((R * B) ∪ (B * R)) := by
    rw [Finset.union_mul, Finset.mul_union, Finset.mul_union]
    ext g; simp only [Finset.mem_union]; tauto
  have hsub1 : (R * R) ∪ (B * B) ⊆ rotCoset n 0 := by
    rw [rot_part_mul_eq]; split_ifs; exacts [Finset.Subset.refl _, Finset.erase_subset _ _]
  have hsub2 : (R * B) ∪ (B * R) ⊆ reflCoset n 0 := by
    intro g hg; rcases Finset.mem_union.mp hg with h1 | h2
    · rw [rotArc_mul_reflOfExponents_eq] at h1
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; exact mem_reflCoset_iff.mpr ⟨_, rfl⟩
    · rw [reflOfExponents_mul_rotArc_eq] at h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩; exact mem_reflCoset_iff.mpr ⟨_, rfl⟩
  rw [hdecomp, Finset.card_union_of_disjoint ((disjoint_rotCoset_reflCoset n 0).mono hsub1 hsub2)]

private theorem card_boundary_div_self (n r : ℕ) [NeZero n] {S : Finset (ZMod (2 * n))}
    (hS : S.Nonempty) :
    #((rotArc n r ∪ reflOfExponents n S) / (rotArc n r ∪ reflOfExponents n S)) =
      (if (n : ZMod (2 * n)) ∈ S - S then 2 * n else 2 * n - 1) + 2 * n := by
  let R := rotArc n r; let B := reflOfExponents n S
  have hdecomp : (R ∪ B) / (R ∪ B) = ((R / R) ∪ (B / B)) ∪ ((R / B) ∪ (B / R)) := by
    ext g; simp only [Finset.mem_div, Finset.mem_union]
    constructor
    · rintro ⟨x, hx1 | hx2, y, hy1 | hy2, rfl⟩
      · exact Or.inl (Or.inl ⟨x, hx1, y, hy1, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx1, y, hy2, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hx2, y, hy1, rfl⟩)
      · exact Or.inl (Or.inr ⟨x, hx2, y, hy2, rfl⟩)
    · rintro ((⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩) |
        (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩))
      · exact ⟨x, Or.inl hx, y, Or.inl hy, rfl⟩
      · exact ⟨x, Or.inr hx, y, Or.inr hy, rfl⟩
      · exact ⟨x, Or.inl hx, y, Or.inr hy, rfl⟩
      · exact ⟨x, Or.inr hx, y, Or.inl hy, rfl⟩
  have hsub1 : (R / R) ∪ (B / B) ⊆ rotCoset n 0 := by
    rw [rot_part_div_eq]; split_ifs; exacts [Finset.Subset.refl _, Finset.erase_subset _ _]
  have hmix : (R / B) ∪ (B / R) = reflCoset n 0 :=
    rotArc_div_reflOfExponents_union_symm n r hS
  have hdisj : Disjoint ((R / R) ∪ (B / B)) ((R / B) ∪ (B / R)) := by
    rw [hmix]; exact (disjoint_rotCoset_reflCoset n 0).mono_left hsub1
  rw [hdecomp, Finset.card_union_of_disjoint hdisj, card_rot_part_div, hmix, card_reflCoset]

private theorem card_refl_part_mul_le (n r : ℕ) [NeZero n] (S : Finset (ZMod (2 * n))) :
    #((rotArc n r * reflOfExponents n S) ∪ (reflOfExponents n S * rotArc n r)) ≤ 2 * n := by
  have hsub : (rotArc n r * reflOfExponents n S) ∪ (reflOfExponents n S * rotArc n r) ⊆
      reflCoset n 0 := by
    intro g hg; rcases Finset.mem_union.mp hg with h1 | h2
    · rw [rotArc_mul_reflOfExponents_eq] at h1
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; exact mem_reflCoset_iff.mpr ⟨_, rfl⟩
    · rw [reflOfExponents_mul_rotArc_eq] at h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩; exact mem_reflCoset_iff.mpr ⟨_, rfl⟩
  calc
    #((rotArc n r * reflOfExponents n S) ∪ (reflOfExponents n S * rotArc n r))
      ≤ #(reflCoset n 0) := Finset.card_le_card hsub
    _ = 2 * n := card_reflCoset n 0

private theorem card_refl_part_mul_eq_of_arc_univ (n r : ℕ) [NeZero n]
    (S : Finset (ZMod (2 * n)))
    (huniv : ((Finset.range n) ×ˢ S).image
      (fun p ↦ ((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2) = Finset.univ) :
    #((rotArc n r * reflOfExponents n S) ∪ (reflOfExponents n S * rotArc n r)) = 2 * n := by
  have himg_refl : rotArc n r * reflOfExponents n S = reflCoset n 0 := by
    rw [rotArc_mul_reflOfExponents_eq]
    ext g; simp only [Finset.mem_image, Finset.mem_product, mem_reflCoset_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i ∈ ((Finset.range n) ×ˢ S).image
          (fun p ↦ ((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2) := by
        rw [huniv]; exact Finset.mem_univ i
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      rw [Finset.mem_product] at hp
      exact ⟨p, hp, rfl⟩
  apply le_antisymm (card_refl_part_mul_le n r S)
  calc
    2 * n = #(reflCoset n 0) := (card_reflCoset n 0).symm
    _ = #(rotArc n r * reflOfExponents n S) := by rw [himg_refl]
    _ ≤ #((rotArc n r * reflOfExponents n S) ∪ (reflOfExponents n S * rotArc n r)) :=
      Finset.card_le_card Finset.subset_union_left

private theorem card_rotArc_mul_reflOfExponents_ge (n r : ℕ) [NeZero n]
    {S : Finset (ZMod (2 * n))} (hcard : #S = n) :
    2 * n - 1 ≤ #(rotArc n r * reflOfExponents n S) := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have h2n : NeZero (2 * n) := zmod_two_mul_neZero n
  let E := ((Finset.range n) ×ˢ S).image fun p ↦
    ((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2
  have hcard_eq : #(rotArc n r * reflOfExponents n S) = #E := by
    rw [rotArc_mul_reflOfExponents_eq]
    have himg : (((Finset.range n) ×ˢ S).image fun p ↦
        refl n (((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2)) = E.image (refl n) := by
      ext g; simp only [E, Finset.mem_image, Finset.mem_product]
      exact ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective _ (refl_injective n)]
  rw [hcard_eq]
  let I : ZMod (2 * n) → Finset (ZMod (2 * n)) := fun x ↦
    (Finset.range n).image fun t ↦ x - ((r + t : ℕ) : ZMod (2 * n))
  have hI_card : ∀ x, #(I x) = n := by
    intro x; dsimp only [I]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro t1 ht1 t2 ht2 h
    rw [Finset.mem_coe, Finset.mem_range] at ht1 ht2
    have h1 : ((r + t1 : ℕ) : ZMod (2 * n)) = ((r + t2 : ℕ) : ZMod (2 * n)) := by
      linear_combination -h
    have h2 : ((t1 : ℕ) : ZMod (2 * n)) = ((t2 : ℕ) : ZMod (2 * n)) := by
      push_cast at h1; exact add_left_cancel h1
    have hval := congrArg ZMod.val h2
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have hnot_mem : ∀ x, x ∉ E → I x = Finset.univ \ S := by
    intro x hx
    have hdisj : Disjoint S (I x) := by
      rw [Finset.disjoint_left]
      intro s hs hIx
      rcases Finset.mem_image.mp hIx with ⟨t, ht, hst⟩
      apply hx
      refine Finset.mem_image.mpr ⟨(t, s), Finset.mem_product.mpr ⟨ht, hs⟩, ?_⟩
      dsimp only; rw [← hst]; push_cast; ring
    have hunion : S ∪ I x = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, hcard, hI_card, ZMod.card, two_mul]
    ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun hy hyS ↦ Finset.disjoint_left.mp hdisj hyS hy,
      fun hyS ↦ (Finset.mem_union.mp (hunion ▸ Finset.mem_univ y)).resolve_left hyS⟩
  have hI_inj : Function.Injective I := by
    intro x1 x2 heq
    have hmem : x1 - ((r : ℕ) : ZMod (2 * n)) ∈ I x2 := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    rcases Finset.mem_image.mp hmem with ⟨t, ht, htx⟩
    rw [Finset.mem_range] at ht
    by_cases ht0 : t = 0
    · subst ht0; simp only [add_zero] at htx; exact sub_left_inj.mp htx.symm
    · exfalso
      have hsucc : x1 - ((r : ℕ) : ZMod (2 * n)) + 1 ∈ I x2 := by
        rw [← htx]
        refine Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hnat : r + t = r + (t - 1) + 1 := by omega
        rw [hnat]; push_cast; ring
      rw [← heq] at hsucc
      rcases Finset.mem_image.mp hsucc with ⟨t', ht', ht'x⟩
      rw [Finset.mem_range] at ht'
      have h2 : ((t' + 1 : ℕ) : ZMod (2 * n)) = 0 := by
        have h3 : ((r : ℕ) : ZMod (2 * n)) + ((t' + 1 : ℕ) : ZMod (2 * n)) =
            ((r : ℕ) : ZMod (2 * n)) + 0 := by
          have h1 : ((r + t' : ℕ) : ZMod (2 * n)) + 1 = ((r : ℕ) : ZMod (2 * n)) := by
            linear_combination -ht'x
          calc
            ((r : ℕ) : ZMod (2 * n)) + ((t' + 1 : ℕ) : ZMod (2 * n))
              = ((r + t' : ℕ) : ZMod (2 * n)) + 1 := by push_cast; ring
            _ = ((r : ℕ) : ZMod (2 * n)) + 0 := by rw [h1, add_zero]
        exact add_left_cancel h3
      have hval := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      omega
  have hcomp_le : #(Finset.univ \ E) ≤ 1 := by
    rw [Finset.card_le_one]
    intro x1 hx1 x2 hx2
    rw [Finset.mem_sdiff] at hx1 hx2
    exact hI_inj ((hnot_mem x1 hx1.2).trans (hnot_mem x2 hx2.2).symm)
  have hsum : #E + #(Finset.univ \ E) = 2 * n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E), Finset.card_univ,
      ZMod.card]
  omega

private theorem isMulDominant_boundary_of_spec {n r : ℕ} [NeZero n]
    {S : Finset (ZMod (2 * n))} (hcard : #S = n)
    (hno_n : (n : ZMod (2 * n)) ∉ S - S)
    (hl_mem : ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) ∈ S - S)
    (huniv : ((Finset.range n) ×ˢ S).image
      (fun p ↦ ((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2) = Finset.univ) :
    (rotArc n r ∪ reflOfExponents n S).IsMulDominant := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.isMulDominant_iff, card_boundary_mul_self, card_rot_part_mul,
    card_boundary_div_self n r hS_ne]
  simp only [hno_n, hl_mem, ↓reduceIte, card_refl_part_mul_eq_of_arc_univ n r S huniv]
  omega

private theorem not_mem_sub_of_isMulDominant_boundary {n r : ℕ} [NeZero n]
    {S : Finset (ZMod (2 * n))} (hcard : #S = n)
    (hdom : (rotArc n r ∪ reflOfExponents n S).IsMulDominant) :
    (n : ZMod (2 * n)) ∉ S - S := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.isMulDominant_iff, card_boundary_mul_self, card_rot_part_mul,
    card_boundary_div_self n r hS_ne] at hdom
  have hrefl_le := card_refl_part_mul_le n r S
  intro hn_mem
  simp only [hn_mem, ↓reduceIte] at hdom
  split_ifs at hdom <;> omega

private theorem halfGroupArcType_sum_eq_sigma {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (P : Finset (QuaternionGroup n) → Prop) [DecidablePred P] :
    #((halfGroupArcType n).filter fun A ↦ #A = 2 * n ∧ P A) =
      ∑ r ∈ Finset.range (n + 1),
        #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
          P (rotArc n r ∪ reflOfExponents n S)) := by
  let dom := (Finset.range (n + 1)) ×ˢ (Finset.univ : Finset (ZMod (2 * n))).powersetCard n
  let φ : ℕ × Finset (ZMod (2 * n)) → Finset (QuaternionGroup n) :=
    fun p ↦ rotArc n p.1 ∪ reflOfExponents n p.2
  have hinj : Set.InjOn φ ↑dom := by
    have hcard_dom : #dom = (n + 1) * (2 * n).choose n := by
      simp [dom, Finset.card_product, Finset.card_range, Finset.card_powersetCard,
        Finset.card_univ, ZMod.card]
    have himg_eq : dom.image φ = halfGroupArcType n := (halfGroupArcType_def n).symm
    have hcard_img : #(dom.image φ) = #dom := by
      rw [himg_eq, card_halfGroupArcType hn, hcard_dom]
    exact Finset.card_image_iff.mp hcard_img
  have hfilter_eq : (halfGroupArcType n).filter (fun A ↦ #A = 2 * n ∧ P A) =
      (dom.filter fun p ↦ P (φ p)).image φ := by
    rw [halfGroupArcType_def]
    ext A; simp only [dom, φ, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, _, hP⟩; exact ⟨p, ⟨hp, hP⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hP⟩, rfl⟩
      have hp_mem : φ p ∈ halfGroupArcType n := by
        rw [halfGroupArcType_def]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, card_mem_halfGroupArcType hp_mem, hP⟩
  rw [hfilter_eq, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  have hbi : dom.filter (fun p ↦ P (φ p)) =
      (Finset.range (n + 1)).biUnion fun r ↦
        (((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter
          fun S ↦ P (rotArc n r ∪ reflOfExponents n S)).image (fun S ↦ (r, S)) := by
    ext ⟨r, S⟩
    simp only [dom, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨by rintro ⟨⟨hr, hS⟩, hP⟩; exact ⟨r, hr, S, ⟨hS, hP⟩, rfl, rfl⟩,
      by rintro ⟨r', hr', S', ⟨hS', hP'⟩, rfl, rfl⟩; exact ⟨⟨hr', hS'⟩, hP'⟩⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.2
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
    exact hne ((Prod.mk.injEq _ _ _ _).mp heq).1.symm

/-! ### 2. Claim 1: MSTD Subset Bounds in the Boundary Family (`Main.tex:713-731`) -/

/-- Lower bound for MSTD subsets in `halfGroupArcType n` for $n \ge 6$
(Claim 1, `Main.tex:713-731`). -/
theorem familyMulDominantCount_halfGroupArcType_ge {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    (n + 1) * (7 * 2 ^ (n - 3) - 4) ≤ familyMulDominantCount n (2 * n) (halfGroupArcType n) := by
  classical
  rw [familyMulDominantCount_def, halfGroupArcType_sum_eq_sigma (by omega : 2 ≤ n)]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      7 * 2 ^ (n - 3) - 4 ≤
        #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
          (rotArc n r ∪ reflOfExponents n S).IsMulDominant) := by
    intro r _
    calc
      7 * 2 ^ (n - 3) - 4
        ≤ #((antipodalFreeHalfSubsets n).filter fun S ↦
            ((Finset.range n) ×ˢ S).image
              (fun p ↦ ((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2) = Finset.univ) :=
          card_antipodalFree_arc_add_eq_univ hn
      _ ≤ #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
            (rotArc n r ∪ reflOfExponents n S).IsMulDominant) := by
          refine Finset.card_le_card fun S hS ↦ ?_
          simp only [Finset.mem_filter, mem_antipodalFreeHalfSubsets_iff, Finset.mem_powersetCard,
            Finset.subset_univ, true_and] at hS ⊢
          obtain ⟨⟨hcard, hno_n⟩, huniv⟩ := hS
          refine ⟨hcard, isMulDominant_boundary_of_spec hcard hno_n ?_ huniv⟩
          rcases Nat.even_or_odd n with heven | hodd
          · exact mem_sub_self_of_even_antipodalFree heven
              (mem_antipodalFreeHalfSubsets_iff.mpr ⟨hcard, hno_n⟩)
          · exact mem_sub_self_of_odd_card_eq hodd hcard
  calc
    (n + 1) * (7 * 2 ^ (n - 3) - 4)
      = ∑ _r ∈ Finset.range (n + 1), (7 * 2 ^ (n - 3) - 4) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ r ∈ Finset.range (n + 1),
          #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
            (rotArc n r ∪ reflOfExponents n S).IsMulDominant) :=
        Finset.sum_le_sum hterm

/-- Upper bound for MSTD subsets in `halfGroupArcType n` for $n \ge 6$
(Claim 1, `Main.tex:730`). -/
theorem familyMulDominantCount_halfGroupArcType_le {n : ℕ} [NeZero n] (hn : 6 ≤ n) :
    familyMulDominantCount n (2 * n) (halfGroupArcType n) ≤ (n + 1) * 2 ^ n := by
  classical
  rw [familyMulDominantCount_def, halfGroupArcType_sum_eq_sigma (by omega : 2 ≤ n)]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
        (rotArc n r ∪ reflOfExponents n S).IsMulDominant) ≤ 2 ^ n := by
    intro r _
    calc
      #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
          (rotArc n r ∪ reflOfExponents n S).IsMulDominant)
        ≤ #(antipodalFreeHalfSubsets n) := by
          refine Finset.card_le_card fun S hS ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            mem_antipodalFreeHalfSubsets_iff] at hS ⊢
          exact ⟨hS.1, not_mem_sub_of_isMulDominant_boundary hS.1 hS.2⟩
      _ = 2 ^ n := card_antipodalFreeHalfSubsets (by omega : 1 ≤ n)
  calc
    ∑ r ∈ Finset.range (n + 1),
        #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
          (rotArc n r ∪ reflOfExponents n S).IsMulDominant)
      ≤ ∑ _r ∈ Finset.range (n + 1), 2 ^ n := Finset.sum_le_sum hterm
    _ = (n + 1) * 2 ^ n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### 3. Claim 2: MDTS Subset Bounds in the Boundary Family (`Main.tex:732-747`) -/

private def parityMod2n (n : ℕ) : ZMod (2 * n) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)

private theorem parityMod2n_natCast (n k : ℕ) :
    parityMod2n n (k : ZMod (2 * n)) = (k : ZMod 2) := by
  dsimp only [parityMod2n]
  rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_mul_right 2 n)]

private theorem card_parityResidues (n : ℕ) [NeZero n] (b : ZMod 2) :
    #(Finset.univ.filter fun x : ZMod (2 * n) ↦ parityMod2n n x = b) = n := by
  let F0 := Finset.univ.filter fun x : ZMod (2 * n) ↦ parityMod2n n x = 0
  let F1 := Finset.univ.filter fun x : ZMod (2 * n) ↦ parityMod2n n x = 1
  have hmap : F0.image (· + (1 : ZMod (2 * n))) = F1 := by
    ext x; simp only [F0, F1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [map_add, hy, map_one, zero_add]
    · intro hx; refine ⟨x - 1, ?_, sub_add_cancel x 1⟩; rw [map_sub, hx, map_one, sub_self]
  have hcard_eq : #F0 = #F1 := by
    rw [← hmap, Finset.card_image_of_injective _ (add_left_injective 1)]
  have hunion : F0 ∪ F1 = (Finset.univ : Finset (ZMod (2 * n))) := by
    ext x
    simp only [F0, F1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, iff_true, true_and]
    generalize parityMod2n n x = y; fin_cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [F0, F1, Finset.mem_filter] at hx0 hx1; rw [hx0.2] at hx1; exact zero_ne_one hx1.2
  have htot : #F0 + #F1 = 2 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  fin_cases b
  · change #F0 = n; omega
  · change #F1 = n; omega

private theorem isDivDominant_parityResidues_of_even {n r : ℕ} [NeZero n] (hn : 6 ≤ n)
    (heven : Even n) (b : ZMod 2) :
    (rotArc n r ∪ reflOfExponents n
      (Finset.univ.filter fun x : ZMod (2 * n) ↦ parityMod2n n x = b)).IsDivDominant := by
  let S := Finset.univ.filter fun x : ZMod (2 * n) ↦ parityMod2n n x = b
  have hcard : #S = n := card_parityResidues n b
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hn_par : parityMod2n n (n : ZMod (2 * n)) = 0 := by
    obtain ⟨k, rfl⟩ := heven
    have htwo : k + k = 2 * k := by omega
    rw [parityMod2n_natCast, htwo, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]
  have hn_mem : (n : ZMod (2 * n)) ∈ S - S := by
    obtain ⟨s0, hs0⟩ := hS_ne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs0
    have hs1 : s0 + (n : ZMod (2 * n)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, hs0, hn_par, add_zero]
    have hs0' : s0 ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hs0
    have hdiff : (s0 + (n : ZMod (2 * n))) - s0 = (n : ZMod (2 * n)) := add_sub_cancel_left _ _
    exact hdiff ▸ Finset.sub_mem_sub hs1 hs0'
  have hl_not : ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) ∉ S - S := by
    intro hmem; rcases Finset.mem_sub.mp hmem with ⟨s1, hs1, s2, hs2, hdiff⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    have hp1 : parityMod2n n (s1 - s2) = 0 := by rw [map_sub, hs1, hs2, sub_self]
    have hp2 : parityMod2n n ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) = 1 := by
      obtain ⟨k, rfl⟩ := heven
      have hodd : 2 * r + (k + k) - 1 = 2 * (r + k - 1) + 1 := by omega
      rw [parityMod2n_natCast, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add, Nat.cast_one]
    rw [hdiff, hp2] at hp1; exact zero_ne_one hp1.symm
  have hrefl_le : #((rotArc n r * reflOfExponents n S) ∪
      (reflOfExponents n S * rotArc n r)) ≤ 2 * n := card_refl_part_mul_le n r S
  change (rotArc n r ∪ reflOfExponents n S).IsDivDominant
  rw [Finset.isDivDominant_iff, card_boundary_mul_self, card_rot_part_mul,
    card_boundary_div_self n r hS_ne]
  simp only [hn_mem, hl_not, ↓reduceIte]
  omega

/-- Lower bound for MDTS subsets in `halfGroupArcType n` for even $n \ge 6$
(Claim 2, `Main.tex:732-745`). -/
theorem familyDivDominantCount_halfGroupArcType_ge_of_even {n : ℕ} [NeZero n]
    (hn : 6 ≤ n) (heven : Even n) :
    2 * (n + 1) ≤ familyDivDominantCount n (2 * n) (halfGroupArcType n) := by
  classical
  rw [familyDivDominantCount_def, halfGroupArcType_sum_eq_sigma (by omega : 2 ≤ n)]
  let S0 := Finset.univ.filter fun x : ZMod (2 * n) ↦ parityMod2n n x = 0
  let S1 := Finset.univ.filter fun x : ZMod (2 * n) ↦ parityMod2n n x = 1
  have hne : S0 ≠ S1 := by
    intro heq; have h0 : (0 : ZMod (2 * n)) ∈ S0 := by simp [S0]
    rw [heq] at h0; simp only [S1, Finset.mem_filter, Finset.mem_univ, map_zero, true_and] at h0
    exact zero_ne_one h0
  have hterm : ∀ r ∈ Finset.range (n + 1),
      2 ≤ #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
        (rotArc n r ∪ reflOfExponents n S).IsDivDominant) := by
    intro r _
    let F := ((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
      (rotArc n r ∪ reflOfExponents n S).IsDivDominant
    have h0F : S0 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_parityResidues n 0⟩,
        isDivDominant_parityResidues_of_even hn heven 0⟩
    have h1F : S1 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_parityResidues n 1⟩,
        isDivDominant_parityResidues_of_even hn heven 1⟩
    calc
      2 = #({S0, S1} : Finset _) := (Finset.card_pair hne).symm
      _ ≤ #F := Finset.card_le_card (Finset.insert_subset h0F (Finset.singleton_subset_iff.mpr h1F))
  calc
    2 * (n + 1) = ∑ _r ∈ Finset.range (n + 1), 2 := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    _ ≤ ∑ r ∈ Finset.range (n + 1),
          #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
            (rotArc n r ∪ reflOfExponents n S).IsDivDominant) :=
        Finset.sum_le_sum hterm

/-- Exact vanishing of MDTS subsets in `halfGroupArcType n` for odd $n \ge 6$
(Claim 2, `Main.tex:733, 746`). -/
theorem familyDivDominantCount_halfGroupArcType_eq_zero_of_odd {n : ℕ} [NeZero n]
    (hn : 6 ≤ n) (hodd : Odd n) :
    familyDivDominantCount n (2 * n) (halfGroupArcType n) = 0 := by
  classical
  rw [familyDivDominantCount_def, halfGroupArcType_sum_eq_sigma (by omega : 2 ≤ n),
    Finset.sum_eq_zero]
  intro r _
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hdiv; rw [Finset.mem_powersetCard] at hS
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hl_mem : ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) ∈ S - S :=
    mem_sub_self_of_odd_card_eq hodd hS.2
  rw [Finset.isDivDominant_iff, card_boundary_mul_self, card_rot_part_mul,
    card_boundary_div_self n r hS_ne] at hdiv
  simp only [hl_mem, ↓reduceIte] at hdiv
  have hmix_ge : 2 * n - 1 ≤
      #((rotArc n r * reflOfExponents n S) ∪ (reflOfExponents n S * rotArc n r)) :=
    le_trans (card_rotArc_mul_reflOfExponents_ge n r hS.2)
      (Finset.card_le_card Finset.subset_union_left)
  by_cases hn_mem : (n : ZMod (2 * n)) ∈ S - S
  · have hmix_univ := card_refl_part_mul_eq_of_arc_univ n r S
      (arc_add_eq_univ_of_mem_sub hn_mem ((r : ℕ) : ZMod (2 * n)))
    simp only [hn_mem, ↓reduceIte, hmix_univ] at hdiv; omega
  · simp only [hn_mem, ↓reduceIte] at hdiv; omega

/-! ### 4. Claim 3: Balanced Subset Bounds in the Boundary Family (`Main.tex:748-773`) -/

private theorem card_powersetCard_avoid_diff_le {n : ℕ} [NeZero n]
    {l : ZMod (2 * n)} (hl_odd : l.val % 2 = 1) :
    #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦ l ∉ S - S) ≤ 2 ^ n := by
  classical
  have hn1 : 1 ≤ n := NeZero.one_le
  have h2n : NeZero (2 * n) := zmod_two_mul_neZero n
  let g : ℕ := Nat.gcd l.val (2 * n)
  have hg_dvd_2n : g ∣ 2 * n := Nat.gcd_dvd_right _ _
  have hg_odd : ¬ 2 ∣ g := fun h2 ↦ by
    have h2l : 2 ∣ l.val := dvd_trans h2 (Nat.gcd_dvd_left _ _)
    omega
  have hg_dvd_n : g ∣ n := by
    have hcop : Nat.Coprime 2 g := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hg_odd
    exact hcop.symm.dvd_of_dvd_mul_left (by simpa [mul_comm] using hg_dvd_2n)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  let k : ℕ := n / g
  have hgk : g * k = n := Nat.mul_div_cancel' hg_dvd_n
  have h2n_eq : 2 * n = g * (2 * k) := by
    calc 2 * n = 2 * (g * k) := by rw [hgk]
      _ = g * (2 * k) := by ring
  let φ : Fin g × Fin (2 * k) → ZMod (2 * n) := fun p ↦
    (p.1.val : ZMod (2 * n)) + (p.2.val : ZMod (2 * n)) * l
  have hφ_inj : Function.Injective φ := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ heq; dsimp only [φ] at heq
    let modG : ZMod (2 * n) →+* ZMod g :=
      ZMod.castHom (dvd_trans hg_dvd_n (dvd_mul_left n 2)) (ZMod g)
    have hmodG_nat : ∀ m : ℕ, modG (m : ZMod (2 * n)) = (m : ZMod g) := fun m ↦ by
      dsimp only [modG]
      rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_trans hg_dvd_n (dvd_mul_left n 2))]
    have hl_modG : modG l = 0 := by
      rw [← ZMod.natCast_zmod_val l, hmodG_nat, ZMod.natCast_eq_zero_iff]
      exact Nat.gcd_dvd_left _ _
    have ha_modG : (a1.val : ZMod g) = (a2.val : ZMod g) := by
      have h1 := congrArg modG heq
      rw [map_add, map_add, map_mul, map_mul, hmodG_nat, hmodG_nat, hl_modG] at h1
      simpa using h1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a1.isLt, Nat.mod_eq_of_lt a2.isLt] at ha_modG
    have ha : a1 = a2 := Fin.ext ha_modG; subst ha
    have hb_mul : (b1.val : ZMod (2 * n)) * l = (b2.val : ZMod (2 * n)) * l :=
      add_left_cancel heq
    have hb_eq : b1 = b2 := by
      suffices hle : ∀ x y : Fin (2 * k),
          (x.val : ZMod (2 * n)) * l = (y.val : ZMod (2 * n)) * l → y.val ≤ x.val → x = y by
        rcases le_total b2.val b1.val with h12 | h21
        · exact hle b1 b2 hb_mul h12
        · exact (hle b2 b1 hb_mul.symm h21).symm
      intro x y hxy hyx
      have h0 : (((x.val - y.val) * l.val : ℕ) : ZMod (2 * n)) = 0 := by
        rw [Nat.cast_mul, Nat.cast_sub hyx, ZMod.natCast_zmod_val, sub_mul, hxy, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hdiv_g : (2 * k) ∣ (x.val - y.val) * (l.val / g) := by
        have hmul_dvd : g * (2 * k) ∣ g * ((x.val - y.val) * (l.val / g)) := by
          have hrw : g * ((x.val - y.val) * (l.val / g)) = (x.val - y.val) * (g * (l.val / g)) := by
            ring
          rw [hrw, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← h2n_eq]; exact h0
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul_dvd
      have hcop : Nat.Coprime (l.val / g) (2 * k) := by
        have hc := Nat.coprime_div_gcd_div_gcd hg_pos
        have h2k_eq : 2 * n / g = 2 * k := Nat.div_eq_of_eq_mul_right hg_pos h2n_eq
        rwa [h2k_eq] at hc
      obtain ⟨q, hq⟩ := hcop.symm.dvd_of_dvd_mul_right hdiv_g
      rcases q with _ | q
      · exact Fin.ext (by omega)
      · have hge : 2 * k * 1 ≤ 2 * k * (q + 1) := Nat.mul_le_mul_left _ (by omega); omega
    exact Prod.ext rfl hb_eq
  have hφ_surj : Function.Surjective φ := by
    have hbi := Fintype.bijective_iff_injective_and_card φ
    have hcard_prod : Fintype.card (Fin g × Fin (2 * k)) = Fintype.card (ZMod (2 * n)) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, h2n_eq]
    exact (hbi.mpr ⟨hφ_inj, hcard_prod⟩).2
  let e : Fin g × Fin (2 * k) ≃ ZMod (2 * n) := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  let ψ : (Fin g × Fin k → Bool) → Finset (ZMod (2 * n)) := fun f ↦ Finset.univ.image fun q ↦
    e (q.1, ⟨2 * q.2.val + if f q then 1 else 0,
      by have := q.2.isLt; cases f q <;> simp; omega⟩)
  have hsub : (((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦ l ∉ S - S) ⊆
      (Finset.univ : Finset (Fin g × Fin k → Bool)).image ψ := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_univ] at hS ⊢
    obtain ⟨hcard, hno_l⟩ := hS
    let f : Fin g × Fin k → Bool := fun q ↦
      decide (e (q.1, ⟨2 * q.2.val + 1, by have := q.2.isLt; omega⟩) ∈ S)
    refine ⟨f, ?_⟩
    have h_pair_step : ∀ q : Fin g × Fin k,
        e (q.1, ⟨2 * q.2.val + 1, by have := q.2.isLt; omega⟩) =
          e (q.1, ⟨2 * q.2.val, by have := q.2.isLt; omega⟩) + l := by
      intro q; change φ _ = φ _ + l; dsimp only [φ]; rw [Nat.cast_add, Nat.cast_one]; ring
    have h_not_both : ∀ q : Fin g × Fin k,
        ¬ (e (q.1, ⟨2 * q.2.val, by have := q.2.isLt; omega⟩) ∈ S ∧
           e (q.1, ⟨2 * q.2.val + 1, by have := q.2.isLt; omega⟩) ∈ S) := by
      rintro q ⟨h0, h1⟩; apply hno_l
      have hdiff : e (q.1, ⟨2 * q.2.val + 1, by have := q.2.isLt; omega⟩) -
          e (q.1, ⟨2 * q.2.val, by have := q.2.isLt; omega⟩) = l := by
        rw [h_pair_step, add_sub_cancel_left]
      exact hdiff ▸ Finset.sub_mem_sub h1 h0
    have hψ_sub : ψ f ⊆ S := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
      by_cases h1 : e (q.1, ⟨2 * q.2.val + 1, by have := q.2.isLt; omega⟩) ∈ S
      · simp [f, h1]
      · simp only [f, h1, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        by_contra h0
        let proj : ZMod (2 * n) → Fin g × Fin k := fun x ↦
          ((e.symm x).1, ⟨(e.symm x).2.val / 2, by have := (e.symm x).2.isLt; omega⟩)
        have hproj_pair : ∀ (q0 : Fin g × Fin k) (x : ZMod (2 * n)), proj x = q0 ↔
            x = e (q0.1, ⟨2 * q0.2.val, by have := q0.2.isLt; omega⟩) ∨
            x = e (q0.1, ⟨2 * q0.2.val + 1, by have := q0.2.isLt; omega⟩) := by
          intro q0 x; constructor
          · intro hp; dsimp only [proj] at hp
            have ha : (e.symm x).1 = q0.1 := (Prod.mk.injEq _ _ _ _).mp hp |>.1
            have hb : (e.symm x).2.val / 2 = q0.2.val :=
              congrArg Fin.val ((Prod.mk.injEq _ _ _ _).mp hp |>.2)
            by_cases hmod : (e.symm x).2.val % 2 = 0
            · left; rw [← e.apply_symm_apply x]; congr 1
              refine Prod.ext ha (Fin.ext ?_); dsimp only; omega
            · right; rw [← e.apply_symm_apply x]; congr 1
              refine Prod.ext ha (Fin.ext ?_); dsimp only; omega
          · rintro (rfl | rfl)
            · simp only [proj, e.symm_apply_apply]
              exact Prod.ext rfl (Fin.ext (by change (2 * q0.2.val) / 2 = q0.2.val; omega))
            · simp only [proj, e.symm_apply_apply]
              exact Prod.ext rfl (Fin.ext (by change (2 * q0.2.val + 1) / 2 = q0.2.val; omega))
        have hS_img : S.image proj ⊆ (Finset.univ : Finset (Fin g × Fin k)).erase q := by
          intro r hr; rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
          rw [Finset.mem_erase]; refine ⟨fun hxq ↦ ?_, Finset.mem_univ _⟩
          rcases (hproj_pair q x).mp hxq with rfl | rfl
          · exact h0 hx
          · exact h1 hx
        have hS_inj : Set.InjOn proj ↑S := by
          intro x1 hx1 x2 hx2 hp12
          let q0 := proj x1
          have hx1' : proj x1 = q0 := rfl
          have hx2' : proj x2 = q0 := hp12.symm
          rcases (hproj_pair q0 x1).mp hx1' with h1' | h1' <;>
            rcases (hproj_pair q0 x2).mp hx2' with h2' | h2'
          · exact h1'.trans h2'.symm
          · exact False.elim (h_not_both q0 ⟨h1' ▸ hx1, h2' ▸ hx2⟩)
          · exact False.elim (h_not_both q0 ⟨h2' ▸ hx2, h1' ▸ hx1⟩)
          · exact h1'.trans h2'.symm
        have hcard_le := Finset.card_le_card hS_img
        rw [Finset.card_image_of_injOn hS_inj, hcard,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, hgk] at hcard_le
        omega
    have hψ_card : #(ψ f) = n := by
      dsimp only [ψ]
      rw [Finset.card_image_of_injective Finset.univ, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, hgk]
      intro q1 q2 h; have hp := e.injective h
      have ha : q1.1 = q2.1 := (Prod.mk.injEq _ _ _ _).mp hp |>.1
      have hb : 2 * q1.2.val + (if f q1 then 1 else 0) =
          2 * q2.2.val + (if f q2 then 1 else 0) :=
        congrArg Fin.val ((Prod.mk.injEq _ _ _ _).mp hp |>.2)
      refine Prod.ext ha (Fin.ext ?_)
      cases h1' : f q1 <;> cases h2' : f q2 <;>
        simp only [h1', h2', ↓reduceIte, Bool.false_eq_true] at hb <;> omega
    exact Finset.eq_of_subset_of_card_le hψ_sub (by omega)
  calc
    #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦ l ∉ S - S)
      ≤ #((Finset.univ : Finset (Fin g × Fin k → Bool)).image ψ) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (Fin g × Fin k → Bool)) := Finset.card_image_le
    _ = 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, hgk]

private theorem sum_range_choose_le (a k : ℕ) :
    ∑ j ∈ Finset.range k, (a + j).choose a ≤ (a + k).choose (a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, Nat.choose_succ_succ (a + k) a,
      add_comm ((a + k).choose a) _]
    exact Nat.add_le_add_right ih _

private theorem even_balanced_sum_plus_two_pow_lt_choose {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (∑ m ∈ Finset.range (n / 2), (2 * n - 3 - 2 * m).choose (n - 3)) + 2 ^ n + 2 ^ n <
      (2 * n).choose n := by
  obtain ⟨k, rfl⟩ := heven
  have hk3 : 3 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  have hsum_le : ∑ m ∈ Finset.range k, (2 * (k + k) - 3 - 2 * m).choose (k + k - 3) ≤
      (2 * (k + k) - 2).choose (k + k - 2) := by
    have himg_le : ∑ m ∈ Finset.range k, (2 * (k + k) - 3 - 2 * m).choose (k + k - 3) ≤
        ∑ j ∈ Finset.range (k + k + 1), ((k + k - 3) + j).choose (k + k - 3) := by
      have hmap : ∑ m ∈ Finset.range k, (2 * (k + k) - 3 - 2 * m).choose (k + k - 3) =
          ∑ j ∈ (Finset.range k).image (fun m ↦ k + k - 2 * m),
            ((k + k - 3) + j).choose (k + k - 3) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm; congr 1; omega
        · intro m1 hm1 m2 hm2 h
          rw [Finset.mem_coe, Finset.mem_range] at hm1 hm2
          have hm1' : m1 < k := hm1; have hm2' : m2 < k := hm2
          dsimp only at h; omega
      rw [hmap]
      refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm ⊢; omega
    calc
      ∑ m ∈ Finset.range k, (2 * (k + k) - 3 - 2 * m).choose (k + k - 3)
        ≤ ∑ j ∈ Finset.range (k + k + 1), ((k + k - 3) + j).choose (k + k - 3) := himg_le
      _ ≤ ((k + k - 3) + (k + k + 1)).choose ((k + k - 3) + 1) :=
          sum_range_choose_le (k + k - 3) (k + k + 1)
      _ = (2 * (k + k) - 2).choose (k + k - 2) := by congr 1 <;> omega
  have hchoose_quad : 4 * (2 * (k + k) - 2).choose (k + k - 2) ≤ (2 * (k + k)).choose (k + k) := by
    let m := k + k - 2
    have hm1 : 2 * (k + k) - 2 = 2 * m + 2 := by omega
    have hm2 : k + k - 2 = m := rfl
    have hm3 : 2 * (k + k) = 2 * m + 4 := by omega
    have hm4 : k + k = m + 2 := by omega
    rw [hm1, hm2, hm3, hm4]
    have hp1 : (2 * m + 4).choose (m + 2) =
        (2 * m + 2).choose m + 2 * (2 * m + 2).choose (m + 1) + (2 * m + 2).choose (m + 2) := by
      rw [Nat.choose_succ_succ (2 * m + 3) (m + 1), Nat.choose_succ_succ (2 * m + 2) m,
        Nat.choose_succ_succ (2 * m + 2) (m + 1)]
      ring
    have hsym : (2 * m + 2).choose (m + 2) = (2 * m + 2).choose m := by
      have hsub : 2 * m + 2 - m = m + 2 := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
    have hmid : (2 * m + 2).choose m ≤ (2 * m + 2).choose (m + 1) := by
      have hmul := Nat.choose_succ_right_eq (2 * m + 2) m
      have hsub : 2 * m + 2 - m = m + 2 := by omega
      rw [hsub] at hmul; nlinarith
    omega
  have hpow_quad : ∀ t : ℕ, 6 ≤ t → 4 * 2 ^ (t + 1) ≤ (2 * t).choose t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ s hs ih =>
      have hs1 : s = (s - 1) + 1 := by omega
      have h2s : 2 * (s + 1) = 2 * s + 2 := by ring
      have hp : (2 * (s + 1)).choose (s + 1) =
          (2 * s).choose (s - 1) + 2 * (2 * s).choose s + (2 * s).choose (s + 1) := by
        rw [h2s, Nat.choose_succ_succ (2 * s + 1) s, Nat.choose_succ_succ (2 * s) s]
        have h2s1 : (2 * s + 1).choose s = (2 * s).choose (s - 1) + (2 * s).choose s := by
          have hstep := Nat.choose_succ_succ (2 * s) (s - 1)
          simp only [Nat.succ_eq_add_one, ← hs1] at hstep
          exact hstep
        rw [h2s1]; ring
      have hpow_s : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by ring
      omega
  have hpow_6 := hpow_quad (k + k) (by omega)
  have hpow_split : 2 ^ (k + k + 1) = 2 ^ (k + k) + 2 ^ (k + k) := by ring
  have hchoose_pos : 0 < (2 * (k + k)).choose (k + k) := Nat.choose_pos (by omega)
  omega

private noncomputable def pickCenter (n : ℕ) [NeZero n] (l : ZMod (2 * n)) : ℕ → ZMod (2 * n)
  | 0 => 0
  | m + 1 =>
    let prev : Finset (ZMod (2 * n)) :=
      (Finset.range (m + 1)).attach.biUnion fun j ↦
        {pickCenter n l j.1, pickCenter n l j.1 + (n : ZMod (2 * n))}
    let bad : Finset (ZMod (2 * n)) := prev ∪ prev.image (· - l)
    if h : (Finset.univ \ bad).Nonempty then Classical.choose h else 0
termination_by m => m
decreasing_by
  have := Finset.mem_range.mp j.2; omega

private theorem pickCenter_spec {n : ℕ} [NeZero n] {l : ZMod (2 * n)} {m : ℕ} (hm : m < n / 2) :
    let prev : Finset (ZMod (2 * n)) :=
      (Finset.range m).biUnion fun j ↦
        {pickCenter n l j, pickCenter n l j + (n : ZMod (2 * n))}
    pickCenter n l m ∉ prev ∧ pickCenter n l m + l ∉ prev := by
  classical
  cases m with
  | zero => simp
  | succ k =>
    let prev : Finset (ZMod (2 * n)) :=
      (Finset.range (k + 1)).biUnion fun j ↦
        {pickCenter n l j, pickCenter n l j + (n : ZMod (2 * n))}
    have hprev_eq : ((Finset.range (k + 1)).attach.biUnion fun j ↦
        {pickCenter n l j.1, pickCenter n l j.1 + (n : ZMod (2 * n))}) = prev := by
      ext x; simp [prev]
    let bad : Finset (ZMod (2 * n)) := prev ∪ prev.image (· - l)
    have hprev_card : #prev ≤ 2 * (k + 1) := by
      calc
        #prev ≤ ∑ j ∈ Finset.range (k + 1),
            #({pickCenter n l j, pickCenter n l j + (n : ZMod (2 * n))} : Finset _) :=
          Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range (k + 1), 2 :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
        _ = 2 * (k + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have hbad_card : #bad < 2 * n := by
      calc
        #bad ≤ #prev + #(prev.image (· - l)) := Finset.card_union_le _ _
        _ ≤ #prev + #prev := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 2 * (k + 1) + 2 * (k + 1) := Nat.add_le_add hprev_card hprev_card
        _ < 2 * n := by omega
    have hex : (Finset.univ \ bad).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, ZMod.card]; omega)
    rw [pickCenter]
    have hmem := Classical.choose_spec hex
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, not_or] at hmem
    by_cases hex' : (Finset.univ \ (prev ∪ prev.image (· - l))).Nonempty
    · have hdite : (if h : (Finset.univ \ (((Finset.range (k + 1)).attach.biUnion fun j ↦
          {pickCenter n l j.1, pickCenter n l j.1 + (n : ZMod (2 * n))}) ∪
          ((Finset.range (k + 1)).attach.biUnion fun j ↦
          {pickCenter n l j.1, pickCenter n l j.1 + (n : ZMod (2 * n))}).image (· - l))).Nonempty
          then Classical.choose h else 0) = Classical.choose hex' := by
        simp only [hprev_eq, hex', ↓reduceDIte]
      dsimp only; rw [hdite]
      exact ⟨hmem.2.1,
        fun hadd ↦ hmem.2.2 ⟨Classical.choose hex' + l, hadd, add_sub_cancel_right _ _⟩⟩
    · exact False.elim (hex' hex)

private theorem card_good_balanced_even_ge {n : ℕ} [NeZero n] (hn : 6 ≤ n) (heven : Even n)
    {l : ZMod (2 * n)} (hl_odd : l.val % 2 = 1) :
    ∑ i ∈ (Finset.Icc 3 (n + 3)).filter Odd, (2 * n - i).choose (n - 3) ≤
      #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
        (n : ZMod (2 * n)) ∈ S - S ∧ l ∈ S - S) := by
  classical
  have hn1 : 1 ≤ n := NeZero.one_le
  have hl_ne_zero : l ≠ 0 := by intro h; rw [h, ZMod.val_zero] at hl_odd; omega
  have hl_ne_n : l ≠ (n : ZMod (2 * n)) := by
    intro h; have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega)] at hval; obtain ⟨k, rfl⟩ := heven; omega
  have h_n_ne_zero : (n : ZMod (2 * n)) ≠ 0 := by
    intro h; have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
  have h_n_add_n : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
    have h : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
    simpa [Nat.cast_mul, two_mul] using h
  let u : ℕ → ZMod (2 * n) := pickCenter n l
  let pairOf : ZMod (2 * n) → Finset (ZMod (2 * n)) := fun x ↦ {x, x + (n : ZMod (2 * n))}
  let prevSet : ℕ → Finset (ZMod (2 * n)) := fun m ↦
    (Finset.range m).biUnion fun j ↦ pairOf (u j)
  have hprev_closed : ∀ (m : ℕ) (x : ZMod (2 * n)),
      x ∈ prevSet m → x + (n : ZMod (2 * n)) ∈ prevSet m := by
    intro m x hx; rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hxj ⊢
    rcases hxj with rfl | rfl
    · exact Or.inr rfl
    · left; rw [add_assoc, h_n_add_n, add_zero]
  have hprev_card_eq : ∀ (m : ℕ), m < n / 2 → #(prevSet m) = 2 * m := by
    intro m
    induction m with
    | zero => intro _; simp [prevSet]
    | succ k ih =>
      intro hk
      have hsplit : prevSet (k + 1) = prevSet k ∪ pairOf (u k) := by
        ext x; simp only [prevSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
        constructor
        · rintro ⟨j, hj, hxj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact Or.inl ⟨j, h, hxj⟩
          · exact Or.inr hxj
        · rintro (⟨j, hj, hxj⟩ | hxk)
          · exact ⟨j, by omega, hxj⟩
          · exact ⟨k, Nat.lt_succ_self k, hxk⟩
      have hdisj : Disjoint (prevSet k) (pairOf (u k)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact (pickCenter_spec (by omega : k < n / 2)).1 hx1
        · have hx' := hprev_closed k _ hx1; rw [add_assoc, h_n_add_n, add_zero] at hx'
          exact (pickCenter_spec (by omega : k < n / 2)).1 hx'
      have hpair_card : #(pairOf (u k)) = 2 :=
        Finset.card_pair
          (fun h ↦ h_n_ne_zero (add_left_cancel (h.symm.trans (add_zero (u k)).symm)))
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih (by omega), hpair_card]; omega
  let fam : ℕ → Finset (Finset (ZMod (2 * n))) := fun m ↦
    ((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
      ({u m, u m + (n : ZMod (2 * n)), u m + l} : Finset (ZMod (2 * n))) ⊆ S ∧
        Disjoint S (prevSet m)
  have hfam_card : ∀ (m : ℕ), m < n / 2 →
      #(fam m) = (2 * n - 3 - 2 * m).choose (n - 3) := by
    intro m hm
    let req : Finset (ZMod (2 * n)) := {u m, u m + (n : ZMod (2 * n)), u m + l}
    have hreq_card : #req = 3 := by
      have h12 : u m ≠ u m + (n : ZMod (2 * n)) :=
        fun h ↦ h_n_ne_zero (add_left_cancel (h.symm.trans (add_zero (u m)).symm))
      have h13 : u m ≠ u m + l :=
        fun h ↦ hl_ne_zero (add_left_cancel (h.symm.trans (add_zero (u m)).symm))
      have h23 : u m + (n : ZMod (2 * n)) ≠ u m + l :=
        fun h ↦ hl_ne_n (add_left_cancel h).symm
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have hdisj_rp : Disjoint req (prevSet m) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [req, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl
      · exact (pickCenter_spec hm).1 hx2
      · have hx' := hprev_closed m _ hx2; rw [add_assoc, h_n_add_n, add_zero] at hx'
        exact (pickCenter_spec hm).1 hx'
      · exact (pickCenter_spec hm).2 hx2
    let rem : Finset (ZMod (2 * n)) := (Finset.univ \ prevSet m) \ req
    have hrem_card : #rem = 2 * n - 3 - 2 * m := by
      have h1 : #(Finset.univ \ prevSet m) = 2 * n - 2 * m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
          hprev_card_eq m hm]
      have hreq_sub : req ⊆ Finset.univ \ prevSet m := fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj_rp hx⟩
      rw [Finset.card_sdiff_of_subset hreq_sub, h1, hreq_card]; omega
    have himg : (rem.powersetCard (n - 3)).image (fun T ↦ req ∪ T) = fam m := by
      ext S; simp only [fam, rem, Finset.mem_image, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
        have hT_disj_req : Disjoint req T := Finset.disjoint_left.mpr fun x hx hTx ↦
          (Finset.mem_sdiff.mp (hTsub hTx)).2 hx
        have hT_disj_prev : Disjoint T (prevSet m) := Finset.disjoint_left.mpr fun x hTx hxP ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hTsub hTx)).1).2 hxP
        refine ⟨?_, Finset.subset_union_left,
          Finset.disjoint_union_left.mpr ⟨hdisj_rp, hT_disj_prev⟩⟩
        rw [Finset.card_union_of_disjoint hT_disj_req, hreq_card, hTcard]; omega
      · rintro ⟨hScard, hreqS, hSprev⟩
        refine ⟨S \ req, ⟨fun x hx ↦ ?_, ?_⟩, Finset.union_sdiff_of_subset hreqS⟩
        · rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hx.2⟩
          exact Finset.disjoint_left.mp hSprev hx.1
        · rw [Finset.card_sdiff_of_subset hreqS, hScard, hreq_card]
    have hinj : Set.InjOn (fun T ↦ req ∪ T) ↑(rem.powersetCard (n - 3)) := by
      intro T1 hT1 T2 hT2 heq; dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hT1 hT2
      have hd1 : Disjoint req T1 := Finset.disjoint_left.mpr fun x hx hTx ↦
        (Finset.mem_sdiff.mp (hT1.1 hTx)).2 hx
      have hd2 : Disjoint req T2 := Finset.disjoint_left.mpr fun x hx hTx ↦
        (Finset.mem_sdiff.mp (hT2.1 hTx)).2 hx
      calc T1 = (req ∪ T1) \ req := (Finset.union_sdiff_cancel_left hd1).symm
        _ = (req ∪ T2) \ req := by rw [heq]
        _ = T2 := Finset.union_sdiff_cancel_left hd2
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hrem_card]
  let good : Finset (Finset (ZMod (2 * n))) :=
    ((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
      (n : ZMod (2 * n)) ∈ S - S ∧ l ∈ S - S
  let unionFam : Finset (Finset (ZMod (2 * n))) := (Finset.range (n / 2)).biUnion fam
  have hunion_sub : unionFam ⊆ good := by
    intro S hS; rcases Finset.mem_biUnion.mp hS with ⟨m, _, hSm⟩
    simp only [fam, good, Finset.mem_filter] at hSm ⊢
    obtain ⟨hpow, hreqS, _⟩ := hSm
    have hu_mem : u m ∈ S := hreqS (by simp)
    have hun_mem : u m + (n : ZMod (2 * n)) ∈ S := hreqS (by simp)
    have hul_mem : u m + l ∈ S := hreqS (by simp)
    have hn_diff : (u m + (n : ZMod (2 * n))) - u m = (n : ZMod (2 * n)) := add_sub_cancel_left _ _
    have hl_diff : (u m + l) - u m = l := add_sub_cancel_left _ _
    exact ⟨hpow, hn_diff ▸ Finset.sub_mem_sub hun_mem hu_mem,
      hl_diff ▸ Finset.sub_mem_sub hul_mem hu_mem⟩
  have hunion_card : #unionFam =
      ∑ m ∈ Finset.range (n / 2), (2 * n - 3 - 2 * m).choose (n - 3) := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun m hm ↦ hfam_card m (Finset.mem_range.mp hm)
    · intro a _ b _ hne
      suffices hlt_disj : ∀ x y : ℕ, x < y → Disjoint (fam x) (fam y) by
        rcases lt_trichotomy a b with h12 | rfl | h21
        · exact hlt_disj a b h12
        · exact False.elim (hne rfl)
        · exact (hlt_disj b a h21).symm
      intro x y hxy; rw [Finset.disjoint_left]; intro S hSx hSy
      simp only [fam, Finset.mem_filter] at hSx hSy
      have hux_mem : u x ∈ S := hSx.2.1 (by simp)
      have hux_prev : u x ∈ prevSet y :=
        Finset.mem_biUnion.mpr ⟨x, Finset.mem_range.mpr hxy, by simp [pairOf]⟩
      exact Finset.disjoint_left.mp hSy.2.2 hux_mem hux_prev
  have hextra : (good \ unionFam).Nonempty := by
    let U := (Finset.univ : Finset (ZMod (2 * n))).powersetCard n
    let B1 := U.filter fun S ↦ (n : ZMod (2 * n)) ∉ S - S
    let B2 := U.filter fun S ↦ l ∉ S - S
    have hU_sub : U ⊆ good ∪ (B1 ∪ B2) := by
      intro S hS; simp only [good, B1, B2, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : (n : ZMod (2 * n)) ∈ S - S
      · by_cases h2 : l ∈ S - S
        · exact Or.inl ⟨hS, h1, h2⟩
        · exact Or.inr (Or.inr ⟨hS, h2⟩)
      · exact Or.inr (Or.inl ⟨hS, h1⟩)
    have hU_card : #U = (2 * n).choose n := by
      simp [U, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
    have hB1_eq : B1 = antipodalFreeHalfSubsets n := by
      ext S; simp only [B1, U, mem_antipodalFreeHalfSubsets_iff, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
    have hB1_card : #B1 = 2 ^ n := by rw [hB1_eq]; exact card_antipodalFreeHalfSubsets hn1
    have hB2_card : #B2 ≤ 2 ^ n := card_powersetCard_avoid_diff_le hl_odd
    have hgood_gt : #unionFam < #good := by
      have h1 : #U ≤ #good + #B1 + #B2 := by
        calc #U ≤ #(good ∪ (B1 ∪ B2)) := Finset.card_le_card hU_sub
          _ ≤ #good + #(B1 ∪ B2) := Finset.card_union_le _ _
          _ ≤ #good + (#B1 + #B2) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = #good + #B1 + #B2 := by ring
      have h2 := even_balanced_sum_plus_two_pow_lt_choose hn heven; omega
    exact Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hunion_sub]; omega)
  have hodd_set : (Finset.Icc 3 (n + 3)).filter Odd =
      insert (n + 3) ((Finset.range (n / 2)).image fun m ↦ 2 * m + 3) := by
    obtain ⟨k, rfl⟩ := heven
    have hk_div : (k + k) / 2 = k := by omega
    rw [hk_div]; ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hi1, hi2⟩, m, rfl⟩
      by_cases hm : m = k + 1
      · left; omega
      · right; exact ⟨m - 1, by omega, by omega⟩
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, ⟨k + 1, by omega⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨m + 1, by omega⟩⟩
  have hnot_mem : n + 3 ∉ (Finset.range (n / 2)).image (fun m ↦ 2 * m + 3) := by
    simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨m, hm, h⟩; omega
  rw [hodd_set, Finset.sum_insert hnot_mem, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have hlast : (2 * n - (n + 3)).choose (n - 3) = 1 := by
    have heq : 2 * n - (n + 3) = n - 3 := by omega
    rw [heq, Nat.choose_self]
  rw [hlast]
  obtain ⟨S0, hS0⟩ := hextra
  have hcard_union_one : #unionFam + 1 ≤ #good := by
    calc #unionFam + 1 = #(insert S0 unionFam) :=
        (Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hS0).2).symm
      _ ≤ #good := Finset.card_le_card
        (Finset.insert_subset (Finset.mem_sdiff.mp hS0).1 hunion_sub)
  have hsum_congr : ∑ x ∈ Finset.range (n / 2), (2 * n - (2 * x + 3)).choose (n - 3) =
      ∑ m ∈ Finset.range (n / 2), (2 * n - 3 - 2 * m).choose (n - 3) :=
    Finset.sum_congr rfl fun m _ ↦ by congr 1; omega
  rw [hsum_congr, ← hunion_card, add_comm 1 _]
  exact hcard_union_one

/-- Lower bound for balanced subsets in `halfGroupArcType n` for even $n \ge 6$
(Claim 3, `Main.tex:748-769`). -/
theorem familyMulDivBalancedCount_halfGroupArcType_ge_of_even {n : ℕ} [NeZero n]
    (hn : 6 ≤ n) (heven : Even n) :
    (n + 1) * ∑ i ∈ (Finset.Icc 3 (n + 3)).filter Odd, (2 * n - i).choose (n - 3) ≤
      familyMulDivBalancedCount n (2 * n) (halfGroupArcType n) := by
  classical
  have h2n : NeZero (2 * n) := zmod_two_mul_neZero n
  rw [familyMulDivBalancedCount_def, halfGroupArcType_sum_eq_sigma (by omega : 2 ≤ n)]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      ∑ i ∈ (Finset.Icc 3 (n + 3)).filter Odd, (2 * n - i).choose (n - 3) ≤
        #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
          (rotArc n r ∪ reflOfExponents n S).IsMulDivBalanced) := by
    intro r hr; rw [Finset.mem_range] at hr
    have hl_odd : (((2 * r + n - 1 : ℕ) : ZMod (2 * n))).val % 2 = 1 := by
      obtain ⟨k, rfl⟩ := heven
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (k + k))]; omega
    calc
      ∑ i ∈ (Finset.Icc 3 (n + 3)).filter Odd, (2 * n - i).choose (n - 3)
        ≤ #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
            (n : ZMod (2 * n)) ∈ S - S ∧ ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) ∈ S - S) :=
          card_good_balanced_even_ge hn heven hl_odd
      _ ≤ #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
            (rotArc n r ∪ reflOfExponents n S).IsMulDivBalanced) := by
          refine Finset.card_le_card fun S hS ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            at hS ⊢
          obtain ⟨hcard, hn_mem, hl_mem⟩ := hS
          have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
          have hmix_eq := card_refl_part_mul_eq_of_arc_univ n r S
            (arc_add_eq_univ_of_mem_sub hn_mem ((r : ℕ) : ZMod (2 * n)))
          refine ⟨hcard, ?_⟩
          rw [Finset.isMulDivBalanced_iff, card_boundary_mul_self, card_rot_part_mul,
            card_boundary_div_self n r hS_ne]
          simp only [hn_mem, hl_mem, ↓reduceIte, hmix_eq]
  calc
    (n + 1) * ∑ i ∈ (Finset.Icc 3 (n + 3)).filter Odd, (2 * n - i).choose (n - 3)
      = ∑ _r ∈ Finset.range (n + 1),
          ∑ i ∈ (Finset.Icc 3 (n + 3)).filter Odd, (2 * n - i).choose (n - 3) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ r ∈ Finset.range (n + 1),
          #(((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
            (rotArc n r ∪ reflOfExponents n S).IsMulDivBalanced) :=
        Finset.sum_le_sum hterm

/-- Lower bound for balanced subsets in `halfGroupArcType n` for odd $n \ge 6$
(Claim 3, `Main.tex:748, 770-771`). -/
theorem familyMulDivBalancedCount_halfGroupArcType_ge_of_odd {n : ℕ} [NeZero n]
    (hn : 6 ≤ n) (hodd : Odd n) :
    (2 * n).choose n * (n + 1) - 2 ^ n * (n + 1) ≤
      familyMulDivBalancedCount n (2 * n) (halfGroupArcType n) := by
  have hsum := familyCounts_sum_eq n (2 * n) (halfGroupArcType n)
  have hfilter : (halfGroupArcType n).filter (fun A ↦ #A = 2 * n) = halfGroupArcType n :=
    Finset.filter_true_of_mem fun _ hA ↦ card_mem_halfGroupArcType hA
  rw [hfilter, card_halfGroupArcType (by omega : 2 ≤ n),
    familyDivDominantCount_halfGroupArcType_eq_zero_of_odd hn hodd] at hsum
  have hmstd_le := familyMulDominantCount_halfGroupArcType_le hn
  have hmul1 : (2 * n).choose n * (n + 1) = (n + 1) * (2 * n).choose n := by ring
  have hmul2 : 2 ^ n * (n + 1) = (n + 1) * 2 ^ n := by ring
  omega

/-! ### 5. Theorem 1.9 (`\label{Theorem 1.9}`) and Non-Vacuity Witnesses (`n = 6, 7`) -/

private theorem familyMulDominantCount_halfGroupArcType_le_global (n : ℕ) [NeZero n] :
    familyMulDominantCount n (2 * n) (halfGroupArcType n) ≤
      Group.mulDominantCardCount (QuaternionGroup n) (2 * n) := by
  rw [mulDominantCardCount_eq_familyMulDominantCount, familyMulDominantCount_def,
    familyMulDominantCount_def]
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [Finset.mem_filter] at hA ⊢
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA.2.1⟩, hA.2⟩

private theorem familyDivDominantCount_halfGroupArcType_le_global (n : ℕ) [NeZero n] :
    familyDivDominantCount n (2 * n) (halfGroupArcType n) ≤
      Group.divDominantCardCount (QuaternionGroup n) (2 * n) := by
  rw [divDominantCardCount_eq_familyDivDominantCount, familyDivDominantCount_def,
    familyDivDominantCount_def]
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [Finset.mem_filter] at hA ⊢
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA.2.1⟩, hA.2⟩

private theorem familyMulDivBalancedCount_halfGroupArcType_le_global (n : ℕ) [NeZero n] :
    familyMulDivBalancedCount n (2 * n) (halfGroupArcType n) ≤
      Group.mulDivBalancedCardCount (QuaternionGroup n) (2 * n) := by
  rw [mulDivBalancedCardCount_eq_familyMulDivBalancedCount, familyMulDivBalancedCount_def,
    familyMulDivBalancedCount_def]
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [Finset.mem_filter] at hA ⊢
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA.2.1⟩, hA.2⟩

/-- Lower bound for the number of MSTD subsets of size $2n$ in $\mathrm{Dic}_{4n}$ for $n \ge 6$
(Theorem 1.9(1) and (2), `\label{Theorem 1.9}`, `Main.tex:284-300`). -/
theorem mulDominantCardCount_two_mul_ge {n : ℕ} (hn : 6 ≤ n) :
    (n + 1) * (7 * 2 ^ (n - 3) - 4) ≤ Group.mulDominantCardCount (QuaternionGroup n) (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  exact le_trans (familyMulDominantCount_halfGroupArcType_ge hn)
    (familyMulDominantCount_halfGroupArcType_le_global n)

/-- Lower bound for the number of MDTS subsets of size $2n$ in $\mathrm{Dic}_{4n}$ for even
$n \ge 6$ (Theorem 1.9(1), `\label{Theorem 1.9}`, `Main.tex:287-292`). -/
theorem divDominantCardCount_two_mul_ge_of_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    2 * (n + 1) ≤ Group.divDominantCardCount (QuaternionGroup n) (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  exact le_trans (familyDivDominantCount_halfGroupArcType_ge_of_even hn heven)
    (familyDivDominantCount_halfGroupArcType_le_global n)

/-- Trivial lower bound $\mathrm{D}_{\mathrm{Dic}_{4n}}(2n) \ge 0$ for odd $n \ge 6$
(Theorem 1.9(2), `\label{Theorem 1.9}`, `Main.tex:293-298`). -/
theorem divDominantCardCount_two_mul_ge_of_odd {n : ℕ} (hn : 6 ≤ n) (hodd : Odd n) :
    0 ≤ Group.divDominantCardCount (QuaternionGroup n) (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  exact le_trans (by rw [familyDivDominantCount_halfGroupArcType_eq_zero_of_odd hn hodd])
    (familyDivDominantCount_halfGroupArcType_le_global n)

/-- Lower bound for the number of balanced subsets of size $2n$ in $\mathrm{Dic}_{4n}$ for even
$n \ge 6$ (Theorem 1.9(1), `\label{Theorem 1.9}`, `Main.tex:287-292`). -/
theorem mulDivBalancedCardCount_two_mul_ge_of_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (n + 1) * ∑ i ∈ (Finset.Icc 3 (n + 3)).filter Odd, (2 * n - i).choose (n - 3) ≤
      Group.mulDivBalancedCardCount (QuaternionGroup n) (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  exact le_trans (familyMulDivBalancedCount_halfGroupArcType_ge_of_even hn heven)
    (familyMulDivBalancedCount_halfGroupArcType_le_global n)

/-- Lower bound for the number of balanced subsets of size $2n$ in $\mathrm{Dic}_{4n}$ for odd
$n \ge 6$ (Theorem 1.9(2), `\label{Theorem 1.9}`, `Main.tex:293-298`). -/
theorem mulDivBalancedCardCount_two_mul_ge_of_odd {n : ℕ} (hn : 6 ≤ n) (hodd : Odd n) :
    (2 * n).choose n * (n + 1) - 2 ^ n * (n + 1) ≤
      Group.mulDivBalancedCardCount (QuaternionGroup n) (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  exact le_trans (familyMulDivBalancedCount_halfGroupArcType_ge_of_odd hn hodd)
    (familyMulDivBalancedCount_halfGroupArcType_le_global n)

/-- Non-vacuity witness at $n = 6$ ($\mathrm{Dic}_{24}$, size $12$): all three lower bounds in
Theorem 1.8 and Theorem 1.9 are strictly positive (`364`, `14`, and `910`). -/
theorem boundaryHalfGroup_witness_six :
    364 ≤ familyMulDominantCount 6 12 (halfGroupArcType 6) ∧
      364 ≤ Group.mulDominantCardCount (QuaternionGroup 6) 12 ∧
      14 ≤ familyDivDominantCount 6 12 (halfGroupArcType 6) ∧
      14 ≤ Group.divDominantCardCount (QuaternionGroup 6) 12 ∧
      910 ≤ familyMulDivBalancedCount 6 12 (halfGroupArcType 6) ∧
      910 ≤ Group.mulDivBalancedCardCount (QuaternionGroup 6) 12 := by
  have hm := familyMulDominantCount_halfGroupArcType_ge (n := 6) (by decide)
  have hmG := mulDominantCardCount_two_mul_ge (n := 6) (by decide)
  have hd := familyDivDominantCount_halfGroupArcType_ge_of_even (n := 6) (by decide) (by decide)
  have hdG := divDominantCardCount_two_mul_ge_of_even (n := 6) (by decide) (by decide)
  have hb := familyMulDivBalancedCount_halfGroupArcType_ge_of_even (n := 6) (by decide) (by decide)
  have hbG := mulDivBalancedCardCount_two_mul_ge_of_even (n := 6) (by decide) (by decide)
  have hval_b : (6 + 1) * ∑ i ∈ (Finset.Icc 3 (6 + 3)).filter Odd, (2 * 6 - i).choose (6 - 3) =
      910 := by decide
  rw [hval_b] at hb hbG; norm_num at hm hmG hd hdG; exact ⟨hm, hmG, hd, hdG, hb, hbG⟩

/-- Non-vacuity witness at $n = 7$ ($\mathrm{Dic}_{28}$, size $14$): MSTD and balanced lower bounds
in Theorem 1.8 and Theorem 1.9 are strictly positive (`864` and `26432`) while MDTS in
`halfGroupArcType 7` vanishes. -/
theorem boundaryHalfGroup_witness_seven :
    864 ≤ familyMulDominantCount 7 14 (halfGroupArcType 7) ∧
      864 ≤ Group.mulDominantCardCount (QuaternionGroup 7) 14 ∧
      familyDivDominantCount 7 14 (halfGroupArcType 7) = 0 ∧
      26432 ≤ familyMulDivBalancedCount 7 14 (halfGroupArcType 7) ∧
      26432 ≤ Group.mulDivBalancedCardCount (QuaternionGroup 7) 14 := by
  have hm := familyMulDominantCount_halfGroupArcType_ge (n := 7) (by decide)
  have hmG := mulDominantCardCount_two_mul_ge (n := 7) (by decide)
  have hd := familyDivDominantCount_halfGroupArcType_eq_zero_of_odd (n := 7) (by decide) (by decide)
  have hb := familyMulDivBalancedCount_halfGroupArcType_ge_of_odd (n := 7) (by decide) (by decide)
  have hbG := mulDivBalancedCardCount_two_mul_ge_of_odd (n := 7) (by decide) (by decide)
  have hval_b : (2 * 7).choose 7 * (7 + 1) - 2 ^ 7 * (7 + 1) = 26432 := by decide
  rw [hval_b] at hb hbG; norm_num at hm hmG; exact ⟨hm, hmG, hd, hb, hbG⟩

/-- Counterexample to the disjointness/avoidance step in the proof of Section 5, Claim 3
(`Main.tex:762`, `arXiv:2602.09073v1`): at $n = 6$ (even, $n \ge 6$) and $r = 0$
($0 \le r \le n$), the third fixed element $2r + n \pmod{2n}$ of the step-2 triple
$\{1,\, 2r + n \pmod{2n},\, n + 1\}$ equals $n = 6 \in \{0, n\}$, colliding with the excluded
antipodal pair $\{0, n\}$ from step 1. The stated lower bound of Claim 3 / Theorem 1.8(1)
nonetheless holds verbatim (`familyMulDivBalancedCount_halfGroupArcType_ge_of_even`). -/
theorem claim3_step2_overlap_counterexample :
    let n : ℕ := 6
    let r : ℕ := 0
    6 ≤ n ∧ Even n ∧ r ≤ n ∧
      ((2 * r + n : ℕ) : ZMod (2 * n)) ∈ ({0, (n : ZMod (2 * n))} : Finset (ZMod (2 * n))) := by
  decide

end Papers.arxiv_2602_09073
