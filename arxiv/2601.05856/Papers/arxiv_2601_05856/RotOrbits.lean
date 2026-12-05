module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Nielsen, "The n-queens solution count
   Q(n) is divisible by 4", arXiv:2601.05856, https://arxiv.org/abs/2601.05856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05856.Decomposition

/-!
# Rotation Orbits on the Board and Residue Classes $n \equiv 2, 3 \pmod{4}$

This module analyzes the $r$-orbits of cells on the $n \times n$ chessboard for Hugo Møller
Nielsen, *"$Q(n)$ is divisible by $4$"* (`arXiv:2601.05856`). It characterizes the unique center
fixed point of $r$ and $r^2$ on odd boards, proves that every $r$-symmetric $n$-queens
configuration on an odd board contains the center cell, deduces $F_r(n) = \emptyset$ whenever
$n \equiv 2, 3 \pmod{4}$, and proves $Q(n) \equiv 0 \pmod{4}$ in those residue classes.

## Main declarations

- **Center cell and fixed points**:
  `Papers.arxiv_2601_05856.centerCell`,
  `Papers.arxiv_2601_05856.boardSymmCell_rotSymm_eq_self_iff`,
  `Papers.arxiv_2601_05856.boardSymmCell_rotSymm_sq_eq_self_iff`,
  `Papers.arxiv_2601_05856.boardSymmCell_reflSymm_centerCell`,
  `Papers.arxiv_2601_05856.boardSymmCell_rotSymm_centerCell`.
- **Mod-$4$ constraints on $F_r(n)$**:
  `Papers.arxiv_2601_05856.centerCell_mem_of_mem_fixedR_odd`,
  `Papers.arxiv_2601_05856.fixedR_mod_four`,
  `Papers.arxiv_2601_05856.fixedR_eq_empty_of_mod_two_or_three`.
- **Divisibility for $n \equiv 2, 3 \pmod{4}$**:
  `Papers.arxiv_2601_05856.four_dvd_queenCount_of_mod_two_or_three`,
  `Papers.arxiv_2601_05856.queenCount_mod_four_eq_zero_of_mod_two_or_three`
  (Lemma ).

## Source correspondence

Corresponds to `Qn_div_4.tex` (`arXiv:2601.05856`):
- Section 3 (, $r$-orbit analysis): `centerCell`,
  `centerCell_mem_of_mem_fixedR_odd`, `fixedR_mod_four`, `fixedR_eq_empty_of_mod_two_or_three`.
- Lemma : `four_dvd_queenCount_of_mod_two_or_three`,
  `queenCount_mod_four_eq_zero_of_mod_two_or_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_05856

open Combinatorics.Chessboard

section RotOrbitsAndModFour

/-- The center cell $\left(\lfloor (n+1)/2 \rfloor, \lfloor (n+1)/2 \rfloor\right)$ of the
$n \times n$ board; when $n$ is odd this is the unique fixed point of $r$ and $r^2$. -/
def centerCell (n : ℕ) : ℤ × ℤ := (((n : ℤ) + 1) / 2, ((n : ℤ) + 1) / 2)

lemma centerCell_def (n : ℕ) :
    centerCell n = (((n : ℤ) + 1) / 2, ((n : ℤ) + 1) / 2) := by rfl

/-- A cell $p \in \mathbb{Z} \times \mathbb{Z}$ is fixed by $r$ if and only if $n$ is odd and
$p = \mathrm{centerCell}(n)$. -/
theorem boardSymmCell_rotSymm_eq_self_iff {n : ℕ} {p : ℤ × ℤ} :
    boardSymmCell n rotSymm p = p ↔ Odd n ∧ p = centerCell n := by
  rw [boardSymmCell_rotSymm, centerCell_def, Prod.ext_iff, Prod.ext_iff, Nat.odd_iff]
  constructor <;> intro h <;> omega

/-- A cell $p \in \mathbb{Z} \times \mathbb{Z}$ is fixed by $r^2$ if and only if $n$ is odd and
$p = \mathrm{centerCell}(n)$. -/
theorem boardSymmCell_rotSymm_sq_eq_self_iff {n : ℕ} {p : ℤ × ℤ} :
    boardSymmCell n (rotSymm ^ 2) p = p ↔ Odd n ∧ p = centerCell n := by
  rw [boardSymmCell_rotSymm_sq, centerCell_def, Prod.ext_iff, Prod.ext_iff, Nat.odd_iff]
  constructor <;> intro h <;> omega

/-- When $n$ is odd, the vertical reflection $s$ fixes `centerCell n`. -/
theorem boardSymmCell_reflSymm_centerCell {n : ℕ} (hodd : Odd n) :
    boardSymmCell n reflSymm (centerCell n) = centerCell n := by
  rw [boardSymmCell_reflSymm, centerCell_def, Prod.ext_iff]
  rw [Nat.odd_iff] at hodd
  exact ⟨rfl, by omega⟩

/-- When $n$ is odd, the $90^\circ$ rotation $r$ fixes `centerCell n`. -/
theorem boardSymmCell_rotSymm_centerCell {n : ℕ} (hodd : Odd n) :
    boardSymmCell n rotSymm (centerCell n) = centerCell n :=
  boardSymmCell_rotSymm_eq_self_iff.mpr ⟨hodd, rfl⟩

private lemma four_dvd_card_of_rotSymm_fixed_point_free {n : ℕ} (S : Finset (ℤ × ℤ))
    (hrot : boardSymm n rotSymm S = S)
    (hfix : ∀ p ∈ S, boardSymmCell n rotSymm p ≠ p) : 4 ∣ S.card := by
  suffices ∀ m (T : Finset (ℤ × ℤ)), T.card = m →
      boardSymm n rotSymm T = T → (∀ p ∈ T, boardSymmCell n rotSymm p ≠ p) → 4 ∣ T.card from
    this S.card S rfl hrot hfix
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hcard hTrot hTfix
    rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · let p1 := boardSymmCell n rotSymm p
      let p2 := boardSymmCell n (rotSymm ^ 2) p
      let p3 := boardSymmCell n (rotSymm ^ 3) p
      let O : Finset (ℤ × ℤ) := {p, p1, p2, p3}
      have hne01 : p ≠ p1 := (hTfix p hp).symm
      have hne02 : p ≠ p2 := by
        intro h
        exact hTfix p hp (boardSymmCell_rotSymm_eq_self_iff.mpr
          (boardSymmCell_rotSymm_sq_eq_self_iff.mp h.symm))
      have hne03 : p ≠ p3 := by
        intro h
        have h' := congrArg (boardSymmCell n rotSymm) h
        dsimp only [p3] at h'
        rw [← boardSymmCell_mul, show rotSymm * rotSymm ^ 3 = 1 by rw [rotSymm_def]; decide,
          boardSymmCell_one] at h'
        exact hTfix p hp h'
      have hne12 : p1 ≠ p2 := by
        intro h
        have h' := congrArg (boardSymmCell n rotSymm⁻¹) h
        dsimp only [p1, p2] at h'
        rw [boardSymmCell_inv_apply, ← boardSymmCell_mul,
          show rotSymm⁻¹ * rotSymm ^ 2 = rotSymm by rw [rotSymm_def]; decide] at h'
        exact hne01 h'
      have hne13 : p1 ≠ p3 := by
        intro h
        have h' := congrArg (boardSymmCell n rotSymm⁻¹) h
        dsimp only [p1, p3] at h'
        rw [boardSymmCell_inv_apply, ← boardSymmCell_mul,
          show rotSymm⁻¹ * rotSymm ^ 3 = rotSymm ^ 2 by rw [rotSymm_def]; decide] at h'
        exact hne02 h'
      have hne23 : p2 ≠ p3 := by
        intro h
        have h' := congrArg (boardSymmCell n (rotSymm ^ 2)⁻¹) h
        dsimp only [p2, p3] at h'
        rw [boardSymmCell_inv_apply, ← boardSymmCell_mul,
          show (rotSymm ^ 2)⁻¹ * rotSymm ^ 3 = rotSymm by rw [rotSymm_def]; decide] at h'
        exact hne01 h'
      have hOcard : O.card = 4 := by
        simp [O, hne01, hne02, hne03, hne12, hne13, hne23]
      have hp1 : p1 ∈ T := by
        rw [← hTrot, mem_boardSymm_iff]
        dsimp only [p1]
        rw [boardSymmCell_inv_apply]
        exact hp
      have hp2 : p2 ∈ T := by
        rw [← boardSymm_rotSymm_sq_of_rotSymm hTrot, mem_boardSymm_iff]
        dsimp only [p2]
        rw [boardSymmCell_inv_apply]
        exact hp
      have hp3 : p3 ∈ T := by
        rw [← boardSymm_rotSymm_cube_eq_self_iff.mpr hTrot, mem_boardSymm_iff]
        dsimp only [p3]
        rw [boardSymmCell_inv_apply]
        exact hp
      have hOsub : O ⊆ T := by
        intro q hq
        simp only [O, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> assumption
      have hOrot : boardSymm n rotSymm O = O := by
        have h1 : boardSymmCell n rotSymm p1 = p2 := by
          dsimp only [p1, p2]
          rw [← boardSymmCell_mul, show rotSymm * rotSymm = rotSymm ^ 2 by rw [rotSymm_def]; decide]
        have h2 : boardSymmCell n rotSymm p2 = p3 := by
          dsimp only [p2, p3]
          rw [← boardSymmCell_mul,
            show rotSymm * rotSymm ^ 2 = rotSymm ^ 3 by rw [rotSymm_def]; decide]
        have h3 : boardSymmCell n rotSymm p3 = p := by
          dsimp only [p3]
          rw [← boardSymmCell_mul,
            show rotSymm * rotSymm ^ 3 = 1 by rw [rotSymm_def]; decide, boardSymmCell_one]
        ext q
        simp only [O, boardSymm_insert, boardSymm_singleton, h1, h2, h3, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      set T' := T \ O
      have hcard' : T'.card + 4 = T.card := by
        have hsd := Finset.card_sdiff_add_card_eq_card hOsub
        rw [hOcard] at hsd
        exact hsd
      have hT'rot : boardSymm n rotSymm T' = T' := by
        simp only [T', boardSymm_sdiff, hTrot, hOrot]
      have hT'fix : ∀ q ∈ T', boardSymmCell n rotSymm q ≠ q :=
        fun q hq ↦ hTfix q (Finset.mem_sdiff.mp hq).1
      have hdiv : 4 ∣ T'.card := ih T'.card (by omega) T' rfl hT'rot hT'fix
      rw [← hcard']
      exact dvd_add hdiv (dvd_refl 4)

/-- If $n$ is odd and $Q \in F_r(n)$, then $Q$ must contain the center cell `centerCell n`. -/
theorem centerCell_mem_of_mem_fixedR_odd {n : ℕ} (hodd : Odd n) {Q : Finset (ℤ × ℤ)}
    (hQ : Q ∈ fixedR n) : centerCell n ∈ Q := by
  obtain ⟨hcfg, hrot⟩ := mem_fixedR_iff.mp hQ
  by_contra hnot
  have hfix : ∀ p ∈ Q, boardSymmCell n rotSymm p ≠ p := by
    intro p hp heq
    obtain ⟨_, rfl⟩ := boardSymmCell_rotSymm_eq_self_iff.mp heq
    exact hnot hp
  have h4 : 4 ∣ n := by
    rw [← hcfg.card_eq]
    exact four_dvd_card_of_rotSymm_fixed_point_free Q hrot hfix
  rw [Nat.odd_iff] at hodd
  omega

/-- Any board size $n$ with $F_r(n) \neq \emptyset$ satisfies $n \equiv 0 \pmod{4}$ or
$n \equiv 1 \pmod{4}$. -/
theorem fixedR_mod_four {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : Q ∈ fixedR n) :
    n % 4 = 0 ∨ n % 4 = 1 := by
  obtain ⟨hcfg, hrot⟩ := mem_fixedR_iff.mp hQ
  rcases Nat.even_or_odd n with heven | hodd
  · left
    have hfix : ∀ p ∈ Q, boardSymmCell n rotSymm p ≠ p := by
      intro p _ heq
      have hodd' := (boardSymmCell_rotSymm_eq_self_iff.mp heq).1
      exact (Nat.not_odd_iff_even.mpr heven) hodd'
    have h4 : 4 ∣ n := by
      rw [← hcfg.card_eq]
      exact four_dvd_card_of_rotSymm_fixed_point_free Q hrot hfix
    omega
  · right
    have hcen : centerCell n ∈ Q := centerCell_mem_of_mem_fixedR_odd hodd hQ
    have hrot' : boardSymm n rotSymm (Q \ {centerCell n}) = Q \ {centerCell n} := by
      rw [boardSymm_sdiff, hrot, boardSymm_singleton, boardSymmCell_rotSymm_centerCell hodd]
    have hfix' : ∀ p ∈ Q \ {centerCell n}, boardSymmCell n rotSymm p ≠ p := by
      intro p hp heq
      obtain ⟨_, rfl⟩ := boardSymmCell_rotSymm_eq_self_iff.mp heq
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_singleton_self _)
    have h4 : 4 ∣ (Q \ {centerCell n}).card :=
      four_dvd_card_of_rotSymm_fixed_point_free _ hrot' hfix'
    have hcard : (Q \ {centerCell n}).card + 1 = n := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hcen)
      rw [Finset.card_singleton, hcfg.card_eq] at hsd
      exact hsd
    omega

/-- If $n \equiv 2 \pmod{4}$ or $n \equiv 3 \pmod{4}$, then $F_r(n) = \emptyset$. -/
theorem fixedR_eq_empty_of_mod_two_or_three {n : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3) :
    fixedR n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro Q hQ
  have h01 := fixedR_mod_four hQ
  omega

/-- For $n \equiv 2 \pmod{4}$ or $n \equiv 3 \pmod{4}$, $4 \mid Q(n)$. -/
theorem four_dvd_queenCount_of_mod_two_or_three {n : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3) :
    4 ∣ queenCount n := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨_, h2, h3, _⟩ := queenCount_decomposition_canonical hn2
  have hFr : (fixedR n).card = 0 := by
    rw [fixedR_eq_empty_of_mod_two_or_three hn, Finset.card_empty]
  have hq : queenCount n = (fixedR n).card + (fixedR2Only n).card + (fixedIdOnly n).card :=
    queenCount_eq_sum_fixed hn2
  rw [hq, hFr, zero_add, h2, h3]
  exact ⟨(orbitRepFixedR2Only n).card + 2 * (orbitRepFixedIdOnly n).card, by ring⟩

/-- Whenever $n \equiv 2 \pmod{4}$ or $n \equiv 3 \pmod{4}$, $Q(n) \equiv 0 \pmod{4}$. -/
theorem queenCount_mod_four_eq_zero_of_mod_two_or_three {n : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3) :
    queenCount n ≡ 0 [MOD 4] :=
  Nat.modEq_zero_iff_dvd.mpr (four_dvd_queenCount_of_mod_two_or_three hn)

end RotOrbitsAndModFour

end Papers.arxiv_2601_05856
