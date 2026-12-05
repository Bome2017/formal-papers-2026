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

public import Papers.arxiv_2601_05856.SmallBoards
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Reflection-Freeness, Parity of $Q(n)$, and the $D_4$-Orbit Decomposition

This module proves that no $n$-queens configuration is fixed by a reflection for $n \ge 2$, deduces
that $Q(n)$ is even for all $n \ge 2$, computes the $D_4$-orbits and stabilizers on the symmetry
classes $F_r$, $F_{r^2 \setminus r}$, and $F_e$ using the orbit-stabilizer theorem, and proves the
decomposition $Q(n) = 2|C_r| + 4|C_{r^2 \setminus r}| + 8|C_e|$ for Hugo Møller Nielsen,
*"$Q(n)$ is divisible by $4$"* (`arXiv:2601.05856`).

## Main declarations

- **No reflection symmetry**: `Papers.arxiv_2601_05856.no_reflection_fixed`
  (Lemma ).
- **Parity of $Q(n)$**: `Papers.arxiv_2601_05856.even_queenCount`
  (Proposition ).
- **Symmetry partition**: `Papers.arxiv_2601_05856.nQueensConfigs_eq_union_fixed` and
  `Papers.arxiv_2601_05856.queenCount_eq_sum_fixed`.
- **Orbits, stabilizers, and orbit representatives**:
  `Papers.arxiv_2601_05856.configOrbit`, `Papers.arxiv_2601_05856.configStab`,
  `Papers.arxiv_2601_05856.card_configOrbit_mul_card_configStab`,
  `Papers.arxiv_2601_05856.IsOrbitRepresentatives`,
  `Papers.arxiv_2601_05856.orbitRepFixedR`, `Papers.arxiv_2601_05856.orbitRepFixedR2Only`,
  `Papers.arxiv_2601_05856.orbitRepFixedIdOnly`.
- **$D_4$-orbit decomposition**: `Papers.arxiv_2601_05856.queenCount_decomposition` and
  `Papers.arxiv_2601_05856.queenCount_decomposition_canonical`
  (Theorem ).

## Source correspondence

Corresponds to `Qn_div_4.tex` (`arXiv:2601.05856`):
- Lemma : `no_reflection_fixed`.
- Proposition : `even_queenCount`.
- Equation : `queenCount_eq_sum_fixed`.
- Theorem  (equations (15)–(19), ):
  `card_fixed_eq_sum_card_orbit`, `card_configOrbit_fixedR`, `card_configOrbit_fixedR2Only`,
  `card_configOrbit_fixedIdOnly`, `queenCount_decomposition`, `queenCount_decomposition_canonical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_05856

open Combinatorics.Chessboard

/-! ### 1. Absence of Reflection Symmetry and Parity of $Q(n)$ -/

section ReflectionAndParity

/-- No $n$-queens configuration is fixed by any of the four reflections $s, rs, r^2s, r^3s$ for
$n \ge 2$. -/
theorem no_reflection_fixed {n : ℕ} (hn : 2 ≤ n) {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) {g : DihedralGroup 4}
    (hg : g = reflSymm ∨ g = rotSymm * reflSymm ∨
      g = rotSymm ^ 2 * reflSymm ∨ g = rotSymm ^ 3 * reflSymm) :
    boardSymm n g Q ≠ Q := by
  by_cases h2 : n = 2
  · subst h2
    have hmem : Q ∈ nQueensConfigs 2 := mem_nQueensConfigs_iff.mpr hQ
    rw [nQueensConfigs_two] at hmem
    exact (Finset.notMem_empty Q hmem).elim
  by_cases h3 : n = 3
  · subst h3
    have hmem : Q ∈ nQueensConfigs 3 := mem_nQueensConfigs_iff.mpr hQ
    rw [nQueensConfigs_three] at hmem
    exact (Finset.notMem_empty Q hmem).elim
  by_cases h4 : n = 4
  · subst h4
    exact no_refl_fixed_four hQ hg
  have hn5 : 5 ≤ n := by omega
  intro hfix
  set mid : ℤ := ((n : ℤ) + 1) / 2
  have hmid_mem : mid ∈ boardInterval n := by
    rw [mem_boardInterval_iff]
    omega
  have hn_mem : (n : ℤ) ∈ boardInterval (2 * n - 1) := by
    rw [mem_boardInterval_iff]
    omega
  let bad : Finset (ℤ × ℤ) :=
    (Q ∩ rowLine n mid) ∪ (Q ∩ colLine n mid) ∪ (Q ∩ diagPlus n n) ∪ (Q ∩ diagMinus n n)
  have hbad_card : bad.card ≤ 4 := by
    dsimp only [bad]
    have h1 := hQ.card_inter_rowLine_le hmid_mem
    have h2' := hQ.card_inter_colLine_le hmid_mem
    have h3' := hQ.card_inter_diagPlus_le hn_mem
    have h4' := hQ.card_inter_diagMinus_le hn_mem
    have hu1 := Finset.card_union_le (Q ∩ rowLine n mid) (Q ∩ colLine n mid)
    have hu2 := Finset.card_union_le ((Q ∩ rowLine n mid) ∪ (Q ∩ colLine n mid)) (Q ∩ diagPlus n n)
    have hu3 := Finset.card_union_le
      (((Q ∩ rowLine n mid) ∪ (Q ∩ colLine n mid)) ∪ (Q ∩ diagPlus n n)) (Q ∩ diagMinus n n)
    omega
  have hnonempty : (Q \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Q ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : Q.card ≤ bad.card := Finset.card_le_card hsub
    rw [hQ.card_eq] at hle
    omega
  obtain ⟨⟨i, j⟩, hij⟩ := hnonempty
  rw [Finset.mem_sdiff] at hij
  rcases hij with ⟨hmemQ, hnotBad⟩
  have hijB := mem_boardGrid_iff.mp (hQ.mem_boardGrid hmemQ)
  have hnotRow : (i, j) ∉ rowLine n mid := fun h ↦ hnotBad <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_inter.mpr ⟨hmemQ, h⟩
  have hnotCol : (i, j) ∉ colLine n mid := fun h ↦ hnotBad <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
      Finset.mem_inter.mpr ⟨hmemQ, h⟩
  have hnotDP : (i, j) ∉ diagPlus n n := fun h ↦ hnotBad <|
    Finset.mem_union_left _ <| Finset.mem_union_right _ <|
      Finset.mem_inter.mpr ⟨hmemQ, h⟩
  have hnotDM : (i, j) ∉ diagMinus n n := fun h ↦ hnotBad <|
    Finset.mem_union_right _ <|
      Finset.mem_inter.mpr ⟨hmemQ, h⟩
  rw [mem_rowLine_iff, mem_boardInterval_iff] at hnotRow
  rw [mem_colLine_iff, mem_boardInterval_iff] at hnotCol
  rw [mem_diagPlus_iff] at hnotDP
  rw [mem_diagMinus_iff] at hnotDM
  have hi_ne : i ≠ mid := fun h ↦ hnotRow ⟨h, hijB.2.2.1, hijB.2.2.2⟩
  have hj_ne : j ≠ mid := fun h ↦ hnotCol ⟨⟨hijB.1, hijB.2.1⟩, h⟩
  have hdp_ne : i + j - 1 ≠ (n : ℤ) := fun h ↦ hnotDP ⟨hQ.mem_boardGrid hmemQ, h⟩
  have hdm_ne : j - i + (n : ℤ) ≠ (n : ℤ) := fun h ↦ hnotDM ⟨hQ.mem_boardGrid hmemQ, h⟩
  have hmemImg : boardSymmCell n g (i, j) ∈ Q := by
    rw [← hfix, mem_boardSymm_iff, boardSymmCell_inv_apply]
    exact hmemQ
  rcases hg with rfl | rfl | rfl | rfl
  · rw [boardSymmCell_reflSymm] at hmemImg
    have heq := hQ.eq_of_fst_eq hmemQ hmemImg rfl
    have hj2 : j = (n : ℤ) + 1 - j := (Prod.mk.inj heq).2
    omega
  · rw [boardSymmCell_rotSymm_mul_reflSymm] at hmemImg
    have heq := hQ.eq_of_add_eq hmemQ hmemImg (by omega)
    have hij_eq : i = j := (Prod.mk.inj heq).1
    omega
  · rw [boardSymmCell_rotSymm_sq_mul_reflSymm] at hmemImg
    have heq := hQ.eq_of_snd_eq hmemQ hmemImg rfl
    have hi2 : i = (n : ℤ) + 1 - i := (Prod.mk.inj heq).1
    omega
  · rw [boardSymmCell_rotSymm_cube_mul_reflSymm] at hmemImg
    have heq := hQ.eq_of_sub_eq hmemQ hmemImg (by omega)
    have hij_eq : i = (n : ℤ) + 1 - j := (Prod.mk.inj heq).1
    omega

/-- The number of $n$-queens configurations $Q(n)$ is even for all $n \ge 2$. -/
theorem even_queenCount {n : ℕ} (hn : 2 ≤ n) : Even (queenCount n) := by
  rw [queenCount_def]
  refine even_card_of_involutive_fixed_point_free (nQueensConfigs n) (boardSymm n reflSymm)
    (fun Q hQ ↦ ?_) (fun Q _ ↦ ?_) (fun Q hQ ↦ ?_)
  · exact mem_nQueensConfigs_iff.mpr
      (isNQueensConfig_boardSymm_iff.mpr (mem_nQueensConfigs_iff.mp hQ))
  · rw [← boardSymm_mul, reflSymm_mul_self, boardSymm_one]
  · exact no_reflection_fixed hn (mem_nQueensConfigs_iff.mp hQ) (Or.inl rfl)

end ReflectionAndParity

/-! ### 2. Partition into $F_r$, $F_{r^2 \setminus r}$, and $F_e$ -/

section SymmetryPartition

/-- For $n \ge 2$, every $n$-queens configuration belongs to $F_r$, $F_{r^2 \setminus r}$, or
$F_e$. -/
theorem nQueensConfigs_eq_union_fixed {n : ℕ} (hn : 2 ≤ n) :
    nQueensConfigs n = fixedR n ∪ fixedR2Only n ∪ fixedIdOnly n := by
  ext Q
  simp only [mem_nQueensConfigs_iff, Finset.mem_union, mem_fixedR_iff, mem_fixedR2Only_iff,
    mem_fixedIdOnly_iff]
  constructor
  · intro hQ
    by_cases hr : boardSymm n rotSymm Q = Q
    · exact Or.inl (Or.inl ⟨hQ, hr⟩)
    · by_cases hr2 : boardSymm n (rotSymm ^ 2) Q = Q
      · exact Or.inl (Or.inr ⟨hQ, hr2, hr⟩)
      · refine Or.inr ⟨hQ, fun g hg ↦ ?_⟩
        rcases dihedralGroup_four_cases g with (rfl | rfl | rfl | rfl) | hrefl
        · rfl
        · exact (hr hg).elim
        · exact (hr2 hg).elim
        · exact (hr (boardSymm_rotSymm_cube_eq_self_iff.mp hg)).elim
        · exact (no_reflection_fixed hn hQ hrefl hg).elim
  · rintro ((⟨hQ, _⟩ | ⟨hQ, _⟩) | ⟨hQ, _⟩) <;> exact hQ

/-- Additive symmetry decomposition $Q(n) = |F_r| + |F_{r^2 \setminus r}| + |F_e|$ for $n \ge 2$.
-/
theorem queenCount_eq_sum_fixed {n : ℕ} (hn : 2 ≤ n) :
    queenCount n = (fixedR n).card + (fixedR2Only n).card + (fixedIdOnly n).card := by
  rw [queenCount_def, nQueensConfigs_eq_union_fixed hn,
    Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr
        ⟨disjoint_fixedR_fixedIdOnly n, disjoint_fixedR2Only_fixedIdOnly n⟩),
    Finset.card_union_of_disjoint (disjoint_fixedR_fixedR2Only n)]

end SymmetryPartition

/-! ### 3. Orbits, Stabilizers, and the Orbit-Stabilizer Decomposition -/

section OrbitsAndDecomposition

/-- The $D_4$-orbit $\mathrm{Orb}(Q) = \{yQ \mid y \in D_4\}$ of a configuration $Q$. -/
def configOrbit (n : ℕ) (Q : Finset (ℤ × ℤ)) : Finset (Finset (ℤ × ℤ)) :=
  Finset.univ.image (fun g : DihedralGroup 4 ↦ boardSymm n g Q)

lemma configOrbit_def (n : ℕ) (Q : Finset (ℤ × ℤ)) :
    configOrbit n Q = Finset.univ.image (fun g : DihedralGroup 4 ↦ boardSymm n g Q) := by rfl

@[simp, grind =]
lemma mem_configOrbit_iff {n : ℕ} {Q P : Finset (ℤ × ℤ)} :
    P ∈ configOrbit n Q ↔ ∃ g : DihedralGroup 4, boardSymm n g Q = P := by
  rw [configOrbit_def, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

lemma self_mem_configOrbit (n : ℕ) (Q : Finset (ℤ × ℤ)) : Q ∈ configOrbit n Q :=
  mem_configOrbit_iff.mpr ⟨1, boardSymm_one n Q⟩

lemma configOrbit_eq_of_mem {n : ℕ} {Q P : Finset (ℤ × ℤ)} (h : P ∈ configOrbit n Q) :
    configOrbit n P = configOrbit n Q := by
  obtain ⟨g, rfl⟩ := mem_configOrbit_iff.mp h
  ext R
  rw [mem_configOrbit_iff, mem_configOrbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k * g, boardSymm_mul n k g Q⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k * g⁻¹, by rw [← boardSymm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩

lemma configOrbit_eq_or_disjoint (n : ℕ) (P Q : Finset (ℤ × ℤ)) :
    configOrbit n P = configOrbit n Q ∨ Disjoint (configOrbit n P) (configOrbit n Q) := by
  by_cases h : Disjoint (configOrbit n P) (configOrbit n Q)
  · exact Or.inr h
  · rw [Finset.not_disjoint_iff] at h
    obtain ⟨R, hRP, hRQ⟩ := h
    exact Or.inl ((configOrbit_eq_of_mem hRP).symm.trans (configOrbit_eq_of_mem hRQ))

/-- The $D_4$-stabilizer $\mathrm{Stab}(Q) = \{y \in D_4 \mid yQ = Q\}$ of a configuration $Q$.
-/
def configStab (n : ℕ) (Q : Finset (ℤ × ℤ)) : Finset (DihedralGroup 4) :=
  Finset.univ.filter (fun g : DihedralGroup 4 ↦ boardSymm n g Q = Q)

lemma configStab_def (n : ℕ) (Q : Finset (ℤ × ℤ)) :
    configStab n Q = Finset.univ.filter (fun g : DihedralGroup 4 ↦ boardSymm n g Q = Q) := by rfl

@[simp, grind =]
lemma mem_configStab_iff {n : ℕ} {Q : Finset (ℤ × ℤ)} {g : DihedralGroup 4} :
    g ∈ configStab n Q ↔ boardSymm n g Q = Q := by
  rw [configStab_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Orbit-stabilizer identity $|\mathrm{Orb}(Q)| \cdot |\mathrm{Stab}(Q)| = 8$ for every
$n$-queens configuration $Q$, proved via `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`.
-/
theorem card_configOrbit_mul_card_configStab {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) :
    (configOrbit n Q).card * (configStab n Q).card = 8 := by
  classical
  let q : NQueensConfig n := ⟨Q, hQ⟩
  have horb : (configOrbit n Q).card = Fintype.card (MulAction.orbit (DihedralGroup 4) q) := by
    refine (Fintype.card_coe (configOrbit n Q)).symm.trans ?_
    refine Fintype.card_congr
      { toFun := fun ⟨P, hP⟩ ↦
          ⟨⟨P, by
              obtain ⟨g, rfl⟩ := mem_configOrbit_iff.mp hP
              exact isNQueensConfig_boardSymm_iff.mpr hQ⟩,
            by
              obtain ⟨g, rfl⟩ := mem_configOrbit_iff.mp hP
              exact ⟨g, Subtype.ext rfl⟩⟩
        invFun := fun ⟨P, hP⟩ ↦
          ⟨P.1, by
            obtain ⟨g, hg⟩ := hP
            exact mem_configOrbit_iff.mpr ⟨g, congrArg Subtype.val hg⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hstab :
      (configStab n Q).card = Fintype.card (MulAction.stabilizer (DihedralGroup 4) q) := by
    refine (Fintype.card_coe (configStab n Q)).symm.trans ?_
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦
          ⟨g, Subtype.ext (mem_configStab_iff.mp hg)⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨g, mem_configStab_iff.mpr (congrArg Subtype.val hg)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [horb, hstab, MulAction.card_orbit_mul_card_stabilizer_eq_card_group, DihedralGroup.card]

/-- For $n \ge 2$ and $Q \in F_r$, $\mathrm{Stab}(Q) = \{1, r, r^2, r^3\}$. -/
theorem configStab_fixedR {n : ℕ} (hn : 2 ≤ n) {Q : Finset (ℤ × ℤ)} (hQ : Q ∈ fixedR n) :
    configStab n Q = {1, rotSymm, rotSymm ^ 2, rotSymm ^ 3} := by
  obtain ⟨hcfg, hr⟩ := mem_fixedR_iff.mp hQ
  ext g
  rw [mem_configStab_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hg
    rcases dihedralGroup_four_cases g with hrot | hrefl
    · exact hrot
    · exact (no_reflection_fixed hn hcfg hrefl hg).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact boardSymm_one n Q
    · exact hr
    · exact boardSymm_rotSymm_sq_of_rotSymm hr
    · exact boardSymm_rotSymm_cube_eq_self_iff.mpr hr

/-- For $n \ge 2$ and $Q \in F_r$, $|\mathrm{Stab}(Q)| = 4$ and $|\mathrm{Orb}(Q)| = 2$. -/
theorem card_configOrbit_fixedR {n : ℕ} (hn : 2 ≤ n) {Q : Finset (ℤ × ℤ)} (hQ : Q ∈ fixedR n) :
    (configStab n Q).card = 4 ∧ (configOrbit n Q).card = 2 := by
  have hstab : (configStab n Q).card = 4 := by
    rw [configStab_fixedR hn hQ, rotSymm_def]
    decide
  have hprod := card_configOrbit_mul_card_configStab (mem_fixedR_iff.mp hQ).1
  rw [hstab] at hprod
  exact ⟨hstab, by omega⟩

/-- For $n \ge 2$ and $Q \in F_{r^2 \setminus r}$, $\mathrm{Stab}(Q) = \{1, r^2\}$. -/
theorem configStab_fixedR2Only {n : ℕ} (hn : 2 ≤ n) {Q : Finset (ℤ × ℤ)}
    (hQ : Q ∈ fixedR2Only n) :
    configStab n Q = {1, rotSymm ^ 2} := by
  obtain ⟨hcfg, hr2, hr⟩ := mem_fixedR2Only_iff.mp hQ
  ext g
  rw [mem_configStab_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hg
    rcases dihedralGroup_four_cases g with (rfl | rfl | rfl | rfl) | hrefl
    · exact Or.inl rfl
    · exact (hr hg).elim
    · exact Or.inr rfl
    · exact (hr (boardSymm_rotSymm_cube_eq_self_iff.mp hg)).elim
    · exact (no_reflection_fixed hn hcfg hrefl hg).elim
  · rintro (rfl | rfl)
    · exact boardSymm_one n Q
    · exact hr2

/-- For $n \ge 2$ and $Q \in F_{r^2 \setminus r}$, $|\mathrm{Stab}(Q)| = 2$ and
$|\mathrm{Orb}(Q)| = 4$. -/
theorem card_configOrbit_fixedR2Only {n : ℕ} (hn : 2 ≤ n) {Q : Finset (ℤ × ℤ)}
    (hQ : Q ∈ fixedR2Only n) :
    (configStab n Q).card = 2 ∧ (configOrbit n Q).card = 4 := by
  have hstab : (configStab n Q).card = 2 := by
    rw [configStab_fixedR2Only hn hQ, rotSymm_def]
    decide
  have hprod := card_configOrbit_mul_card_configStab (mem_fixedR2Only_iff.mp hQ).1
  rw [hstab] at hprod
  exact ⟨hstab, by omega⟩

/-- For $Q \in F_e$, $\mathrm{Stab}(Q) = \{1\}$. -/
theorem configStab_fixedIdOnly {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : Q ∈ fixedIdOnly n) :
    configStab n Q = {1} := by
  obtain ⟨_, hid⟩ := mem_fixedIdOnly_iff.mp hQ
  ext g
  rw [mem_configStab_iff, Finset.mem_singleton]
  exact ⟨hid g, fun h ↦ h ▸ boardSymm_one n Q⟩

/-- For $Q \in F_e$, $|\mathrm{Stab}(Q)| = 1$ and $|\mathrm{Orb}(Q)| = 8$. -/
theorem card_configOrbit_fixedIdOnly {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : Q ∈ fixedIdOnly n) :
    (configStab n Q).card = 1 ∧ (configOrbit n Q).card = 8 := by
  have hstab : (configStab n Q).card = 1 := by
    rw [configStab_fixedIdOnly hQ, Finset.card_singleton]
  have hprod := card_configOrbit_mul_card_configStab (mem_fixedIdOnly_iff.mp hQ).1
  rw [hstab] at hprod
  exact ⟨hstab, by omega⟩

/-- A subset $C \subseteq F$ is a set of $D_4$-orbit representatives for $F$ if each $Q \in C$
has its orbit contained in $F$, distinct elements of $C$ have disjoint orbits, and $F$ is the union
of those orbits. -/
def IsOrbitRepresentatives (n : ℕ) (F C : Finset (Finset (ℤ × ℤ))) : Prop :=
  C ⊆ F ∧
  (∀ Q ∈ C, configOrbit n Q ⊆ F) ∧
  (C : Set (Finset (ℤ × ℤ))).PairwiseDisjoint (configOrbit n) ∧
  C.biUnion (configOrbit n) = F

lemma isOrbitRepresentatives_def (n : ℕ) (F C : Finset (Finset (ℤ × ℤ))) :
    IsOrbitRepresentatives n F C ↔
      C ⊆ F ∧
      (∀ Q ∈ C, configOrbit n Q ⊆ F) ∧
      (C : Set (Finset (ℤ × ℤ))).PairwiseDisjoint (configOrbit n) ∧
      C.biUnion (configOrbit n) = F :=
  Iff.rfl

/-- For any set of $D_4$-orbit representatives $C$ of $F$, $|F| = \sum_{Q \in C} |\mathrm{Orb}(Q)|$.
-/
theorem card_fixed_eq_sum_card_orbit {n : ℕ} {F C : Finset (Finset (ℤ × ℤ))}
    (hC : IsOrbitRepresentatives n F C) :
    F.card = ∑ Q ∈ C, (configOrbit n Q).card := by
  rw [← hC.2.2.2, Finset.card_biUnion hC.2.2.1]

/-- Every $D_4$-invariant finite family of configurations admits a set of $D_4$-orbit
representatives. -/
theorem exists_isOrbitRepresentatives {n : ℕ} (F : Finset (Finset (ℤ × ℤ)))
    (hinv : ∀ g : DihedralGroup 4, ∀ Q ∈ F, boardSymm n g Q ∈ F) :
    ∃ C : Finset (Finset (ℤ × ℤ)), IsOrbitRepresentatives n F C := by
  classical
  let orbits : Finset (Finset (Finset (ℤ × ℤ))) := F.image (configOrbit n)
  have hne : ∀ O ∈ orbits, O.Nonempty := by
    intro O hO
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hO
    exact ⟨Q, self_mem_configOrbit n Q⟩
  have hpick_ex : ∃ pick : Finset (Finset (ℤ × ℤ)) → Finset (ℤ × ℤ),
      ∀ O ∈ orbits, pick O ∈ O := by
    refine ⟨fun O ↦ if h : O.Nonempty then h.choose else ∅, fun O hO ↦ ?_⟩
    dsimp only
    split_ifs with h
    · exact h.choose_spec
    · exact (h (hne O hO)).elim
  obtain ⟨pick, hpick_mem⟩ := hpick_ex
  have hpick_orb : ∀ O ∈ orbits, configOrbit n (pick O) = O := by
    intro O hO
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hO
    exact configOrbit_eq_of_mem (hpick_mem (configOrbit n Q) hO)
  refine ⟨orbits.image pick, ?_, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hP
    have hmemO := hpick_mem O hO
    obtain ⟨Q, hQF, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨g, hg⟩ := mem_configOrbit_iff.mp hmemO
    exact hg ▸ hinv g Q hQF
  · intro P hP R hR
    obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hP
    rw [hpick_orb O hO] at hR
    obtain ⟨Q, hQF, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨g, rfl⟩ := mem_configOrbit_iff.mp hR
    exact hinv g Q hQF
  · intro P₁ hP₁ P₂ hP₂ hneP
    obtain ⟨O₁, hO₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₁)
    obtain ⟨O₂, hO₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₂)
    rcases configOrbit_eq_or_disjoint n (pick O₁) (pick O₂) with heq | hdisj
    · exfalso
      apply hneP
      have hOeq : O₁ = O₂ := by rw [← hpick_orb O₁ hO₁, ← hpick_orb O₂ hO₂, heq]
      rw [hOeq]
    · exact hdisj
  · ext P
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨Q, hQ, hPQ⟩
      obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hQ
      rw [hpick_orb O hO] at hPQ
      obtain ⟨R, hRF, rfl⟩ := Finset.mem_image.mp hO
      obtain ⟨g, rfl⟩ := mem_configOrbit_iff.mp hPQ
      exact hinv g R hRF
    · intro hPF
      have hO : configOrbit n P ∈ orbits := Finset.mem_image.mpr ⟨P, hPF, rfl⟩
      refine ⟨pick (configOrbit n P), Finset.mem_image.mpr ⟨configOrbit n P, hO, rfl⟩, ?_⟩
      rw [hpick_orb _ hO]
      exact self_mem_configOrbit n P

/-- A chosen set of $D_4$-orbit representatives $C_r$ of $F_r(n)$. -/
noncomputable def orbitRepFixedR (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (exists_isOrbitRepresentatives (fixedR n)
    (fun g _ hQ ↦ (boardSymm_mem_fixedR_iff g).mpr hQ)).choose

/-- `orbitRepFixedR n` is a set of $D_4$-orbit representatives of `fixedR n`. -/
theorem isOrbitRepresentatives_orbitRepFixedR (n : ℕ) :
    IsOrbitRepresentatives n (fixedR n) (orbitRepFixedR n) :=
  (exists_isOrbitRepresentatives (fixedR n)
    (fun g _ hQ ↦ (boardSymm_mem_fixedR_iff g).mpr hQ)).choose_spec

/-- A chosen set of $D_4$-orbit representatives $C_{r^2 \setminus r}$ of
$F_{r^2 \setminus r}(n)$. -/
noncomputable def orbitRepFixedR2Only (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (exists_isOrbitRepresentatives (fixedR2Only n)
    (fun g _ hQ ↦ (boardSymm_mem_fixedR2Only_iff g).mpr hQ)).choose

/-- `orbitRepFixedR2Only n` is a set of $D_4$-orbit representatives of `fixedR2Only n`. -/
theorem isOrbitRepresentatives_orbitRepFixedR2Only (n : ℕ) :
    IsOrbitRepresentatives n (fixedR2Only n) (orbitRepFixedR2Only n) :=
  (exists_isOrbitRepresentatives (fixedR2Only n)
    (fun g _ hQ ↦ (boardSymm_mem_fixedR2Only_iff g).mpr hQ)).choose_spec

/-- A chosen set of $D_4$-orbit representatives $C_e$ of $F_e(n)$. -/
noncomputable def orbitRepFixedIdOnly (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (exists_isOrbitRepresentatives (fixedIdOnly n)
    (fun g _ hQ ↦ (boardSymm_mem_fixedIdOnly_iff g).mpr hQ)).choose

/-- `orbitRepFixedIdOnly n` is a set of $D_4$-orbit representatives of `fixedIdOnly n`. -/
theorem isOrbitRepresentatives_orbitRepFixedIdOnly (n : ℕ) :
    IsOrbitRepresentatives n (fixedIdOnly n) (orbitRepFixedIdOnly n) :=
  (exists_isOrbitRepresentatives (fixedIdOnly n)
    (fun g _ hQ ↦ (boardSymm_mem_fixedIdOnly_iff g).mpr hQ)).choose_spec

/-- For $n \ge 2$ and any sets of $D_4$-orbit representatives $C_r, C_{r^2 \setminus r}, C_e$ of
$F_r, F_{r^2 \setminus r}, F_e$, we have $|F_r| = 2|C_r|$, $|F_{r^2 \setminus r}| =
4|C_{r^2 \setminus r}|$, $|F_e| = 8|C_e|$, and $Q(n) = 2|C_r| + 4|C_{r^2 \setminus r}| + 8|C_e|$.
-/
theorem queenCount_decomposition {n : ℕ} (hn : 2 ≤ n)
    {C_r C_r2 C_e : Finset (Finset (ℤ × ℤ))}
    (hCr : IsOrbitRepresentatives n (fixedR n) C_r)
    (hCr2 : IsOrbitRepresentatives n (fixedR2Only n) C_r2)
    (hCe : IsOrbitRepresentatives n (fixedIdOnly n) C_e) :
    (fixedR n).card = 2 * C_r.card ∧
    (fixedR2Only n).card = 4 * C_r2.card ∧
    (fixedIdOnly n).card = 8 * C_e.card ∧
    queenCount n = 2 * C_r.card + 4 * C_r2.card + 8 * C_e.card := by
  have h1 : (fixedR n).card = 2 * C_r.card := by
    rw [card_fixed_eq_sum_card_orbit hCr,
      Finset.sum_congr rfl (fun Q hQ ↦ (card_configOrbit_fixedR hn (hCr.1 hQ)).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (fixedR2Only n).card = 4 * C_r2.card := by
    rw [card_fixed_eq_sum_card_orbit hCr2,
      Finset.sum_congr rfl (fun Q hQ ↦ (card_configOrbit_fixedR2Only hn (hCr2.1 hQ)).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h3 : (fixedIdOnly n).card = 8 * C_e.card := by
    rw [card_fixed_eq_sum_card_orbit hCe,
      Finset.sum_congr rfl (fun Q hQ ↦ (card_configOrbit_fixedIdOnly (hCe.1 hQ)).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨h1, h2, h3, ?_⟩
  rw [queenCount_eq_sum_fixed hn, h1, h2, h3]

/-- Canonical $D_4$-orbit decomposition of $Q(n)$ for $n \ge 2$ using `orbitRepFixedR`,
`orbitRepFixedR2Only`, and `orbitRepFixedIdOnly`. -/
theorem queenCount_decomposition_canonical {n : ℕ} (hn : 2 ≤ n) :
    (fixedR n).card = 2 * (orbitRepFixedR n).card ∧
    (fixedR2Only n).card = 4 * (orbitRepFixedR2Only n).card ∧
    (fixedIdOnly n).card = 8 * (orbitRepFixedIdOnly n).card ∧
    queenCount n = 2 * (orbitRepFixedR n).card + 4 * (orbitRepFixedR2Only n).card +
      8 * (orbitRepFixedIdOnly n).card :=
  queenCount_decomposition hn
    (isOrbitRepresentatives_orbitRepFixedR n)
    (isOrbitRepresentatives_orbitRepFixedR2Only n)
    (isOrbitRepresentatives_orbitRepFixedIdOnly n)

/-- For $n \ge 2$, $2 \mid |F_r|$, $4 \mid |F_{r^2 \setminus r}|$, and $8 \mid |F_e|$. -/
theorem dvd_card_fixed_classes {n : ℕ} (hn : 2 ≤ n) :
    2 ∣ (fixedR n).card ∧ 4 ∣ (fixedR2Only n).card ∧ 8 ∣ (fixedIdOnly n).card := by
  obtain ⟨h1, h2, h3, _⟩ := queenCount_decomposition_canonical hn
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩

end OrbitsAndDecomposition

end Papers.arxiv_2601_05856
