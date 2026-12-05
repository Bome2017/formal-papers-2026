module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Garg, "A note on partitions in the
   image of pre$_2$", arXiv:2606.02683, https://arxiv.org/abs/2606.02683. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02683.Defs

/-!
# Characterization of Integers $n$ with $\mathrm{pre}_2(n) = 1$

This module formalizes the complete proof of the main theorem of Arnav Garg's note
`arXiv:2606.02683`: $\mathrm{pre}_2(n) = 1$ if and only if $n \in \{1, 2, 4\}$, and
$\mathrm{pre}_2(n) \ge 2$ for every $n \ge 5$.

For $n \ge 5$, five exhaustive arithmetic cases exhibit explicit partitions $\lambda$ with at
least three parts satisfying $\mathrm{esymm}_2(\lambda) = n$:
1. $n$ odd, $n \ge 5$: $\lambda = ((n - 1)/2, 1, 1)$;
2. $n$ even, $3 \mid n$, $n \ge 6$: $\lambda = (n/3 - 1, 1, 1, 1)$;
3. $n$ even, $3 \nmid n$, $4 \mid n$, $n \ge 12$: $\lambda = ((n - 4)/4, 2, 2)$;
4. $n$ even, $3 \nmid n$, $n \equiv 2 \pmod{4}$, $n \ge 10$: $\lambda = ((n - 6)/4, 1, 1, 1, 1)$;
5. $n = 8$: $\lambda = (2, 2, 1)$.

For $n \le 4$, any partition with at least three parts satisfies $\binom{\ell}{2} \le
\mathrm{esymm}_2(\lambda)$, immediately excluding $n = 1, 2$; $\lambda = (1, 1, 1)$ gives
$\mathrm{pre}_2(3) \ge 2$ (and in fact $\mathrm{pre}_2(3) = 2$); and an exhaustive analysis
of three-part and $\ge 4$-part partitions excludes $n = 4$, yielding $\mathrm{pre}_2(4) = 1$.

## Main declarations

- `Papers.arxiv_2606_02683.two_le_pre2Count_of_odd`,
  `Papers.arxiv_2606_02683.two_le_pre2Count_of_dvd_three`,
  `Papers.arxiv_2606_02683.two_le_pre2Count_of_dvd_four`,
  `Papers.arxiv_2606_02683.two_le_pre2Count_of_mod_four_eq_two`,
  `Papers.arxiv_2606_02683.two_le_pre2Count_eight`: the five explicit constructions for $n \ge 5$.
- `Papers.arxiv_2606_02683.two_le_pre2Count`: $\mathrm{pre}_2(n) \ge 2$ for every $n \ge 5$.
- `Papers.arxiv_2606_02683.choose_two_le_esymm_two`,
  `Papers.arxiv_2606_02683.three_le_esymm_two_of_three_le_card`:
  lower bound $\binom{\ell(\lambda)}{2} \le \mathrm{esymm}_2(\lambda)$.
- `Papers.arxiv_2606_02683.pre2Count_one`, `Papers.arxiv_2606_02683.pre2Count_two`,
  `Papers.arxiv_2606_02683.two_le_pre2Count_three`,
  `Papers.arxiv_2606_02683.pre2Count_three`, `Papers.arxiv_2606_02683.pre2Count_four`:
  exact values and bounds for $1 \le n \le 4$.
- `Papers.arxiv_2606_02683.pre2Count_eq_one_iff`,
  `Papers.arxiv_2606_02683.pre2Count_eq_one_iff_mem_finset`,
  `Papers.arxiv_2606_02683.thm_main`: main characterization theorem.

## Source correspondence

Source file: `arxiv_problem3.tex` (`arXiv:2606.02683`):

- Section 2, Cases 1--5 and exhaustiveness for $n \ge 5$:
  `two_le_pre2Count_of_odd`, `two_le_pre2Count_of_dvd_three`, `two_le_pre2Count_of_dvd_four`,
  `two_le_pre2Count_of_mod_four_eq_two`, `two_le_pre2Count_eight`, `two_le_pre2Count`.
- Section 2, small cases $n \le 4$:
  `choose_two_le_esymm_two`, `three_le_esymm_two_of_three_le_card`, `pre2Count_one`,
  `pre2Count_two`, `two_le_pre2Count_three`, `pre2Count_three`,
  `esymm_two_ne_four_of_three_le_card`, `pre2Count_four`.
- Section 1, `\label{thm:main}`:
  `pre2Count_eq_one_iff`, `pre2Count_eq_one_iff_mem_finset`, `thm_main`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02683

private def mkPosPartition (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) : Nat.Partition s.sum where
  parts := s
  parts_pos hx := hs _ hx
  parts_sum := rfl

private theorem mkPosPartition_parts (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    (mkPosPartition s hs).parts = s :=
  rfl

private theorem pos_cons_replicate_one {a r : ℕ} (ha : 0 < a) :
    ∀ x ∈ a ::ₘ Multiset.replicate r 1, 0 < x := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx_rep
  · exact ha
  · rw [Multiset.eq_of_mem_replicate hx_rep]
    exact Nat.one_pos

private theorem pos_cons_two_two {a : ℕ} (ha : 0 < a) :
    ∀ x ∈ a ::ₘ ({2, 2} : Multiset ℕ), 0 < x := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx_mem
  · exact ha
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl <;> omega

/-! ### Five Exhaustive Cases for $n \ge 5$ -/

/-- Case 1 ($n$ odd, $n \ge 5$): $\lambda = ((n - 1)/2, 1, 1)$ has $3$ parts and pairwise-product
sum $n$, yielding `2 ≤ pre2Count n`. -/
theorem two_le_pre2Count_of_odd {n : ℕ} (hodd : n % 2 = 1) (hn : 5 ≤ n) :
    2 ≤ pre2Count n := by
  set a := (n - 1) / 2
  have ha : 0 < a := by omega
  let lam := mkPosPartition (a ::ₘ Multiset.replicate 2 1) (pos_cons_replicate_one ha)
  have hcard : 3 ≤ lam.parts.card := by
    rw [mkPosPartition_parts]
    simp
  have hsum : lam.parts.esymm 2 = n := by
    rw [mkPosPartition_parts, esymm_two_cons_replicate_one]
    have hchoose : Nat.choose 2 2 = 1 := by decide
    rw [hchoose]
    omega
  exact two_le_pre2Count_of_three_parts (by omega) lam hcard hsum

/-- Case 2 ($n$ even, $3 \mid n$, $n \ge 6$): $\lambda = (n/3 - 1, 1, 1, 1)$ has $4$ parts and
pairwise-product sum $n$, yielding `2 ≤ pre2Count n`. -/
theorem two_le_pre2Count_of_dvd_three {n : ℕ} (hdvd : 3 ∣ n) (hn : 6 ≤ n) :
    2 ≤ pre2Count n := by
  set a := n / 3 - 1
  have ha : 0 < a := by omega
  let lam := mkPosPartition (a ::ₘ Multiset.replicate 3 1) (pos_cons_replicate_one ha)
  have hcard : 3 ≤ lam.parts.card := by
    rw [mkPosPartition_parts]
    simp
  have hsum : lam.parts.esymm 2 = n := by
    rw [mkPosPartition_parts, esymm_two_cons_replicate_one]
    have hchoose : Nat.choose 3 2 = 3 := by decide
    rw [hchoose]
    omega
  exact two_le_pre2Count_of_three_parts (by omega) lam hcard hsum

/-- Case 3 ($4 \mid n$, $n \ge 12$): $\lambda = ((n - 4)/4, 2, 2)$ has $3$ parts and
pairwise-product sum $n$, yielding `2 ≤ pre2Count n`. -/
theorem two_le_pre2Count_of_dvd_four {n : ℕ} (hdvd : 4 ∣ n) (hn : 12 ≤ n) :
    2 ≤ pre2Count n := by
  set a := (n - 4) / 4
  have ha : 0 < a := by omega
  let lam := mkPosPartition (a ::ₘ {2, 2}) (pos_cons_two_two ha)
  have hcard : 3 ≤ lam.parts.card := by
    rw [mkPosPartition_parts]
    simp
  have hsum : lam.parts.esymm 2 = n := by
    rw [mkPosPartition_parts, esymm_two_cons_two_two]
    omega
  exact two_le_pre2Count_of_three_parts (by omega) lam hcard hsum

/-- Case 4 ($n \equiv 2 \pmod{4}$, $n \ge 10$): $\lambda = ((n - 6)/4, 1, 1, 1, 1)$ has $5$ parts
and pairwise-product sum $n$, yielding `2 ≤ pre2Count n`. -/
theorem two_le_pre2Count_of_mod_four_eq_two {n : ℕ} (hmod : n % 4 = 2) (hn : 10 ≤ n) :
    2 ≤ pre2Count n := by
  set a := (n - 6) / 4
  have ha : 0 < a := by omega
  let lam := mkPosPartition (a ::ₘ Multiset.replicate 4 1) (pos_cons_replicate_one ha)
  have hcard : 3 ≤ lam.parts.card := by
    rw [mkPosPartition_parts]
    simp
  have hsum : lam.parts.esymm 2 = n := by
    rw [mkPosPartition_parts, esymm_two_cons_replicate_one]
    have hchoose : Nat.choose 4 2 = 6 := by decide
    rw [hchoose]
    omega
  exact two_le_pre2Count_of_three_parts (by omega) lam hcard hsum

/-- Case 5 ($n = 8$): $\lambda = (2, 2, 1)$ satisfies $\mathrm{pre}_2(2, 2, 1) = (4, 2, 2)$ with
sum $8$, yielding `2 ≤ pre2Count 8`. -/
theorem two_le_pre2Count_eight : 2 ≤ pre2Count 8 := by
  let lam := mkPosPartition (2 ::ₘ {2, 1}) (by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega)
  have hcard : 3 ≤ lam.parts.card := by
    rw [mkPosPartition_parts]
    simp
  have hsum : lam.parts.esymm 2 = 8 := by
    rw [mkPosPartition_parts]
    decide
  exact two_le_pre2Count_of_three_parts (by omega) lam hcard hsum

/-- Second part of Theorem `\label{thm:main}`: for every $n \ge 5$, $\mathrm{pre}_2(n) \ge 2$. -/
theorem two_le_pre2Count {n : ℕ} (hn : 5 ≤ n) : 2 ≤ pre2Count n := by
  by_cases hodd : n % 2 = 1
  · exact two_le_pre2Count_of_odd hodd hn
  · have heven : n % 2 = 0 := by omega
    by_cases h3 : n % 3 = 0
    · exact two_le_pre2Count_of_dvd_three (Nat.dvd_of_mod_eq_zero h3) (by omega)
    · by_cases h4 : n % 4 = 0
      · by_cases h8 : n = 8
        · subst h8
          exact two_le_pre2Count_eight
        · exact two_le_pre2Count_of_dvd_four (Nat.dvd_of_mod_eq_zero h4) (by omega)
      · exact two_le_pre2Count_of_mod_four_eq_two (by omega) (by omega)

/-! ### Small Cases $n \le 4$ -/

/-- For any partition `lam`, $\binom{\ell(\lambda)}{2} \le \mathrm{esymm}_2(\lambda)$, because
each of the $\binom{\ell(\lambda)}{2}$ pairwise products is at least `1`. -/
theorem choose_two_le_esymm_two {m : ℕ} (lam : Nat.Partition m) :
    lam.parts.card.choose 2 ≤ lam.parts.esymm 2 := by
  have hle : (prePartition 2 lam).parts.card • 1 ≤ (prePartition 2 lam).parts.sum :=
    Multiset.card_nsmul_le_sum (a := 1) fun _ hx ↦ (prePartition 2 lam).parts_pos hx
  rw [card_prePartition_parts, smul_eq_mul, mul_one, (prePartition 2 lam).parts_sum] at hle
  exact hle

/-- Any partition `lam` with at least three parts satisfies `3 ≤ lam.parts.esymm 2`. -/
theorem three_le_esymm_two_of_three_le_card {m : ℕ} (lam : Nat.Partition m)
    (hcard : 3 ≤ lam.parts.card) : 3 ≤ lam.parts.esymm 2 := by
  calc
    3 = Nat.choose 3 2 := by decide
    _ ≤ lam.parts.card.choose 2 := Nat.choose_le_choose 2 hcard
    _ ≤ lam.parts.esymm 2 := choose_two_le_esymm_two lam

/-- For `n = 1`, $\mathrm{pre}_2(1) = 1$. -/
theorem pre2Count_one : pre2Count 1 = 1 := by
  refine pre2Count_eq_one_of_forall_three_parts_ne le_rfl fun m lam hcard ↦ ?_
  have h3 := three_le_esymm_two_of_three_le_card lam hcard
  omega

/-- For `n = 2`, $\mathrm{pre}_2(2) = 1$. -/
theorem pre2Count_two : pre2Count 2 = 1 := by
  refine pre2Count_eq_one_of_forall_three_parts_ne (by omega) fun m lam hcard ↦ ?_
  have h3 := three_le_esymm_two_of_three_le_card lam hcard
  omega

/-- The partition `(1, 1, 1)` satisfies `prePartition 2 (ones 3) = ones 3` and has pairwise-product
sum `3`, giving `2 ≤ pre2Count 3`. -/
theorem two_le_pre2Count_three : 2 ≤ pre2Count 3 := by
  have hcard : 3 ≤ (TauCeti.Nat.Partition.ones 3).parts.card := by
    rw [TauCeti.Nat.Partition.ones_parts]
    simp
  have hsum : (TauCeti.Nat.Partition.ones 3).parts.esymm 2 = 3 := by
    rw [TauCeti.Nat.Partition.ones_parts]
    decide
  exact two_le_pre2Count_of_three_parts (by omega) (TauCeti.Nat.Partition.ones 3) hcard hsum

private theorem esymm_two_triple (x y z : ℕ) :
    ({x, y, z} : Multiset ℕ).esymm 2 = x * y + x * z + y * z := by
  rw [Multiset.insert_eq_cons, Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
    Multiset.sum_add, Multiset.insert_eq_cons, Multiset.powersetCard_one, Multiset.map_map]
  have hpair : ({y, z} : Multiset ℕ).powersetCard (1 + 1) = {{y, z}} :=
    powersetCard_two_pair y z
  rw [Multiset.insert_eq_cons] at hpair
  rw [hpair]
  simp [add_assoc, add_comm]

/-- For `n = 3`, the exact count is `pre2Count 3 = 2`, with
$\mathrm{Pre}_2(3) = \{(3), (1, 1, 1)\}$. -/
theorem pre2Count_three : pre2Count 3 = 2 := by
  have himg : pre2Image 3 =
      {Nat.Partition.indiscrete 3, TauCeti.Nat.Partition.ones 3} := by
    ext μ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hμ
      by_cases hne : μ = Nat.Partition.indiscrete 3
      · exact Or.inl hne
      · right
        obtain ⟨m, lam, hcard, hsum, hparts⟩ :=
          three_le_card_parts_of_mem_pre2Image_ne (by omega) hμ hne
        have hlt4 : lam.parts.card < 4 := by
          by_contra! hge4
          have h6 : 6 ≤ lam.parts.esymm 2 := by
            calc
              6 = Nat.choose 4 2 := by decide
              _ ≤ lam.parts.card.choose 2 := Nat.choose_le_choose 2 hge4
              _ ≤ lam.parts.esymm 2 := choose_two_le_esymm_two lam
          omega
        have hcard3 : lam.parts.card = 3 := by omega
        obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.mp hcard3
        have hx : 1 ≤ x := lam.parts_pos (hxyz ▸ by simp)
        have hy : 1 ≤ y := lam.parts_pos (hxyz ▸ by simp)
        have hz : 1 ≤ z := lam.parts_pos (hxyz ▸ by simp)
        rw [hxyz, esymm_two_triple] at hsum
        have hxy : x ≤ x * y := Nat.le_mul_of_pos_right x hy
        have hxz : x ≤ x * z := Nat.le_mul_of_pos_right x hz
        have hyz : 1 ≤ y * z := Nat.mul_pos hy hz
        have hyx : y ≤ x * y := Nat.le_mul_of_pos_left y hx
        have hyz2 : y ≤ y * z := Nat.le_mul_of_pos_right y hz
        have hzx : z ≤ x * z := Nat.le_mul_of_pos_left z hx
        have hzy : z ≤ y * z := Nat.le_mul_of_pos_left z hy
        have hx1 : x = 1 := by omega
        have hy1 : y = 1 := by omega
        have hz1 : z = 1 := by omega
        subst hx1 hy1 hz1
        have hones : lam.parts = (TauCeti.Nat.Partition.ones 3).parts := by
          rw [hxyz, TauCeti.Nat.Partition.ones_parts]
          decide
        rw [Nat.Partition.ext_iff, hparts, prePartition_parts, hones,
          TauCeti.Nat.Partition.ones_parts]
        decide
    · rintro (rfl | rfl)
      · exact indiscrete_mem_pre2Image (by omega)
      · rw [mem_pre2Image_iff]
        refine ⟨3, TauCeti.Nat.Partition.ones 3, ?_, ?_⟩
        · rw [TauCeti.Nat.Partition.ones_parts]
          simp
        · rw [prePartition_parts, TauCeti.Nat.Partition.ones_parts]
          decide
  have hne : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 := by
    intro h
    have hc := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by omega), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  rw [pre2Count_eq_card, himg, Finset.card_pair hne]

/-- The three small candidates mentioned in the proof of $n = 4$:
`(1, 1, 1)` gives sum `3`, `(2, 1, 1)` gives sum `5`, and `(1, 1, 1, 1)` gives sum `6`. -/
theorem four_candidate_sums :
    (TauCeti.Nat.Partition.ones 3).parts.esymm 2 = 3 ∧
      (2 ::ₘ Multiset.replicate 2 (1 : ℕ)).esymm 2 = 5 ∧
      (TauCeti.Nat.Partition.ones 4).parts.esymm 2 = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.Nat.Partition.ones_parts]
    decide
  · rw [esymm_two_cons_replicate_one]
    decide
  · rw [TauCeti.Nat.Partition.ones_parts]
    decide

/-- No partition `lam` with at least three parts has pairwise-product sum `4`. -/
theorem esymm_two_ne_four_of_three_le_card {m : ℕ} (lam : Nat.Partition m)
    (hcard : 3 ≤ lam.parts.card) : lam.parts.esymm 2 ≠ 4 := by
  by_cases h4 : 4 ≤ lam.parts.card
  · have h6 : 6 ≤ lam.parts.esymm 2 := by
      calc
        6 = Nat.choose 4 2 := by decide
        _ ≤ lam.parts.card.choose 2 := Nat.choose_le_choose 2 h4
        _ ≤ lam.parts.esymm 2 := choose_two_le_esymm_two lam
    omega
  · have hcard3 : lam.parts.card = 3 := by omega
    obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.mp hcard3
    have hx : 1 ≤ x := lam.parts_pos (hxyz ▸ by simp)
    have hy : 1 ≤ y := lam.parts_pos (hxyz ▸ by simp)
    have hz : 1 ≤ z := lam.parts_pos (hxyz ▸ by simp)
    rw [hxyz, esymm_two_triple]
    rcases Nat.eq_or_lt_of_le hx with rfl | hx2 <;>
      rcases Nat.eq_or_lt_of_le hy with rfl | hy2 <;>
      rcases Nat.eq_or_lt_of_le hz with rfl | hz2
    · omega
    · simp; omega
    · simp; omega
    · have h4_yz : 4 ≤ y * z := Nat.mul_le_mul hy2 hz2
      omega
    · simp; omega
    · have h4_xz : 4 ≤ x * z := Nat.mul_le_mul hx2 hz2
      simp only [mul_one, one_mul]
      omega
    · have h4_xy : 4 ≤ x * y := Nat.mul_le_mul hx2 hy2
      simp only [mul_one]
      omega
    · have h4_xy : 4 ≤ x * y := Nat.mul_le_mul hx2 hy2
      have h1_xz : 1 ≤ x * z := Nat.mul_pos hx hz
      have h1_yz : 1 ≤ y * z := Nat.mul_pos hy hz
      omega

/-- For `n = 4`, $\mathrm{pre}_2(4) = 1$. -/
theorem pre2Count_four : pre2Count 4 = 1 :=
  pre2Count_eq_one_of_forall_three_parts_ne (by omega) fun _ lam hcard ↦
    esymm_two_ne_four_of_three_le_card lam hcard

/-! ### Main Theorem -/

/-- First part of Theorem `\label{thm:main}`: $\mathrm{pre}_2(n) = 1$ if and only if
$n \in \{1, 2, 4\}$. -/
theorem pre2Count_eq_one_iff {n : ℕ} :
    pre2Count n = 1 ↔ n = 1 ∨ n = 2 ∨ n = 4 := by
  constructor
  · intro h
    by_cases h0 : n = 0
    · subst h0
      simp at h
    · by_cases h1 : n = 1
      · exact Or.inl h1
      · by_cases h2 : n = 2
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : n = 3
          · subst h3
            have hge := two_le_pre2Count_three
            omega
          · by_cases h4 : n = 4
            · exact Or.inr (Or.inr h4)
            · have hge := two_le_pre2Count (by omega : 5 ≤ n)
              omega
  · rintro (rfl | rfl | rfl)
    · exact pre2Count_one
    · exact pre2Count_two
    · exact pre2Count_four

/-- `Finset` membership form of Theorem `\label{thm:main}`:
`pre2Count n = 1 ↔ n ∈ ({1, 2, 4} : Finset ℕ)`. -/
theorem pre2Count_eq_one_iff_mem_finset {n : ℕ} :
    pre2Count n = 1 ↔ n ∈ ({1, 2, 4} : Finset ℕ) := by
  simp [pre2Count_eq_one_iff]

/-- Combined statement of Theorem `\label{thm:main}` from `arXiv:2606.02683`. -/
theorem thm_main :
    (∀ n : ℕ, pre2Count n = 1 ↔ n = 1 ∨ n = 2 ∨ n = 4) ∧
      (∀ n : ℕ, 5 ≤ n → 2 ≤ pre2Count n) :=
  ⟨fun _ ↦ pre2Count_eq_one_iff, fun _ hn ↦ two_le_pre2Count hn⟩

/-- Non-vacuity and sanity check verifying `pre2Count` across all five construction families and
small values `n = 0, 1, 2, 3, 4, 5, 6, 8, 10, 12`. -/
theorem main_witnesses :
    pre2Count 0 = 0 ∧ pre2Count 1 = 1 ∧ pre2Count 2 = 1 ∧ pre2Count 3 = 2 ∧
      pre2Count 4 = 1 ∧ 2 ≤ pre2Count 5 ∧ 2 ≤ pre2Count 6 ∧ 2 ≤ pre2Count 8 ∧
      2 ≤ pre2Count 10 ∧ 2 ≤ pre2Count 12 :=
  ⟨pre2Count_zero, pre2Count_one, pre2Count_two, pre2Count_three, pre2Count_four,
    two_le_pre2Count (by omega), two_le_pre2Count (by omega), two_le_pre2Count (by omega),
    two_le_pre2Count (by omega), two_le_pre2Count (by omega)⟩

end Papers.arxiv_2606_02683
