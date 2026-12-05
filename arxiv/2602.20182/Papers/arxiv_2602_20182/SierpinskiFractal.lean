module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoro Okubo, Yuzuri Kashiwagi, Nobumitsu
   Niida, "Recursive Patterns in the Chocolate Game", arXiv:2602.20182,
   https://arxiv.org/abs/2602.20182. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20182.SierpinskiSections

/-!
# Fractal Limit, Half-Integer Sections, and Alternative Enumeration

This module completes the formalization of Section 5 (*Self-Similar Structure and Cellular
Automata*) of Tomoro Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida, *"Recursive Patterns in the
Chocolate Game"* (`arXiv:2602.20182`), proved in Lean under standard Lean axioms.

## Mathematical Overview

1. **Alternative Proof of Theorem 4.3 (`pCount_two_pow_add_two_mul_sum_eq_six_pow`,
   `sum_pCount_alt`)**:
   - Scaling the constituent octahedron centers `octahedronWordCenter w` (`w : Fin n → Fin 6`) by
     `2 ^ n` gives integer vectors with odd coordinate sum for `n ≥ 1`.
   - For `1 ≤ m ≤ 2 ^ n`, P-position cell midpoints map bijectively under `phiMap n m` onto the
     centers at height `z = 1 - m / 2 ^ n`, while reflection `reflectZ` pairs the lower levels
     `2 ^ n < m < 2 ^ (n + 1)` with `1 ≤ 2 ^ (n + 1) - m < 2 ^ n`.
   - Counting all `6 ^ n` constituent octahedra yields
     `pCount (2 ^ n) + 2 * ∑ m ∈ Finset.Icc 1 (2 ^ n - 1), pCount m = 6 ^ n`, recovering
     `∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m = (4 ^ n + 6 ^ n) / 2`.

2. **Half-Integer Horizontal Sections**:
   - Half-integer slices satisfy `sectionReal n (m + 1 / 2) = sectionH (n + 1) (2 * m + 1)`
     (`sectionReal_half_eq_sectionH_succ`).
   - Whenever `2 * m + 1 ≤ 2 ^ n`, `sectionReal n (m + 1 / 2)` is congruent to
     `scaleSet (1 / 2) (sectionH n (2 * m + 1))` (`sectionH_half_areCongruent_half`).
   - A counterexample at `n = 1, m = 1` (`sectionH_half_not_areCongruent_half_one_one`) shows that
     the paper's hypothesis `0 < m < 2 ^ n` must be strengthened to `2 * m + 1 ≤ 2 ^ n`.

3. **Sierpinski Octahedron Fractal Limit `S_∞` and Theorem 5.3**:
   - `sierpinskiOctahedronIFS` is a hyperbolic IFS of six contracting similarities of ratio `1 / 2`
     (`isContractingSimilarity_sierpinskiOctahedronIFS`,
     `isHyperbolicIFS_sierpinskiOctahedronIFS`).
   - Its Hutchinson–Barnsley attractor `sierpinskiOctahedronLimit` (`S_∞`) is the Hausdorff limit of
     `sierpinskiOctahedron n` (`tendsto_sierpinskiOctahedron`) and equals
     `⋂ n, sierpinskiOctahedron n` (`coe_sierpinskiOctahedronLimit_eq_iInter`).
   - Cross-sections `limitSection r` (`H_r = S_∞ ∩ {z = 1 - r}`) agree with finite-order sections
     `sectionH n m = limitSection (m / 2 ^ n)` for `m ≤ 2 ^ n` (`sectionH_eq_limitSection`),
     yielding Theorem 5.3: `Set.AreSimilar (pattern m m) (limitSection (m / 2 ^ m))` for `0 < m`
     (`pattern_areSimilar_limitSection`).

## Main declarations

- `Papers.arxiv_2602_20182.pCount_two_pow_add_two_mul_sum_eq_six_pow`,
  `Papers.arxiv_2602_20182.sum_pCount_alt`
- `Papers.arxiv_2602_20182.sectionReal_half_eq_sectionH_succ`,
  `Papers.arxiv_2602_20182.sectionH_half_areCongruent_half`,
  `Papers.arxiv_2602_20182.sectionH_half_not_areCongruent_half_one_one`
- `Papers.arxiv_2602_20182.isContractingSimilarity_sierpinskiOctahedronIFS`,
  `Papers.arxiv_2602_20182.isHyperbolicIFSWith_sierpinskiOctahedronIFS`,
  `Papers.arxiv_2602_20182.isHyperbolicIFS_sierpinskiOctahedronIFS`,
  `Papers.arxiv_2602_20182.octahedronZeroOne`,
  `Papers.arxiv_2602_20182.sierpinskiOctahedronLimit`,
  `Papers.arxiv_2602_20182.tendsto_sierpinskiOctahedron`,
  `Papers.arxiv_2602_20182.coe_sierpinskiOctahedronLimit_eq_iInter`
- `Papers.arxiv_2602_20182.limitSection`, `Papers.arxiv_2602_20182.limitSection_def`,
  `Papers.arxiv_2602_20182.sectionH_eq_limitSection`,
  `Papers.arxiv_2602_20182.pattern_areSimilar_limitSection`
- `Papers.arxiv_2602_20182.sierpinskiFractal_nonvacuity_witness`

## Source correspondence

- `main.tex` (Section 5, lines 550–597):
  - Alternative proof of Theorem 4.3 (lines 550–565):
    `pCount_two_pow_add_two_mul_sum_eq_six_pow`, `sum_pCount_alt`.
  - Half-integer sections (lines 567–581):
    `sectionReal_half_eq_sectionH_succ`, `sectionH_half_areCongruent_half`.
  - Limit `S_∞`, `H_r`, `H_{n,m} = H_{m/2^n}`, Theorem 5.3 (lines 583–596):
    `sierpinskiOctahedronLimit`, `tendsto_sierpinskiOctahedron`,
    `coe_sierpinskiOctahedronLimit_eq_iInter`, `limitSection`,
    `sectionH_eq_limitSection`, `pattern_areSimilar_limitSection`.

## Formalization Notes

- Section 5 (lines 568–573) states for `0 < m < 2 ^ n` that `H_{n, m + 1/2}` is congruent to
  `(1 / 2) H_{n, 2m + 1}`; this holds when `2 * m + 1 ≤ 2 ^ n` (`sectionH_half_areCongruent_half`),
  and fails at `n = 1, m = 1` (`sectionH_half_not_areCongruent_half_one_one`).
-/

@[expose] public section

namespace Papers.arxiv_2602_20182

open Filter Function Metric Set TopologicalSpace
open scoped NNReal Topology

/-! ### 1. Alternative Proof of Theorem 4.3 via Octahedron Centers -/

section AlternativeTotalSum

private def octVertexInt : Fin 6 → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | 1 => (-1, 0, 0)
  | 2 => (0, 1, 0)
  | 3 => (0, -1, 0)
  | 4 => (0, 0, 1)
  | 5 => (0, 0, -1)

private def octahedronWordInt : {n : ℕ} → (Fin n → Fin 6) → ℤ × ℤ × ℤ
  | 0, _ => (0, 0, 0)
  | n + 1, w =>
    let prev := octahedronWordInt (Fin.tail w)
    let v := octVertexInt (w 0)
    (prev.1 + 2 ^ n * v.1, prev.2.1 + 2 ^ n * v.2.1, prev.2.2 + 2 ^ n * v.2.2)

private lemma octVertex_eq_int (k : Fin 6) :
    octVertex k 0 = (octVertexInt k).1 ∧
    octVertex k 1 = (octVertexInt k).2.1 ∧
    octVertex k 2 = (octVertexInt k).2.2 := by
  fin_cases k <;> simp [octVertexInt]

private lemma octahedronWordCenter_eq_int {n : ℕ} (w : Fin n → Fin 6) :
    octahedronWordCenter w 0 = ((octahedronWordInt w).1 : ℝ) / 2 ^ n ∧
    octahedronWordCenter w 1 = ((octahedronWordInt w).2.1 : ℝ) / 2 ^ n ∧
    octahedronWordCenter w 2 = ((octahedronWordInt w).2.2 : ℝ) / 2 ^ n := by
  induction n with
  | zero =>
    simp [octahedronWordCenter_zero, octahedronWordInt]
  | succ n ih =>
    rcases ih (Fin.tail w) with ⟨h0, h1, h2⟩
    rcases octVertex_eq_int (w 0) with ⟨v0, v1, v2⟩
    rw [octahedronWordCenter_succ]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h0, h1, h2, v0, v1, v2]
    dsimp only [octahedronWordInt]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> (rw [pow_succ]; field_simp)

private lemma octahedronWordInt_sum_parity {n : ℕ} (w : Fin (n + 1) → Fin 6) :
    ((octahedronWordInt w).1 + (octahedronWordInt w).2.1 + (octahedronWordInt w).2.2) % 2 = 1 := by
  induction n with
  | zero =>
    have hv : ∀ k : Fin 6, ((octVertexInt k).1 + (octVertexInt k).2.1 +
        (octVertexInt k).2.2) % 2 = 1 := by decide
    have h0 : octahedronWordInt w =
        ((octVertexInt (w 0)).1, (octVertexInt (w 0)).2.1, (octVertexInt (w 0)).2.2) := by
      simp [octahedronWordInt]
    rw [h0]
    exact hv (w 0)
  | succ n ih =>
    have hp := ih (Fin.tail w)
    set prev := octahedronWordInt (Fin.tail w)
    set v := octVertexInt (w 0)
    have h1 : (octahedronWordInt w).1 = prev.1 + 2 ^ (n + 1) * v.1 := rfl
    have h2 : (octahedronWordInt w).2.1 = prev.2.1 + 2 ^ (n + 1) * v.2.1 := rfl
    have h3 : (octahedronWordInt w).2.2 = prev.2.2 + 2 ^ (n + 1) * v.2.2 := rfl
    rw [h1, h2, h3]
    have heven : (2 ^ (n + 1) * v.1 + 2 ^ (n + 1) * v.2.1 + 2 ^ (n + 1) * v.2.2) % 2 = 0 := by
      have hmul : 2 ^ (n + 1) * v.1 + 2 ^ (n + 1) * v.2.1 + 2 ^ (n + 1) * v.2.2 =
          2 * (2 ^ n * (v.1 + v.2.1 + v.2.2)) := by
        rw [pow_succ']
        ring
      rw [hmul]
      omega
    omega

private lemma octahedronWordInt_snd_snd_bounds {n : ℕ} (w : Fin n → Fin 6) :
    -((2 ^ n : ℤ) - 1) ≤ (octahedronWordInt w).2.2 ∧
      (octahedronWordInt w).2.2 ≤ (2 ^ n : ℤ) - 1 := by
  have hle := l1Norm_octahedronWordCenter_le w
  rcases octahedronWordCenter_eq_int w with ⟨_, _, h2⟩
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have hdiv : |((octahedronWordInt w).2.2 : ℝ)| / 2 ^ n = |octahedronWordCenter w 2| := by
    rw [h2, abs_div, abs_of_pos hpow]
  have habs : |((octahedronWordInt w).2.2 : ℝ)| / 2 ^ n ≤ 1 - 1 / 2 ^ n := by
    rw [hdiv]
    linarith [abs_nonneg (octahedronWordCenter w 0), abs_nonneg (octahedronWordCenter w 1)]
  have hmul : |((octahedronWordInt w).2.2 : ℝ)| ≤ (2 : ℝ) ^ n - 1 := by
    calc |((octahedronWordInt w).2.2 : ℝ)|
        = (|((octahedronWordInt w).2.2 : ℝ)| / 2 ^ n) * 2 ^ n := by field_simp
      _ ≤ (1 - 1 / 2 ^ n) * 2 ^ n := by gcongr
      _ = 2 ^ n - 1 := by field_simp
  rw [abs_le] at hmul
  have hlo : (-((2 ^ n : ℤ) - 1) : ℝ) ≤ (octahedronWordInt w).2.2 := by
    push_cast
    linarith [hmul.1]
  have hhi : ((octahedronWordInt w).2.2 : ℝ) ≤ ((2 ^ n : ℤ) - 1 : ℤ) := by
    push_cast
    linarith [hmul.2]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private def swap45 : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 4

private lemma octVertexInt_swap45 (k : Fin 6) :
    (octVertexInt (swap45 k)).1 = (octVertexInt k).1 ∧
    (octVertexInt (swap45 k)).2.1 = (octVertexInt k).2.1 ∧
    (octVertexInt (swap45 k)).2.2 = -(octVertexInt k).2.2 := by
  fin_cases k <;> simp [swap45, octVertexInt]

private def wordReflectZ {n : ℕ} (w : Fin n → Fin 6) : Fin n → Fin 6 :=
  fun i ↦ swap45 (w i)

private lemma wordReflectZ_involutive {n : ℕ} : Involutive (wordReflectZ (n := n)) := by
  intro w
  funext i
  have hswap : ∀ k : Fin 6, swap45 (swap45 k) = k := by decide
  exact hswap (w i)

private lemma octahedronWordInt_wordReflectZ {n : ℕ} (w : Fin n → Fin 6) :
    (octahedronWordInt (wordReflectZ w)).2.2 = -(octahedronWordInt w).2.2 := by
  induction n with
  | zero => simp [octahedronWordInt]
  | succ n ih =>
    have htail : Fin.tail (wordReflectZ w) = wordReflectZ (Fin.tail w) := rfl
    have h0 : wordReflectZ w 0 = swap45 (w 0) := rfl
    dsimp only [octahedronWordInt]
    rw [htail, h0, ih (Fin.tail w), (octVertexInt_swap45 (w 0)).2.2]
    ring

private lemma eq_zero_of_l1_le_one_of_sum_even {a b c : ℤ}
    (hl1 : |a| + |b| + |c| ≤ 1) (heven : (a + b + c) % 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩
  all_goals
    rw [ha, hb, hc] at hl1
    omega

private lemma pPositions_of_midpoint_mem_pattern {m : ℕ} {i j : ℤ}
    (hq : (!₂[(i : ℝ) - 1 / 2, (j : ℝ) - 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ pattern m m) :
    (i, j) ∈ pPositions m m := by
  rcases mem_pattern_iff.mp hq with ⟨i', j', hij', x, y, hx0, hx1, hy0, hy1, heq⟩
  have h0 : (i : ℝ) - 1 / 2 = (i' : ℝ) - x := by
    simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  have h1 : (j : ℝ) - 1 / 2 = (j' : ℝ) - y := by
    simpa using congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
  have hi_eq : i' = i := by
    have hlo : (i' - i : ℝ) < 1 := by linarith
    have hhi : (-1 : ℝ) < i' - i := by linarith
    have hloZ : i' - i < 1 := by exact_mod_cast hlo
    have hhiZ : -1 < i' - i := by exact_mod_cast hhi
    omega
  have hj_eq : j' = j := by
    have hlo : (j' - j : ℝ) < 1 := by linarith
    have hhi : (-1 : ℝ) < j' - j := by linarith
    have hloZ : j' - j < 1 := by exact_mod_cast hlo
    have hhiZ : -1 < j' - j := by exact_mod_cast hhi
    omega
  subst hi_eq hj_eq
  exact hij'

private lemma card_word_slice_eq_pCount {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ 2 ^ n) :
    (Finset.univ.filter fun w : Fin n → Fin 6 ↦
      (octahedronWordInt w).2.2 = (2 ^ n : ℤ) - m).card = pCount m := by
  let W : Finset (Fin n → Fin 6) :=
    Finset.univ.filter fun w ↦ (octahedronWordInt w).2.2 = (2 ^ n : ℤ) - m
  let T : Finset (ℤ × ℤ) :=
    (Finset.Icc 1 (m : ℤ) ×ˢ Finset.Icc 1 (m : ℤ)).filter fun p ↦ cellValue m m p.1 p.2 = 0
  have hT_eq : pCount m = T.card := pCount_eq_card_filter m
  rw [hT_eq]
  have hword_info : ∀ w ∈ W,
      ∃ i j : ℤ, (i, j) ∈ T ∧
        (octahedronWordInt w).1 + (octahedronWordInt w).2.1 + m = 2 * i - 1 ∧
        (octahedronWordInt w).1 - (octahedronWordInt w).2.1 + m = 2 * j - 1 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hw2 : (octahedronWordInt w).2.2 = (2 ^ n : ℤ) - m := hw.2
    rcases octahedronWordCenter_eq_int w with ⟨hc0, hc1, hc2⟩
    have hz : octahedronWordCenter w 2 = 1 - (m : ℝ) / 2 ^ n := by
      rw [hc2, hw2]
      push_cast
      have hpow : (0 : ℝ) < 2 ^ n := by positivity
      field_simp
    have hmem_Sn : octahedronWordCenter w ∈ sierpinskiOctahedron n := by
      rw [sierpinskiOctahedron_eq_biUnion_octahedra]
      refine Set.mem_iUnion.mpr ⟨w, ?_⟩
      rw [mem_octahedron_iff]
      simp only [sub_self, abs_zero, add_zero]
      positivity
    have hmem_H : octahedronWordCenter w ∈ sectionH n m := ⟨hmem_Sn, hz⟩
    rw [sectionH_eq_image_pattern hm0 hmn] at hmem_H
    rcases hmem_H with ⟨q, hq, hq_eq⟩
    have hq0_eq : q 0 + q 1 - m = (octahedronWordInt w).1 := by
      have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) hq_eq
      rw [phiMap_def, hc0] at h0
      have hlhs : (!₂[(q 0 + q 1 - m) / 2 ^ n, (q 0 - q 1) / 2 ^ n,
          1 - (m : ℝ) / 2 ^ n] : EuclideanSpace ℝ (Fin 3)) 0 = (q 0 + q 1 - m) / 2 ^ n := rfl
      rw [hlhs] at h0
      have hpow : (0 : ℝ) < 2 ^ n := by positivity
      field_simp at h0
      linarith
    have hq1_eq : q 0 - q 1 = (octahedronWordInt w).2.1 := by
      have h1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) hq_eq
      rw [phiMap_def, hc1] at h1
      have hlhs : (!₂[(q 0 + q 1 - m) / 2 ^ n, (q 0 - q 1) / 2 ^ n,
          1 - (m : ℝ) / 2 ^ n] : EuclideanSpace ℝ (Fin 3)) 1 = (q 0 - q 1) / 2 ^ n := rfl
      rw [hlhs] at h1
      have hpow : (0 : ℝ) < 2 ^ n := by positivity
      field_simp at h1
      linarith
    have hpar_add : ((octahedronWordInt w).1 + (octahedronWordInt w).2.1 + m) % 2 = 1 := by
      rcases n with _ | k
      · have hm1 : m = 1 := by omega
        subst hm1
        simp [octahedronWordInt]
      · have hp := octahedronWordInt_sum_parity w
        have hpow_even : ((2 ^ (k + 1) : ℤ)) % 2 = 0 := by
          rw [pow_succ']
          omega
        omega
    have hpar_sub : ((octahedronWordInt w).1 - (octahedronWordInt w).2.1 + m) % 2 = 1 := by
      omega
    set i : ℤ := ((octahedronWordInt w).1 + (octahedronWordInt w).2.1 + m + 1) / 2
    set j : ℤ := ((octahedronWordInt w).1 - (octahedronWordInt w).2.1 + m + 1) / 2
    have hi_eq : (octahedronWordInt w).1 + (octahedronWordInt w).2.1 + m = 2 * i - 1 := by omega
    have hj_eq : (octahedronWordInt w).1 - (octahedronWordInt w).2.1 + m = 2 * j - 1 := by omega
    have hq_vec : q = !₂[(i : ℝ) - 1 / 2, (j : ℝ) - 1 / 2] := by
      have hiR : ((octahedronWordInt w).1 : ℝ) + (octahedronWordInt w).2.1 + m =
          2 * (i : ℝ) - 1 := by exact_mod_cast hi_eq
      have hjR : ((octahedronWordInt w).1 : ℝ) - (octahedronWordInt w).2.1 + m =
          2 * (j : ℝ) - 1 := by exact_mod_cast hj_eq
      ext d
      fin_cases d <;> simp <;> linarith
    rw [hq_vec] at hq
    have hij_p := pPositions_of_midpoint_mem_pattern hq
    have hB := mem_board_iff.mp (pPositions_subset_board m m hij_p)
    have hcell := (mem_pPositions_iff hB).mp hij_p
    refine ⟨i, j, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hB.1, hB.2.1⟩, Finset.mem_Icc.mpr ⟨hB.2.2.1, hB.2.2.2⟩⟩, hcell⟩,
      hi_eq, hj_eq⟩
  refine Finset.card_bij
    (fun w _ ↦ (((octahedronWordInt w).1 + (octahedronWordInt w).2.1 + m + 1) / 2,
      ((octahedronWordInt w).1 - (octahedronWordInt w).2.1 + m + 1) / 2))
    ?_ ?_ ?_
  · intro w hw
    rcases hword_info w hw with ⟨i, j, hij, hi_eq, hj_eq⟩
    have hfst : ((octahedronWordInt w).1 + (octahedronWordInt w).2.1 + m + 1) / 2 = i := by omega
    have hsnd : ((octahedronWordInt w).1 - (octahedronWordInt w).2.1 + m + 1) / 2 = j := by omega
    rwa [hfst, hsnd]
  · intro w₁ hw₁ w₂ hw₂ heq
    rcases hword_info w₁ hw₁ with ⟨i₁, j₁, _, hi₁, hj₁⟩
    rcases hword_info w₂ hw₂ with ⟨i₂, j₂, _, hi₂, hj₂⟩
    rw [Finset.mem_filter] at hw₁ hw₂
    have hfst := congr_arg Prod.fst heq
    have hsnd := congr_arg Prod.snd heq
    dsimp only at hfst hsnd
    have hi_eq : i₁ = i₂ := by omega
    have hj_eq : j₁ = j₂ := by omega
    have hx_eq : (octahedronWordInt w₁).1 = (octahedronWordInt w₂).1 := by omega
    have hy_eq : (octahedronWordInt w₁).2.1 = (octahedronWordInt w₂).2.1 := by omega
    have hz_eq : (octahedronWordInt w₁).2.2 = (octahedronWordInt w₂).2.2 :=
      hw₁.2.trans hw₂.2.symm
    rcases octahedronWordCenter_eq_int w₁ with ⟨a0, a1, a2⟩
    rcases octahedronWordCenter_eq_int w₂ with ⟨b0, b1, b2⟩
    apply octahedronWordCenter_injective n
    ext d
    have hd3 : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> decide
    rcases hd3 with rfl | rfl | rfl
    · rw [a0, b0, hx_eq]
    · rw [a1, b1, hy_eq]
    · rw [a2, b2, hz_eq]
  · rintro ⟨i, j⟩ hij
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hij
    have hB : (i, j) ∈ board m m := mem_board_iff.mpr ⟨hij.1.1.1, hij.1.1.2, hij.1.2.1, hij.1.2.2⟩
    have hij_p : (i, j) ∈ pPositions m m := (mem_pPositions_iff hB).mpr hij.2
    let q : EuclideanSpace ℝ (Fin 2) := !₂[(i : ℝ) - 1 / 2, (j : ℝ) - 1 / 2]
    have hq_mem : q ∈ pattern m m :=
      mem_pattern_iff.mpr ⟨i, j, hij_p, 1 / 2, 1 / 2, by norm_num, by norm_num,
        by norm_num, by norm_num, rfl⟩
    have hp_mem : phiMap n m q ∈ sierpinskiOctahedron n := by
      have hsec : phiMap n m q ∈ sectionH n m := by
        rw [sectionH_eq_image_pattern hm0 hmn]
        exact ⟨q, hq_mem, rfl⟩
      exact hsec.1
    rw [sierpinskiOctahedron_eq_biUnion_octahedra, Set.mem_iUnion] at hp_mem
    rcases hp_mem with ⟨w, hw⟩
    rw [mem_octahedron_iff] at hw
    rcases octahedronWordCenter_eq_int w with ⟨c0, c1, c2⟩
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    have hp0 : phiMap n m q 0 = ((i + j - 1 - m : ℤ) : ℝ) / 2 ^ n := by
      rw [phiMap_def]
      have hq0 : q 0 = (i : ℝ) - 1 / 2 := rfl
      have hq1 : q 1 = (j : ℝ) - 1 / 2 := rfl
      have hphi0 : (!₂[(q 0 + q 1 - m) / 2 ^ n, (q 0 - q 1) / 2 ^ n,
          1 - (m : ℝ) / 2 ^ n] : EuclideanSpace ℝ (Fin 3)) 0 = (q 0 + q 1 - m) / 2 ^ n := rfl
      rw [hphi0, hq0, hq1]
      push_cast
      ring
    have hp1 : phiMap n m q 1 = ((i - j : ℤ) : ℝ) / 2 ^ n := by
      rw [phiMap_def]
      have hq0 : q 0 = (i : ℝ) - 1 / 2 := rfl
      have hq1 : q 1 = (j : ℝ) - 1 / 2 := rfl
      have hphi1 : (!₂[(q 0 + q 1 - m) / 2 ^ n, (q 0 - q 1) / 2 ^ n,
          1 - (m : ℝ) / 2 ^ n] : EuclideanSpace ℝ (Fin 3)) 1 = (q 0 - q 1) / 2 ^ n := rfl
      rw [hphi1, hq0, hq1]
      push_cast
      ring
    have hp2 : phiMap n m q 2 = (((2 ^ n : ℤ) - m : ℤ) : ℝ) / 2 ^ n := by
      rw [phiMap_def]
      have hphi2 : (!₂[(q 0 + q 1 - m) / 2 ^ n, (q 0 - q 1) / 2 ^ n,
          1 - (m : ℝ) / 2 ^ n] : EuclideanSpace ℝ (Fin 3)) 2 = 1 - (m : ℝ) / 2 ^ n := rfl
      rw [hphi2]
      push_cast
      field_simp
    rw [hp0, hp1, hp2, c0, c1, c2] at hw
    set d₀ : ℤ := i + j - 1 - m - (octahedronWordInt w).1
    set d₁ : ℤ := i - j - (octahedronWordInt w).2.1
    set d₂ : ℤ := (2 ^ n : ℤ) - m - (octahedronWordInt w).2.2
    have hl1R : |(d₀ : ℝ)| + |(d₁ : ℝ)| + |(d₂ : ℝ)| ≤ 1 := by
      have hmul : (|(d₀ : ℝ)| / 2 ^ n + |(d₁ : ℝ)| / 2 ^ n + |(d₂ : ℝ)| / 2 ^ n) * 2 ^ n ≤
          (1 / 2 ^ n) * 2 ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ hpow.le
        have hs0 : ((i + j - 1 - m : ℤ) : ℝ) / 2 ^ n - ((octahedronWordInt w).1 : ℝ) / 2 ^ n =
            (d₀ : ℝ) / 2 ^ n := by dsimp [d₀]; push_cast; ring
        have hs1 : ((i - j : ℤ) : ℝ) / 2 ^ n - ((octahedronWordInt w).2.1 : ℝ) / 2 ^ n =
            (d₁ : ℝ) / 2 ^ n := by dsimp [d₁]; push_cast; ring
        have hs2 : (((2 ^ n : ℤ) - m : ℤ) : ℝ) / 2 ^ n -
            ((octahedronWordInt w).2.2 : ℝ) / 2 ^ n = (d₂ : ℝ) / 2 ^ n := by
          dsimp [d₂]; push_cast; ring
        rw [hs0, hs1, hs2, abs_div, abs_div, abs_div, abs_of_pos hpow] at hw
        exact hw
      have hdiv : (|(d₀ : ℝ)| / 2 ^ n + |(d₁ : ℝ)| / 2 ^ n + |(d₂ : ℝ)| / 2 ^ n) * 2 ^ n =
          |(d₀ : ℝ)| + |(d₁ : ℝ)| + |(d₂ : ℝ)| := by field_simp
      rw [hdiv, one_div, inv_mul_cancel₀ hpow.ne'] at hmul
      exact hmul
    have hl1Z : |d₀| + |d₁| + |d₂| ≤ 1 := by exact_mod_cast hl1R
    have hsum_even : (d₀ + d₁ + d₂) % 2 = 0 := by
      have hd_sum : d₀ + d₁ + d₂ =
          (2 * i - 1 - 2 * m + (2 ^ n : ℤ)) -
            ((octahedronWordInt w).1 + (octahedronWordInt w).2.1 + (octahedronWordInt w).2.2) := by
        dsimp [d₀, d₁, d₂]
        ring
      rw [hd_sum]
      rcases n with _ | k
      · have hm1 : m = 1 := by omega
        subst hm1
        have hzero : octahedronWordInt w = (0, 0, 0) := rfl
        rw [hzero]
        simp only [Nat.cast_one, mul_one, pow_zero, add_zero, sub_zero]
        omega
      · have hp := octahedronWordInt_sum_parity w
        have hpow_even : ((2 ^ (k + 1) : ℤ)) % 2 = 0 := by
          rw [pow_succ']
          omega
        omega
    obtain ⟨hd0, hd1, hd2⟩ := eq_zero_of_l1_le_one_of_sum_even hl1Z hsum_even
    have hw_in : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by dsimp [d₂] at hd2; omega⟩
    refine ⟨w, hw_in, Prod.ext ?_ ?_⟩
    · dsimp [d₀, d₁] at hd0 hd1 ⊢
      omega
    · dsimp [d₀, d₁] at hd0 hd1 ⊢
      omega

private lemma card_word_slice_neg_eq_pCount {n k : ℕ} (hk0 : 0 < k) (hkn : k < 2 ^ n) :
    (Finset.univ.filter fun w : Fin n → Fin 6 ↦
      (octahedronWordInt w).2.2 = -((2 ^ n : ℤ) - k)).card = pCount k := by
  have hbij : (Finset.univ.filter fun w : Fin n → Fin 6 ↦
      (octahedronWordInt w).2.2 = -((2 ^ n : ℤ) - k)).card =
      (Finset.univ.filter fun w : Fin n → Fin 6 ↦
        (octahedronWordInt w).2.2 = (2 ^ n : ℤ) - k).card := by
    refine Finset.card_bij (fun w _ ↦ wordReflectZ w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [octahedronWordInt_wordReflectZ, hw.2, neg_neg]
    · intro w₁ _ w₂ _ heq
      exact wordReflectZ_involutive.injective heq
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨wordReflectZ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        wordReflectZ_involutive w⟩
      rw [octahedronWordInt_wordReflectZ, hw.2]
  rw [hbij, card_word_slice_eq_pCount hk0 hkn.le]

/-- **Octahedron-Center Sum Identity.** Counting the `6 ^ n` constituent regular octahedra of
`S_n` by horizontal level gives
`pCount (2 ^ n) + 2 * ∑ m ∈ Finset.Icc 1 (2 ^ n - 1), pCount m = 6 ^ n`. -/
theorem pCount_two_pow_add_two_mul_sum_eq_six_pow (n : ℕ) :
    pCount (2 ^ n) + 2 * ∑ m ∈ Finset.Icc 1 (2 ^ n - 1), pCount m = 6 ^ n := by
  let N : ℕ := 2 ^ n
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hNZ : (N : ℤ) = (2 ^ n : ℤ) := by simp [N]
  have hfib : (Finset.univ : Finset (Fin n → Fin 6)).card =
      ∑ z ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1),
        (Finset.univ.filter fun w : Fin n → Fin 6 ↦ (octahedronWordInt w).2.2 = z).card := by
    refine Finset.card_eq_sum_card_fiberwise fun w _ ↦ Finset.mem_Icc.mpr ?_
    rw [hNZ]
    exact octahedronWordInt_snd_snd_bounds w
  have hcard : (Finset.univ : Finset (Fin n → Fin 6)).card = 6 ^ n := by simp
  have hsplit_z : Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1) =
      Finset.Icc (-((N : ℤ) - 1)) (-1) ∪ Finset.Icc 0 ((N : ℤ) - 1) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj_z : Disjoint (Finset.Icc (-((N : ℤ) - 1)) (-1))
      (Finset.Icc 0 ((N : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_Icc] at hz1 hz2
    omega
  rw [hcard, hsplit_z, Finset.sum_union hdisj_z] at hfib
  have hupper : ∑ z ∈ Finset.Icc 0 ((N : ℤ) - 1),
      (Finset.univ.filter fun w : Fin n → Fin 6 ↦ (octahedronWordInt w).2.2 = z).card =
      ∑ m ∈ Finset.Icc 1 N, pCount m := by
    refine Finset.sum_bij (fun z _ ↦ ((N : ℤ) - z).toNat) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_Icc] at hz ⊢
      omega
    · intro z₁ hz₁ z₂ hz₂ heq
      rw [Finset.mem_Icc] at hz₁ hz₂
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨(N : ℤ) - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro z hz
      rw [Finset.mem_Icc] at hz
      set m : ℕ := ((N : ℤ) - z).toNat
      have hm0 : 0 < m := by omega
      have hmn : m ≤ 2 ^ n := by dsimp [N] at *; omega
      have hz_eq : z = (2 ^ n : ℤ) - m := by rw [← hNZ]; omega
      rw [hz_eq, card_word_slice_eq_pCount hm0 hmn]
  have hlower : ∑ z ∈ Finset.Icc (-((N : ℤ) - 1)) (-1),
      (Finset.univ.filter fun w : Fin n → Fin 6 ↦ (octahedronWordInt w).2.2 = z).card =
      ∑ k ∈ Finset.Icc 1 (N - 1), pCount k := by
    refine Finset.sum_bij (fun z _ ↦ ((N : ℤ) + z).toNat) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_Icc] at hz ⊢
      omega
    · intro z₁ hz₁ z₂ hz₂ heq
      rw [Finset.mem_Icc] at hz₁ hz₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨(k : ℤ) - N, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro z hz
      rw [Finset.mem_Icc] at hz
      set k : ℕ := ((N : ℤ) + z).toNat
      have hk0 : 0 < k := by omega
      have hkn : k < 2 ^ n := by dsimp [N] at *; omega
      have hz_eq : z = -((2 ^ n : ℤ) - k) := by rw [← hNZ]; omega
      rw [hz_eq, card_word_slice_neg_eq_pCount hk0 hkn]
  have hsplit_m : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_m : N ∉ Finset.Icc 1 (N - 1) := by
    simp only [Finset.mem_Icc, not_and]
    omega
  rw [hupper, hlower, hsplit_m, Finset.sum_insert hnot_m] at hfib
  dsimp [N] at hfib
  omega

/-- **Total P-Position Sum via Sierpinski Octahedron Cross-Sections.** Combining
`pCount_two_pow_add_two_mul_sum_eq_six_pow` with `pCount_pow_two` gives
`∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m = (4 ^ n + 6 ^ n) / 2` for all `n : ℕ`. -/
theorem sum_pCount_alt (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m = (4 ^ n + 6 ^ n) / 2 := by
  have hpow := pCount_pow_two n
  have hsix := pCount_two_pow_add_two_mul_sum_eq_six_pow n
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hsplit : Finset.Icc 1 (2 ^ n) = insert (2 ^ n) (Finset.Icc 1 (2 ^ n - 1)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (2 ^ n : ℕ) ∉ Finset.Icc 1 (2 ^ n - 1) := by
    simp only [Finset.mem_Icc, not_and]
    omega
  rw [hsplit, Finset.sum_insert hnot]
  omega

end AlternativeTotalSum

/-! ### 2. Half-Integer Horizontal Sections -/

section HalfIntegerSections

private noncomputable def halfSectionZ (n : ℕ) (m : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  sierpinskiOctahedron n ∩ {p | p 2 = 1 - ((m : ℝ) + 1 / 2) / 2 ^ n}

private lemma halfSectionZ_subset_succ :
    ∀ (n : ℕ) (m : ℤ), halfSectionZ n m ⊆ sierpinskiOctahedron (n + 1)
  | 0, m => by
    intro p hp
    rcases hp with ⟨hpS, hz⟩
    rw [sierpinskiOctahedron_zero, mem_octahedron_iff] at hpS
    simp only [PiLp.zero_apply, sub_zero] at hpS
    dsimp only [Set.mem_ofPred_eq] at hz
    simp only [pow_zero, div_one] at hz
    have habs_z : (1 / 2 : ℝ) ≤ |p 2| := by
      rcases le_or_gt m 0 with hm | hm
      · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm
        have hpos : (1 / 2 : ℝ) ≤ p 2 := by linarith
        exact hpos.trans (le_abs_self (p 2))
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hneg : p 2 ≤ -(1 / 2 : ℝ) := by linarith
        have hpos : (1 / 2 : ℝ) ≤ -p 2 := by linarith
        exact hpos.trans (neg_le_abs (p 2))
    have htri : |p 0| + |p 1| ≤ |p 2| := by linarith
    have hnot_open : p ∉ ⋃ ε : Bool × Bool × Bool, openFaceTetrahedron 0 1 ε := by
      rw [Set.mem_iUnion]
      rintro ⟨ε, hε⟩
      simp only [openFaceTetrahedron_def, PiLp.zero_apply, sub_zero, Set.mem_ofPred_eq] at hε
      linarith [hε.2.2.2.2.2.2]
    have hp_oct : p ∈ octahedron 0 1 := by
      rw [mem_octahedron_iff]
      simpa only [PiLp.zero_apply, sub_zero] using hpS
    have hop : p ∈ octahedronOp 0 1 := ⟨hp_oct, hnot_open⟩
    rw [octahedronOp_eq_iUnion (by norm_num : (0 : ℝ) ≤ 1)] at hop
    rw [sierpinskiOctahedron_succ, sierpinskiOctahedron_zero]
    rw [Set.mem_iUnion] at hop ⊢
    rcases hop with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [image_octahedron_sierpinskiOctahedronIFS]
    simpa only [zero_add, one_div] using hk
  | n + 1, m => by
    intro p hp
    rcases hp with ⟨hpS, hz⟩
    dsimp only [Set.mem_ofPred_eq] at hz
    rw [sierpinskiOctahedron_succ, Set.mem_iUnion] at hpS
    rcases hpS with ⟨k, q, hq, rfl⟩
    have hz_ifs : (q 2 + octVertex k 2) / 2 = 1 - ((m : ℝ) + 1 / 2) / 2 ^ (n + 1) := by
      simp only [sierpinskiOctahedronIFS_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul] at hz
      linarith
    have hq_succ : q ∈ sierpinskiOctahedron (n + 1) := by
      have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> decide
      rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl
      · have hq2 : q 2 = 1 - (((m - 2 ^ n : ℤ) : ℝ) + 1 / 2) / 2 ^ n := by
          rw [show octVertex 0 2 = 0 from rfl, pow_succ] at hz_ifs
          push_cast
          field_simp at hz_ifs ⊢
          linarith
        exact halfSectionZ_subset_succ n (m - 2 ^ n) ⟨hq, hq2⟩
      · have hq2 : q 2 = 1 - (((m - 2 ^ n : ℤ) : ℝ) + 1 / 2) / 2 ^ n := by
          rw [show octVertex 1 2 = 0 from rfl, pow_succ] at hz_ifs
          push_cast
          field_simp at hz_ifs ⊢
          linarith
        exact halfSectionZ_subset_succ n (m - 2 ^ n) ⟨hq, hq2⟩
      · have hq2 : q 2 = 1 - (((m - 2 ^ n : ℤ) : ℝ) + 1 / 2) / 2 ^ n := by
          rw [show octVertex 2 2 = 0 from rfl, pow_succ] at hz_ifs
          push_cast
          field_simp at hz_ifs ⊢
          linarith
        exact halfSectionZ_subset_succ n (m - 2 ^ n) ⟨hq, hq2⟩
      · have hq2 : q 2 = 1 - (((m - 2 ^ n : ℤ) : ℝ) + 1 / 2) / 2 ^ n := by
          rw [show octVertex 3 2 = 0 from rfl, pow_succ] at hz_ifs
          push_cast
          field_simp at hz_ifs ⊢
          linarith
        exact halfSectionZ_subset_succ n (m - 2 ^ n) ⟨hq, hq2⟩
      · have hq2 : q 2 = 1 - ((m : ℝ) + 1 / 2) / 2 ^ n := by
          rw [show octVertex 4 2 = 1 from rfl, pow_succ] at hz_ifs
          field_simp at hz_ifs ⊢
          linarith
        exact halfSectionZ_subset_succ n m ⟨hq, hq2⟩
      · have hq2 : q 2 = 1 - (((m - 2 * 2 ^ n : ℤ) : ℝ) + 1 / 2) / 2 ^ n := by
          rw [show octVertex 5 2 = -1 from rfl, pow_succ] at hz_ifs
          push_cast
          field_simp at hz_ifs ⊢
          linarith
        exact halfSectionZ_subset_succ n (m - 2 * 2 ^ n) ⟨hq, hq2⟩
    rw [sierpinskiOctahedron_succ, Set.mem_iUnion]
    exact ⟨k, q, hq_succ, rfl⟩

/-- **Half-Integer Section Identity.** For all `n m : ℕ`, intersecting `S_n` with the half-integer
plane `z = 1 - (m + 1 / 2) / 2 ^ n` gives the `(2 * m + 1)`-th horizontal section of `S_{n + 1}`:
`sectionReal n (m + 1 / 2) = sectionH (n + 1) (2 * m + 1)`. -/
theorem sectionReal_half_eq_sectionH_succ (n m : ℕ) :
    sectionReal n ((m : ℝ) + 1 / 2) = sectionH (n + 1) (2 * m + 1) := by
  have hz_eq : (1 - ((m : ℝ) + 1 / 2) / 2 ^ n) =
      1 - ((2 * m + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := by
    rw [pow_succ]
    push_cast
    field_simp
  ext p
  rw [sectionReal_def, sectionH_def, Set.mem_inter_iff, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hz_eq]
  constructor
  · rintro ⟨hpS, hpz⟩
    exact ⟨halfSectionZ_subset_succ n m ⟨hpS, hpz⟩, hpz⟩
  · rintro ⟨hpS1, hpz⟩
    exact ⟨sierpinskiOctahedron_antitone (Nat.le_succ n) hpS1, hpz⟩

/-- **Half-Integer Section Congruence.** Whenever `2 * m + 1 ≤ 2 ^ n`, the half-integer section
`sectionReal n (m + 1 / 2)` is congruent to `scaleSet (1 / 2) (sectionH n (2 * m + 1))`. -/
theorem sectionH_half_areCongruent_half {n m : ℕ} (hm : 2 * m + 1 ≤ 2 ^ n) :
    Set.AreCongruent (sectionReal n ((m : ℝ) + 1 / 2))
      (scaleSet (1 / 2 : ℝ) (sectionH n (2 * m + 1))) := by
  have hm0 : 0 < 2 * m + 1 := by positivity
  have hm1 : 2 * m + 1 ≤ 2 ^ (n + 1) :=
    hm.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
  rw [sectionReal_half_eq_sectionH_succ, sectionH_eq_image_pattern hm0 hm1,
    sectionH_eq_image_pattern hm0 hm]
  let f := phiMap (n + 1) (2 * m + 1)
  let g := fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • phiMap n (2 * m + 1) q
  have hg_inj : Injective g := by
    intro q₁ q₂ h
    exact phiMap_injective n (2 * m + 1) (smul_right_injective _ (by norm_num) h)
  have himg : scaleSet (1 / 2 : ℝ) (phiMap n (2 * m + 1) '' pattern (2 * m + 1) (2 * m + 1)) =
      g '' pattern (2 * m + 1) (2 * m + 1) := by
    rw [scaleSet_def, Set.image_image]
  rw [himg]
  let e₁ := (Equiv.Set.image f (pattern (2 * m + 1) (2 * m + 1))
    (phiMap_injective (n + 1) (2 * m + 1))).symm
  let e₂ := Equiv.Set.image g (pattern (2 * m + 1) (2 * m + 1)) hg_inj
  refine ⟨e₁.trans e₂, fun x y ↦ ?_⟩
  rcases x with ⟨_, q₁, hq₁, rfl⟩
  rcases y with ⟨_, q₂, hq₂, rfl⟩
  have he₁ : e₁ ⟨f q₁, ⟨q₁, hq₁, rfl⟩⟩ = ⟨q₁, hq₁⟩ :=
    Equiv.symm_apply_apply (Equiv.Set.image f _ _) ⟨q₁, hq₁⟩
  have he₂ : e₁ ⟨f q₂, ⟨q₂, hq₂, rfl⟩⟩ = ⟨q₂, hq₂⟩ :=
    Equiv.symm_apply_apply (Equiv.Set.image f _ _) ⟨q₂, hq₂⟩
  change edist (f q₁) (f q₂) =
    edist ((e₂ (e₁ ⟨f q₁, ⟨q₁, hq₁, rfl⟩⟩) : EuclideanSpace ℝ (Fin 3)))
      ((e₂ (e₁ ⟨f q₂, ⟨q₂, hq₂, rfl⟩⟩) : EuclideanSpace ℝ (Fin 3)))
  rw [he₁, he₂]
  change edist (phiMap (n + 1) (2 * m + 1) q₁) (phiMap (n + 1) (2 * m + 1) q₂) =
    edist ((1 / 2 : ℝ) • phiMap n (2 * m + 1) q₁) ((1 / 2 : ℝ) • phiMap n (2 * m + 1) q₂)
  rw [edist_dist, edist_dist, dist_phiMap, dist_eq_norm ((1 / 2 : ℝ) • _) ((1 / 2 : ℝ) • _),
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← dist_eq_norm, dist_phiMap, pow_succ]
  congr 1
  ring

private lemma dist_vec2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma dist_vec3 (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- **Counterexample for Unrestricted Half-Integer Sections.** When `n = 1` and `m = 1`
(`0 < m < 2 ^ 1`, so `2 * m + 1 = 3 > 2 ^ 1`), `sectionReal 1 (1 + 1 / 2)` contains
`!₂[3 / 4, 0, 1 / 4]` and `!₂[-3 / 4, 0, 1 / 4]` at distance `3 / 2`, whereas
`scaleSet (1 / 2) (sectionH 1 3)` has diameter at most `1 / 2`, so the two sets are not
congruent. -/
theorem sectionH_half_not_areCongruent_half_one_one :
    ¬ Set.AreCongruent (sectionReal 1 ((1 : ℝ) + 1 / 2))
      (scaleSet (1 / 2 : ℝ) (sectionH 1 (2 * 1 + 1))) := by
  intro hcong
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[3 / 4, 0, 1 / 4]
  let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[-3 / 4, 0, 1 / 4]
  have hp₁ : p₁ ∈ sectionReal 1 ((1 : ℝ) + 1 / 2) := by
    refine ⟨?_, by norm_num [p₁]⟩
    rw [sierpinskiOctahedron_succ, sierpinskiOctahedron_zero, Set.mem_iUnion]
    refine ⟨0, ?_⟩
    rw [image_octahedron_sierpinskiOctahedronIFS, mem_octahedron_iff]
    simp only [p₁, zero_add, PiLp.smul_apply, octVertex_zero, smul_eq_mul]
    norm_num
  have hp₂ : p₂ ∈ sectionReal 1 ((1 : ℝ) + 1 / 2) := by
    refine ⟨?_, by norm_num [p₂]⟩
    rw [sierpinskiOctahedron_succ, sierpinskiOctahedron_zero, Set.mem_iUnion]
    refine ⟨1, ?_⟩
    rw [image_octahedron_sierpinskiOctahedronIFS, mem_octahedron_iff]
    simp only [p₂, zero_add, PiLp.smul_apply, octVertex_one, smul_eq_mul]
    norm_num
  obtain ⟨e, he⟩ := hcong
  have hd := he.dist_eq ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
  have hd_left : dist p₁ p₂ = 3 / 2 := by
    rw [dist_vec3]
    have h0a : p₁ 0 = 3 / 4 := rfl
    have h0b : p₂ 0 = -3 / 4 := rfl
    have h1a : p₁ 1 = 0 := rfl
    have h1b : p₂ 1 = 0 := rfl
    have h2a : p₁ 2 = 1 / 4 := rfl
    have h2b : p₂ 2 = 1 / 4 := rfl
    rw [h0a, h0b, h1a, h1b, h2a, h2b]
    have hsq : (3 / 4 - (-3 / 4) : ℝ) ^ 2 + (0 - 0) ^ 2 + (1 / 4 - 1 / 4) ^ 2 =
        (3 / 2 : ℝ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by norm_num)]
  set x₁ := (e ⟨p₁, hp₁⟩ : EuclideanSpace ℝ (Fin 3))
  set x₂ := (e ⟨p₂, hp₂⟩ : EuclideanSpace ℝ (Fin 3))
  have hx₁ : x₁ ∈ scaleSet (1 / 2 : ℝ) (sectionH 1 (2 * 1 + 1)) := (e ⟨p₁, hp₁⟩).2
  have hx₂ : x₂ ∈ scaleSet (1 / 2 : ℝ) (sectionH 1 (2 * 1 + 1)) := (e ⟨p₂, hp₂⟩).2
  rcases mem_scaleSet_iff.mp hx₁ with ⟨y₁, hy₁, hxy₁⟩
  rcases mem_scaleSet_iff.mp hx₂ with ⟨y₂, hy₂, hxy₂⟩
  have hrz_bound : ∀ y ∈ sectionH 1 3, ∃ q ∈ pattern 1 1, reflectZ y = phiMap 1 1 q := by
    intro y hy
    have hry : reflectZ y ∈ sectionH 1 1 := by
      refine ⟨reflectZ_image_sierpinskiOctahedron 1 ▸ ⟨y, hy.1, rfl⟩, ?_⟩
      dsimp only [Set.mem_ofPred_eq]
      have h2 : y 2 = 1 - ((3 : ℕ) : ℝ) / 2 ^ 1 := hy.2
      have hrz2 : reflectZ y 2 = -y 2 := rfl
      rw [hrz2, h2]
      norm_num
    rw [sectionH_eq_image_pattern (by norm_num) (by norm_num)] at hry
    rcases hry with ⟨q, hq, hq_eq⟩
    exact ⟨q, hq, hq_eq.symm⟩
  rcases hrz_bound y₁ hy₁ with ⟨q₁, hq₁, hrq₁⟩
  rcases hrz_bound y₂ hy₂ with ⟨q₂, hq₂, hrq₂⟩
  have hbox : pattern 1 1 =
      {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 0 ∧ q 0 ≤ 1 ∧ 0 ≤ q 1 ∧ q 1 ≤ 1} := by
    simpa using pattern_pow_two_eq_box 0
  rw [hbox] at hq₁ hq₂
  simp only [Set.mem_ofPred_eq] at hq₁ hq₂
  have hq_dist : dist q₁ q₂ ≤ Real.sqrt 2 := by
    rw [dist_vec2]
    have hsq : (q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 ≤ 2 := by
      nlinarith [hq₁.1, hq₁.2.1, hq₁.2.2.1, hq₁.2.2.2, hq₂.1, hq₂.2.1, hq₂.2.2.1, hq₂.2.2.2]
    exact Real.sqrt_le_sqrt hsq
  have hy_dist : dist y₁ y₂ ≤ 1 := by
    have hdist_rz : dist y₁ y₂ = dist (reflectZ y₁) (reflectZ y₂) := by
      rw [dist_vec3, dist_vec3]
      have ha : reflectZ y₁ 0 = y₁ 0 := rfl
      have hb : reflectZ y₂ 0 = y₂ 0 := rfl
      have hc : reflectZ y₁ 1 = y₁ 1 := rfl
      have hd' : reflectZ y₂ 1 = y₂ 1 := rfl
      have he' : reflectZ y₁ 2 = -y₁ 2 := rfl
      have hf : reflectZ y₂ 2 = -y₂ 2 := rfl
      rw [ha, hb, hc, hd', he', hf]
      congr 1
      ring
    rw [hdist_rz, hrq₁, hrq₂, dist_phiMap]
    have hmul : Real.sqrt 2 / (2 : ℝ) ^ 1 * dist q₁ q₂ ≤ Real.sqrt 2 / 2 * Real.sqrt 2 := by
      gcongr
      norm_num
    have htwo : Real.sqrt 2 / 2 * Real.sqrt 2 = 1 := by
      calc Real.sqrt 2 / 2 * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
        _ = 2 / 2 := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = 1 := by norm_num
    linarith
  have hx_dist : dist ((1 / 2 : ℝ) • y₁) ((1 / 2 : ℝ) • y₂) ≤ 1 / 2 := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← dist_eq_norm]
    linarith
  change dist p₁ p₂ = dist x₁ x₂ at hd
  rw [← hxy₁, ← hxy₂] at hd
  linarith

end HalfIntegerSections

/-! ### 3. Sierpinski Octahedron Fractal Limit and Theorem 5.3 -/

section FractalLimit

/-- Each map `sierpinskiOctahedronIFS k` (`k : Fin 6`) is a contracting similarity with contraction
ratio `1 / 2`. -/
theorem isContractingSimilarity_sierpinskiOctahedronIFS (k : Fin 6) :
    Dynamics.IsContractingSimilarity (1 / 2) (sierpinskiOctahedronIFS k) := by
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [sierpinskiOctahedronIFS_apply]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsub : x + octVertex k - (y + octVertex k) = x - y := by abel
  rw [hsub]

/-- `sierpinskiOctahedronIFS` is a hyperbolic IFS with contraction factor `1 / 2`. -/
theorem isHyperbolicIFSWith_sierpinskiOctahedronIFS :
    Dynamics.IsHyperbolicIFSWith (1 / 2) sierpinskiOctahedronIFS :=
  Dynamics.isHyperbolicIFSWith_of_dist_le (by norm_num) (by norm_num) fun k x y ↦
    ((isContractingSimilarity_sierpinskiOctahedronIFS k).dist_eq x y).le

/-- `sierpinskiOctahedronIFS` is a hyperbolic iterated function system. -/
theorem isHyperbolicIFS_sierpinskiOctahedronIFS :
    Dynamics.IsHyperbolicIFS sierpinskiOctahedronIFS :=
  isHyperbolicIFSWith_sierpinskiOctahedronIFS.isHyperbolicIFS

/-- The unit regular octahedron `octahedron 0 1` packaged as a `NonemptyCompacts` element. -/
noncomputable def octahedronZeroOne : NonemptyCompacts (EuclideanSpace ℝ (Fin 3)) :=
  ⟨⟨octahedron 0 1, octahedron_isCompact 0 1⟩, ⟨0, by simp⟩⟩

/-- Definitional unfolding of `octahedronZeroOne`. -/
lemma octahedronZeroOne_coe :
    (octahedronZeroOne : Set (EuclideanSpace ℝ (Fin 3))) = octahedron 0 1 := rfl

/-- The fractal limit `S_∞` of the Sierpinski octahedra, defined as the unique nonempty compact
Hutchinson–Barnsley attractor of `sierpinskiOctahedronIFS`. -/
noncomputable def sierpinskiOctahedronLimit : NonemptyCompacts (EuclideanSpace ℝ (Fin 3)) :=
  isHyperbolicIFS_sierpinskiOctahedronIFS.attractor

/-- Definitional unfolding of `sierpinskiOctahedronLimit`. -/
lemma sierpinskiOctahedronLimit_def :
    sierpinskiOctahedronLimit = isHyperbolicIFS_sierpinskiOctahedronIFS.attractor := rfl

private lemma coe_iterate_hutchinsonOp_octahedronZeroOne (n : ℕ) :
    ((Dynamics.hutchinsonOp sierpinskiOctahedronIFS
        isHyperbolicIFS_sierpinskiOctahedronIFS.continuous)^[n] octahedronZeroOne :
      Set (EuclideanSpace ℝ (Fin 3))) = sierpinskiOctahedron n := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, octahedronZeroOne_coe, sierpinskiOctahedron_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Dynamics.coe_hutchinsonOp_eq_setHutchinsonOp, ih,
      sierpinskiOctahedron_succ, Dynamics.setHutchinsonOp_apply]

/-- The finite-order Sierpinski octahedra converge in the Hausdorff metric to
`sierpinskiOctahedronLimit`. -/
theorem tendsto_sierpinskiOctahedron :
    Tendsto
      (fun n ↦ (Dynamics.hutchinsonOp sierpinskiOctahedronIFS
        isHyperbolicIFS_sierpinskiOctahedronIFS.continuous)^[n] octahedronZeroOne)
      atTop (𝓝 sierpinskiOctahedronLimit) :=
  Dynamics.tendsto_iterate_hutchinsonOp isHyperbolicIFS_sierpinskiOctahedronIFS octahedronZeroOne

/-- The fractal Sierpinski octahedron `S_∞` equals the nested intersection `⋂ n, S_n`. -/
theorem coe_sierpinskiOctahedronLimit_eq_iInter :
    (sierpinskiOctahedronLimit : Set (EuclideanSpace ℝ (Fin 3))) =
      ⋂ n : ℕ, sierpinskiOctahedron n := by
  have hsub_n : ∀ n : ℕ,
      (sierpinskiOctahedronLimit : Set (EuclideanSpace ℝ (Fin 3))) ⊆ sierpinskiOctahedron n := by
    intro n
    induction n with
    | zero =>
      rw [sierpinskiOctahedron_zero, sierpinskiOctahedronLimit_def]
      refine Dynamics.attractor_subset_of_mapsTo isHyperbolicIFS_sierpinskiOctahedronIFS
        (octahedron_isCompact 0 1).isClosed ⟨0, by simp⟩ fun k p hp ↦ ?_
      apply sierpinskiOctahedron_subset_octahedron_zero_one 1
      rw [sierpinskiOctahedron_succ, sierpinskiOctahedron_zero, Set.mem_iUnion]
      exact ⟨k, p, hp, rfl⟩
    | succ n ih =>
      rw [sierpinskiOctahedronLimit_def] at ih ⊢
      rw [← Dynamics.iUnion_image_attractor isHyperbolicIFS_sierpinskiOctahedronIFS,
        sierpinskiOctahedron_succ]
      exact Set.iUnion_mono fun k ↦ Set.image_mono ih
  refine Subset.antisymm (Set.subset_iInter hsub_n) fun p hp ↦ ?_
  rw [Set.mem_iInter] at hp
  rw [Metric.mem_iff_infEDist_zero_of_closed sierpinskiOctahedronLimit.isCompact.isClosed]
  have htend0 : Tendsto
      (fun n ↦ edist
        ((Dynamics.hutchinsonOp sierpinskiOctahedronIFS
          isHyperbolicIFS_sierpinskiOctahedronIFS.continuous)^[n] octahedronZeroOne)
        sierpinskiOctahedronLimit)
      atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
      (EMetric.tendsto_nhds.mp tendsto_sierpinskiOctahedron ε hε).mono fun _ hn ↦ hn.le
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 fun n ↦ ?_) zero_le
  rw [NonemptyCompacts.edist_eq]
  refine Metric.infEDist_le_hausdorffEDist_of_mem ?_
  rw [coe_iterate_hutchinsonOp_octahedronZeroOne]
  exact hp n

/-- The horizontal cross-section `H_r := S_∞ ∩ {z = 1 - r}` of the fractal Sierpinski octahedron
`S_∞`. -/
noncomputable def limitSection (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (sierpinskiOctahedronLimit : Set (EuclideanSpace ℝ (Fin 3))) ∩ {p | p 2 = 1 - r}

/-- Definitional unfolding of `limitSection`. -/
lemma limitSection_def (r : ℝ) :
    limitSection r =
      (sierpinskiOctahedronLimit : Set (EuclideanSpace ℝ (Fin 3))) ∩ {p | p 2 = 1 - r} := rfl

private lemma top_mem_sierpinskiOctahedron (n : ℕ) :
    (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ sierpinskiOctahedron n := by
  induction n with
  | zero =>
    rw [sierpinskiOctahedron_zero, mem_octahedron_iff]
    norm_num
  | succ n ih =>
    rw [sierpinskiOctahedron_succ, Set.mem_iUnion]
    refine ⟨4, !₂[0, 0, 1], ih, ?_⟩
    ext d
    fin_cases d <;> simp [sierpinskiOctahedronIFS_apply, octVertex_four]; ring

private lemma phiMap_succ_two_mul (n m : ℕ) (q : EuclideanSpace ℝ (Fin 2)) :
    phiMap (n + 1) (2 * m) ((2 : ℝ) • q) = phiMap n m q := by
  ext d
  fin_cases d
  · simp [phiMap_def, pow_succ]; field_simp
  · simp [phiMap_def, pow_succ]; field_simp
  · simp [phiMap_def, pow_succ]; field_simp

private lemma sectionH_eq_sectionH_succ_two_mul {n m : ℕ} (hmn : m ≤ 2 ^ n) :
    sectionH n m = sectionH (n + 1) (2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · ext p
    rw [sectionH_def, sectionH_def, Set.mem_inter_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
    constructor
    · rintro ⟨hpS, hz⟩
      have hp_top : p = !₂[0, 0, 1] := by
        have hp_oct := mem_octahedron_iff.mp (sierpinskiOctahedron_subset_octahedron_zero_one n hpS)
        simp only [PiLp.zero_apply, sub_zero, hz, abs_one] at hp_oct
        have h0 : p 0 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p 1)])
        have h1 : p 1 = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (p 0)])
        ext d
        fin_cases d <;> simp [h0, h1, hz]
      subst hp_top
      exact ⟨top_mem_sierpinskiOctahedron (n + 1), rfl⟩
    · rintro ⟨hpS, hz⟩
      exact ⟨sierpinskiOctahedron_antitone (Nat.le_succ n) hpS, hz⟩
  · have hm1 : 2 * m ≤ 2 ^ (n + 1) := by
      rw [pow_succ']
      omega
    rw [sectionH_eq_image_pattern hm0 hmn, sectionH_eq_image_pattern (by omega) hm1,
      pattern_two_mul m]
    ext p
    simp only [Set.mem_image, mem_scaleSet_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(2 : ℝ) • q, ⟨q, hq, rfl⟩, phiMap_succ_two_mul n m q⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, (phiMap_succ_two_mul n m q).symm⟩

private lemma sectionH_eq_sectionH_add (n m d : ℕ) (hmn : m ≤ 2 ^ n) :
    sectionH n m = sectionH (n + d) (2 ^ d * m) := by
  induction d generalizing n m with
  | zero => simp
  | succ d ih =>
    have hpow_le : 2 ^ d * m ≤ 2 ^ (n + d) := by
      rw [pow_add, mul_comm (2 ^ n) (2 ^ d)]
      exact Nat.mul_le_mul_left (2 ^ d) hmn
    calc sectionH n m
        = sectionH (n + d) (2 ^ d * m) := ih n m hmn
      _ = sectionH (n + d + 1) (2 * (2 ^ d * m)) := sectionH_eq_sectionH_succ_two_mul hpow_le
      _ = sectionH (n + (d + 1)) (2 ^ (d + 1) * m) := by
          rw [pow_succ', mul_assoc, add_assoc]

/-- **Finite-to-Limit Cross-Section Equality.** For `m ≤ 2 ^ n`, the `m`-th horizontal
cross-section `sectionH n m` of `S_n` equals the cross-section `limitSection (m / 2 ^ n)` of
the fractal limit `S_∞`: `H_{n, m} = H_{m / 2^n}`. -/
theorem sectionH_eq_limitSection {n m : ℕ} (hmn : m ≤ 2 ^ n) :
    sectionH n m = limitSection ((m : ℝ) / 2 ^ n) := by
  ext p
  rw [limitSection_def, coe_sierpinskiOctahedronLimit_eq_iInter, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hp
    refine ⟨fun k ↦ ?_, hp.2⟩
    rcases le_or_gt k n with hkn | hnk
    · exact sierpinskiOctahedron_antitone hkn hp.1
    · have hk_eq : k = n + (k - n) := by omega
      have hp' : p ∈ sectionH (n + (k - n)) (2 ^ (k - n) * m) :=
        (sectionH_eq_sectionH_add n m (k - n) hmn) ▸ hp
      rw [← hk_eq] at hp'
      exact hp'.1
  · rintro ⟨hp_all, hpz⟩
    exact ⟨hp_all n, hpz⟩

/-- **Fractal Self-Similarity of P-Position Patterns.** For every positive integer `m`, the
chocolate game pattern `pattern m m` is geometrically similar to the horizontal cross-section
`limitSection (m / 2 ^ m)` of the fractal Sierpinski octahedron `S_∞`. -/
theorem pattern_areSimilar_limitSection {m : ℕ} (hm0 : 0 < m) :
    Set.AreSimilar (pattern m m) (limitSection ((m : ℝ) / 2 ^ m)) := by
  have hlt : m < 2 ^ m := Nat.lt_two_pow_self
  rw [← sectionH_eq_limitSection hlt.le]
  exact pattern_areSimilar_sectionH hm0 hlt.le

end FractalLimit

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness verifying `pCount_two_pow_add_two_mul_sum_eq_six_pow` and
`sum_pCount_alt` at `n = 2`, the half-integer congruence `sectionH_half_areCongruent_half` at
`n = 2, m = 1`, `sectionH_eq_limitSection` at `(n, m) = (2, 3)`, and
`pattern_areSimilar_limitSection` at `m = 3`. -/
theorem sierpinskiFractal_nonvacuity_witness :
    (pCount (2 ^ 2) + 2 * ∑ m ∈ Finset.Icc 1 (2 ^ 2 - 1), pCount m = 6 ^ 2) ∧
      (∑ m ∈ Finset.Icc 1 (2 ^ 2), pCount m = (4 ^ 2 + 6 ^ 2) / 2) ∧
      (sectionReal 2 ((1 : ℝ) + 1 / 2) = sectionH 3 3) ∧
      Set.AreCongruent (sectionReal 2 ((1 : ℝ) + 1 / 2))
        (scaleSet (1 / 2 : ℝ) (sectionH 2 3)) ∧
      (sectionH 2 3 = limitSection ((3 : ℝ) / 2 ^ 2)) ∧
      Set.AreSimilar (pattern 3 3) (limitSection ((3 : ℝ) / 2 ^ 3)) :=
  ⟨pCount_two_pow_add_two_mul_sum_eq_six_pow 2, sum_pCount_alt 2,
    by simpa using sectionReal_half_eq_sectionH_succ 2 1,
    by simpa using sectionH_half_areCongruent_half (n := 2) (m := 1) (by decide),
    sectionH_eq_limitSection (n := 2) (m := 3) (by decide),
    pattern_areSimilar_limitSection (by decide)⟩

end Witness

end Papers.arxiv_2602_20182
