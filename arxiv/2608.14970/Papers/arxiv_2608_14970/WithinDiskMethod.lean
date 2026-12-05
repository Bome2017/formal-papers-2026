module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Churchill, Dakota Williams, "A
   Discretization of Bertrand's Paradox", arXiv:2608.14970v1, https://arxiv.org/abs/2608.14970v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14970.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Discretization of the Within-Disk Method

Formalization of Section 4 ("Discretization of the Within-disk Method") of Churchill and
Williams (`arXiv:2608.14970`), together with the two mathematical discrepancies in that
section and the equal-area concentric-circle repair, proved under standard Lean axioms:

## Main declarations

- `concentricCircle`, `concentricRoots`: concentric circles $S^{j/m} = \{z \in \mathbb{C} :
  \|z\| = j/m\}$ and the scaled $n$-th roots of unity $R^{j/m}_n = \{(j/m) A : A \in R_n\}$.
- `norm_of_pow_eq_div_ne_div`, `erratum1_counterexample`: proof that solutions to the literal
  equation $z^n = j/m$ have modulus $(j/m)^{1/n} \neq j/m$ for $1 \le j \le m - 1$ and $n \ge 2$,
  with an explicit counterexample at $m = 2, n = 2, j = 1$.
- `withinDiskChordSet`, `withinDiskSampleSpace`, `card_withinDiskSampleSpace`: the chord sets
  $\mathcal{C}^{j/m}_n$ and sample space $\Omega_{m,n}$ of cardinality $(m - 1)n$ for equidistant
  concentric circles $r_j = j/m$.
- `isLongChord_iff_of_mem_withinDiskChordSet`, `erratum2_counterexample`,
  `uniformChordProb_withinDiskSampleSpace`, `tendsto_uniformChordProb_withinDiskSampleSpace`:
  proof that on equidistant circles $r_j = j/m$, chords are long iff $j/m < 1/2$ (not
  $j/m \le 1/4$, refuting the paper's threshold at $m = 3, n = 2, j = 1$), yielding exact long-chord
  probability $(\lceil m/2 \rceil - 1)/(m - 1) \to 1/2$.
- `card_Icc_filter_div_le_quarter`, `tendsto_paper_withinDisk_prob`: the paper's floor count
  $\lfloor m/4 \rfloor / (m - 1) \to 1/4$ for $j/m \le 1/4$.
- `equalAreaWithinDiskChordSet`, `equalAreaWithinDiskSampleSpace`,
  `uniformChordProb_equalAreaWithinDiskSampleSpace`,
  `tendsto_uniformChordProb_equalAreaWithinDiskSampleSpace`: equal-area concentric circles
  $r_j = \sqrt{j/m}$, for which chords are long iff $j/m < 1/4$ and the limiting long-chord
  probability is $1/4$.

## Source correspondence

- `pmetemplate03.tex`, Section 4 (lines 299–312).
- See `README.md#formalization-notes` for discussion of the two Section 4 discrepancies
  formalized in `norm_of_pow_eq_div_ne_div` / `erratum1_counterexample` and
  `isLongChord_iff_of_mem_withinDiskChordSet` / `erratum2_counterexample`.
-/

public section

namespace Papers.arxiv_2608_14970

open Complex Real Filter Topology

/-! ### Concentric circles and scaled roots of unity -/

/-- The circle $S^r = \{z \in \mathbb{C} : \|z\| = r\}$ of radius $r$ centered at the origin. -/
@[expose] def concentricCircle (r : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ = r}

theorem concentricCircle_def (r : ℝ) : concentricCircle r = {z : ℂ | ‖z‖ = r} :=
  rfl

@[simp]
theorem mem_concentricCircle_iff (r : ℝ) (z : ℂ) : z ∈ concentricCircle r ↔ ‖z‖ = r :=
  Iff.rfl

/-- The $n$ equally spaced points $R^{j/m}_n = \{(j/m) A : A \in R_n\}$ on the concentric
circle $S^{j/m}$, satisfying $z^n = (j/m)^n$. -/
noncomputable def concentricRoots (m n j : ℕ) : Finset ℂ := by
  classical
  exact (nthRootsOfUnityCircle n).image fun A : Circle ↦ ((j : ℝ) / (m : ℝ)) * (A : ℂ)

private lemma ofReal_div_natCast (j m : ℕ) :
    (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) = ((j : ℝ) / (m : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma norm_scaled_circle_point (r : ℝ) (hr : 0 ≤ r) (A : Circle) :
    ‖(r : ℂ) * (A : ℂ)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one]

/-- Membership characterization for $R^{j/m}_n$: $z \in R^{j/m}_n$ if and only if
$z^n = (j/m)^n$. -/
theorem mem_concentricRoots_iff_pow (m n j : ℕ) [NeZero n] (z : ℂ) :
    z ∈ concentricRoots m n j ↔ z ^ n = (((j : ℝ) / (m : ℝ)) : ℂ) ^ n := by
  classical
  set r : ℝ := (j : ℝ) / (m : ℝ)
  have hr_eq : ((j : ℝ) / (m : ℝ) : ℂ) = (r : ℂ) := (ofReal_div_natCast j m).symm
  by_cases hr0 : r = 0
  · have hrC : (r : ℂ) = 0 := by simp [hr0]
    simp only [concentricRoots, Finset.mem_image, hr_eq, hrC, zero_mul, zero_pow (NeZero.ne n)]
    constructor
    · rintro ⟨_, _, rfl⟩
      exact zero_pow (NeZero.ne n)
    · intro hzn
      have hz0 : z = 0 := (pow_eq_zero_iff (NeZero.ne n)).mp hzn
      exact ⟨1, one_mem_nthRootsOfUnityCircle n, hz0.symm⟩
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
    simp only [concentricRoots, Finset.mem_image, hr_eq]
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [mem_nthRootsOfUnityCircle_iff] at hA
      rw [mul_pow, hA, mul_one]
    · intro hzn
      set w : ℂ := z / (r : ℂ)
      have hwn : w ^ n = 1 := by
        rw [div_pow, hzn, div_self (pow_ne_zero n hrC)]
      have hwnorm : ‖w‖ = 1 := by
        have hpow : ‖w‖ ^ n = 1 := by
          rw [← norm_pow, hwn, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (NeZero.ne n)).mp hpow
      let A : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hwnorm⟩
      refine ⟨A, (mem_nthRootsOfUnityCircle_iff n A).mpr hwn, ?_⟩
      exact mul_div_cancel₀ z hrC

/-- Every point of $R^{j/m}_n$ lies on the concentric circle $S^{j/m}$. -/
theorem concentricRoots_subset_concentricCircle (m n j : ℕ) :
    (concentricRoots m n j : Set ℂ) ⊆ concentricCircle ((j : ℝ) / (m : ℝ)) := by
  classical
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨A, _, rfl⟩
  rw [mem_concentricCircle_iff, ← ofReal_div_natCast]
  exact norm_scaled_circle_point _ (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg m)) A

/-- For $1 \le m$ and $1 \le j$, the set $R^{j/m}_n$ has cardinality $n$. -/
theorem card_concentricRoots (m n j : ℕ) (hm1 : 1 ≤ m) (hj1 : 1 ≤ j) [NeZero n] :
    (concentricRoots m n j).card = n := by
  classical
  have hr_ne : ((j : ℝ) / (m : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_div_natCast]
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hinj : Function.Injective (fun A : Circle ↦ ((j : ℝ) / (m : ℝ)) * (A : ℂ)) := by
    intro A₁ A₂ h
    exact Subtype.ext (mul_left_cancel₀ hr_ne h)
  rw [concentricRoots, Finset.card_image_of_injective _ hinj, card_nthRootsOfUnityCircle]

/-! ### Erratum 1: Literal equation $z^n = j/m$ versus $S^{j/m}$ -/

/-- For $1 \le j \le m - 1$ and $n \ge 2$, any $z \in \mathbb{C}$ satisfying the paper's literal
equation $z^n = j/m$ has $\|z\|^n = j/m$, hence $\|z\| \neq j/m$ and $z \notin S^{j/m}$. -/
theorem norm_of_pow_eq_div_ne_div {m n j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1)
    (hn : 2 ≤ n) {z : ℂ} (hz : z ^ n = (((j : ℝ) / (m : ℝ) : ℝ) : ℂ)) :
    ‖z‖ ≠ (j : ℝ) / (m : ℝ) := by
  set r : ℝ := (j : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr (by omega)) hm_pos
  have hr_lt_one : r < 1 := by
    rw [div_lt_one hm_pos]
    exact Nat.cast_lt.mpr (by omega)
  have hnorm_pow : ‖z‖ ^ n = r := by
    calc ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
      _ = ‖(r : ℂ)‖ := by rw [hz]
      _ = r := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
  intro hnorm_eq
  rw [hnorm_eq] at hnorm_pow
  have hle : r ^ n ≤ r ^ 2 := pow_le_pow_of_le_one (le_of_lt hr_pos) (le_of_lt hr_lt_one) hn
  have hlt : r ^ 2 < r := by nlinarith
  linarith

/-- The solution set $\{z \in \mathbb{C} : z^n = j/m\}$ is disjoint from $S^{j/m}$ for all
$1 \le j \le m - 1$ and $n \ge 2$. -/
theorem disjoint_pow_eq_div_concentricCircle {m n j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m - 1) (hn : 2 ≤ n) :
    Disjoint {z : ℂ | z ^ n = (((j : ℝ) / (m : ℝ) : ℝ) : ℂ)}
      (concentricCircle ((j : ℝ) / (m : ℝ))) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  exact norm_of_pow_eq_div_ne_div hm hj1 hjm hn hz1 hz2

/-- Explicit counterexample to $R^{j/m}_n = \{z \in \mathbb{C} : z^n = j/m\} \subseteq S^{j/m}$
at $m = 2, n = 2, j = 1$: $z = 1/\sqrt{2}$ satisfies $z^2 = 1/2$ but $z \notin S^{1/2}$. -/
theorem erratum1_counterexample :
    let z : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    z ^ (2 : ℕ) = (((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ∧
      z ∉ concentricCircle ((1 : ℝ) / (2 : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · norm_cast
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  · rw [mem_concentricCircle_iff, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    intro h
    have hsq : (1 / Real.sqrt 2) ^ 2 = ((1 : ℝ) / 2) ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-! ### Equidistant concentric-circle sample space $\Omega_{m,n}$ -/

private lemma scaledRoot_ne_zero {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (A : Circle) :
    ((j : ℝ) / (m : ℝ)) * (A : ℂ) ≠ 0 := by
  rw [← ofReal_div_natCast]
  apply mul_ne_zero
  · apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  · intro hA
    have := congrArg norm hA
    simp at this

private lemma scaledRoot_norm_lt_one {m j : ℕ} (hm : 2 ≤ m) (hjm : j ≤ m - 1) (A : Circle) :
    ‖((j : ℝ) / (m : ℝ)) * (A : ℂ)‖ < 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [← ofReal_div_natCast,
    norm_scaled_circle_point _ (div_nonneg (Nat.cast_nonneg j) (le_of_lt hm_pos)) A,
    div_lt_one hm_pos]
  exact Nat.cast_lt.mpr (by omega)

/-- The set $\mathcal{C}^{j/m}_n$ of $n$ chords of $S^1$ whose midpoints lie on $R^{j/m}_n$. -/
noncomputable def withinDiskChordSet (m n j : ℕ) (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    Finset Chord := by
  classical
  exact (nthRootsOfUnityCircle n).image fun A : Circle ↦
    chordOfMidpoint (((j : ℝ) / (m : ℝ)) * (A : ℂ))
      (scaledRoot_ne_zero hm hj1 A) (scaledRoot_norm_lt_one hm hjm A)

theorem mem_withinDiskChordSet_iff {m n j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1)
    (c : Chord) :
    c ∈ withinDiskChordSet m n j hm hj1 hjm ↔ chordMidpoint c ∈ concentricRoots m n j := by
  classical
  simp only [withinDiskChordSet, concentricRoots, Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hA, (chordMidpoint_chordOfMidpoint _ _ _).symm⟩
  · rintro ⟨A, hA, hmid⟩
    refine ⟨A, hA, chordMidpoint_injOn_ne_zero ?_ ?_⟩
    · rw [chordMidpoint_chordOfMidpoint]
      exact scaledRoot_ne_zero hm hj1 A
    · rw [chordMidpoint_chordOfMidpoint, hmid]

theorem norm_chordMidpoint_of_mem_withinDiskChordSet {m n j : ℕ} {hm : 2 ≤ m} {hj1 : 1 ≤ j}
    {hjm : j ≤ m - 1} {c : Chord} (hc : c ∈ withinDiskChordSet m n j hm hj1 hjm) :
    ‖chordMidpoint c‖ = (j : ℝ) / (m : ℝ) := by
  rw [mem_withinDiskChordSet_iff] at hc
  exact concentricRoots_subset_concentricCircle m n j hc

theorem card_withinDiskChordSet (m n j : ℕ) (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1)
    [NeZero n] : (withinDiskChordSet m n j hm hj1 hjm).card = n := by
  classical
  have hr_ne : ((j : ℝ) / (m : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_div_natCast]
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [withinDiskChordSet, Finset.card_image_of_injective, card_nthRootsOfUnityCircle]
  intro A₁ A₂ h
  have hmid := congrArg chordMidpoint h
  simp only [chordMidpoint_chordOfMidpoint] at hmid
  exact Subtype.ext (mul_left_cancel₀ hr_ne hmid)

/-- The sample space $\Omega_{m,n} = \bigcup_{1 \le j \le m - 1} \mathcal{C}^{j/m}_n$ for the
discretized within-disk method with equidistant concentric circles $r_j = j/m$. -/
noncomputable def withinDiskSampleSpace (m n : ℕ) (hm : 2 ≤ m) : Finset Chord := by
  classical
  exact (Finset.Icc 1 (m - 1)).attach.biUnion fun ⟨j, hj⟩ ↦
    withinDiskChordSet m n j hm (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

theorem mem_withinDiskSampleSpace_iff {m n : ℕ} (hm : 2 ≤ m) (c : Chord) :
    c ∈ withinDiskSampleSpace m n hm ↔
      ∃ j ∈ Finset.Icc 1 (m - 1), ∃ A ∈ nthRootsOfUnityCircle n,
        chordMidpoint c = ((j : ℝ) / (m : ℝ)) * (A : ℂ) := by
  classical
  rw [withinDiskSampleSpace, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j, hj⟩, _, hc⟩
    rw [mem_withinDiskChordSet_iff] at hc
    rcases Finset.mem_image.mp hc with ⟨A, hA, hmid⟩
    exact ⟨j, hj, A, hA, hmid.symm⟩
  · rintro ⟨j, hj, A, hA, hmid⟩
    refine ⟨⟨j, hj⟩, Finset.mem_attach _ _, ?_⟩
    rw [mem_withinDiskChordSet_iff]
    exact Finset.mem_image.mpr ⟨A, hA, hmid.symm⟩

private lemma withinDiskChordSet_pairwiseDisjoint (m n : ℕ) (hm : 2 ≤ m) :
    ((Finset.Icc 1 (m - 1)).attach : Set {j // j ∈ Finset.Icc 1 (m - 1)}).PairwiseDisjoint
      fun j ↦ withinDiskChordSet m n j.1 hm
        (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2 := by
  intro j₁ _ j₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  have hn1 := norm_chordMidpoint_of_mem_withinDiskChordSet hc1
  have hn2 := norm_chordMidpoint_of_mem_withinDiskChordSet hc2
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_eq : (j₁.1 : ℝ) = (j₂.1 : ℝ) := (div_left_inj₀ hm_ne).mp (hn1.symm.trans hn2)
  exact hne (Subtype.ext (Nat.cast_injective hj_eq))

/-- $|\Omega_{m,n}| = (m - 1)n$. -/
theorem card_withinDiskSampleSpace (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    (withinDiskSampleSpace m n hm).card = (m - 1) * n := by
  classical
  rw [withinDiskSampleSpace, Finset.card_biUnion (withinDiskChordSet_pairwiseDisjoint m n hm)]
  simp only [card_withinDiskChordSet, Finset.sum_const, Finset.card_attach, Nat.card_Icc,
    smul_eq_mul]
  congr 1

/-! ### Erratum 2: True long-chord threshold $j/m < 1/2$ versus $j/m \le 1/4$ -/

/-- On equidistant concentric circles $r_j = j/m$, a chord in $\mathcal{C}^{j/m}_n$ is long if
and only if $j/m < 1/2$ (since $\|M\| = j/m$ and long chords satisfy $\|M\| < 1/2$). -/
theorem isLongChord_iff_of_mem_withinDiskChordSet {m n j : ℕ} {hm : 2 ≤ m} {hj1 : 1 ≤ j}
    {hjm : j ≤ m - 1} {c : Chord} (hc : c ∈ withinDiskChordSet m n j hm hj1 hjm) :
    IsLongChord c ↔ (j : ℝ) / (m : ℝ) < 1 / 2 := by
  rw [isLongChord_iff_norm_midpoint_lt_half, norm_chordMidpoint_of_mem_withinDiskChordSet hc]

/-- Explicit counterexample to the paper's claim that $\mathcal{C}^{j/m}_n$ consists of long
chords iff $j/m \le 1/4$: at $m = 3, n = 2, j = 1$, $1/3 > 1/4$ yet every chord in
$\mathcal{C}^{1/3}_2$ has length $4\sqrt{2}/3 > \sqrt{3}$ and is therefore long. -/
theorem erratum2_counterexample :
    ¬ ((1 : ℝ) / 3 ≤ 1 / 4) ∧
      (withinDiskChordSet 3 2 1 (by decide) le_rfl (by norm_num)).Nonempty ∧
      ∀ c ∈ withinDiskChordSet 3 2 1 (by decide) le_rfl (by norm_num),
        IsLongChord c ∧ chordLength c = 4 * Real.sqrt 2 / 3 ∧ Real.sqrt 3 < chordLength c := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [← Finset.card_pos, card_withinDiskChordSet]
    decide
  · intro c hc
    have hmid : ‖chordMidpoint c‖ = 1 / 3 := by
      simpa using norm_chordMidpoint_of_mem_withinDiskChordSet hc
    have hpar := norm_chordMidpoint_sq_add_length_sq c
    rw [hmid] at hpar
    have hlen_sq : chordLength c ^ 2 = (4 * Real.sqrt 2 / 3) ^ 2 := by
      have hr : (4 * Real.sqrt 2 / 3) ^ 2 = 32 / 9 := by
        calc (4 * Real.sqrt 2 / 3) ^ 2 = 16 * Real.sqrt 2 ^ 2 / 9 := by ring
          _ = 16 * 2 / 9 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 32 / 9 := by norm_num
      linarith
    have hlen : chordLength c = 4 * Real.sqrt 2 / 3 := by
      have hpos1 : 0 ≤ chordLength c := le_of_lt (chordLength_pos c)
      have hpos2 : 0 ≤ 4 * Real.sqrt 2 / 3 := by positivity
      nlinarith
    have hlong : IsLongChord c := by
      rw [isLongChord_iff_of_mem_withinDiskChordSet hc]
      norm_num
    exact ⟨hlong, hlen, by simpa [isLongChord_def] using hlong⟩

private lemma card_attach_Icc_biUnion_filter (m n : ℕ) [DecidableEq Chord]
    (f : {j // j ∈ Finset.Icc 1 (m - 1)} → Finset Chord)
    (P : Chord → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q]
    (hdisj : ((Finset.Icc 1 (m - 1)).attach : Set _).PairwiseDisjoint f)
    (hcard : ∀ j, (f j).card = n)
    (hiff : ∀ j, ∀ c ∈ f j, P c ↔ Q j.1) :
    (((Finset.Icc 1 (m - 1)).attach.biUnion f).filter P).card =
      ((Finset.Icc 1 (m - 1)).filter Q).card * n := by
  have hdisj' : ((Finset.Icc 1 (m - 1)).attach : Set _).PairwiseDisjoint
      (fun j ↦ (f j).filter P) := fun i hi j hj hij ↦
    (hdisj hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.filter_biUnion, Finset.card_biUnion hdisj']
  have hterm : ∀ j ∈ (Finset.Icc 1 (m - 1)).attach,
      ((f j).filter P).card = if Q j.1 then n else 0 := by
    intro j _
    by_cases hQj : Q j.1
    · have hsub : (f j).filter P = f j := by
        ext c
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hc ↦ (hiff j c hc).mpr hQj
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hQj)), hsub, hcard j]
    · have hemp : (f j).filter P = ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hc hPc ↦ hQj ((hiff j c hc).mp hPc)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hQj h)), hemp, Finset.card_empty]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext j
  simp [and_comm]

private lemma card_Icc_filter_div_lt (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ((Finset.Icc 1 (m - 1)).filter (fun j : ℕ ↦ (j : ℝ) / (m : ℝ) < 1 / (k : ℝ))).card =
      Nat.ceil ((m : ℝ) / (k : ℝ)) - 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hceil_le : Nat.ceil ((m : ℝ) / (k : ℝ)) ≤ m := by
    rw [Nat.ceil_le]
    calc (m : ℝ) / (k : ℝ) ≤ (m : ℝ) / 1 := by gcongr; exact Nat.one_le_cast.mpr hk
      _ = (m : ℝ) := div_one _
  have heq : (Finset.Icc 1 (m - 1)).filter (fun j : ℕ ↦ (j : ℝ) / (m : ℝ) < 1 / (k : ℝ)) =
      Finset.Icc 1 (Nat.ceil ((m : ℝ) / (k : ℝ)) - 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, _⟩, hjlt⟩
      rw [div_lt_div_iff₀ hm_pos hk_pos, one_mul, ← lt_div_iff₀ hk_pos] at hjlt
      exact ⟨hj1, by have := Nat.lt_ceil.mpr hjlt; omega⟩
    · rintro ⟨hj1, hj2⟩
      have h1 : (j : ℝ) < (m : ℝ) / (k : ℝ) := Nat.lt_ceil.mp (by omega)
      refine ⟨⟨hj1, by omega⟩, ?_⟩
      rw [div_lt_div_iff₀ hm_pos hk_pos, one_mul, ← lt_div_iff₀ hk_pos]
      exact h1
  rw [heq, Nat.card_Icc]
  have hceil_pos : 1 ≤ Nat.ceil ((m : ℝ) / (k : ℝ)) :=
    Nat.one_le_ceil_iff.mpr (div_pos hm_pos hk_pos)
  omega

/-- The true number of long chords in $\Omega_{m,n}$ (with equidistant radii $r_j = j/m$) is
$n(\lceil m/2 \rceil - 1)$. -/
theorem card_filter_isLongChord_withinDiskSampleSpace (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    (@Finset.filter _ IsLongChord (Classical.decPred _) (withinDiskSampleSpace m n hm)).card =
      n * (Nat.ceil ((m : ℝ) / 2) - 1) := by
  classical
  rw [withinDiskSampleSpace, card_attach_Icc_biUnion_filter m n _ IsLongChord
    (fun j : ℕ ↦ (j : ℝ) / (m : ℝ) < 1 / 2)
    (withinDiskChordSet_pairwiseDisjoint m n hm)
    (fun j ↦ card_withinDiskChordSet m n j.1 hm _ _)
    (fun j c hc ↦ isLongChord_iff_of_mem_withinDiskChordSet hc), mul_comm]
  congr 1
  simpa using card_Icc_filter_div_lt m 2 hm (by decide)

/-- The exact uniform probability of selecting a long chord from $\Omega_{m,n}$ (with equidistant
radii $r_j = j/m$) is $(\lceil m/2 \rceil - 1)/(m - 1)$. -/
theorem uniformChordProb_withinDiskSampleSpace (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    uniformChordProb (withinDiskSampleSpace m n hm) =
      ((Nat.ceil ((m : ℝ) / 2) - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
  rw [uniformChordProb_eq_card_div, card_filter_isLongChord_withinDiskSampleSpace,
    card_withinDiskSampleSpace]
  push_cast
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [mul_comm ((m - 1 : ℕ) : ℝ) (n : ℝ), mul_div_mul_left _ _ hn]

private lemma abs_ceil_sub_one_div_sub_inv_le (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    |((Nat.ceil ((m : ℝ) / (k : ℝ)) - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / (k : ℝ)| ≤
      1 / ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hceil_pos : 1 ≤ Nat.ceil ((m : ℝ) / (k : ℝ)) :=
    Nat.one_le_ceil_iff.mpr (div_pos hm_pos hk_pos)
  have hceil_cast : ((Nat.ceil ((m : ℝ) / (k : ℝ)) - 1 : ℕ) : ℝ) =
      (Nat.ceil ((m : ℝ) / (k : ℝ)) : ℝ) - 1 := by
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  have hlow : (m : ℝ) / (k : ℝ) ≤ (Nat.ceil ((m : ℝ) / (k : ℝ)) : ℝ) := Nat.le_ceil _
  have hhigh : (Nat.ceil ((m : ℝ) / (k : ℝ)) : ℝ) < (m : ℝ) / (k : ℝ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (le_of_lt hm_pos) (le_of_lt hk_pos))
  have hm1_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm1_sub_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_sub_pos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hinv_nonneg : 0 ≤ 1 / (k : ℝ) := by positivity
  have hinv_le_one : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1
  have hsplit : 1 / (k : ℝ) * ((m : ℝ) - 1) = (m : ℝ) / (k : ℝ) - 1 / (k : ℝ) := by ring
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, hm1_cast, le_div_iff₀ hm1_sub_pos, hceil_cast, add_mul, neg_mul,
      div_mul_cancel₀ _ hm1_sub_ne]
    linarith
  · rw [sub_le_iff_le_add, hm1_cast, div_le_iff₀ hm1_sub_pos, hceil_cast, add_mul,
      div_mul_cancel₀ _ hm1_sub_ne]
    linarith

private lemma tendsto_ceil_sub_one_div_sub_one (k : ℕ) (hk : 1 ≤ k) :
    Tendsto
      (fun p : {m : ℕ // 2 ≤ m} × {n : ℕ // 1 ≤ n} ↦
        ((Nat.ceil ((p.1.1 : ℝ) / (k : ℝ)) - 1 : ℕ) : ℝ) / ((p.1.1 - 1 : ℕ) : ℝ))
      atTop (nhds (1 / (k : ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let M : ℕ := max 2 (N + 2)
  filter_upwards [Filter.eventually_ge_atTop (⟨M, le_max_left 2 (N + 2)⟩,
    (⟨1, le_rfl⟩ : {n : ℕ // 1 ≤ n}))] with p hp
  have hpN : N + 2 ≤ p.1.1 := le_trans (le_max_right 2 (N + 2)) hp.1
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_ceil_sub_one_div_sub_inv_le p.1.1 k p.1.2 hk) ?_
  have hm1_pos : (0 : ℝ) < ((p.1.1 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_lt : (N : ℝ) < ((p.1.1 - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos zero_lt_one hε) hN
  rw [div_lt_iff₀ hm1_pos]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

/-- On equidistant concentric circles $r_j = j/m$, the uniform long-chord probability on
$\Omega_{m,n}$ converges to $1/2$ as $(m, n) \to (\infty, \infty)$. -/
theorem tendsto_uniformChordProb_withinDiskSampleSpace :
    Tendsto
      (fun p : {m : ℕ // 2 ≤ m} × {n : ℕ // 1 ≤ n} ↦
        have : NeZero p.2.1 := ⟨by have := p.2.2; omega⟩
        uniformChordProb (withinDiskSampleSpace p.1.1 p.2.1 p.1.2))
      atTop (nhds (1 / 2)) := by
  have hfun :
      (fun p : {m : ℕ // 2 ≤ m} × {n : ℕ // 1 ≤ n} ↦
        have : NeZero p.2.1 := ⟨by have := p.2.2; omega⟩
        uniformChordProb (withinDiskSampleSpace p.1.1 p.2.1 p.1.2)) =
      (fun p : {m : ℕ // 2 ≤ m} × {n : ℕ // 1 ≤ n} ↦
        ((Nat.ceil ((p.1.1 : ℝ) / (2 : ℕ)) - 1 : ℕ) : ℝ) / ((p.1.1 - 1 : ℕ) : ℝ)) := by
    ext p
    have : NeZero p.2.1 := ⟨by have := p.2.2; omega⟩
    simpa using uniformChordProb_withinDiskSampleSpace p.1.1 p.2.1 p.1.2
  rw [hfun]
  simpa using tendsto_ceil_sub_one_div_sub_one 2 (by decide)

/-! ### The paper's $j/m \le 1/4$ count formula and limit $1/4$ -/

/-- The number of indices $1 \le j \le m - 1$ satisfying $j/m \le 1/4$ equals $\lfloor m/4 \rfloor$
for every $m \ge 2$. -/
theorem card_Icc_filter_div_le_quarter (m : ℕ) (hm : 2 ≤ m) :
    ((Finset.Icc 1 (m - 1)).filter (fun j : ℕ ↦ (j : ℝ) / (m : ℝ) ≤ 1 / 4)).card =
      Nat.floor ((m : ℝ) / 4) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hfloor_le : Nat.floor ((m : ℝ) / 4) ≤ m - 1 := by
    have hle_real : (m : ℝ) / 4 ≤ ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hm_ge : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    calc Nat.floor ((m : ℝ) / 4) ≤ Nat.floor (((m - 1 : ℕ) : ℝ)) := Nat.floor_mono hle_real
      _ = m - 1 := Nat.floor_natCast (m - 1)
  have heq : (Finset.Icc 1 (m - 1)).filter (fun j : ℕ ↦ (j : ℝ) / (m : ℝ) ≤ 1 / 4) =
      Finset.Icc 1 (Nat.floor ((m : ℝ) / 4)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, _⟩, hjle⟩
      rw [div_le_div_iff₀ hm_pos (by norm_num), one_mul] at hjle
      exact ⟨hj1, Nat.le_floor (by linarith)⟩
    · rintro ⟨hj1, hj2⟩
      have h1 : (j : ℝ) ≤ (m : ℝ) / 4 := le_trans (Nat.cast_le.mpr hj2)
        (Nat.floor_le (div_nonneg (le_of_lt hm_pos) (by norm_num)))
      refine ⟨⟨hj1, le_trans hj2 hfloor_le⟩, ?_⟩
      rw [div_le_div_iff₀ hm_pos (by norm_num), one_mul]
      linarith
  rw [heq, Nat.card_Icc]
  omega

/-- Cancellation of $n$ in the paper's probability formula
$(n \lfloor m/4 \rfloor) / ((m - 1) n) = \lfloor m/4 \rfloor / (m - 1)$. -/
theorem paper_withinDisk_prob_eq (m n : ℕ) [NeZero n] :
    ((n * Nat.floor ((m : ℝ) / 4) : ℕ) : ℝ) / (((m - 1) * n : ℕ) : ℝ) =
      (Nat.floor ((m : ℝ) / 4) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
  push_cast
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [mul_comm ((m - 1 : ℕ) : ℝ) (n : ℝ), mul_div_mul_left _ _ hn]

/-- The paper's ratio $\lfloor m/4 \rfloor / (m - 1)$ converges to $1/4$ as $m \to \infty$. -/
theorem tendsto_paper_withinDisk_prob :
    Tendsto
      (fun m : {m : ℕ // 2 ≤ m} ↦ (Nat.floor ((m.1 : ℝ) / 4) : ℝ) / ((m.1 - 1 : ℕ) : ℝ))
      atTop (nhds (1 / 4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [Filter.eventually_ge_atTop (⟨N + 2, by omega⟩ : {m : ℕ // 2 ≤ m})] with m hmN
  have hN2 : N + 2 ≤ m.1 := hmN
  have hm2 : 2 ≤ m.1 := m.2
  have hm_pos : (0 : ℝ) < m.1 := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m.1 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_cast : ((m.1 - 1 : ℕ) : ℝ) = (m.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m.1), Nat.cast_one]
  have hm1_sub_pos : (0 : ℝ) < (m.1 : ℝ) - 1 := by linarith
  have hm1_sub_ne : (m.1 : ℝ) - 1 ≠ 0 := ne_of_gt hm1_sub_pos
  have hfl_low : (m.1 : ℝ) / 4 - 1 < (Nat.floor ((m.1 : ℝ) / 4) : ℝ) := Nat.sub_one_lt_floor _
  have hfl_high : (Nat.floor ((m.1 : ℝ) / 4) : ℝ) ≤ (m.1 : ℝ) / 4 :=
    Nat.floor_le (div_nonneg (le_of_lt hm_pos) (by norm_num))
  have habs : |(Nat.floor ((m.1 : ℝ) / 4) : ℝ) / ((m.1 - 1 : ℕ) : ℝ) - 1 / 4| ≤
      1 / ((m.1 - 1 : ℕ) : ℝ) := by
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, hm1_cast, le_div_iff₀ hm1_sub_pos, add_mul, neg_mul,
        div_mul_cancel₀ _ hm1_sub_ne]
      linarith
    · rw [sub_le_iff_le_add, hm1_cast, div_le_iff₀ hm1_sub_pos, add_mul,
        div_mul_cancel₀ _ hm1_sub_ne]
      linarith
  rw [Real.dist_eq]
  refine lt_of_le_of_lt habs ?_
  have hN_lt : (N : ℝ) < ((m.1 - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos zero_lt_one hε) hN
  rw [div_lt_iff₀ hm1_pos]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

/-! ### Equal-area concentric-circle repair ($r_j = \sqrt{j/m}$) -/

private lemma equalAreaScaledRoot_ne_zero {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (A : Circle) :
    ((Real.sqrt ((j : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (A : ℂ) ≠ 0 := by
  apply mul_ne_zero
  · apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (Real.sqrt_pos.mpr
      (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))))
  · intro hA
    have := congrArg norm hA
    simp at this

private lemma equalAreaScaledRoot_norm_lt_one {m j : ℕ} (hm : 2 ≤ m) (hjm : j ≤ m - 1)
    (A : Circle) :
    ‖((Real.sqrt ((j : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (A : ℂ)‖ < 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [norm_scaled_circle_point _ (Real.sqrt_nonneg _) A, Real.sqrt_lt' zero_lt_one, one_pow,
    div_lt_one hm_pos]
  exact Nat.cast_lt.mpr (by omega)

/-- The set of $n$ chords of $S^1$ whose midpoints lie at the $n$-th roots of unity scaled to the
equal-area concentric circle of radius $r_j = \sqrt{j/m}$. -/
noncomputable def equalAreaWithinDiskChordSet (m n j : ℕ) (hm : 2 ≤ m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m - 1) : Finset Chord := by
  classical
  exact (nthRootsOfUnityCircle n).image fun A : Circle ↦
    chordOfMidpoint ((Real.sqrt ((j : ℝ) / (m : ℝ)) : ℝ) * (A : ℂ))
      (equalAreaScaledRoot_ne_zero hm hj1 A) (equalAreaScaledRoot_norm_lt_one hm hjm A)

private lemma norm_chordMidpoint_of_mem_equalAreaWithinDiskChordSet {m n j : ℕ} {hm : 2 ≤ m}
    {hj1 : 1 ≤ j} {hjm : j ≤ m - 1} {c : Chord}
    (hc : c ∈ equalAreaWithinDiskChordSet m n j hm hj1 hjm) :
    ‖chordMidpoint c‖ = Real.sqrt ((j : ℝ) / (m : ℝ)) := by
  classical
  rcases Finset.mem_image.mp hc with ⟨A, _, rfl⟩
  rw [chordMidpoint_chordOfMidpoint]
  exact norm_scaled_circle_point _ (Real.sqrt_nonneg _) A

theorem card_equalAreaWithinDiskChordSet (m n j : ℕ) (hm : 2 ≤ m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m - 1) [NeZero n] :
    (equalAreaWithinDiskChordSet m n j hm hj1 hjm).card = n := by
  classical
  have hr_ne : ((Real.sqrt ((j : ℝ) / (m : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (Real.sqrt_pos.mpr
      (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))))
  rw [equalAreaWithinDiskChordSet, Finset.card_image_of_injective, card_nthRootsOfUnityCircle]
  intro A₁ A₂ h
  have hmid := congrArg chordMidpoint h
  simp only [chordMidpoint_chordOfMidpoint] at hmid
  exact Subtype.ext (mul_left_cancel₀ hr_ne hmid)

/-- The equal-area within-disk sample space $\Omega^{\mathrm{area}}_{m,n}$ formed from the $m - 1$
concentric circles of radii $r_j = \sqrt{j/m}$ ($1 \le j \le m - 1$). -/
noncomputable def equalAreaWithinDiskSampleSpace (m n : ℕ) (hm : 2 ≤ m) :
    Finset Chord := by
  classical
  exact (Finset.Icc 1 (m - 1)).attach.biUnion fun ⟨j, hj⟩ ↦
    equalAreaWithinDiskChordSet m n j hm (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

private lemma equalAreaWithinDiskChordSet_pairwiseDisjoint (m n : ℕ) (hm : 2 ≤ m) :
    ((Finset.Icc 1 (m - 1)).attach : Set {j // j ∈ Finset.Icc 1 (m - 1)}).PairwiseDisjoint
      fun j ↦ equalAreaWithinDiskChordSet m n j.1 hm
        (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2 := by
  intro j₁ _ j₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  have hn1 := norm_chordMidpoint_of_mem_equalAreaWithinDiskChordSet hc1
  have hn2 := norm_chordMidpoint_of_mem_equalAreaWithinDiskChordSet hc2
  have hsqrt : Real.sqrt ((j₁.1 : ℝ) / (m : ℝ)) = Real.sqrt ((j₂.1 : ℝ) / (m : ℝ)) :=
    hn1.symm.trans hn2
  have hdiv : (j₁.1 : ℝ) / (m : ℝ) = (j₂.1 : ℝ) / (m : ℝ) :=
    (Real.sqrt_inj (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp hsqrt
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_eq : (j₁.1 : ℝ) = (j₂.1 : ℝ) := (div_left_inj₀ hm_ne).mp hdiv
  exact hne (Subtype.ext (Nat.cast_injective hj_eq))

/-- $|\Omega^{\mathrm{area}}_{m,n}| = (m - 1)n$. -/
theorem card_equalAreaWithinDiskSampleSpace (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    (equalAreaWithinDiskSampleSpace m n hm).card = (m - 1) * n := by
  classical
  rw [equalAreaWithinDiskSampleSpace,
    Finset.card_biUnion (equalAreaWithinDiskChordSet_pairwiseDisjoint m n hm)]
  simp only [card_equalAreaWithinDiskChordSet, Finset.sum_const, Finset.card_attach, Nat.card_Icc,
    smul_eq_mul]
  congr 1

/-- On equal-area concentric circles $r_j = \sqrt{j/m}$, a chord in the $j$-th layer is long
if and only if $j/m < 1/4$. -/
theorem isLongChord_iff_of_mem_equalAreaWithinDiskChordSet {m n j : ℕ} {hm : 2 ≤ m} {hj1 : 1 ≤ j}
    {hjm : j ≤ m - 1} {c : Chord}
    (hc : c ∈ equalAreaWithinDiskChordSet m n j hm hj1 hjm) :
    IsLongChord c ↔ (j : ℝ) / (m : ℝ) < 1 / 4 := by
  rw [isLongChord_iff_norm_midpoint_lt_half,
    norm_chordMidpoint_of_mem_equalAreaWithinDiskChordSet hc,
    Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The number of long chords in $\Omega^{\mathrm{area}}_{m,n}$ is $n(\lceil m/4 \rceil - 1)$. -/
theorem card_filter_isLongChord_equalAreaWithinDiskSampleSpace (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    (@Finset.filter _ IsLongChord (Classical.decPred _)
        (equalAreaWithinDiskSampleSpace m n hm)).card =
      n * (Nat.ceil ((m : ℝ) / 4) - 1) := by
  classical
  rw [equalAreaWithinDiskSampleSpace, card_attach_Icc_biUnion_filter m n _ IsLongChord
    (fun j : ℕ ↦ (j : ℝ) / (m : ℝ) < 1 / 4)
    (equalAreaWithinDiskChordSet_pairwiseDisjoint m n hm)
    (fun j ↦ card_equalAreaWithinDiskChordSet m n j.1 hm _ _)
    (fun j c hc ↦ isLongChord_iff_of_mem_equalAreaWithinDiskChordSet hc), mul_comm]
  congr 1
  simpa using card_Icc_filter_div_lt m 4 hm (by decide)

/-- The exact uniform probability of selecting a long chord from $\Omega^{\mathrm{area}}_{m,n}$
is $(\lceil m/4 \rceil - 1)/(m - 1)$. -/
theorem uniformChordProb_equalAreaWithinDiskSampleSpace (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    uniformChordProb (equalAreaWithinDiskSampleSpace m n hm) =
      ((Nat.ceil ((m : ℝ) / 4) - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
  rw [uniformChordProb_eq_card_div, card_filter_isLongChord_equalAreaWithinDiskSampleSpace,
    card_equalAreaWithinDiskSampleSpace]
  push_cast
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [mul_comm ((m - 1 : ℕ) : ℝ) (n : ℝ), mul_div_mul_left _ _ hn]

/-- On equal-area concentric circles $r_j = \sqrt{j/m}$, the uniform long-chord probability on
$\Omega^{\mathrm{area}}_{m,n}$ converges to $1/4$ as $(m, n) \to (\infty, \infty)$. -/
theorem tendsto_uniformChordProb_equalAreaWithinDiskSampleSpace :
    Tendsto
      (fun p : {m : ℕ // 2 ≤ m} × {n : ℕ // 1 ≤ n} ↦
        have : NeZero p.2.1 := ⟨by have := p.2.2; omega⟩
        uniformChordProb (equalAreaWithinDiskSampleSpace p.1.1 p.2.1 p.1.2))
      atTop (nhds (1 / 4)) := by
  have hfun :
      (fun p : {m : ℕ // 2 ≤ m} × {n : ℕ // 1 ≤ n} ↦
        have : NeZero p.2.1 := ⟨by have := p.2.2; omega⟩
        uniformChordProb (equalAreaWithinDiskSampleSpace p.1.1 p.2.1 p.1.2)) =
      (fun p : {m : ℕ // 2 ≤ m} × {n : ℕ // 1 ≤ n} ↦
        ((Nat.ceil ((p.1.1 : ℝ) / (4 : ℕ)) - 1 : ℕ) : ℝ) / ((p.1.1 - 1 : ℕ) : ℝ)) := by
    ext p
    have : NeZero p.2.1 := ⟨by have := p.2.2; omega⟩
    simpa using uniformChordProb_equalAreaWithinDiskSampleSpace p.1.1 p.2.1 p.1.2
  rw [hfun]
  simpa using tendsto_ceil_sub_one_div_sub_one 4 (by decide)

end Papers.arxiv_2608_14970
