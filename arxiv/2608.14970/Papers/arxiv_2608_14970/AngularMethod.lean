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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Topology.Algebra.Order.Field

/-!
# Discretization of the Angular Separation Method

Formalization of Section 2 ("Discretization of the Angular Separation Method") of Churchill and
Williams (`arXiv:2608.14970`).

For an integer $n \ge 2$, let $R_n \subset S^1$ be the set of $n$-th roots of unity and
$\Omega_n$ the sample space of all $\binom{n}{2}$ chords with both endpoints in $R_n$.

## Main declarations

- `angularSampleSpace`: the finite sample space $\Omega_n$ of chords with endpoints in $R_n$,
  together with `card_angularSampleSpace` proving $|\Omega_n| = \binom{n}{2}$.
- `angularLongChords`, `angularLongChordCountAt`: the set of long chords in $\Omega_n$ and the
  incident long-chord count $\ell_A$ at a point $A \in S^1$.
- `isLongChord_mkChord_iff`, `isLongChord_one_mkChord_iff`, `isLongChord_one_exp_iff`:
  characterizations of long chords via $\mathrm{Re}(A \overline{B}) < -1/2$ and the angular
  interval $n/3 < k < 2n/3$.
- `angularLongChordCountAt_one_lt_bound`, `angularLongChordCountAt_one_ge_bound`: the arc-length
  inequalities (1) and (2), yielding $n/3 - 1 \le \ell_A < n/3 + 1$ for all $A \in R_n$.
- `two_mul_card_angularLongChords`, `card_angularLongChords_eq_half_sum`: the double-counting
  identity (3) for long chords in $\Omega_n$.
- `le_card_angularLongChords`, `card_angularLongChords_lt`: the count bounds (4) on
  $\mathcal{L}$.
- `uniformChordProb_angularSampleSpace_eq`, `le_uniformChordProb_angularSampleSpace`,
  `uniformChordProb_angularSampleSpace_lt`: probability formulas (5) and (6).
- `tendsto_uniformChordProb_angularSampleSpace`: convergence $P[E] \to 1/3$ as $n \to \infty$
  under standard Lean axioms.

## Source correspondence

- `pmetemplate03.tex`, Section 2 (lines 159–214), Equations (1)–(6).
-/

public section

namespace Papers.arxiv_2608_14970

open Complex Real Filter Topology

/-- The discrete sample space $\Omega_n$ of all non-degenerate chords of $S^1$ with both
endpoints in the set $R_n$ of $n$-th roots of unity. -/
noncomputable def angularSampleSpace (n : ℕ) : Finset Chord := by
  classical
  exact ((nthRootsOfUnityCircle n).sym2.filter (fun c ↦ ¬ c.IsDiag)).subtype
    (fun c ↦ ¬ c.IsDiag)

theorem mem_angularSampleSpace_iff (n : ℕ) (c : Chord) :
    c ∈ angularSampleSpace n ↔ ∀ A ∈ c.1, A ∈ nthRootsOfUnityCircle n := by
  classical
  simp [angularSampleSpace, Finset.mem_sym2_iff, c.2]

theorem mkChord_mem_angularSampleSpace {n : ℕ} {A B : Circle} (hAB : A ≠ B)
    (hA : A ∈ nthRootsOfUnityCircle n) (hB : B ∈ nthRootsOfUnityCircle n) :
    mkChord hAB ∈ angularSampleSpace n := by
  rw [mem_angularSampleSpace_iff]
  intro X hX
  change X ∈ s(A, B) at hX
  rw [Sym2.mem_iff] at hX
  rcases hX with rfl | rfl <;> assumption

@[simp]
theorem mkChord_mem_angularSampleSpace_iff {n : ℕ} {A B : Circle} (hAB : A ≠ B) :
    mkChord hAB ∈ angularSampleSpace n ↔
      A ∈ nthRootsOfUnityCircle n ∧ B ∈ nthRootsOfUnityCircle n := by
  rw [mem_angularSampleSpace_iff]
  change (∀ X ∈ s(A, B), X ∈ nthRootsOfUnityCircle n) ↔ _
  simp

/-- The discrete angular sample space $\Omega_n$ has cardinality $\binom{n}{2}$. -/
theorem card_angularSampleSpace (n : ℕ) [NeZero n] :
    (angularSampleSpace n).card = Nat.choose n 2 := by
  classical
  let s := nthRootsOfUnityCircle n
  have hsub : (angularSampleSpace n).card = (s.sym2.filter (fun c ↦ ¬ c.IsDiag)).card := by
    change (((s.sym2.filter (fun c ↦ ¬ c.IsDiag)).subtype (fun c ↦ ¬ c.IsDiag))).card = _
    rw [Finset.card_subtype, Finset.filter_filter]
    congr 1
    ext c
    simp
  have hdiag : s.sym2.filter (fun c ↦ c.IsDiag) = s.image Sym2.diag := by
    ext c
    induction c using Sym2.ind with
    | _ A B =>
      simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff, forall_eq_or_imp,
        forall_eq, Sym2.mk_isDiag_iff, Finset.mem_image, Sym2.diag]
      constructor
      · rintro ⟨⟨hA, _⟩, rfl⟩
        exact ⟨A, hA, rfl⟩
      · rintro ⟨A, hA, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hdiag_card : (s.sym2.filter (fun c ↦ c.IsDiag)).card = n := by
    rw [hdiag, Finset.card_image_of_injective _ Sym2.diag_injective]
    exact card_nthRootsOfUnityCircle n
  have hsum : (s.sym2.filter (fun c ↦ c.IsDiag)).card +
      (s.sym2.filter (fun c ↦ ¬ c.IsDiag)).card = s.sym2.card :=
    Finset.card_filter_add_card_filter_not (s := s.sym2) (fun c ↦ c.IsDiag)
  have hsym2 : s.sym2.card = Nat.choose (n + 1) 2 := by
    rw [Finset.card_sym2, card_nthRootsOfUnityCircle n]
  have hchoose : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
    simp [Nat.choose_succ_succ, Nat.add_comm]
  omega

/-- The finite set of long chords in $\Omega_n$. -/
noncomputable def angularLongChords (n : ℕ) : Finset Chord := by
  classical
  exact (angularSampleSpace n).filter IsLongChord

theorem mem_angularLongChords_iff (n : ℕ) (c : Chord) :
    c ∈ angularLongChords n ↔ c ∈ angularSampleSpace n ∧ IsLongChord c := by
  classical
  simp [angularLongChords]

/-- The number $\ell_A$ of long chords in $\Omega_n$ having $A \in S^1$ as an endpoint. -/
noncomputable def angularLongChordCountAt (n : ℕ) (A : Circle) : ℕ := by
  classical
  exact ((angularLongChords n).filter (fun c ↦ A ∈ c.1)).card

/-- A chord $\overline{AB}$ ($A \neq B$) of $S^1$ is long if and only if
$\mathrm{Re}(A \overline{B}) < -1/2$. -/
theorem isLongChord_mkChord_iff {A B : Circle} (hAB : A ≠ B) :
    IsLongChord (mkChord hAB) ↔ ((A : ℂ) * starRingEnd ℂ (B : ℂ)).re < -1 / 2 := by
  rw [isLongChord_iff_sq, chordLength_mk, Complex.dist_eq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  have hA : Complex.normSq (A : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hB : Complex.normSq (B : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [hA, hB]
  constructor <;> intro h <;> linarith

/-- For $Q \in S^1 \setminus \{1\}$, the chord $\overline{1Q}$ is long if and only if
$\mathrm{Re}(Q) < -1/2$. -/
theorem isLongChord_one_mkChord_iff {Q : Circle} (hQ : (1 : Circle) ≠ Q) :
    IsLongChord (mkChord hQ) ↔ (Q : ℂ).re < -1 / 2 := by
  rw [isLongChord_mkChord_iff]
  simp

private lemma cos_lt_neg_half_iff_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (h2pi : θ ≤ 2 * Real.pi) :
    Real.cos θ < -1 / 2 ↔ 2 * Real.pi / 3 < θ ∧ θ < 4 * Real.pi / 3 := by
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  rcases le_total θ Real.pi with hle | hge
  · have hmem1 : θ ∈ Set.Icc 0 Real.pi := ⟨h0, hle⟩
    have hmem2 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [← hcos23, Real.strictAntiOn_cos.lt_iff_gt hmem1 hmem2]
    exact ⟨fun h ↦ ⟨h, by linarith [Real.pi_pos]⟩, fun h ↦ h.1⟩
  · have hcos_symm : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
      rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
    have hmem1 : 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hmem2 : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [hcos_symm, ← hcos23, Real.strictAntiOn_cos.lt_iff_gt hmem1 hmem2]
    exact ⟨fun h ↦ ⟨by linarith [Real.pi_pos], by linarith⟩, fun h ↦ by linarith⟩

private lemma circle_exp_root_eq_imp {n : ℕ} [NeZero n] {k₁ k₂ : Fin n}
    (h : Circle.exp (2 * Real.pi * (k₁ : ℝ) / n) =
      Circle.exp (2 * Real.pi * (k₂ : ℝ) / n)) :
    k₁ = k₂ := by
  have h1 : Complex.exp (2 * Real.pi * (k₁ : ℝ) / n * Complex.I) =
      Complex.exp (2 * Real.pi * (k₂ : ℝ) / n * Complex.I) := by
    simpa [Circle.coe_exp] using congrArg Subtype.val h
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  rcases h1 with ⟨m, hm⟩
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hm' : (k₁ : ℝ) / n = (k₂ : ℝ) / n + m := by
    have : ((k₁ : ℂ) / n - (k₂ : ℂ) / n - m) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination hm
    have hzero : (k₁ : ℂ) / n - (k₂ : ℂ) / n - m = 0 := (mul_eq_zero.mp this).resolve_right hpi
    have hre := congrArg Complex.re hzero
    have hcast1 : (((k₁ : ℝ) / n : ℝ) : ℂ) = (k₁ : ℂ) / n := by push_cast; rfl
    have hcast2 : (((k₂ : ℝ) / n : ℝ) : ℂ) = (k₂ : ℂ) / n := by push_cast; rfl
    rw [← hcast1, ← hcast2] at hre
    simp only [sub_re, ofReal_re, intCast_re, zero_re] at hre
    linarith
  have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) + m * n := by
    field_simp [hn] at hm'
    linarith
  have hm0 : m = 0 := by
    have hk1 : (0 : ℝ) ≤ k₁ ∧ (k₁ : ℝ) < n := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k₁.2⟩
    have hk2 : (0 : ℝ) ≤ k₂ ∧ (k₂ : ℝ) < n := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k₂.2⟩
    have hm_gt : ((-1 : ℤ) : ℝ) < m := by
      rw [Int.cast_neg, Int.cast_one]
      nlinarith
    have hm_lt : (m : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [Int.cast_one]
      nlinarith
    have hm1 : (-1 : ℤ) < m := Int.cast_lt.mp hm_gt
    have hm2 : m < (1 : ℤ) := Int.cast_lt.mp hm_lt
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul, add_zero, Nat.cast_inj] at hk_eq
  exact Fin.ext hk_eq

private lemma circle_exp_root_ne_one {n : ℕ} [NeZero n] {k : Fin n} (hk0 : (k : ℕ) ≠ 0) :
    (1 : Circle) ≠ Circle.exp (2 * Real.pi * (k : ℝ) / n) := by
  intro h
  have h0 : Circle.exp (2 * Real.pi * ((0 : Fin n) : ℝ) / n) =
      Circle.exp (2 * Real.pi * (k : ℝ) / n) := by
    rw [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Circle.exp_zero]
    exact h
  exact hk0 (congrArg Fin.val (circle_exp_root_eq_imp h0)).symm

private lemma circle_exp_root_mem_nthRoots {n : ℕ} [NeZero n] (k : Fin n) :
    Circle.exp (2 * Real.pi * (k : ℝ) / n) ∈ nthRootsOfUnityCircle n := by
  rw [mem_nthRootsOfUnityCircle_iff, Circle.coe_exp, ← Complex.exp_nat_mul]
  have hmul : (n : ℂ) * (((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) =
      (k : ℕ) * (2 * Real.pi * Complex.I) := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    push_cast
    field_simp [hn]
  rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma exists_circle_exp_of_mem_nthRoots {n : ℕ} [NeZero n] {Q : Circle}
    (hQ : Q ∈ nthRootsOfUnityCircle n) :
    ∃ k : Fin n, Circle.exp (2 * Real.pi * (k : ℝ) / n) = Q := by
  classical
  let imgs : Finset Circle :=
    Finset.univ.image (fun k : Fin n ↦ Circle.exp (2 * Real.pi * (k : ℝ) / n))
  have hsub : imgs ⊆ nthRootsOfUnityCircle n := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    exact circle_exp_root_mem_nthRoots k
  have hcard : imgs.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ circle_exp_root_eq_imp h), Finset.card_fin]
  have heq : imgs = nthRootsOfUnityCircle n :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_nthRootsOfUnityCircle])
  have hQ' : Q ∈ imgs := heq ▸ hQ
  rcases Finset.mem_image.mp hQ' with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- For the $k$-th root of unity $Q_k = e^{2\pi i k / n}$ ($0 \le k < n$), the chord
$\overline{1 Q_k}$ is long if and only if $n/3 < k < 2n/3$. -/
theorem isLongChord_one_exp_iff {n : ℕ} [NeZero n] (k : Fin n)
    (hQ : (1 : Circle) ≠ Circle.exp (2 * Real.pi * (k : ℝ) / n)) :
    IsLongChord (mkChord hQ) ↔
      (n : ℝ) / 3 < (k : ℝ) ∧ (k : ℝ) < 2 * (n : ℝ) / 3 := by
  rw [isLongChord_one_mkChord_iff, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h0 : 0 ≤ 2 * Real.pi * (k : ℝ) / n := by positivity
  have h2pi : 2 * Real.pi * (k : ℝ) / n ≤ 2 * Real.pi := by
    rw [div_le_iff₀ hn_pos]
    have hk : (k : ℝ) ≤ n := Nat.cast_le.mpr (le_of_lt k.2)
    nlinarith [Real.pi_pos]
  rw [cos_lt_neg_half_iff_of_mem_Icc h0 h2pi]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_lt_div_iff₀ (by norm_num) hn_pos] at h1
    rw [div_lt_div_iff₀ hn_pos (by norm_num)] at h2
    exact ⟨by rw [div_lt_iff₀ (by norm_num)]; nlinarith,
      by rw [lt_div_iff₀ (by norm_num)]; nlinarith⟩
  · rintro ⟨h1, h2⟩
    rw [div_lt_iff₀ (by norm_num)] at h1
    rw [lt_div_iff₀ (by norm_num)] at h2
    exact ⟨by rw [div_lt_div_iff₀ (by norm_num) hn_pos]; nlinarith,
      by rw [div_lt_div_iff₀ hn_pos (by norm_num)]; nlinarith⟩

private noncomputable def angularLongIndicesAtOne (n : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun k : Fin n ↦ (n : ℝ) / 3 < (k : ℝ) ∧ (k : ℝ) < 2 * (n : ℝ) / 3)

private lemma mem_angularLongIndicesAtOne_iff {n : ℕ} {k : Fin n} :
    k ∈ angularLongIndicesAtOne n ↔ (n : ℝ) / 3 < (k : ℝ) ∧ (k : ℝ) < 2 * (n : ℝ) / 3 := by
  classical
  simp [angularLongIndicesAtOne]

private lemma val_ne_zero_of_mem_angularLongIndicesAtOne {n : ℕ} [NeZero n] {k : Fin n}
    (hk : k ∈ angularLongIndicesAtOne n) : (k : ℕ) ≠ 0 := by
  have hk' := mem_angularLongIndicesAtOne_iff.mp hk
  intro h0
  rw [h0, Nat.cast_zero] at hk'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  linarith [hk'.1]

private lemma angularLongChordCountAt_one_eq_card_indices (n : ℕ) [NeZero n] :
    angularLongChordCountAt n 1 = (angularLongIndicesAtOne n).card := by
  classical
  let lhs := (angularLongChords n).filter (fun c ↦ (1 : Circle) ∈ c.1)
  let rhs := angularLongIndicesAtOne n
  change lhs.card = rhs.card
  symm
  refine Finset.card_bij (s := rhs) (t := lhs)
    (fun k hk ↦ mkChord (circle_exp_root_ne_one (val_ne_zero_of_mem_angularLongIndicesAtOne hk)))
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_) (fun c hc ↦ ?_)
  · have hne := circle_exp_root_ne_one (val_ne_zero_of_mem_angularLongIndicesAtOne hk)
    have hlong : IsLongChord (mkChord hne) :=
      (isLongChord_one_exp_iff k hne).mpr (mem_angularLongIndicesAtOne_iff.mp hk)
    exact Finset.mem_filter.mpr ⟨(mem_angularLongChords_iff n _).mpr
      ⟨mkChord_mem_angularSampleSpace hne (one_mem_nthRootsOfUnityCircle n)
        (circle_exp_root_mem_nthRoots k), hlong⟩, Sym2.mem_mk_left _ _⟩
  · have hsym : s((1 : Circle), Circle.exp (2 * Real.pi * (k₁ : ℝ) / n)) =
        s((1 : Circle), Circle.exp (2 * Real.pi * (k₂ : ℝ) / n)) :=
      congrArg Subtype.val hEq
    rcases Sym2.eq_iff.mp hsym with ⟨_, hQeq⟩ | ⟨_, h1eq⟩
    · exact circle_exp_root_eq_imp hQeq
    · exact absurd h1eq.symm
        (circle_exp_root_ne_one (val_ne_zero_of_mem_angularLongIndicesAtOne hk₁))
  · simp only [lhs, Finset.mem_filter, mem_angularLongChords_iff,
      mem_angularSampleSpace_iff] at hc
    rcases hc with ⟨⟨hroots, hlong⟩, h1mem⟩
    rcases c with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ A B =>
      simp only [Sym2.mem_iff] at h1mem
      have hAB : A ≠ B := by simpa [Sym2.mk_isDiag_iff] using hs
      have hpair : ∃ Q : Circle, ∃ hQ : (1 : Circle) ≠ Q,
          Q ∈ nthRootsOfUnityCircle n ∧ IsLongChord (mkChord hQ) ∧
            (⟨s(A, B), hs⟩ : Chord) = mkChord hQ := by
        rcases h1mem with rfl | rfl
        · exact ⟨B, hAB, hroots B (Sym2.mem_mk_right _ _), hlong, rfl⟩
        · refine ⟨A, hAB.symm, hroots A (Sym2.mem_mk_left _ _), ?_, Subtype.ext Sym2.eq_swap⟩
          rw [mkChord_symm hAB]
          exact hlong
      rcases hpair with ⟨Q, hQ, hQmem, hQlong, hceq⟩
      rcases exists_circle_exp_of_mem_nthRoots hQmem with ⟨k, rfl⟩
      exact ⟨k, mem_angularLongIndicesAtOne_iff.mpr
        ((isLongChord_one_exp_iff k hQ).mp hQlong), hceq.symm⟩

private lemma angularLongChordCountAt_one_eq_sub {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    angularLongChordCountAt n 1 = (2 * n + 2) / 3 - n / 3 - 1 := by
  classical
  rw [angularLongChordCountAt_one_eq_card_indices]
  let w : ℕ := n / 3
  let z : ℕ := (2 * n + 2) / 3
  have hz_ge : 2 ≤ z := by omega
  have hz_le : z ≤ n := by omega
  have hw_lt : w < z := by omega
  have hiff : ∀ k : Fin n,
      k ∈ angularLongIndicesAtOne n ↔ (k : ℕ) ∈ Finset.Icc (w + 1) (z - 1) := by
    intro k
    simp only [angularLongIndicesAtOne, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rw [div_lt_iff₀ (by norm_num)] at h1
      rw [lt_div_iff₀ (by norm_num)] at h2
      have h1' : n < (k : ℕ) * 3 := by exact_mod_cast h1
      have h2' : (k : ℕ) * 3 < 2 * n := by exact_mod_cast h2
      omega
    · rintro ⟨h1, h2⟩
      have h1' : (n : ℝ) < (k : ℝ) * 3 := by exact_mod_cast (show n < (k : ℕ) * 3 by omega)
      have h2' : (k : ℝ) * 3 < 2 * (n : ℝ) := by exact_mod_cast (show (k : ℕ) * 3 < 2 * n by omega)
      exact ⟨by rw [div_lt_iff₀ (by norm_num)]; linarith,
        by rw [lt_div_iff₀ (by norm_num)]; linarith⟩
  have hcard : (angularLongIndicesAtOne n).card = (Finset.Icc (w + 1) (z - 1)).card := by
    refine Finset.card_bij (fun k _ ↦ (k : ℕ)) (fun k hk ↦ (hiff k).mp hk)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
    have hm_le : m ≤ z - 1 := (Finset.mem_Icc.mp hm).2
    have hm_lt : m < n := by omega
    exact ⟨⟨m, hm_lt⟩, (hiff ⟨m, hm_lt⟩).mpr hm, rfl⟩
  rw [hcard, Nat.card_Icc]
  omega

/-- Equation (1) (`eq:less`): for $n \ge 2$, the arc length $(2\pi / n)(\ell_1 - 1)$
between the extremal long-chord endpoints from $P = 1$ is strictly less than $2\pi / 3$. -/
theorem angularLongChordCountAt_one_lt_bound {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (2 * Real.pi / (n : ℝ)) * ((angularLongChordCountAt n 1 : ℝ) - 1) < 2 * Real.pi / 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hstep : 0 < 2 * Real.pi / (n : ℝ) := div_pos (by positivity) hn_pos
  rcases Nat.eq_zero_or_pos (angularLongChordCountAt n 1) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have hneg : (2 * Real.pi / (n : ℝ)) * ((0 : ℝ) - 1) < 0 := by nlinarith
    have hpos' : (0 : ℝ) < 2 * Real.pi / 3 := by positivity
    linarith
  · rw [angularLongChordCountAt_one_eq_sub hn] at hpos ⊢
    let w : ℕ := n / 3
    let z : ℕ := (2 * n + 2) / 3
    have hwz : w + 2 ≤ z := by omega
    have hcast : (((z - w - 1 : ℕ) : ℝ) - 1) = ((z - 1 : ℕ) : ℝ) - ((w + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_add, Nat.cast_one]
      ring
    have hw_gt : (n : ℝ) / 3 < ((w + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by norm_num)]
      exact_mod_cast (show n < (w + 1) * 3 by omega)
    have hz_lt : ((z - 1 : ℕ) : ℝ) < 2 * (n : ℝ) / 3 := by
      rw [lt_div_iff₀ (by norm_num)]
      exact_mod_cast (show (z - 1) * 3 < 2 * n by omega)
    change (2 * Real.pi / (n : ℝ)) * (((z - w - 1 : ℕ) : ℝ) - 1) < 2 * Real.pi / 3
    rw [hcast]
    have hdiff : ((z - 1 : ℕ) : ℝ) - ((w + 1 : ℕ) : ℝ) < (n : ℝ) / 3 := by linarith
    calc (2 * Real.pi / (n : ℝ)) * (((z - 1 : ℕ) : ℝ) - ((w + 1 : ℕ) : ℝ))
        < (2 * Real.pi / (n : ℝ)) * ((n : ℝ) / 3) := mul_lt_mul_of_pos_left hdiff hstep
      _ = 2 * Real.pi / 3 := by field_simp [ne_of_gt hn_pos]

/-- Equation (2) (`eq:more`): for $n \ge 2$, the arc length $(2\pi / n)(\ell_1 + 1)$
between the bounding short-chord endpoints from $P = 1$ is at least $2\pi / 3$. -/
theorem angularLongChordCountAt_one_ge_bound {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    2 * Real.pi / 3 ≤
      (2 * Real.pi / (n : ℝ)) * ((angularLongChordCountAt n 1 : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hstep : 0 < 2 * Real.pi / (n : ℝ) := div_pos (by positivity) hn_pos
  rw [angularLongChordCountAt_one_eq_sub hn]
  let w : ℕ := n / 3
  let z : ℕ := (2 * n + 2) / 3
  have hwz : w + 1 ≤ z := by omega
  have hcast : (((z - w - 1 : ℕ) : ℝ) + 1) = (z : ℝ) - (w : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hw_le : (w : ℝ) ≤ (n : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show w * 3 ≤ n by omega)
  have hz_ge : 2 * (n : ℝ) / 3 ≤ (z : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show 2 * n ≤ z * 3 by omega)
  change 2 * Real.pi / 3 ≤ (2 * Real.pi / (n : ℝ)) * (((z - w - 1 : ℕ) : ℝ) + 1)
  rw [hcast]
  have hdiff : (n : ℝ) / 3 ≤ (z : ℝ) - (w : ℝ) := by linarith
  calc 2 * Real.pi / 3
      = (2 * Real.pi / (n : ℝ)) * ((n : ℝ) / 3) := by field_simp [ne_of_gt hn_pos]
    _ ≤ (2 * Real.pi / (n : ℝ)) * ((z : ℝ) - (w : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiff (le_of_lt hstep)

private noncomputable def rotateChord (A : Circle) (c : Chord) : Chord :=
  ⟨c.1.map (A * ·), fun hd ↦ c.2 ((Sym2.isDiag_map (mul_right_injective A)).mp hd)⟩

private lemma chordLength_rotateChord (A : Circle) (c : Chord) :
    chordLength (rotateChord A c) = chordLength c := by
  rcases c with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ X Y =>
    change dist ((A * X : Circle) : ℂ) ((A * Y : Circle) : ℂ) = dist (X : ℂ) (Y : ℂ)
    simp only [Circle.coe_mul, Complex.dist_eq]
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]

private lemma isLongChord_rotateChord_iff (A : Circle) (c : Chord) :
    IsLongChord (rotateChord A c) ↔ IsLongChord c := by
  rw [isLongChord_def, isLongChord_def, chordLength_rotateChord]

private lemma rotateChord_inv_rotateChord (A : Circle) (c : Chord) :
    rotateChord A⁻¹ (rotateChord A c) = c := by
  apply Subtype.ext
  change (c.1.map (A * ·)).map (A⁻¹ * ·) = c.1
  rw [Sym2.map_map]
  have hid : ((A⁻¹ * ·) ∘ (A * ·)) = id := by funext X; simp
  rw [hid, Sym2.map_id]
  rfl

private lemma rotateChord_rotateChord_inv (A : Circle) (c : Chord) :
    rotateChord A (rotateChord A⁻¹ c) = c := by
  simpa using rotateChord_inv_rotateChord A⁻¹ c

private lemma mem_rotateChord_iff (A B : Circle) (c : Chord) :
    A * B ∈ (rotateChord A c).1 ↔ B ∈ c.1 := by
  rcases c with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ X Y => simp [rotateChord, Sym2.mem_iff]

/-- By rotational symmetry of $R_n$, every $n$-th root of unity $A \in R_n$ is an endpoint
of the same number $\ell_A = \ell_1$ of long chords in $\Omega_n$. -/
theorem angularLongChordCountAt_eq_one {n : ℕ} [NeZero n] {A : Circle}
    (hA : A ∈ nthRootsOfUnityCircle n) :
    angularLongChordCountAt n A = angularLongChordCountAt n 1 := by
  classical
  let s1 := (angularLongChords n).filter (fun c ↦ (1 : Circle) ∈ c.1)
  let sA := (angularLongChords n).filter (fun c ↦ A ∈ c.1)
  change sA.card = s1.card
  symm
  refine Finset.card_bij (s := s1) (t := sA) (fun c _ ↦ rotateChord A c) (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ hEq ↦ ?_) (fun c hc ↦ ?_)
  · simp only [s1, sA, Finset.mem_filter, mem_angularLongChords_iff,
      mem_angularSampleSpace_iff] at hc ⊢
    rcases hc with ⟨⟨hroots, hlong⟩, h1mem⟩
    refine ⟨⟨?_, (isLongChord_rotateChord_iff A c).mpr hlong⟩, ?_⟩
    · intro Z hZ
      rcases Sym2.mem_map.mp hZ with ⟨X, hX, rfl⟩
      exact mul_mem_nthRootsOfUnityCircle hA (hroots X hX)
    · simpa using (mem_rotateChord_iff A 1 c).mpr h1mem
  · calc c₁ = rotateChord A⁻¹ (rotateChord A c₁) := (rotateChord_inv_rotateChord A c₁).symm
      _ = rotateChord A⁻¹ (rotateChord A c₂) := by rw [hEq]
      _ = c₂ := rotateChord_inv_rotateChord A c₂
  · simp only [s1, sA, Finset.mem_filter, mem_angularLongChords_iff,
      mem_angularSampleSpace_iff] at hc ⊢
    rcases hc with ⟨⟨hroots, hlong⟩, hAmem⟩
    refine ⟨rotateChord A⁻¹ c, ⟨⟨?_, (isLongChord_rotateChord_iff A⁻¹ c).mpr hlong⟩, ?_⟩,
      rotateChord_rotateChord_inv A c⟩
    · intro Z hZ
      rcases Sym2.mem_map.mp hZ with ⟨X, hX, rfl⟩
      exact mul_mem_nthRootsOfUnityCircle (inv_mem_nthRootsOfUnityCircle hA) (hroots X hX)
    · have h1 : A⁻¹ * A ∈ (rotateChord A⁻¹ c).1 := (mem_rotateChord_iff A⁻¹ A c).mpr hAmem
      simpa using h1

/-- Lower bound $n/3 - 1 \le \ell_A$ on the number of long chords in $\Omega_n$ incident to
any root $A \in R_n$ ($n \ge 2$). -/
theorem le_angularLongChordCountAt {n : ℕ} [NeZero n] (hn : 2 ≤ n) {A : Circle}
    (hA : A ∈ nthRootsOfUnityCircle n) :
    (n : ℝ) / 3 - 1 ≤ (angularLongChordCountAt n A : ℝ) := by
  rw [angularLongChordCountAt_eq_one hA]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hstep : 0 < 2 * Real.pi / (n : ℝ) := div_pos (by positivity) hn_pos
  have hmul : (2 * Real.pi / (n : ℝ)) * ((n : ℝ) / 3) ≤
      (2 * Real.pi / (n : ℝ)) * ((angularLongChordCountAt n 1 : ℝ) + 1) := by
    calc (2 * Real.pi / (n : ℝ)) * ((n : ℝ) / 3)
        = 2 * Real.pi / 3 := by field_simp [ne_of_gt hn_pos]
      _ ≤ (2 * Real.pi / (n : ℝ)) * ((angularLongChordCountAt n 1 : ℝ) + 1) :=
          angularLongChordCountAt_one_ge_bound hn
  have hle : (n : ℝ) / 3 ≤ (angularLongChordCountAt n 1 : ℝ) + 1 :=
    (mul_le_mul_iff_of_pos_left hstep).mp hmul
  linarith

/-- Upper bound $\ell_A < n/3 + 1$ on the number of long chords in $\Omega_n$ incident to
any root $A \in R_n$ ($n \ge 2$). -/
theorem angularLongChordCountAt_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) {A : Circle}
    (hA : A ∈ nthRootsOfUnityCircle n) :
    (angularLongChordCountAt n A : ℝ) < (n : ℝ) / 3 + 1 := by
  rw [angularLongChordCountAt_eq_one hA]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hstep : 0 < 2 * Real.pi / (n : ℝ) := div_pos (by positivity) hn_pos
  have hmul : (2 * Real.pi / (n : ℝ)) * ((angularLongChordCountAt n 1 : ℝ) - 1) <
      (2 * Real.pi / (n : ℝ)) * ((n : ℝ) / 3) := by
    calc (2 * Real.pi / (n : ℝ)) * ((angularLongChordCountAt n 1 : ℝ) - 1)
        < 2 * Real.pi / 3 := angularLongChordCountAt_one_lt_bound hn
      _ = (2 * Real.pi / (n : ℝ)) * ((n : ℝ) / 3) := by field_simp [ne_of_gt hn_pos]
  have hlt : (angularLongChordCountAt n 1 : ℝ) - 1 < (n : ℝ) / 3 :=
    (mul_lt_mul_iff_of_pos_left hstep).mp hmul
  linarith

/-- Double counting of endpoints of long chords in $\Omega_n$:
$2 \mathcal{L} = \sum_{A \in R_n} \ell_A$. -/
theorem two_mul_card_angularLongChords (n : ℕ) :
    2 * (angularLongChords n).card =
      ∑ A ∈ nthRootsOfUnityCircle n, angularLongChordCountAt n A := by
  classical
  have hpair : ∀ c ∈ angularLongChords n,
      (∑ A ∈ nthRootsOfUnityCircle n, if A ∈ c.1 then (1 : ℕ) else 0) = 2 := by
    intro c hc
    rw [mem_angularLongChords_iff, mem_angularSampleSpace_iff] at hc
    rcases c with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ X Y =>
      have hXY : X ≠ Y := by simpa [Sym2.mk_isDiag_iff] using hs
      have hX : X ∈ nthRootsOfUnityCircle n := hc.1 X (Sym2.mem_mk_left _ _)
      have hY : Y ∈ nthRootsOfUnityCircle n := hc.1 Y (Sym2.mem_mk_right _ _)
      have hfilter : (nthRootsOfUnityCircle n).filter (fun A ↦ A ∈ s(X, Y)) = {X, Y} := by
        ext A
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro (rfl | rfl) <;> simp [hX, hY]⟩
      simp only [Finset.sum_boole, Nat.cast_id, hfilter, Finset.card_pair hXY]
  calc 2 * (angularLongChords n).card
      = ∑ _c ∈ angularLongChords n, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ c ∈ angularLongChords n,
          ∑ A ∈ nthRootsOfUnityCircle n, if A ∈ c.1 then (1 : ℕ) else 0 :=
          (Finset.sum_congr rfl hpair).symm
    _ = ∑ A ∈ nthRootsOfUnityCircle n,
          ∑ c ∈ angularLongChords n, if A ∈ c.1 then (1 : ℕ) else 0 :=
          Finset.sum_comm
    _ = ∑ A ∈ nthRootsOfUnityCircle n, angularLongChordCountAt n A := by
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          simp [angularLongChordCountAt, Finset.sum_boole]

/-- Equation (3): the total number $\mathcal{L}$ of long chords in $\Omega_n$ satisfies
$\mathcal{L} = \frac{1}{2} \sum_{A \in R_n} \ell_A$. -/
theorem card_angularLongChords_eq_half_sum (n : ℕ) :
    ((angularLongChords n).card : ℝ) =
      (1 / 2) * ∑ A ∈ nthRootsOfUnityCircle n, (angularLongChordCountAt n A : ℝ) := by
  have hreal : (2 : ℝ) * ((angularLongChords n).card : ℝ) =
      ∑ A ∈ nthRootsOfUnityCircle n, (angularLongChordCountAt n A : ℝ) := by
    exact_mod_cast two_mul_card_angularLongChords n
  linarith

/-- Lower bound in Equation (4) (`eq:bounds`):
$\frac{n}{2}\left(\frac{n}{3} - 1\right) \le \mathcal{L}$ for $n \ge 2$. -/
theorem le_card_angularLongChords {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (n : ℝ) / 2 * ((n : ℝ) / 3 - 1) ≤ ((angularLongChords n).card : ℝ) := by
  rw [card_angularLongChords_eq_half_sum]
  have hsum : (n : ℝ) * ((n : ℝ) / 3 - 1) ≤
      ∑ A ∈ nthRootsOfUnityCircle n, (angularLongChordCountAt n A : ℝ) := by
    calc (n : ℝ) * ((n : ℝ) / 3 - 1)
        = ∑ _A ∈ nthRootsOfUnityCircle n, ((n : ℝ) / 3 - 1) := by
            rw [Finset.sum_const, card_nthRootsOfUnityCircle, nsmul_eq_mul]
      _ ≤ ∑ A ∈ nthRootsOfUnityCircle n, (angularLongChordCountAt n A : ℝ) :=
            Finset.sum_le_sum fun A hA ↦ le_angularLongChordCountAt hn hA
  linarith

/-- Upper bound in Equation (4) (`eq:bounds`):
$\mathcal{L} < \frac{n}{2}\left(\frac{n}{3} + 1\right)$ for $n \ge 2$. -/
theorem card_angularLongChords_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((angularLongChords n).card : ℝ) < (n : ℝ) / 2 * ((n : ℝ) / 3 + 1) := by
  rw [card_angularLongChords_eq_half_sum]
  have hne : (nthRootsOfUnityCircle n).Nonempty := ⟨1, one_mem_nthRootsOfUnityCircle n⟩
  have hsum : (∑ A ∈ nthRootsOfUnityCircle n, (angularLongChordCountAt n A : ℝ)) <
      (n : ℝ) * ((n : ℝ) / 3 + 1) := by
    calc (∑ A ∈ nthRootsOfUnityCircle n, (angularLongChordCountAt n A : ℝ))
        < ∑ _A ∈ nthRootsOfUnityCircle n, ((n : ℝ) / 3 + 1) :=
            Finset.sum_lt_sum_of_nonempty hne fun A hA ↦ angularLongChordCountAt_lt hn hA
      _ = (n : ℝ) * ((n : ℝ) / 3 + 1) := by
            rw [Finset.sum_const, card_nthRootsOfUnityCircle, nsmul_eq_mul]
  linarith

/-- Equation (5): the uniform probability of selecting a long chord from $\Omega_n$ is
$P[E] = \mathcal{L} / \binom{n}{2}$. -/
theorem uniformChordProb_angularSampleSpace_eq (n : ℕ) [NeZero n] :
    uniformChordProb (angularSampleSpace n) =
      ((angularLongChords n).card : ℝ) / (Nat.choose n 2 : ℝ) := by
  classical
  rw [uniformChordProb_eq_card_div, card_angularSampleSpace]
  rfl

private lemma choose_two_cast_real {n : ℕ} (hn : 2 ≤ n) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hreal : (2 : ℝ) * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (2 : ℝ) * (Nat.choose n 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  linarith

/-- Lower bound in Equation (6):
$\frac{n/3 - 1}{n - 1} \le P[E]$ for $n \ge 2$. -/
theorem le_uniformChordProb_angularSampleSpace {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((n : ℝ) / 3 - 1) / ((n : ℝ) - 1) ≤ uniformChordProb (angularSampleSpace n) := by
  rw [uniformChordProb_angularSampleSpace_eq, choose_two_cast_real hn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) / 2 := by positivity
  calc ((n : ℝ) / 3 - 1) / ((n : ℝ) - 1)
      = ((n : ℝ) / 2 * ((n : ℝ) / 3 - 1)) / ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hnm1_pos]
    _ ≤ ((angularLongChords n).card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) / 2) :=
          div_le_div_of_nonneg_right (le_card_angularLongChords hn) (le_of_lt hden_pos)

/-- Upper bound in Equation (6):
$P[E] < \frac{n/3 + 1}{n - 1}$ for $n \ge 2$. -/
theorem uniformChordProb_angularSampleSpace_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    uniformChordProb (angularSampleSpace n) < ((n : ℝ) / 3 + 1) / ((n : ℝ) - 1) := by
  rw [uniformChordProb_angularSampleSpace_eq, choose_two_cast_real hn]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) / 2 := by positivity
  calc ((angularLongChords n).card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) / 2)
      < ((n : ℝ) / 2 * ((n : ℝ) / 3 + 1)) / ((n : ℝ) * ((n : ℝ) - 1) / 2) :=
          div_lt_div_of_pos_right (card_angularLongChords_lt hn) hden_pos
    _ = ((n : ℝ) / 3 + 1) / ((n : ℝ) - 1) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hnm1_pos]

private lemma tendsto_linear_div_sub_one (a : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) / 3 + a) / ((n : ℝ) - 1))
      Filter.atTop (nhds (1 / 3)) := by
  have hrew : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) / 3 + a) / ((n : ℝ) - 1) = 1 / 3 + (a + 1 / 3) * ((n : ℝ) - 1)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hnm1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp [hnm1]
    ring
  rw [Filter.tendsto_congr' hrew]
  have hsub : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsub
  simpa using tendsto_const_nhds.add (hinv.const_mul (a + 1 / 3))

/-- Main limit theorem of Section 2: as $n \to \infty$, the uniform probability of selecting a
long chord in the angular separation discretization converges to $1/3$. -/
theorem tendsto_uniformChordProb_angularSampleSpace :
    Filter.Tendsto (fun n : ℕ ↦ uniformChordProb (angularSampleSpace n))
      Filter.atTop (nhds (1 / 3)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [sub_eq_add_neg] using tendsto_linear_div_sub_one (-1))
    (tendsto_linear_div_sub_one 1) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have : NeZero n := ⟨by omega⟩
    exact le_uniformChordProb_angularSampleSpace hn
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have : NeZero n := ⟨by omega⟩
    exact le_of_lt (uniformChordProb_angularSampleSpace_lt hn)

/-- Main limit theorem of Section 2 indexed by positive integers $n \in \mathbb{N}_+$. -/
theorem tendsto_uniformChordProb_angularSampleSpace_pnat :
    Filter.Tendsto (fun n : ℕ+ ↦ uniformChordProb (angularSampleSpace n))
      Filter.atTop (nhds (1 / 3)) := by
  refine tendsto_uniformChordProb_angularSampleSpace.comp ?_
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ ?_⟩
  exact le_trans (Nat.le_succ b) hn

end Papers.arxiv_2608_14970
