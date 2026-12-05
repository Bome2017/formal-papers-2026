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
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Discretization of the Radial Method

Formalization of Section 3 ("Discretization of the Radial Method") of Churchill and Williams
(`arXiv:2608.14970`):

## Main declarations

- `radialMidpoint`: the $m - 1$ evenly spaced points $(j/m) A$ on the radius $\overline{OA}$
  for $A \in S^1$ and $1 \leq j \leq m - 1$.
- `radialChordSetAt`, `card_radialChordSetAt`: the set $\mathcal{C}_A$ of $m - 1$ chords with
  midpoints on $\overline{OA}$ and pairwise disjointness across distinct radii.
- `radialLongChordCountAt`, `radialLongChordCountAt_eq`, `radialLongChordCountAt_bounds`: exact
  count $\ell_A = \lceil m/2 \rceil - 1$ and two-sided bounds on long chords along $\overline{OA}$.
- `radialSampleSpace`, `card_radialSampleSpace`: the sample space
  $\Omega_{m,n} = \bigcup_{A \in R_n} \mathcal{C}_A$ of cardinality $(m - 1)n$.
- `radialLongChords`, `card_radialLongChords_bounds`: the long-chord count $\mathcal{L}$ in
  $\Omega_{m,n}$ and its two-sided bounds $n(\lceil m/2 \rceil - 1) \leq \mathcal{L} < nm/2$.
- `uniformChordProb_radialSampleSpace_eq`, `uniformChordProb_radialSampleSpace_bounds`: exact
  probability $P[E] = \mathcal{L}/((m-1)n)$ and squeeze bounds.
- `tendsto_uniformChordProb_radialSampleSpace_m`, `tendsto_uniformChordProb_radialSampleSpace`:
  convergence $P[E] \to 1/2$ both for fixed $n$ as $m \to \infty$ and jointly as $m, n \to \infty$.

## Source correspondence

- `pmetemplate03.tex`, Section 3 (lines 226–284), equations
  `(7)`–`(12)`.
-/

public section

namespace Papers.arxiv_2608_14970

open Complex Real Filter Topology

/-- The $j$-th evenly spaced point $\frac{j}{m} A \in \mathbb{C}$ along the radius $\overline{OA}$
from the origin $O$ to $A \in S^1$. -/
@[expose] noncomputable def radialMidpoint (m : ℕ) (A : Circle) (j : ℕ) : ℂ :=
  ((j : ℝ) / (m : ℝ)) * (A : ℂ)

theorem radialMidpoint_def (m : ℕ) (A : Circle) (j : ℕ) :
    radialMidpoint m A j = ((j : ℝ) / (m : ℝ)) * (A : ℂ) :=
  rfl

@[simp]
theorem radialMidpoint_one (m j : ℕ) :
    radialMidpoint m (1 : Circle) j = ((j : ℝ) / (m : ℝ) : ℂ) := by
  simp [radialMidpoint_def]

@[simp]
theorem norm_radialMidpoint (m : ℕ) (A : Circle) (j : ℕ) :
    ‖radialMidpoint m A j‖ = (j : ℝ) / (m : ℝ) := by
  rw [radialMidpoint_def, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_natCast, Real.norm_natCast, Circle.norm_coe, mul_one]

theorem radialMidpoint_ne_zero {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (A : Circle) :
    radialMidpoint m A j ≠ 0 := by
  rw [radialMidpoint_def]
  have hj : ((j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hm0 : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hA : (A : ℂ) ≠ 0 := Circle.coe_ne_zero A
  exact mul_ne_zero (div_ne_zero hj hm0) hA

theorem norm_radialMidpoint_lt_one {m j : ℕ} (hm : 2 ≤ m) (hjm : j ≤ m - 1) (A : Circle) :
    ‖radialMidpoint m A j‖ < 1 := by
  rw [norm_radialMidpoint, div_lt_one (by positivity)]
  exact Nat.cast_lt.mpr (by omega)

theorem radialMidpoint_injective_left {m : ℕ} (hm : 2 ≤ m) (A : Circle) :
    Function.Injective (radialMidpoint m A) := by
  intro j₁ j₂ h
  have hnorm : ‖radialMidpoint m A j₁‖ = ‖radialMidpoint m A j₂‖ := congrArg norm h
  rw [norm_radialMidpoint, norm_radialMidpoint] at hnorm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Nat.cast_injective ((div_left_inj₀ hm0).mp hnorm)

theorem radialMidpoint_eq_iff {m j₁ j₂ : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j₁) (hj2 : 1 ≤ j₂)
    (A₁ A₂ : Circle) :
    radialMidpoint m A₁ j₁ = radialMidpoint m A₂ j₂ ↔ A₁ = A₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hnorm : ‖radialMidpoint m A₁ j₁‖ = ‖radialMidpoint m A₂ j₂‖ := congrArg norm h
    rw [norm_radialMidpoint, norm_radialMidpoint] at hnorm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj_eq : j₁ = j₂ := Nat.cast_injective ((div_left_inj₀ hm0).mp hnorm)
    subst hj_eq
    rw [radialMidpoint_def, radialMidpoint_def] at h
    have hcoeff : ((j₁ : ℝ) : ℂ) / ((m : ℝ) : ℂ) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
        (Complex.ofReal_ne_zero.mpr hm0)
    have hA_coe : (A₁ : ℂ) = (A₂ : ℂ) := mul_left_cancel₀ hcoeff h
    exact ⟨Subtype.ext hA_coe, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The finite set $\mathcal{C}_A$ of $m - 1$ chords of $S^1$ whose midpoints are the evenly
spaced points $(j/m) A$ ($1 \leq j \leq m - 1$) along the radius $\overline{OA}$. -/
noncomputable def radialChordSetAt (m : ℕ) (hm : 2 ≤ m) (A : Circle) : Finset Chord := by
  classical
  exact (Finset.Icc 1 (m - 1)).attach.image fun j ↦
    chordOfMidpoint (radialMidpoint m A j.1)
      (radialMidpoint_ne_zero hm (Finset.mem_Icc.mp j.2).1 A)
      (norm_radialMidpoint_lt_one hm (Finset.mem_Icc.mp j.2).2 A)

theorem chordOfMidpoint_radialMidpoint_mem_radialChordSetAt {m j : ℕ} (hm : 2 ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) (A : Circle) :
    chordOfMidpoint (radialMidpoint m A j)
      (radialMidpoint_ne_zero hm hj1 A)
      (norm_radialMidpoint_lt_one hm hjm A) ∈ radialChordSetAt m hm A := by
  classical
  rw [radialChordSetAt, Finset.mem_image]
  refine ⟨⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩⟩, Finset.mem_attach _ _, rfl⟩

theorem mem_radialChordSetAt_iff {m : ℕ} (hm : 2 ≤ m) (A : Circle) (c : Chord) :
    c ∈ radialChordSetAt m hm A ↔
      ∃ j ∈ Finset.Icc 1 (m - 1), chordMidpoint c = radialMidpoint m A j := by
  classical
  rw [radialChordSetAt, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, hj⟩, _, rfl⟩
    exact ⟨j, hj, chordMidpoint_chordOfMidpoint _ _ _⟩
  · rintro ⟨j, hj, hmid⟩
    refine ⟨⟨j, hj⟩, Finset.mem_attach _ _, ?_⟩
    have hj_mem := Finset.mem_Icc.mp hj
    apply chordMidpoint_injOn_ne_zero
    · rw [chordMidpoint_chordOfMidpoint]
      exact radialMidpoint_ne_zero hm hj_mem.1 A
    · rw [chordMidpoint_chordOfMidpoint, hmid]

private lemma radialChordMap_injective (m : ℕ) (hm : 2 ≤ m) (A : Circle) :
    Function.Injective fun j : {j // j ∈ Finset.Icc 1 (m - 1)} ↦
      chordOfMidpoint (radialMidpoint m A j.1)
        (radialMidpoint_ne_zero hm (Finset.mem_Icc.mp j.2).1 A)
        (norm_radialMidpoint_lt_one hm (Finset.mem_Icc.mp j.2).2 A) := by
  intro j₁ j₂ h
  have hmid : radialMidpoint m A j₁.1 = radialMidpoint m A j₂.1 := by
    simpa only [chordMidpoint_chordOfMidpoint] using congrArg chordMidpoint h
  exact Subtype.ext (radialMidpoint_injective_left hm A hmid)

theorem card_radialChordSetAt (m : ℕ) (hm : 2 ≤ m) (A : Circle) :
    (radialChordSetAt m hm A).card = m - 1 := by
  classical
  rw [radialChordSetAt, Finset.card_image_of_injective _ (radialChordMap_injective m hm A),
    Finset.card_attach, Nat.card_Icc]
  omega

theorem pairwiseDisjoint_radialChordSetAt (m : ℕ) (hm : 2 ≤ m) (S : Set Circle) :
    S.PairwiseDisjoint (radialChordSetAt m hm) := by
  intro A₁ _ A₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rcases (mem_radialChordSetAt_iff hm A₁ c).mp hc₁ with ⟨j₁, hj₁, hmid₁⟩
  rcases (mem_radialChordSetAt_iff hm A₂ c).mp hc₂ with ⟨j₂, hj₂, hmid₂⟩
  have heq : radialMidpoint m A₁ j₁ = radialMidpoint m A₂ j₂ := hmid₁.symm.trans hmid₂
  have hA := ((radialMidpoint_eq_iff hm (Finset.mem_Icc.mp hj₁).1
    (Finset.mem_Icc.mp hj₂).1 A₁ A₂).mp heq).1
  exact hne hA

/-- Along a radius $\overline{OA}$, the point $(j/m) A$ is the midpoint of a long chord if and
only if $j/m < 1/2$. -/
theorem isLongChord_chordOfMidpoint_radialMidpoint_iff {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) (A : Circle) :
    IsLongChord (chordOfMidpoint (radialMidpoint m A j)
      (radialMidpoint_ne_zero hm hj1 A)
      (norm_radialMidpoint_lt_one hm hjm A)) ↔
      (j : ℝ) / (m : ℝ) < 1 / 2 := by
  rw [isLongChord_iff_norm_midpoint_lt_half, chordMidpoint_chordOfMidpoint, norm_radialMidpoint]

private lemma radialMidpoint_div_lt_half_iff {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    (j : ℝ) / (m : ℝ) < 1 / 2 ↔ (j : ℝ) < (m : ℝ) / 2 := by
  rw [div_lt_iff₀ (by positivity), div_mul_eq_mul_div, one_mul]

private lemma lt_half_iff_le_ceil_half_sub_one {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    (j : ℝ) < (m : ℝ) / 2 ↔ j ≤ Nat.ceil ((m : ℝ) / 2) - 1 := by
  have hceil_pos : 1 ≤ Nat.ceil ((m : ℝ) / 2) := Nat.ceil_pos.mpr (by positivity)
  rw [← Nat.lt_ceil]
  omega

theorem isLongChord_chordOfMidpoint_radialMidpoint_iff_lt_half {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) (A : Circle) :
    IsLongChord (chordOfMidpoint (radialMidpoint m A j)
      (radialMidpoint_ne_zero hm hj1 A)
      (norm_radialMidpoint_lt_one hm hjm A)) ↔
      (j : ℝ) < (m : ℝ) / 2 := by
  rw [isLongChord_chordOfMidpoint_radialMidpoint_iff hm hj1 hjm A,
    radialMidpoint_div_lt_half_iff hm j]

theorem isLongChord_chordOfMidpoint_radialMidpoint_iff_le {m j : ℕ}
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) (A : Circle) :
    IsLongChord (chordOfMidpoint (radialMidpoint m A j)
      (radialMidpoint_ne_zero hm hj1 A)
      (norm_radialMidpoint_lt_one hm hjm A)) ↔
      j ≤ Nat.ceil ((m : ℝ) / 2) - 1 := by
  rw [isLongChord_chordOfMidpoint_radialMidpoint_iff_lt_half hm hj1 hjm A,
    lt_half_iff_le_ceil_half_sub_one hm j]

private lemma ceil_half_sub_one_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.ceil ((m : ℝ) / 2) - 1 ≤ m - 1 := by
  have hle : Nat.ceil ((m : ℝ) / 2) ≤ m := Nat.ceil_le.mpr (by linarith)
  omega

/-- The count $\ell_A$ of long chords of $S^1$ with midpoints among the $m - 1$ evenly spaced
points along the radius $\overline{OA}$. -/
noncomputable def radialLongChordCountAt (m : ℕ) (hm : 2 ≤ m) (A : Circle) : ℕ := by
  classical
  exact ((radialChordSetAt m hm A).filter IsLongChord).card

/-- Exact formula $\ell_A = \lceil m/2 \rceil - 1$ for the number of long chords along the radius
$\overline{OA}$. -/
theorem radialLongChordCountAt_eq (m : ℕ) (hm : 2 ≤ m) (A : Circle) :
    radialLongChordCountAt m hm A = Nat.ceil ((m : ℝ) / 2) - 1 := by
  classical
  rw [radialLongChordCountAt]
  have hcard :
      ((radialChordSetAt m hm A).filter IsLongChord).card =
        (Finset.Icc 1 (Nat.ceil ((m : ℝ) / 2) - 1)).card := by
    refine Finset.card_bij
      (fun c _ ↦ Nat.floor (‖chordMidpoint c‖ * (m : ℝ)))
      ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      rcases (mem_radialChordSetAt_iff hm A c).mp hc.1 with ⟨j, hj, hmid⟩
      have hj_mem := Finset.mem_Icc.mp hj
      have hc_eq : c = chordOfMidpoint (radialMidpoint m A j)
          (radialMidpoint_ne_zero hm hj_mem.1 A)
          (norm_radialMidpoint_lt_one hm hj_mem.2 A) := by
        apply chordMidpoint_injOn_ne_zero
        · rw [hmid]
          exact radialMidpoint_ne_zero hm hj_mem.1 A
        · rw [hmid, chordMidpoint_chordOfMidpoint]
      have hj_le : j ≤ Nat.ceil ((m : ℝ) / 2) - 1 := by
        rw [← isLongChord_chordOfMidpoint_radialMidpoint_iff_le hm hj_mem.1 hj_mem.2 A, ← hc_eq]
        exact hc.2
      have hidx : Nat.floor (‖chordMidpoint c‖ * (m : ℝ)) = j := by
        rw [hmid, norm_radialMidpoint, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
          Nat.floor_natCast]
      rw [hidx]
      exact Finset.mem_Icc.mpr ⟨hj_mem.1, hj_le⟩
    · intro c₁ hc₁ c₂ hc₂ hidx
      rw [Finset.mem_filter] at hc₁ hc₂
      rcases (mem_radialChordSetAt_iff hm A c₁).mp hc₁.1 with ⟨j₁, hj₁, hmid₁⟩
      rcases (mem_radialChordSetAt_iff hm A c₂).mp hc₂.1 with ⟨j₂, hj₂, hmid₂⟩
      have h1 : Nat.floor (‖chordMidpoint c₁‖ * (m : ℝ)) = j₁ := by
        rw [hmid₁, norm_radialMidpoint, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
          Nat.floor_natCast]
      have h2 : Nat.floor (‖chordMidpoint c₂‖ * (m : ℝ)) = j₂ := by
        rw [hmid₂, norm_radialMidpoint, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
          Nat.floor_natCast]
      have hj_eq : j₁ = j₂ := h1.symm.trans (hidx.trans h2)
      subst hj_eq
      apply chordMidpoint_injOn_ne_zero
      · rw [hmid₁]
        exact radialMidpoint_ne_zero hm (Finset.mem_Icc.mp hj₁).1 A
      · rw [hmid₁, hmid₂]
    · intro j hj
      have hj_mem := Finset.mem_Icc.mp hj
      have hjm : j ≤ m - 1 := le_trans hj_mem.2 (ceil_half_sub_one_le hm)
      refine ⟨chordOfMidpoint (radialMidpoint m A j)
        (radialMidpoint_ne_zero hm hj_mem.1 A)
        (norm_radialMidpoint_lt_one hm hjm A), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨chordOfMidpoint_radialMidpoint_mem_radialChordSetAt hm hj_mem.1 hjm A, ?_⟩
        rw [isLongChord_chordOfMidpoint_radialMidpoint_iff_le hm hj_mem.1 hjm A]
        exact hj_mem.2
      · rw [chordMidpoint_chordOfMidpoint, norm_radialMidpoint,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Nat.floor_natCast]
  rw [hcard, Nat.card_Icc]
  omega

/-- Two-sided bounds on $\ell_A$ for any $A \in S^1$:
$\lceil m/2 \rceil - 1 \leq \ell_A < m/2$. -/
theorem radialLongChordCountAt_bounds (m : ℕ) (hm : 2 ≤ m) (A : Circle) :
    (Nat.ceil ((m : ℝ) / 2) : ℝ) - 1 ≤ (radialLongChordCountAt m hm A : ℝ) ∧
      (radialLongChordCountAt m hm A : ℝ) < (m : ℝ) / 2 := by
  rw [radialLongChordCountAt_eq m hm A]
  have hceil_pos : 1 ≤ Nat.ceil ((m : ℝ) / 2) := Nat.ceil_pos.mpr (by positivity)
  have hcast : ((Nat.ceil ((m : ℝ) / 2) - 1 : ℕ) : ℝ) = (Nat.ceil ((m : ℝ) / 2) : ℝ) - 1 := by
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  rw [hcast]
  refine ⟨le_rfl, ?_⟩
  have hlt : (Nat.ceil ((m : ℝ) / 2) : ℝ) < (m : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/-- Two-sided bounds on $\ell_P$ along the fixed radius $\overline{OP}$ ($P = (1, 0) \in S^1$):
$\lceil m/2 \rceil - 1 \leq \ell_P < m/2$. -/
theorem radialLongChordCountAt_one_bounds (m : ℕ) (hm : 2 ≤ m) :
    (Nat.ceil ((m : ℝ) / 2) : ℝ) - 1 ≤ (radialLongChordCountAt m hm (1 : Circle) : ℝ) ∧
      (radialLongChordCountAt m hm (1 : Circle) : ℝ) < (m : ℝ) / 2 :=
  radialLongChordCountAt_bounds m hm (1 : Circle)

/-- The radial discretization sample space $\Omega_{m,n} = \bigcup_{A \in R_n} \mathcal{C}_A$
of $(m - 1)n$ chords of $S^1$. -/
noncomputable def radialSampleSpace (m n : ℕ) (hm : 2 ≤ m) : Finset Chord := by
  classical
  exact (nthRootsOfUnityCircle n).biUnion (radialChordSetAt m hm)

theorem mem_radialSampleSpace_iff (m n : ℕ) (hm : 2 ≤ m) (c : Chord) :
    c ∈ radialSampleSpace m n hm ↔
      ∃ A ∈ nthRootsOfUnityCircle n, c ∈ radialChordSetAt m hm A := by
  classical
  rw [radialSampleSpace, Finset.mem_biUnion]

theorem card_radialSampleSpace (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    (radialSampleSpace m n hm).card = (m - 1) * n := by
  classical
  rw [radialSampleSpace, Finset.card_biUnion (pairwiseDisjoint_radialChordSetAt m hm _)]
  simp [card_radialChordSetAt, card_nthRootsOfUnityCircle, Nat.mul_comm]

theorem radialSampleSpace_nonempty (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    (radialSampleSpace m n hm).Nonempty := by
  rw [← Finset.card_pos, card_radialSampleSpace]
  have hn : 0 < n := NeZero.pos n
  exact Nat.mul_pos (by omega) hn

/-- The subset of long chords in $\Omega_{m,n}$, whose cardinality is $\mathcal{L}$. -/
noncomputable def radialLongChords (m n : ℕ) (hm : 2 ≤ m) : Finset Chord := by
  classical
  exact (radialSampleSpace m n hm).filter IsLongChord

theorem card_radialLongChords_eq_sum (m n : ℕ) (hm : 2 ≤ m) :
    (radialLongChords m n hm).card =
      ∑ A ∈ nthRootsOfUnityCircle n, radialLongChordCountAt m hm A := by
  classical
  have hfilter :
      radialLongChords m n hm =
        (nthRootsOfUnityCircle n).biUnion fun A ↦ (radialChordSetAt m hm A).filter IsLongChord := by
    rw [radialLongChords, radialSampleSpace, Finset.filter_biUnion]
  have hdisj :
      (nthRootsOfUnityCircle n : Set Circle).PairwiseDisjoint
        fun A ↦ (radialChordSetAt m hm A).filter IsLongChord := by
    intro A₁ hA₁ A₂ hA₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (pairwiseDisjoint_radialChordSetAt m hm _ hA₁ hA₂ hne)
  rw [hfilter, Finset.card_biUnion hdisj]
  rfl

theorem card_radialLongChords_cast_eq_sum (m n : ℕ) (hm : 2 ≤ m) :
    ((radialLongChords m n hm).card : ℝ) =
      ∑ A ∈ nthRootsOfUnityCircle n, (radialLongChordCountAt m hm A : ℝ) := by
  rw [card_radialLongChords_eq_sum, Nat.cast_sum]

theorem card_radialLongChords_eq (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    (radialLongChords m n hm).card = n * (Nat.ceil ((m : ℝ) / 2) - 1) := by
  rw [card_radialLongChords_eq_sum]
  simp [radialLongChordCountAt_eq, card_nthRootsOfUnityCircle]

/-- Two-sided bounds on the total number $\mathcal{L}$ of long chords in $\Omega_{m,n}$:
$n(\lceil m/2 \rceil - 1) \leq \mathcal{L} < n \frac{m}{2}$. -/
theorem card_radialLongChords_bounds (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    (n : ℝ) * ((Nat.ceil ((m : ℝ) / 2) : ℝ) - 1) ≤ ((radialLongChords m n hm).card : ℝ) ∧
      ((radialLongChords m n hm).card : ℝ) < (n : ℝ) * ((m : ℝ) / 2) := by
  rw [card_radialLongChords_cast_eq_sum]
  constructor
  · calc (n : ℝ) * ((Nat.ceil ((m : ℝ) / 2) : ℝ) - 1)
        = ∑ _A ∈ nthRootsOfUnityCircle n, ((Nat.ceil ((m : ℝ) / 2) : ℝ) - 1) := by
          simp [card_nthRootsOfUnityCircle]
          ring
      _ ≤ ∑ A ∈ nthRootsOfUnityCircle n, (radialLongChordCountAt m hm A : ℝ) :=
          Finset.sum_le_sum fun A _ ↦ (radialLongChordCountAt_bounds m hm A).1
  · have hne : (nthRootsOfUnityCircle n).Nonempty := ⟨1, one_mem_nthRootsOfUnityCircle n⟩
    calc ∑ A ∈ nthRootsOfUnityCircle n, (radialLongChordCountAt m hm A : ℝ)
        < ∑ _A ∈ nthRootsOfUnityCircle n, ((m : ℝ) / 2) :=
          Finset.sum_lt_sum_of_nonempty hne fun A _ ↦ (radialLongChordCountAt_bounds m hm A).2
      _ = (n : ℝ) * ((m : ℝ) / 2) := by
          simp [card_nthRootsOfUnityCircle]

theorem uniformChordProb_radialSampleSpace_eq_card_div (m n : ℕ) (hm : 2 ≤ m) :
    uniformChordProb (radialSampleSpace m n hm) =
      ((radialLongChords m n hm).card : ℝ) / ((radialSampleSpace m n hm).card : ℝ) :=
  uniformChordProb_eq_card_div (radialSampleSpace m n hm)

/-- Exact uniform probability $P[E] = \frac{\mathcal{L}}{(m-1)n}$ of selecting a long chord in
the radial discretization model. -/
theorem uniformChordProb_radialSampleSpace_eq (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    uniformChordProb (radialSampleSpace m n hm) =
      ((radialLongChords m n hm).card : ℝ) / (((m - 1) * n : ℕ) : ℝ) := by
  rw [uniformChordProb_radialSampleSpace_eq_card_div, card_radialSampleSpace]

/-- Two-sided squeeze bounds on the long-chord probability $P[E]$ in the radial model:
$\frac{\lceil m/2 \rceil - 1}{m - 1} \leq P[E] < \frac{m}{2(m - 1)}$. -/
theorem uniformChordProb_radialSampleSpace_bounds (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    ((Nat.ceil ((m : ℝ) / 2) : ℝ) - 1) / ((m : ℝ) - 1) ≤
      uniformChordProb (radialSampleSpace m n hm) ∧
    uniformChordProb (radialSampleSpace m n hm) <
      (m : ℝ) / (2 * ((m : ℝ) - 1)) := by
  rw [uniformChordProb_radialSampleSpace_eq]
  have hm1_cast : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdenom_cast : ((((m - 1) * n : ℕ) : ℝ)) = ((m : ℝ) - 1) * (n : ℝ) := by
    rw [Nat.cast_mul, hm1_cast]
  rw [hdenom_cast]
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdenom_pos : (0 : ℝ) < ((m : ℝ) - 1) * (n : ℝ) := mul_pos hm1_pos hn_pos
  rcases card_radialLongChords_bounds m n hm with ⟨hlow, hhigh⟩
  constructor
  · calc ((Nat.ceil ((m : ℝ) / 2) : ℝ) - 1) / ((m : ℝ) - 1)
        = ((n : ℝ) * ((Nat.ceil ((m : ℝ) / 2) : ℝ) - 1)) / (((m : ℝ) - 1) * (n : ℝ)) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hm1_pos]
      _ ≤ ((radialLongChords m n hm).card : ℝ) / (((m : ℝ) - 1) * (n : ℝ)) :=
          div_le_div_of_nonneg_right hlow (le_of_lt hdenom_pos)
  · calc ((radialLongChords m n hm).card : ℝ) / (((m : ℝ) - 1) * (n : ℝ))
        < ((n : ℝ) * ((m : ℝ) / 2)) / (((m : ℝ) - 1) * (n : ℝ)) :=
          div_lt_div_of_pos_right hhigh hdenom_pos
      _ = (m : ℝ) / (2 * ((m : ℝ) - 1)) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hm1_pos]

/-- Explicit deviation bound $|P[E] - 1/2| \leq \frac{1}{2(m - 1)}$ for all $m \geq 2$ and
$n \geq 1$. -/
theorem abs_uniformChordProb_radialSampleSpace_sub_half_le (m n : ℕ) (hm : 2 ≤ m) [NeZero n] :
    |uniformChordProb (radialSampleSpace m n hm) - 1 / 2| ≤ 1 / (2 * ((m : ℝ) - 1)) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
  rcases uniformChordProb_radialSampleSpace_bounds m n hm with ⟨hlow, hhigh⟩
  have hceil : (m : ℝ) / 2 ≤ (Nat.ceil ((m : ℝ) / 2) : ℝ) := Nat.le_ceil _
  have hlow' : 1 / 2 - 1 / (2 * ((m : ℝ) - 1)) ≤ uniformChordProb (radialSampleSpace m n hm) := by
    have h1 :
        1 / 2 - 1 / (2 * ((m : ℝ) - 1)) = ((m : ℝ) / 2 - 1) / ((m : ℝ) - 1) := by
      field_simp [hm1_ne]
      ring
    have h2 :
        ((m : ℝ) / 2 - 1) / ((m : ℝ) - 1) ≤
          ((Nat.ceil ((m : ℝ) / 2) : ℝ) - 1) / ((m : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hm1_pos)
    linarith
  have hhigh' : uniformChordProb (radialSampleSpace m n hm) ≤ 1 / 2 + 1 / (2 * ((m : ℝ) - 1)) := by
    have h1 : (m : ℝ) / (2 * ((m : ℝ) - 1)) = 1 / 2 + 1 / (2 * ((m : ℝ) - 1)) := by
      field_simp [hm1_ne]
      ring
    linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma tendsto_radial_error_zero :
    Filter.Tendsto (fun m : ℕ ↦ 1 / (2 * ((m : ℝ) - 1))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ) - 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (h1.atTop_add tendsto_const_nhds)
  exact tendsto_const_nhds.div_atTop h2

/-- For any fixed $n \geq 1$, the long-chord probability $P[E]$ in the radial discretization
model converges to $1/2$ as $m \to \infty$. -/
theorem tendsto_uniformChordProb_radialSampleSpace_m (n : ℕ) [NeZero n] :
    Filter.Tendsto
      (fun m : ℕ ↦ if hm : 2 ≤ m then uniformChordProb (radialSampleSpace m n hm) else 0)
      Filter.atTop (nhds (1 / 2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_ tendsto_radial_error_zero
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  rw [dite_eq_left_of_eq_true (eq_true hm), Real.dist_eq]
  exact abs_uniformChordProb_radialSampleSpace_sub_half_le m n hm

/-- Joint asymptotic limit of the radial discretization model: $P[E] \to 1/2$ as
$(m, n) \to (\infty, \infty)$. -/
theorem tendsto_uniformChordProb_radialSampleSpace :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        if h : 2 ≤ p.1 ∧ 2 ≤ p.2 then
          have : NeZero p.2 := ⟨by omega⟩
          uniformChordProb (radialSampleSpace p.1 p.2 h.1)
        else 0)
      (Filter.atTop ×ˢ Filter.atTop) (nhds (1 / 2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
    ?_
    (tendsto_radial_error_zero.comp Filter.tendsto_fst)
  have hev : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop, 2 ≤ p.1 ∧ 2 ≤ p.2 :=
    (Filter.eventually_ge_atTop 2).prod_mk (Filter.eventually_ge_atTop 2)
  filter_upwards [hev] with p hp
  rw [dite_eq_left_of_eq_true (eq_true hp), Real.dist_eq]
  have : NeZero p.2 := ⟨by omega⟩
  exact abs_uniformChordProb_radialSampleSpace_sub_half_le p.1 p.2 hp.1

end Papers.arxiv_2608_14970
