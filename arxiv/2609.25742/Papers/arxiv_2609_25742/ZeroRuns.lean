module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Zai-Ting Huang, Louis Kao,
   "Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes", arXiv:2609.25742v1,
   https://arxiv.org/abs/2609.25742v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Raney.ZeroRuns
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Maximal Zero Runs, Prefix Runs, and Left-to-Right Maxima

This module develops the finite-prefix maximal zero-run API and extends the general combinatorial
zero-run framework from `PaperLib.Combinatorics.Enumerative.Raney.ZeroRuns`
(`Combinatorics.IsZeroRunStart`, `Combinatorics.IsMaxZeroRun`, `Combinatorics.nthZeroRunStart`,
`Combinatorics.nthZeroRunLength`, `Combinatorics.IsLeftToRightMaxAt`) with $1$-based endpoints,
intervals, congruence bridges, and left-to-right maximum characterizations for
`Combinatorics.nthZeroRunLength`.

## Main declarations

- `IsPrefixMaxZeroRun`, `prefixZeroRunEnd`, `prefixZeroRunLen`: maximal zero runs and their
  truncated endpoints and lengths inside the finite prefix `[0, N)`.
- `HasZeroRun`, `numZeroRunsBefore`, `zeroRunEnd`, `zeroRunInterval`: $1$-based indexing of
  maximal zero runs, run-counting before `N`, and bridges to prefix runs.
- `isZeroRunStart_zero`, `isZeroRunStart_succ`, `isMaxZeroRun_congr_zero`, `isMaxZeroRun_shift`,
  `existsUnique_isMaxZeroRun_of_exists_ne_zero`: paper-local helper lemmas for `Combinatorics`
  zero-run predicates.
- `isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun`,
  `isLeftToRightMaxAt_nthZeroRunLength_iff_of_infinite`,
  `isLeftToRightMaxAt_nthZeroRunLength_of_prefix_ne_zero`,
  `exists_isLeftToRightMaxAt_nthZeroRunLength_iff`: exact characterizations of left-to-right maxima
  (records with ties allowed) of `Combinatorics.nthZeroRunLength`.

## Source correspondence

- Section 1.2 (`arXiv:2609.25742`): maximal zero runs
  $\mathcal{R}_i^{(p)}$ for $i \ge 1$ and left-to-right maxima (records with ties allowed), built on
  `Combinatorics.IsZeroRunStart`, `Combinatorics.IsMaxZeroRun`, `Combinatorics.nthZeroRunStart`,
  `Combinatorics.nthZeroRunLength`, and `Combinatorics.IsLeftToRightMaxAt`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open PaperLib

section StartsAndMaxRuns

variable {R R' : Type*} [Zero R] [Zero R']

/-- At index `0`, `Combinatorics.IsZeroRunStart f 0` holds iff `f 0 = 0`. -/
@[grind =]
theorem isZeroRunStart_zero (f : ℕ → R) : Combinatorics.IsZeroRunStart f 0 ↔ f 0 = 0 := by
  simp [Combinatorics.isZeroRunStart_iff]

/-- At `n + 1`, `Combinatorics.IsZeroRunStart f (n + 1)` holds iff `f (n + 1) = 0 ∧ f n ≠ 0`. -/
@[grind =]
theorem isZeroRunStart_succ (f : ℕ → R) (n : ℕ) :
    Combinatorics.IsZeroRunStart f (n + 1) ↔ f (n + 1) = 0 ∧ f n ≠ 0 := by
  simp [Combinatorics.isZeroRunStart_iff]

/-- The starting index of a zero run has `f a = 0`. -/
theorem isZeroRunStart_eq_zero {f : ℕ → R} {a : ℕ} (h : Combinatorics.IsZeroRunStart f a) :
    f a = 0 :=
  h.1

/-- A positive zero-run start `a > 0` has nonzero predecessor `f (a - 1) ≠ 0`. -/
theorem isZeroRunStart_pred_ne_zero {f : ℕ → R} {a : ℕ}
    (h : Combinatorics.IsZeroRunStart f a) (ha : 0 < a) : f (a - 1) ≠ 0 :=
  h.2.resolve_left ha.ne'

/-- `Combinatorics.IsZeroRunStart` depends only on the zero-vanishing pattern up to `a`. -/
theorem isZeroRunStart_congr_zero_le {f : ℕ → R} {g : ℕ → R'} {a : ℕ}
    (h : ∀ n ≤ a, f n = 0 ↔ g n = 0) :
    Combinatorics.IsZeroRunStart f a ↔ Combinatorics.IsZeroRunStart g a := by
  simp only [Combinatorics.isZeroRunStart_iff, h a le_rfl, ne_eq]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · simp [ha, h (a - 1) (Nat.sub_le a 1)]

/-- `Combinatorics.IsZeroRunStart` depends only on the zero-vanishing pattern of the sequence. -/
theorem isZeroRunStart_congr_zero {f : ℕ → R} {g : ℕ → R'}
    (h : ∀ n, f n = 0 ↔ g n = 0) (a : ℕ) :
    Combinatorics.IsZeroRunStart f a ↔ Combinatorics.IsZeroRunStart g a :=
  isZeroRunStart_congr_zero_le fun n _ ↦ h n

/-- A finite maximal zero run `[a, b]` satisfies `a ≤ b`. -/
theorem isMaxZeroRun_le {f : ℕ → R} {a b : ℕ} (h : Combinatorics.IsMaxZeroRun f a b) :
    a ≤ b :=
  h.1

/-- Every index `k ∈ [a, b]` of a maximal zero run satisfies `f k = 0`. -/
theorem isMaxZeroRun_eq_zero {f : ℕ → R} {a b k : ℕ} (h : Combinatorics.IsMaxZeroRun f a b)
    (hak : a ≤ k) (hkb : k ≤ b) : f k = 0 :=
  h.2.2.1 k hak hkb

/-- The index `b + 1` immediately following a finite maximal zero run `[a, b]` has `f (b + 1) ≠ 0`.
-/
theorem isMaxZeroRun_succ_ne_zero {f : ℕ → R} {a b : ℕ} (h : Combinatorics.IsMaxZeroRun f a b) :
    f (b + 1) ≠ 0 :=
  h.2.2.2

/-- A finite maximal zero run `[a, b]` has positive length `0 < b + 1 - a`. -/
theorem isMaxZeroRun_len_pos {f : ℕ → R} {a b : ℕ} (h : Combinatorics.IsMaxZeroRun f a b) :
    0 < b + 1 - a := by
  have := h.1
  omega

/-- Distinct finite maximal zero runs of the same sequence are disjoint intervals. -/
theorem isMaxZeroRun_disjoint {f : ℕ → R} {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : Combinatorics.IsMaxZeroRun f a₁ b₁) (h₂ : Combinatorics.IsMaxZeroRun f a₂ b₂)
    (hne : a₁ ≠ a₂) :
    Disjoint (Finset.Icc a₁ b₁) (Finset.Icc a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [Finset.mem_Icc] at hk₁ hk₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h₁.succ_lt_of_lt_start h₂.isZeroRunStart hlt; omega
  · have := h₂.succ_lt_of_lt_start h₁.isZeroRunStart hlt; omega

/-- Overlapping finite maximal zero runs of the same sequence coincide. -/
theorem isMaxZeroRun_eq_of_mem {f : ℕ → R} {a₁ b₁ a₂ b₂ k : ℕ}
    (h₁ : Combinatorics.IsMaxZeroRun f a₁ b₁) (h₂ : Combinatorics.IsMaxZeroRun f a₂ b₂)
    (hk₁ : k ∈ Finset.Icc a₁ b₁) (hk₂ : k ∈ Finset.Icc a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    exact (Finset.disjoint_left.mp (isMaxZeroRun_disjoint h₁ h₂ hne) hk₁) hk₂
  subst ha
  exact ⟨rfl, h₁.unique_right h₂⟩

private lemma find_isMaxZeroRun {f : ℕ → R} {a : ℕ}
    (ha : Combinatorics.IsZeroRunStart f a) (hex : ∃ k, a < k ∧ f k ≠ 0) :
    Combinatorics.IsMaxZeroRun f a (by classical exact Nat.find hex - 1) := by
  classical
  set k₀ := Nat.find hex
  have hk₀_spec : a < k₀ ∧ f k₀ ≠ 0 := Nat.find_spec hex
  refine ⟨by omega, ha.2, fun k hak hkb ↦ ?_, ?_⟩
  · rcases hak.eq_or_lt with rfl | hlt
    · exact isZeroRunStart_eq_zero ha
    · by_contra hnz
      exact Nat.find_min hex (by omega) ⟨hlt, hnz⟩
  · have hsub : k₀ - 1 + 1 = k₀ := by omega
    rw [hsub]
    exact hk₀_spec.2

/-- Existence and uniqueness of the right endpoint `b` of a finite maximal zero run starting at `a`
when `f k ≠ 0` for some `k > a`. -/
theorem existsUnique_isMaxZeroRun_of_exists_ne_zero {f : ℕ → R} {a : ℕ}
    (ha : Combinatorics.IsZeroRunStart f a) (hex : ∃ k > a, f k ≠ 0) :
    ∃! b, Combinatorics.IsMaxZeroRun f a b := by
  classical
  have hrun := find_isMaxZeroRun ha hex
  exact ⟨Nat.find hex - 1, hrun, fun _ hb ↦ hb.unique_right hrun⟩

/-- `Combinatorics.IsMaxZeroRun` depends only on the zero-vanishing pattern of the sequence. -/
theorem isMaxZeroRun_congr_zero {f : ℕ → R} {g : ℕ → R'}
    (h : ∀ n, f n = 0 ↔ g n = 0) (a b : ℕ) :
    Combinatorics.IsMaxZeroRun f a b ↔ Combinatorics.IsMaxZeroRun g a b := by
  simp only [Combinatorics.isMaxZeroRun_iff, ne_eq, h]

/-- Translation invariance of `Combinatorics.IsMaxZeroRun` across a separated shift `M`. -/
theorem isMaxZeroRun_shift {f : ℕ → R} {g : ℕ → R'} {M a b : ℕ}
    (hfg : ∀ k, f (M + k) = 0 ↔ g k = 0) (hsep : M = 0 ∨ f (M - 1) ≠ 0) :
    Combinatorics.IsMaxZeroRun f (M + a) (M + b) ↔ Combinatorics.IsMaxZeroRun g a b := by
  simp only [Combinatorics.isMaxZeroRun_iff, ne_eq]
  constructor
  · rintro ⟨hab, ha, hz, hs⟩
    refine ⟨by omega, ?_, fun k hak hkb ↦ (hfg k).mp (hz (M + k) (by omega) (by omega)), ?_⟩
    · rcases eq_or_ne a 0 with rfl | ha0
      · exact Or.inl rfl
      · right
        have hsub : M + a - 1 = M + (a - 1) := by omega
        have hne : f (M + (a - 1)) ≠ 0 := by
          rcases ha with h0 | hne; · omega
          simpa [hsub] using hne
        exact fun hg ↦ hne ((hfg (a - 1)).mpr hg)
    · exact fun hg ↦ hs (by simpa [Nat.add_assoc] using (hfg (b + 1)).mpr hg)
  · rintro ⟨hab, ha, hz, hs⟩
    refine ⟨by omega, ?_, fun k hak hkb ↦ ?_, ?_⟩
    · rcases eq_or_ne a 0 with rfl | ha0
      · simpa using hsep
      · right
        have hsub : M + a - 1 = M + (a - 1) := by omega
        rw [hsub]
        exact fun hf ↦ ha.resolve_left ha0 ((hfg (a - 1)).mp hf)
    · have hk : k = M + (k - M) := by omega
      rw [hk]
      exact (hfg (k - M)).mpr (hz (k - M) (by omega) (by omega))
    · exact fun hf ↦ hs ((hfg (b + 1)).mp (by simpa [Nat.add_assoc] using hf))

end StartsAndMaxRuns

section PrefixZeroRuns

variable {R R' : Type*} [Zero R] [Zero R']

/-- The closed interval `[a, b]` is a maximal zero run of `f` inside the finite prefix
`[0, N)` if `a ≤ b`, `b < N`, `a` starts a zero run of `f`, `f` vanishes on `Finset.Icc a b`, and
either `b + 1 = N` or `f (b + 1) ≠ 0`. -/
def IsPrefixMaxZeroRun (f : ℕ → R) (N a b : ℕ) : Prop :=
  a ≤ b ∧ b < N ∧ (a = 0 ∨ f (a - 1) ≠ 0) ∧ (∀ k ∈ Finset.Icc a b, f k = 0) ∧
    (b + 1 = N ∨ f (b + 1) ≠ 0)

/-- Definitional unfolding of `IsPrefixMaxZeroRun`. -/
theorem isPrefixMaxZeroRun_def (f : ℕ → R) (N a b : ℕ) :
    IsPrefixMaxZeroRun f N a b ↔
      a ≤ b ∧ b < N ∧ (a = 0 ∨ f (a - 1) ≠ 0) ∧ (∀ k ∈ Finset.Icc a b, f k = 0) ∧
        (b + 1 = N ∨ f (b + 1) ≠ 0) :=
  Iff.rfl

/-- Decidability instance for `IsPrefixMaxZeroRun`. -/
instance instDecidableIsPrefixMaxZeroRun [DecidableEq R] (f : ℕ → R) (N a b : ℕ) :
    Decidable (IsPrefixMaxZeroRun f N a b) :=
  decidable_of_iff
    (a ≤ b ∧ b < N ∧ (a = 0 ∨ f (a - 1) ≠ 0) ∧ (∀ k ∈ Finset.Icc a b, f k = 0) ∧
      (b + 1 = N ∨ f (b + 1) ≠ 0))
    (isPrefixMaxZeroRun_def f N a b).symm

/-- Unfolded pointwise characterization of `IsPrefixMaxZeroRun`. -/
theorem isPrefixMaxZeroRun_iff (f : ℕ → R) (N a b : ℕ) :
    IsPrefixMaxZeroRun f N a b ↔
      a ≤ b ∧ b < N ∧ (a = 0 ∨ f (a - 1) ≠ 0) ∧ (∀ k, a ≤ k → k ≤ b → f k = 0) ∧
        (b + 1 = N ∨ f (b + 1) ≠ 0) := by
  simp [isPrefixMaxZeroRun_def, Finset.mem_Icc]

/-- No interval is a prefix maximal zero run on the empty prefix `[0, 0)`. -/
@[simp]
theorem isPrefixMaxZeroRun_zero_right (f : ℕ → R) (a b : ℕ) : ¬ IsPrefixMaxZeroRun f 0 a b :=
  fun h ↦ Nat.not_lt_zero b h.2.1

/-- Left endpoint is at most right endpoint in a prefix maximal zero run. -/
theorem IsPrefixMaxZeroRun.le {f : ℕ → R} {N a b : ℕ} (h : IsPrefixMaxZeroRun f N a b) : a ≤ b :=
  h.1

/-- Right endpoint of a prefix maximal zero run in `[0, N)` is strictly below `N`. -/
theorem IsPrefixMaxZeroRun.lt {f : ℕ → R} {N a b : ℕ} (h : IsPrefixMaxZeroRun f N a b) : b < N :=
  h.2.1

/-- Left endpoint of a prefix maximal zero run in `[0, N)` is strictly below `N`. -/
theorem IsPrefixMaxZeroRun.start_lt {f : ℕ → R} {N a b : ℕ} (h : IsPrefixMaxZeroRun f N a b) :
    a < N :=
  lt_of_le_of_lt h.1 h.2.1

/-- Left endpoint of a prefix maximal zero run satisfies `Combinatorics.IsZeroRunStart`. -/
theorem IsPrefixMaxZeroRun.isZeroRunStart {f : ℕ → R} {N a b : ℕ}
    (h : IsPrefixMaxZeroRun f N a b) : Combinatorics.IsZeroRunStart f a :=
  ⟨h.2.2.2.1 a (Finset.left_mem_Icc.mpr h.1), h.2.2.1⟩

/-- Every index in `[a, b]` of a prefix maximal zero run vanishes. -/
theorem IsPrefixMaxZeroRun.eq_zero {f : ℕ → R} {N a b k : ℕ}
    (h : IsPrefixMaxZeroRun f N a b) (hak : a ≤ k) (hkb : k ≤ b) : f k = 0 :=
  h.2.2.2.1 k (Finset.mem_Icc.mpr ⟨hak, hkb⟩)

/-- Termination condition `b + 1 = N ∨ f (b + 1) ≠ 0` of a prefix maximal zero run. -/
theorem IsPrefixMaxZeroRun.end_cond {f : ℕ → R} {N a b : ℕ}
    (h : IsPrefixMaxZeroRun f N a b) : b + 1 = N ∨ f (b + 1) ≠ 0 :=
  h.2.2.2.2

/-- A prefix maximal zero run has positive length `0 < b + 1 - a`. -/
theorem IsPrefixMaxZeroRun.len_pos {f : ℕ → R} {N a b : ℕ}
    (h : IsPrefixMaxZeroRun f N a b) : 0 < b + 1 - a := by
  have := h.le
  omega

/-- The right endpoint of a prefix maximal zero run is uniquely determined by `a`. -/
theorem IsPrefixMaxZeroRun.eq_end {f : ℕ → R} {N a b₁ b₂ : ℕ}
    (h₁ : IsPrefixMaxZeroRun f N a b₁) (h₂ : IsPrefixMaxZeroRun f N a b₂) : b₁ = b₂ := by
  by_contra hne
  wlog hlt : b₁ < b₂
  · exact this h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hbn : b₁ + 1 < N := by have := h₂.lt; omega
  have := h₁.le
  exact (h₁.end_cond.resolve_left hbn.ne) (h₂.eq_zero (by omega) hlt)

/-- If `[a₁, b₁]` and `[a₂, b₂]` are prefix maximal zero runs with `a₁ < a₂`, then `b₁ + 1 < a₂`. -/
theorem IsPrefixMaxZeroRun.lt_of_lt_start {f : ℕ → R} {N a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsPrefixMaxZeroRun f N a₁ b₁) (h₂ : IsPrefixMaxZeroRun f N a₂ b₂) (hlt : a₁ < a₂) :
    b₁ + 1 < a₂ := by
  by_contra hle
  have hge : a₂ ≤ b₁ + 1 := le_of_not_gt hle
  rcases hge.eq_or_lt with rfl | hlt'
  · have hbn : b₁ + 1 < N := h₂.start_lt
    exact (h₁.end_cond.resolve_left hbn.ne) (isZeroRunStart_eq_zero h₂.isZeroRunStart)
  · have := h₁.le
    exact (isZeroRunStart_pred_ne_zero h₂.isZeroRunStart (by omega))
      (h₁.eq_zero (by omega) (by omega))

/-- Prefix maximal zero runs with distinct start indices are disjoint intervals. -/
theorem IsPrefixMaxZeroRun.disjoint {f : ℕ → R} {N a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsPrefixMaxZeroRun f N a₁ b₁) (h₂ : IsPrefixMaxZeroRun f N a₂ b₂) (hne : a₁ ≠ a₂) :
    Disjoint (Finset.Icc a₁ b₁) (Finset.Icc a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [Finset.mem_Icc] at hk₁ hk₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h₁.lt_of_lt_start h₂ hlt; omega
  · have := h₂.lt_of_lt_start h₁ hlt; omega

/-- Overlapping prefix maximal zero runs of the same sequence on `[0, N)` are equal. -/
theorem IsPrefixMaxZeroRun.eq_of_mem {f : ℕ → R} {N a₁ b₁ a₂ b₂ k : ℕ}
    (h₁ : IsPrefixMaxZeroRun f N a₁ b₁) (h₂ : IsPrefixMaxZeroRun f N a₂ b₂)
    (hk₁ : k ∈ Finset.Icc a₁ b₁) (hk₂ : k ∈ Finset.Icc a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    exact (Finset.disjoint_left.mp (h₁.disjoint h₂ hne) hk₁) hk₂
  subst ha
  exact ⟨rfl, h₁.eq_end h₂⟩

/-- A prefix maximal zero run ending strictly before `N - 1` is globally maximal. -/
theorem IsPrefixMaxZeroRun.isMaxZeroRun_of_lt {f : ℕ → R} {N a b : ℕ}
    (h : IsPrefixMaxZeroRun f N a b) (hlt : b + 1 < N) : Combinatorics.IsMaxZeroRun f a b :=
  ⟨h.1, h.2.2.1, fun _ hk1 hk2 ↦ h.eq_zero hk1 hk2, h.end_cond.resolve_left hlt.ne⟩

/-- When `f N ≠ 0`, every prefix maximal zero run on `[0, N)` is globally maximal. -/
theorem IsPrefixMaxZeroRun.isMaxZeroRun_of_ne_zero {f : ℕ → R} {N a b : ℕ}
    (h : IsPrefixMaxZeroRun f N a b) (hN : f N ≠ 0) : Combinatorics.IsMaxZeroRun f a b :=
  ⟨h.1, h.2.2.1, fun _ hk1 hk2 ↦ h.eq_zero hk1 hk2, h.end_cond.elim (fun heq ↦ heq ▸ hN) id⟩

/-- When `f N ≠ 0`, prefix maximal zero runs on `[0, N)` coincide with global maximal zero runs
starting before `N`. -/
theorem isPrefixMaxZeroRun_iff_isMaxZeroRun_of_ne_zero {f : ℕ → R} {N a b : ℕ} (hN : f N ≠ 0) :
    IsPrefixMaxZeroRun f N a b ↔ a < N ∧ Combinatorics.IsMaxZeroRun f a b := by
  constructor
  · intro h; exact ⟨h.start_lt, h.isMaxZeroRun_of_ne_zero hN⟩
  · rintro ⟨haN, h⟩
    have hbN : b < N := by
      by_contra hle
      exact hN (isMaxZeroRun_eq_zero h haN.le (le_of_not_gt hle))
    exact ⟨h.1, hbN, h.2.1, fun k hk ↦
      isMaxZeroRun_eq_zero h (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2, Or.inr h.2.2.2⟩

/-- Appending a nonzero value `f N ≠ 0` leaves prefix maximal zero runs unchanged. -/
theorem isPrefixMaxZeroRun_succ_of_ne_zero {f : ℕ → R} {N a b : ℕ} (hN : f N ≠ 0) :
    IsPrefixMaxZeroRun f (N + 1) a b ↔ IsPrefixMaxZeroRun f N a b := by
  constructor
  · intro h
    have hbN : b < N := by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h.lt) with hlt' | rfl
      · exact hlt'
      · exact False.elim (hN (h.eq_zero h.le le_rfl))
    exact ⟨h.1, hbN, h.2.2.1, h.2.2.2.1, h.end_cond.imp_left (by omega)⟩
  · intro h
    exact ⟨h.1, Nat.lt_succ_of_lt h.lt, h.2.2.1, h.2.2.2.1,
      h.end_cond.elim (fun heq ↦ Or.inr (heq ▸ hN)) Or.inr⟩

/-- `IsPrefixMaxZeroRun` depends only on the zero-vanishing pattern on `[0, N)`. -/
theorem isPrefixMaxZeroRun_congr_zero {f : ℕ → R} {g : ℕ → R'} {N : ℕ}
    (h : ∀ n < N, f n = 0 ↔ g n = 0) (a b : ℕ) :
    IsPrefixMaxZeroRun f N a b ↔ IsPrefixMaxZeroRun g N a b := by
  simp only [isPrefixMaxZeroRun_def, ne_eq]
  constructor
  · rintro ⟨hab, hbN, ha, hz, hend⟩
    refine ⟨hab, hbN, ?_, fun k hk ↦ (h k ((Finset.mem_Icc.mp hk).2.trans_lt hbN)).mp (hz k hk),
      ?_⟩
    · rcases ha with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr fun hg ↦ ha ((h (a - 1) (by omega)).mpr hg)
    · by_cases hbn : b + 1 = N
      · exact Or.inl hbn
      · exact Or.inr fun hg ↦ hend.resolve_left hbn ((h (b + 1) (by omega)).mpr hg)
  · rintro ⟨hab, hbN, ha, hz, hend⟩
    refine ⟨hab, hbN, ?_, fun k hk ↦ (h k ((Finset.mem_Icc.mp hk).2.trans_lt hbN)).mpr (hz k hk),
      ?_⟩
    · rcases ha with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr fun hf ↦ ha ((h (a - 1) (by omega)).mp hf)
    · by_cases hbn : b + 1 = N
      · exact Or.inl hbn
      · exact Or.inr fun hf ↦ hend.resolve_left hbn ((h (b + 1) (by omega)).mp hf)

/-- Right endpoint of the maximal zero run in `[0, N)` starting at `a`. Guarded to return `0`
when `¬ (a < N ∧ Combinatorics.IsZeroRunStart f a)`. -/
noncomputable def prefixZeroRunEnd (f : ℕ → R) (N a : ℕ) : ℕ := by
  classical
  exact if h : a < N ∧ Combinatorics.IsZeroRunStart f a then
    Nat.find (⟨N, h.1, Or.inl rfl⟩ : ∃ k, a < k ∧ (k = N ∨ f k ≠ 0)) - 1
  else 0

/-- Definitional unfolding of `prefixZeroRunEnd`. -/
theorem prefixZeroRunEnd_def (f : ℕ → R) (N a : ℕ) :
    prefixZeroRunEnd f N a = by
      classical
      exact if h : a < N ∧ Combinatorics.IsZeroRunStart f a then
        Nat.find (⟨N, h.1, Or.inl rfl⟩ : ∃ k, a < k ∧ (k = N ∨ f k ≠ 0)) - 1
      else 0 :=
  rfl

/-- Length of the maximal zero run in `[0, N)` starting at `a`. Guarded to return `0` when
`¬ (a < N ∧ Combinatorics.IsZeroRunStart f a)`. -/
noncomputable def prefixZeroRunLen (f : ℕ → R) (N a : ℕ) : ℕ := by
  classical
  exact if a < N ∧ Combinatorics.IsZeroRunStart f a then prefixZeroRunEnd f N a + 1 - a else 0

/-- Definitional unfolding of `prefixZeroRunLen`. -/
theorem prefixZeroRunLen_def (f : ℕ → R) (N a : ℕ) :
    prefixZeroRunLen f N a = by
      classical
      exact if a < N ∧ Combinatorics.IsZeroRunStart f a then
        prefixZeroRunEnd f N a + 1 - a else 0 :=
  rfl

/-- Out-of-domain guard for `prefixZeroRunEnd`. -/
theorem prefixZeroRunEnd_of_not {f : ℕ → R} {N a : ℕ}
    (h : ¬ (a < N ∧ Combinatorics.IsZeroRunStart f a)) :
    prefixZeroRunEnd f N a = 0 := by
  classical
  rw [prefixZeroRunEnd_def]
  exact dite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)

/-- Out-of-domain guard for `prefixZeroRunLen`. -/
theorem prefixZeroRunLen_of_not {f : ℕ → R} {N a : ℕ}
    (h : ¬ (a < N ∧ Combinatorics.IsZeroRunStart f a)) :
    prefixZeroRunLen f N a = 0 := by
  classical
  rw [prefixZeroRunLen_def]
  exact ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)

/-- `[a, prefixZeroRunEnd f N a]` is a prefix maximal zero run on `[0, N)` whenever `a < N` starts a
zero run. -/
theorem isPrefixMaxZeroRun_prefixZeroRunEnd {f : ℕ → R} {N a : ℕ}
    (haN : a < N) (ha : Combinatorics.IsZeroRunStart f a) :
    IsPrefixMaxZeroRun f N a (prefixZeroRunEnd f N a) := by
  classical
  let hex : ∃ k, a < k ∧ (k = N ∨ f k ≠ 0) := ⟨N, haN, Or.inl rfl⟩
  have hdef : prefixZeroRunEnd f N a = Nat.find hex - 1 := by
    rw [prefixZeroRunEnd_def, dite_eq_left ⟨haN, ha⟩]
  rw [hdef]
  set k₀ := Nat.find hex
  have hk₀_spec : a < k₀ ∧ (k₀ = N ∨ f k₀ ≠ 0) := Nat.find_spec hex
  have hk₀_le : k₀ ≤ N := Nat.find_min' hex ⟨haN, Or.inl rfl⟩
  refine ⟨by omega, by omega, ha.2, fun m hm ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc] at hm
    rcases hm.1.eq_or_lt with rfl | hlt
    · exact isZeroRunStart_eq_zero ha
    · by_contra hnz
      exact Nat.find_min hex (by omega) ⟨hlt, Or.inr hnz⟩
  · have hsucc : k₀ - 1 + 1 = k₀ := by omega
    rw [hsucc]
    exact hk₀_spec.2

/-- Existence and uniqueness of the right endpoint of a prefix maximal zero run starting at `a < N`.
-/
theorem existsUnique_isPrefixMaxZeroRun {f : ℕ → R} {N a : ℕ}
    (haN : a < N) (ha : Combinatorics.IsZeroRunStart f a) :
    ∃! b, IsPrefixMaxZeroRun f N a b :=
  ⟨prefixZeroRunEnd f N a, isPrefixMaxZeroRun_prefixZeroRunEnd haN ha,
    fun _ hb ↦ hb.eq_end (isPrefixMaxZeroRun_prefixZeroRunEnd haN ha)⟩

/-- Characterization of `prefixZeroRunEnd` from `IsPrefixMaxZeroRun`. -/
theorem prefixZeroRunEnd_eq_of_isPrefixMaxZeroRun {f : ℕ → R} {N a b : ℕ}
    (h : IsPrefixMaxZeroRun f N a b) : prefixZeroRunEnd f N a = b :=
  (isPrefixMaxZeroRun_prefixZeroRunEnd h.start_lt h.isZeroRunStart).eq_end h

/-- Endpoint formula for `prefixZeroRunLen` when `a < N` starts a zero run. -/
theorem prefixZeroRunLen_eq_sub_add_one {f : ℕ → R} {N a : ℕ}
    (haN : a < N) (ha : Combinatorics.IsZeroRunStart f a) :
    prefixZeroRunLen f N a = prefixZeroRunEnd f N a + 1 - a := by
  classical
  rw [prefixZeroRunLen_def, ite_eq_left ⟨haN, ha⟩]

/-- Length formula for `prefixZeroRunLen` from `IsPrefixMaxZeroRun`. -/
theorem prefixZeroRunLen_eq_of_isPrefixMaxZeroRun {f : ℕ → R} {N a b : ℕ}
    (h : IsPrefixMaxZeroRun f N a b) : prefixZeroRunLen f N a = b + 1 - a := by
  rw [prefixZeroRunLen_eq_sub_add_one h.start_lt h.isZeroRunStart,
    prefixZeroRunEnd_eq_of_isPrefixMaxZeroRun h]

/-- Positivity of `prefixZeroRunLen` whenever `a < N` starts a zero run. -/
theorem prefixZeroRunLen_pos {f : ℕ → R} {N a : ℕ}
    (haN : a < N) (ha : Combinatorics.IsZeroRunStart f a) : 0 < prefixZeroRunLen f N a := by
  have hrun := isPrefixMaxZeroRun_prefixZeroRunEnd haN ha
  rw [prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrun]
  exact hrun.len_pos

/-- Congruence of `prefixZeroRunEnd` under pointwise zero-vanishing equivalence on `[0, N)`. -/
theorem prefixZeroRunEnd_congr_zero {f : ℕ → R} {g : ℕ → R'} {N : ℕ}
    (h : ∀ n < N, f n = 0 ↔ g n = 0) (a : ℕ) :
    prefixZeroRunEnd f N a = prefixZeroRunEnd g N a := by
  by_cases haN : a < N
  · have hstart : Combinatorics.IsZeroRunStart f a ↔ Combinatorics.IsZeroRunStart g a :=
      isZeroRunStart_congr_zero_le fun n hn ↦ h n (lt_of_le_of_lt hn haN)
    by_cases ha : Combinatorics.IsZeroRunStart f a
    · have hrun := isPrefixMaxZeroRun_prefixZeroRunEnd haN ha
      have hrun' := (isPrefixMaxZeroRun_congr_zero h a (prefixZeroRunEnd f N a)).mp hrun
      exact (prefixZeroRunEnd_eq_of_isPrefixMaxZeroRun hrun').symm
    · have ha' : ¬ Combinatorics.IsZeroRunStart g a := fun hg ↦ ha (hstart.mpr hg)
      rw [prefixZeroRunEnd_of_not (not_and.mpr fun _ ↦ ha),
        prefixZeroRunEnd_of_not (not_and.mpr fun _ ↦ ha')]
  · rw [prefixZeroRunEnd_of_not fun hc ↦ haN hc.1,
      prefixZeroRunEnd_of_not fun hc ↦ haN hc.1]

/-- Congruence of `prefixZeroRunLen` under pointwise zero-vanishing equivalence on `[0, N)`. -/
theorem prefixZeroRunLen_congr_zero {f : ℕ → R} {g : ℕ → R'} {N : ℕ}
    (h : ∀ n < N, f n = 0 ↔ g n = 0) (a : ℕ) :
    prefixZeroRunLen f N a = prefixZeroRunLen g N a := by
  by_cases haN : a < N
  · have hstart : Combinatorics.IsZeroRunStart f a ↔ Combinatorics.IsZeroRunStart g a :=
      isZeroRunStart_congr_zero_le fun n hn ↦ h n (lt_of_le_of_lt hn haN)
    by_cases ha : Combinatorics.IsZeroRunStart f a
    · rw [prefixZeroRunLen_eq_sub_add_one haN ha,
        prefixZeroRunLen_eq_sub_add_one haN (hstart.mp ha), prefixZeroRunEnd_congr_zero h a]
    · have ha' : ¬ Combinatorics.IsZeroRunStart g a := fun hg ↦ ha (hstart.mpr hg)
      rw [prefixZeroRunLen_of_not (not_and.mpr fun _ ↦ ha),
        prefixZeroRunLen_of_not (not_and.mpr fun _ ↦ ha')]
  · rw [prefixZeroRunLen_of_not fun hc ↦ haN hc.1,
      prefixZeroRunLen_of_not fun hc ↦ haN hc.1]

/-- Every zero entry `n < N` belongs to a unique prefix maximal zero run in `[0, N)`. -/
theorem existsUnique_isPrefixMaxZeroRun_mem {f : ℕ → R} {N n : ℕ}
    (hn : n < N) (hf : f n = 0) :
    ∃! p : ℕ × ℕ, IsPrefixMaxZeroRun f N p.1 p.2 ∧ n ∈ Finset.Icc p.1 p.2 := by
  classical
  have hex : ∃ a, a ≤ n ∧ ∀ k ∈ Finset.Icc a n, f k = 0 :=
    ⟨n, le_rfl, fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      obtain rfl : k = n := by omega
      exact hf⟩
  let a := Nat.find hex
  have ha_spec : a ≤ n ∧ ∀ k ∈ Finset.Icc a n, f k = 0 := Nat.find_spec hex
  have ha_start : Combinatorics.IsZeroRunStart f a := by
    refine ⟨ha_spec.2 a (Finset.left_mem_Icc.mpr ha_spec.1), ?_⟩
    rcases eq_or_ne a 0 with ha0 | ha0
    · exact Or.inl ha0
    · right
      have hapos : 0 < a := Nat.pos_of_ne_zero ha0
      intro hf_prev
      apply Nat.find_min hex (Nat.sub_lt hapos Nat.one_pos)
      refine ⟨by omega, fun k hk ↦ ?_⟩
      rw [Finset.mem_Icc] at hk
      by_cases hka : k = a - 1
      · subst hka; exact hf_prev
      · exact ha_spec.2 k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
  have haN : a < N := lt_of_le_of_lt ha_spec.1 hn
  let b := prefixZeroRunEnd f N a
  have hrun : IsPrefixMaxZeroRun f N a b := isPrefixMaxZeroRun_prefixZeroRunEnd haN ha_start
  have hle_ab : a ≤ b := hrun.le
  have hnb : n ≤ b := by
    by_contra hlt
    have hbn : b + 1 ≤ n := by omega
    have hbN : b + 1 < N := lt_of_le_of_lt hbn hn
    have hnz : f (b + 1) ≠ 0 := hrun.end_cond.resolve_left hbN.ne
    exact hnz (ha_spec.2 (b + 1) (Finset.mem_Icc.mpr ⟨by omega, hbn⟩))
  refine ⟨(a, b), ⟨hrun, Finset.mem_Icc.mpr ⟨ha_spec.1, hnb⟩⟩, fun p hp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := hp.1.eq_of_mem hrun hp.2 (Finset.mem_Icc.mpr ⟨ha_spec.1, hnb⟩)
  exact Prod.ext hp1 hp2

/-- Partition of zeros in `[0, N)` as a disjoint union of prefix maximal zero-run intervals. -/
theorem filter_range_zero_eq_biUnion (f : ℕ → R) (N : ℕ) [DecidablePred (fun n ↦ f n = 0)]
    [DecidablePred (Combinatorics.IsZeroRunStart f)] :
    (Finset.range N).filter (fun n ↦ f n = 0) =
      ((Finset.range N).filter (Combinatorics.IsZeroRunStart f)).biUnion
        (fun a ↦ Finset.Icc a (prefixZeroRunEnd f N a)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, hf⟩
    obtain ⟨p, ⟨hrun, hmem⟩, -⟩ := existsUnique_isPrefixMaxZeroRun_mem hn hf
    rw [Finset.mem_Icc] at hmem
    refine ⟨p.1, ⟨hrun.start_lt, hrun.isZeroRunStart⟩, hmem.1, ?_⟩
    rw [prefixZeroRunEnd_eq_of_isPrefixMaxZeroRun hrun]
    exact hmem.2
  · rintro ⟨a, ⟨haN, ha⟩, han, hnb⟩
    have hrun := isPrefixMaxZeroRun_prefixZeroRunEnd haN ha
    exact ⟨lt_of_le_of_lt hnb hrun.lt, hrun.eq_zero han hnb⟩

/-- Total number of zeros in `[0, N)` equals the sum of `prefixZeroRunLen` over run starts. -/
theorem card_filter_range_zero_eq_sum (f : ℕ → R) (N : ℕ) [DecidablePred (fun n ↦ f n = 0)]
    [DecidablePred (Combinatorics.IsZeroRunStart f)] :
    ((Finset.range N).filter (fun n ↦ f n = 0)).card =
      ∑ a ∈ (Finset.range N).filter (Combinatorics.IsZeroRunStart f), prefixZeroRunLen f N a := by
  rw [filter_range_zero_eq_biUnion f N, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Nat.card_Icc, prefixZeroRunLen_eq_sub_add_one ha.1 ha.2]
  · intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    exact (isPrefixMaxZeroRun_prefixZeroRunEnd ha₁.1 ha₁.2).disjoint
      (isPrefixMaxZeroRun_prefixZeroRunEnd ha₂.1 ha₂.2) hne

end PrefixZeroRuns

section IndexedZeroRuns

variable {R R' : Type*} [Zero R] [Zero R']

/-- Predicate asserting that the `i`-th (`1`-based) zero-run start exists in `f`. -/
def HasZeroRun (f : ℕ → R) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∀ hf : (Set.ofPred (Combinatorics.IsZeroRunStart f)).Finite, i - 1 < hf.toFinset.card

/-- Definitional unfolding of `HasZeroRun`. -/
theorem hasZeroRun_def (f : ℕ → R) (i : ℕ) :
    HasZeroRun f i ↔
      1 ≤ i ∧ ∀ hf : (Set.ofPred (Combinatorics.IsZeroRunStart f)).Finite,
        i - 1 < hf.toFinset.card :=
  Iff.rfl

/-- Index `0` never satisfies `HasZeroRun`. -/
@[simp]
theorem hasZeroRun_zero (f : ℕ → R) : ¬ HasZeroRun f 0 :=
  fun h ↦ Nat.not_succ_le_zero 0 h.1

/-- An infinite zero-run-start set satisfies `HasZeroRun f i` for every `i ≥ 1`. -/
theorem hasZeroRun_of_infinite {f : ℕ → R}
    (hinf : (Set.ofPred (Combinatorics.IsZeroRunStart f)).Infinite) {i : ℕ} (hi : 1 ≤ i) :
    HasZeroRun f i :=
  ⟨hi, fun hf ↦ False.elim (hinf hf)⟩

/-- Number of maximal zero runs starting strictly before `N`. -/
noncomputable def numZeroRunsBefore (f : ℕ → R) (N : ℕ) : ℕ := by
  classical
  exact Nat.count (Combinatorics.IsZeroRunStart f) N

/-- Definitional unfolding of `numZeroRunsBefore`. -/
theorem numZeroRunsBefore_def (f : ℕ → R) (N : ℕ) :
    numZeroRunsBefore f N = by
      classical
      exact Nat.count (Combinatorics.IsZeroRunStart f) N :=
  rfl

/-- Equivalence between `numZeroRunsBefore f N` and `Nat.count` under any decidable instance. -/
theorem numZeroRunsBefore_eq_count (f : ℕ → R) (N : ℕ)
    [DecidablePred (Combinatorics.IsZeroRunStart f)] :
    numZeroRunsBefore f N = Nat.count (Combinatorics.IsZeroRunStart f) N := by
  classical
  rw [numZeroRunsBefore_def, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1; ext a; simp

/-- At `N = 0`, `numZeroRunsBefore f 0 = 0`. -/
@[simp]
theorem numZeroRunsBefore_zero (f : ℕ → R) : numZeroRunsBefore f 0 = 0 := by
  classical
  rw [numZeroRunsBefore_def]
  simp

/-- Filter-cardinality formula for `numZeroRunsBefore f N`. -/
theorem numZeroRunsBefore_eq_card_filter (f : ℕ → R) (N : ℕ)
    [DecidablePred (Combinatorics.IsZeroRunStart f)] :
    numZeroRunsBefore f N =
      ((Finset.range N).filter (Combinatorics.IsZeroRunStart f)).card := by
  rw [numZeroRunsBefore_eq_count, Nat.count_eq_card_filter_range]

/-- Monotonicity of `numZeroRunsBefore f`. -/
theorem numZeroRunsBefore_mono (f : ℕ → R) : Monotone (numZeroRunsBefore f) := by
  classical
  intro a b hab
  rw [numZeroRunsBefore_def, numZeroRunsBefore_def]
  exact Nat.count_monotone (Combinatorics.IsZeroRunStart f) hab

/-- Step recurrence for `numZeroRunsBefore f (N + 1)`. -/
theorem numZeroRunsBefore_succ (f : ℕ → R) (N : ℕ)
    [DecidablePred (Combinatorics.IsZeroRunStart f)] :
    numZeroRunsBefore f (N + 1) =
      numZeroRunsBefore f N + if Combinatorics.IsZeroRunStart f N then 1 else 0 := by
  rw [numZeroRunsBefore_eq_count, numZeroRunsBefore_eq_count, Nat.count_succ]

/-- Congruence of `numZeroRunsBefore` under pointwise zero-vanishing equivalence on `[0, N)`. -/
theorem numZeroRunsBefore_congr_zero {f : ℕ → R} {g : ℕ → R'} {N : ℕ}
    (h : ∀ n < N, f n = 0 ↔ g n = 0) :
    numZeroRunsBefore f N = numZeroRunsBefore g N := by
  classical
  rw [numZeroRunsBefore_eq_card_filter, numZeroRunsBefore_eq_card_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun haN ↦
    isZeroRunStart_congr_zero_le fun n hn ↦ h n (lt_of_le_of_lt hn haN)

/-- Right endpoint of the `i`-th (`1`-based) maximal zero run of `f`, guarded to return `0`
when the `i`-th run does not exist or does not terminate. -/
noncomputable def zeroRunEnd (f : ℕ → R) (i : ℕ) : ℕ := by
  classical
  exact if HasZeroRun f i then
    let a := Combinatorics.nthZeroRunStart f i
    if hex : ∃ k, a < k ∧ f k ≠ 0 then Nat.find hex - 1 else 0
  else 0

/-- Definitional unfolding of `zeroRunEnd`. -/
theorem zeroRunEnd_def (f : ℕ → R) (i : ℕ) :
    zeroRunEnd f i = by
      classical
      exact if HasZeroRun f i then
        let a := Combinatorics.nthZeroRunStart f i
        if hex : ∃ k, a < k ∧ f k ≠ 0 then Nat.find hex - 1 else 0
      else 0 :=
  rfl

/-- Finset interval `Finset.Icc (Combinatorics.nthZeroRunStart f i) (zeroRunEnd f i)` of the
`i`-th (`1`-based) maximal zero run of `f`, guarded to `∅` when no finite `i`-th run exists. -/
noncomputable def zeroRunInterval (f : ℕ → R) (i : ℕ) : Finset ℕ := by
  classical
  exact if HasZeroRun f i then
    let a := Combinatorics.nthZeroRunStart f i
    if hex : ∃ k, a < k ∧ f k ≠ 0 then Finset.Icc a (Nat.find hex - 1) else ∅
  else ∅

/-- Definitional unfolding of `zeroRunInterval`. -/
theorem zeroRunInterval_def (f : ℕ → R) (i : ℕ) :
    zeroRunInterval f i = by
      classical
      exact if HasZeroRun f i then
        let a := Combinatorics.nthZeroRunStart f i
        if hex : ∃ k, a < k ∧ f k ≠ 0 then Finset.Icc a (Nat.find hex - 1) else ∅
      else ∅ :=
  rfl

/-- At `i = 0`, `zeroRunEnd f 0 = 0`. -/
@[simp]
theorem zeroRunEnd_zero (f : ℕ → R) : zeroRunEnd f 0 = 0 := by
  classical
  rw [zeroRunEnd_def]
  simp

/-- At `i = 0`, `zeroRunInterval f 0 = ∅`. -/
@[simp]
theorem zeroRunInterval_zero (f : ℕ → R) : zeroRunInterval f 0 = ∅ := by
  classical
  rw [zeroRunInterval_def]
  simp

/-- Guarded zero value of `Combinatorics.nthZeroRunStart f i` when `¬ HasZeroRun f i`. -/
theorem nthZeroRunStart_of_not {f : ℕ → R} {i : ℕ} (h : ¬ HasZeroRun f i) :
    Combinatorics.nthZeroRunStart f i = 0 := by
  rw [Combinatorics.nthZeroRunStart_def]
  split_ifs with hi0
  · rfl
  · rw [hasZeroRun_def, not_and, not_forall] at h
    rcases h (Nat.pos_of_ne_zero hi0) with ⟨hf, hle⟩
    exact Nat.nth_of_card_le hf (Nat.le_of_not_lt hle)

/-- Guarded zero value of `zeroRunEnd f i` when `¬ HasZeroRun f i`. -/
theorem zeroRunEnd_of_not {f : ℕ → R} {i : ℕ} (h : ¬ HasZeroRun f i) :
    zeroRunEnd f i = 0 := by
  classical
  rw [zeroRunEnd_def, ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]

/-- Guarded zero value of `Combinatorics.nthZeroRunLength f i` when `¬ HasZeroRun f i`. -/
theorem nthZeroRunLength_of_not {f : ℕ → R} {i : ℕ} (h : ¬ HasZeroRun f i) :
    Combinatorics.nthZeroRunLength f i = 0 := by
  classical
  rw [Combinatorics.nthZeroRunLength_def,
    dite_eq_right_iff.mpr fun hc ↦ False.elim (h ⟨hc.1, hc.2.1⟩)]

/-- The cardinality of `zeroRunInterval f i` equals `Combinatorics.nthZeroRunLength f i`. -/
theorem card_zeroRunInterval (f : ℕ → R) (i : ℕ) :
    (zeroRunInterval f i).card = Combinatorics.nthZeroRunLength f i := by
  classical
  by_cases hi : HasZeroRun f i
  · by_cases hex : ∃ k, Combinatorics.nthZeroRunStart f i < k ∧ f k ≠ 0
    · obtain ⟨k, hk_lt, hfk⟩ := hex
      let p : ∃ k, Combinatorics.nthZeroRunStart f i < k ∧ f k ≠ 0 := ⟨k, hk_lt, hfk⟩
      have hex' : ∃ b, Combinatorics.nthZeroRunStart f i ≤ b ∧ f (b + 1) ≠ 0 := by
        have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk_lt
        refine ⟨k - 1, by omega, ?_⟩
        rwa [Nat.sub_add_cancel hk0]
      have hfind_eq : Nat.find hex' + 1 = Nat.find p := by
        have hk_spec := Nat.find_spec p
        have hx_spec := Nat.find_spec hex'
        have hpos : 0 < Nat.find p :=
          lt_of_le_of_lt (Nat.zero_le _) hk_spec.1
        have hle1 : Nat.find hex' ≤ Nat.find p - 1 :=
          Nat.find_min' hex' ⟨by omega, by rw [Nat.sub_add_cancel hpos]; exact hk_spec.2⟩
        have hle2 : Nat.find p ≤ Nat.find hex' + 1 :=
          Nat.find_min' p ⟨Nat.lt_succ_of_le hx_spec.1, hx_spec.2⟩
        omega
      have hlt_find : Combinatorics.nthZeroRunStart f i < Nat.find p :=
        (Nat.find_spec p).1
      rw [zeroRunInterval_def, ite_eq_left hi, dite_eq_left p,
        Combinatorics.nthZeroRunLength_def, dite_eq_left ⟨hi.1, hi.2, hex'⟩, Nat.card_Icc]
      omega
    · have hex' : ¬ ∃ b, Combinatorics.nthZeroRunStart f i ≤ b ∧ f (b + 1) ≠ 0 := by
        rintro ⟨b, hb, hfb⟩
        exact hex ⟨b + 1, Nat.lt_succ_of_le hb, hfb⟩
      rw [zeroRunInterval_def, ite_eq_left hi, dite_eq_right_iff.mpr fun hc ↦ False.elim (hex hc),
        Combinatorics.nthZeroRunLength_def,
        dite_eq_right_iff.mpr fun hc ↦ False.elim (hex' hc.2.2)]
      simp
  · rw [zeroRunInterval_def, ite_eq_right_iff.mpr fun hc ↦ False.elim (hi hc),
      nthZeroRunLength_of_not hi]
    simp

/-- Whenever `HasZeroRun f i`, `Combinatorics.nthZeroRunStart f i` starts a zero run. -/
theorem isZeroRunStart_nthZeroRunStart {f : ℕ → R} {i : ℕ} (hi : HasZeroRun f i) :
    Combinatorics.IsZeroRunStart f (Combinatorics.nthZeroRunStart f i) := by
  rw [Combinatorics.nthZeroRunStart_def, ite_eq_right_iff.mpr fun h0 ↦ by have := hi.1; omega]
  exact Nat.nth_mem (i - 1) hi.2

/-- `[Combinatorics.nthZeroRunStart f i, zeroRunEnd f i]` is a finite maximal zero run whenever
`HasZeroRun f i` and `f` does not vanish identically above `Combinatorics.nthZeroRunStart f i`. -/
theorem isMaxZeroRun_nthZeroRunStart_zeroRunEnd {f : ℕ → R} {i : ℕ} (hi : HasZeroRun f i)
    (hex : ∃ k, Combinatorics.nthZeroRunStart f i < k ∧ f k ≠ 0) :
    Combinatorics.IsMaxZeroRun f (Combinatorics.nthZeroRunStart f i) (zeroRunEnd f i) := by
  classical
  have ha := isZeroRunStart_nthZeroRunStart hi
  rw [zeroRunEnd_def, ite_eq_left hi, dite_eq_left hex]
  exact find_isMaxZeroRun ha hex

/-- Endpoint difference formula for `Combinatorics.nthZeroRunLength f i`. -/
theorem nthZeroRunLength_eq_end_sub_start_add_one {f : ℕ → R} {i : ℕ} (hi : HasZeroRun f i)
    (hex : ∃ k, Combinatorics.nthZeroRunStart f i < k ∧ f k ≠ 0) :
    Combinatorics.nthZeroRunLength f i =
      zeroRunEnd f i + 1 - Combinatorics.nthZeroRunStart f i :=
  Combinatorics.nthZeroRunLength_eq_of_isMaxZeroRun hi.1 hi.2 rfl
    (isMaxZeroRun_nthZeroRunStart_zeroRunEnd hi hex)

/-- Nonzero `Combinatorics.nthZeroRunLength f i` yields existence, maximality, and the endpoint
length formula. -/
theorem isMaxZeroRun_of_nthZeroRunLength_ne_zero {f : ℕ → R} {i : ℕ}
    (hle : Combinatorics.nthZeroRunLength f i ≠ 0) :
    HasZeroRun f i ∧
      Combinatorics.IsMaxZeroRun f (Combinatorics.nthZeroRunStart f i) (zeroRunEnd f i) ∧
      Combinatorics.nthZeroRunLength f i =
        zeroRunEnd f i + 1 - Combinatorics.nthZeroRunStart f i := by
  classical
  have hi : HasZeroRun f i := by
    by_contra h
    exact hle (nthZeroRunLength_of_not h)
  have hex : ∃ k, Combinatorics.nthZeroRunStart f i < k ∧ f k ≠ 0 := by
    by_contra h
    have hnot : ¬ (1 ≤ i ∧
        (∀ hf : (Set.ofPred (Combinatorics.IsZeroRunStart f)).Finite, i - 1 < hf.toFinset.card) ∧
        ∃ b, Combinatorics.nthZeroRunStart f i ≤ b ∧ f (b + 1) ≠ 0) := by
      rintro ⟨_, _, b, hb, hfb⟩
      exact h ⟨b + 1, Nat.lt_succ_of_le hb, hfb⟩
    apply hle
    rw [Combinatorics.nthZeroRunLength_def, dite_eq_right_iff.mpr fun hc ↦ False.elim (hnot hc)]
  exact ⟨hi, isMaxZeroRun_nthZeroRunStart_zeroRunEnd hi hex,
    nthZeroRunLength_eq_end_sub_start_add_one hi hex⟩

/-- When `f` has infinitely many zero-run starts, every zero run `i ≥ 1` terminates. -/
theorem exists_ne_zero_gt_nthZeroRunStart_of_infinite {f : ℕ → R}
    (hinf : (Set.ofPred (Combinatorics.IsZeroRunStart f)).Infinite) {i : ℕ} (hi : 1 ≤ i) :
    ∃ k, Combinatorics.nthZeroRunStart f i < k ∧ f k ≠ 0 := by
  have has : HasZeroRun f i := hasZeroRun_of_infinite hinf hi
  have has' : HasZeroRun f (i + 1) := hasZeroRun_of_infinite hinf (by omega)
  have h1 : Combinatorics.nthZeroRunStart f i =
      Nat.nth (Combinatorics.IsZeroRunStart f) (i - 1) := by
    rw [Combinatorics.nthZeroRunStart_def, ite_eq_right_iff.mpr (by omega)]
  have h2 : Combinatorics.nthZeroRunStart f (i + 1) =
      Nat.nth (Combinatorics.IsZeroRunStart f) i := by
    rw [Combinatorics.nthZeroRunStart_succ]
  have hlt : Combinatorics.nthZeroRunStart f i < Combinatorics.nthZeroRunStart f (i + 1) := by
    rw [h1, h2]
    exact (Nat.nth_lt_nth hinf).mpr (by omega)
  have hstart1 := isZeroRunStart_nthZeroRunStart has
  have hstart2 := isZeroRunStart_nthZeroRunStart has'
  have hpos : 0 < Combinatorics.nthZeroRunStart f (i + 1) := by omega
  have hnz : f (Combinatorics.nthZeroRunStart f (i + 1) - 1) ≠ 0 :=
    isZeroRunStart_pred_ne_zero hstart2 hpos
  have hlt_pred :
      Combinatorics.nthZeroRunStart f i < Combinatorics.nthZeroRunStart f (i + 1) - 1 := by
    rcases (by omega :
        Combinatorics.nthZeroRunStart f i ≤
          Combinatorics.nthZeroRunStart f (i + 1) - 1).eq_or_lt with heq | hlt'
    · exact False.elim (hnz (heq ▸ isZeroRunStart_eq_zero hstart1))
    · exact hlt'
  exact ⟨Combinatorics.nthZeroRunStart f (i + 1) - 1, hlt_pred, hnz⟩

/-- When `f` has infinitely many zero-run starts, every `i ≥ 1` gives a finite maximal zero run. -/
theorem isMaxZeroRun_nthZeroRunStart_zeroRunEnd_of_infinite {f : ℕ → R}
    (hinf : (Set.ofPred (Combinatorics.IsZeroRunStart f)).Infinite) {i : ℕ} (hi : 1 ≤ i) :
    Combinatorics.IsMaxZeroRun f (Combinatorics.nthZeroRunStart f i) (zeroRunEnd f i) :=
  isMaxZeroRun_nthZeroRunStart_zeroRunEnd (hasZeroRun_of_infinite hinf hi)
    (exists_ne_zero_gt_nthZeroRunStart_of_infinite hinf hi)

/-- When `f` has infinitely many zero-run starts, every `i ≥ 1` has positive run length. -/
theorem nthZeroRunLength_pos_of_infinite {f : ℕ → R}
    (hinf : (Set.ofPred (Combinatorics.IsZeroRunStart f)).Infinite) {i : ℕ} (hi : 1 ≤ i) :
    0 < Combinatorics.nthZeroRunLength f i := by
  have has := hasZeroRun_of_infinite hinf hi
  have hex := exists_ne_zero_gt_nthZeroRunStart_of_infinite hinf hi
  rw [nthZeroRunLength_eq_end_sub_start_add_one has hex]
  exact isMaxZeroRun_len_pos (isMaxZeroRun_nthZeroRunStart_zeroRunEnd has hex)

/-- Indexing of a maximal zero run `[a, b]` recovers its start `a`. -/
theorem nthZeroRunStart_of_isMaxZeroRun {f : ℕ → R} {a b : ℕ}
    (h : Combinatorics.IsMaxZeroRun f a b) :
    Combinatorics.nthZeroRunStart f (numZeroRunsBefore f a + 1) = a := by
  classical
  rw [Combinatorics.nthZeroRunStart_succ, numZeroRunsBefore_eq_count,
    Nat.nth_count h.isZeroRunStart]

/-- Indexing of a maximal zero run `[a, b]` recovers its right endpoint `b`. -/
theorem zeroRunEnd_of_isMaxZeroRun {f : ℕ → R} {a b : ℕ}
    (h : Combinatorics.IsMaxZeroRun f a b) :
    zeroRunEnd f (numZeroRunsBefore f a + 1) = b := by
  classical
  have has : HasZeroRun f (numZeroRunsBefore f a + 1) := by
    refine ⟨Nat.le_add_left 1 _, fun hf ↦ ?_⟩
    rw [numZeroRunsBefore_eq_count]
    exact Nat.count_lt_card hf h.isZeroRunStart
  have hs := nthZeroRunStart_of_isMaxZeroRun h
  have hex : ∃ k, Combinatorics.nthZeroRunStart f (numZeroRunsBefore f a + 1) < k ∧ f k ≠ 0 :=
    ⟨b + 1, by rw [hs]; have := h.1; omega, isMaxZeroRun_succ_ne_zero h⟩
  have hrun := isMaxZeroRun_nthZeroRunStart_zeroRunEnd has hex
  rw [hs] at hrun
  exact hrun.unique_right h

/-- Indexing of a maximal zero run `[a, b]` recovers its length `b + 1 - a`. -/
theorem nthZeroRunLength_of_isMaxZeroRun {f : ℕ → R} {a b : ℕ}
    (h : Combinatorics.IsMaxZeroRun f a b) :
    Combinatorics.nthZeroRunLength f (numZeroRunsBefore f a + 1) = b + 1 - a := by
  classical
  have has : HasZeroRun f (numZeroRunsBefore f a + 1) := by
    refine ⟨Nat.le_add_left 1 _, fun hf ↦ ?_⟩
    rw [numZeroRunsBefore_eq_count]
    exact Nat.count_lt_card hf h.isZeroRunStart
  have hs := nthZeroRunStart_of_isMaxZeroRun h
  have he := zeroRunEnd_of_isMaxZeroRun h
  have hex : ∃ k, Combinatorics.nthZeroRunStart f (numZeroRunsBefore f a + 1) < k ∧ f k ≠ 0 :=
    ⟨b + 1, by rw [hs]; have := h.1; omega, isMaxZeroRun_succ_ne_zero h⟩
  rw [nthZeroRunLength_eq_end_sub_start_add_one has hex, hs, he]

/-- `numZeroRunsBefore f (Combinatorics.nthZeroRunStart f i) + 1 = i` when `HasZeroRun f i`. -/
theorem numZeroRunsBefore_nthZeroRunStart {f : ℕ → R} {i : ℕ} (hi : HasZeroRun f i) :
    numZeroRunsBefore f (Combinatorics.nthZeroRunStart f i) + 1 = i := by
  classical
  have hnth : Combinatorics.nthZeroRunStart f i =
      Nat.nth (Combinatorics.IsZeroRunStart f) (i - 1) := by
    rw [Combinatorics.nthZeroRunStart_def, ite_eq_right_iff.mpr (by have := hi.1; omega)]
  rw [numZeroRunsBefore_eq_count, hnth, Nat.count_nth hi.2]
  have := hi.1
  omega

/-- Runs `1 ≤ i ≤ numZeroRunsBefore f N` when `f N ≠ 0` correspond to prefix maximal zero runs
in `[0, N)`. -/
theorem hasZeroRun_of_le_numZeroRunsBefore_of_ne_zero {f : ℕ → R} {N i : ℕ}
    (hN : f N ≠ 0) (hi1 : 1 ≤ i) (hiN : i ≤ numZeroRunsBefore f N) :
    HasZeroRun f i ∧ Combinatorics.nthZeroRunStart f i < N ∧
      Combinatorics.IsMaxZeroRun f (Combinatorics.nthZeroRunStart f i) (zeroRunEnd f i) ∧
      IsPrefixMaxZeroRun f N (Combinatorics.nthZeroRunStart f i) (zeroRunEnd f i) ∧
      Combinatorics.nthZeroRunLength f i =
        prefixZeroRunLen f N (Combinatorics.nthZeroRunStart f i) := by
  classical
  have hcount : i - 1 < Nat.count (Combinatorics.IsZeroRunStart f) N := by
    rw [← numZeroRunsBefore_eq_count]
    omega
  have has : HasZeroRun f i := ⟨hi1, fun hf ↦ lt_of_lt_of_le hcount (Nat.count_le_card hf N)⟩
  have hs_lt : Combinatorics.nthZeroRunStart f i < N := by
    have hnth : Combinatorics.nthZeroRunStart f i =
        Nat.nth (Combinatorics.IsZeroRunStart f) (i - 1) := by
      rw [Combinatorics.nthZeroRunStart_def, ite_eq_right_iff.mpr (by omega)]
    rw [hnth]
    exact Nat.nth_lt_of_lt_count hcount
  have hex : ∃ k, Combinatorics.nthZeroRunStart f i < k ∧ f k ≠ 0 := ⟨N, hs_lt, hN⟩
  have hmax := isMaxZeroRun_nthZeroRunStart_zeroRunEnd has hex
  have hpref := (isPrefixMaxZeroRun_iff_isMaxZeroRun_of_ne_zero hN).mpr ⟨hs_lt, hmax⟩
  have hlen : Combinatorics.nthZeroRunLength f i =
      prefixZeroRunLen f N (Combinatorics.nthZeroRunStart f i) := by
    rw [nthZeroRunLength_eq_end_sub_start_add_one has hex,
      prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hpref]
  exact ⟨has, hs_lt, hmax, hpref, hlen⟩

/-- `Combinatorics.nthZeroRunStart` depends only on the zero-vanishing pattern of the sequence. -/
theorem nthZeroRunStart_congr_zero {f : ℕ → R} {g : ℕ → R'}
    (h : ∀ n, f n = 0 ↔ g n = 0) (i : ℕ) :
    Combinatorics.nthZeroRunStart f i = Combinatorics.nthZeroRunStart g i := by
  have hpred : Combinatorics.IsZeroRunStart f = Combinatorics.IsZeroRunStart g :=
    funext fun a ↦ propext (isZeroRunStart_congr_zero h a)
  rw [Combinatorics.nthZeroRunStart_def, Combinatorics.nthZeroRunStart_def, hpred]

/-- `zeroRunEnd` depends only on the zero-vanishing pattern of the sequence. -/
theorem zeroRunEnd_congr_zero {f : ℕ → R} {g : ℕ → R'}
    (h : ∀ n, f n = 0 ↔ g n = 0) (i : ℕ) :
    zeroRunEnd f i = zeroRunEnd g i := by
  have hpred : Combinatorics.IsZeroRunStart f = Combinatorics.IsZeroRunStart g :=
    funext fun a ↦ propext (isZeroRunStart_congr_zero h a)
  by_cases hi : HasZeroRun f i
  · have hi' : HasZeroRun g i := by simpa [hasZeroRun_def, hpred] using hi
    have hstart : Combinatorics.nthZeroRunStart f i = Combinatorics.nthZeroRunStart g i :=
      nthZeroRunStart_congr_zero h i
    by_cases hex_f : ∃ k, Combinatorics.nthZeroRunStart f i < k ∧ f k ≠ 0
    · have hex_g : ∃ k, Combinatorics.nthZeroRunStart g i < k ∧ g k ≠ 0 := by
        obtain ⟨k, hk, hnz⟩ := hex_f
        exact ⟨k, hstart ▸ hk, fun hg ↦ hnz ((h k).mpr hg)⟩
      have hf := isMaxZeroRun_nthZeroRunStart_zeroRunEnd hi hex_f
      have hg := (isMaxZeroRun_congr_zero h _ _).mp hf
      rw [hstart] at hg
      exact hg.unique_right (isMaxZeroRun_nthZeroRunStart_zeroRunEnd hi' hex_g)
    · have hex_g : ¬ ∃ k, Combinatorics.nthZeroRunStart g i < k ∧ g k ≠ 0 := by
        rintro ⟨k, hk, hnz⟩
        exact hex_f ⟨k, hstart.symm ▸ hk, fun hf ↦ hnz ((h k).mp hf)⟩
      classical
      rw [zeroRunEnd_def, zeroRunEnd_def, ite_eq_left hi, ite_eq_left hi',
        dite_eq_right_iff.mpr fun hc ↦ False.elim (hex_f hc),
        dite_eq_right_iff.mpr fun hc ↦ False.elim (hex_g hc)]
  · have hi' : ¬ HasZeroRun g i := by simpa [hasZeroRun_def, hpred] using hi
    rw [zeroRunEnd_of_not hi, zeroRunEnd_of_not hi']

/-- `Combinatorics.nthZeroRunLength` depends only on the zero-vanishing pattern of the sequence. -/
theorem nthZeroRunLength_congr_zero {f : ℕ → R} {g : ℕ → R'}
    (h : ∀ n, f n = 0 ↔ g n = 0) (i : ℕ) :
    Combinatorics.nthZeroRunLength f i = Combinatorics.nthZeroRunLength g i := by
  have hpred : Combinatorics.IsZeroRunStart f = Combinatorics.IsZeroRunStart g :=
    funext fun a ↦ propext (isZeroRunStart_congr_zero h a)
  by_cases hi : HasZeroRun f i
  · have hi' : HasZeroRun g i := by simpa [hasZeroRun_def, hpred] using hi
    by_cases hex_f : ∃ k, Combinatorics.nthZeroRunStart f i < k ∧ f k ≠ 0
    · have hex_g : ∃ k, Combinatorics.nthZeroRunStart g i < k ∧ g k ≠ 0 := by
        obtain ⟨k, hk, hnz⟩ := hex_f
        exact ⟨k, nthZeroRunStart_congr_zero h i ▸ hk, fun hg ↦ hnz ((h k).mpr hg)⟩
      rw [nthZeroRunLength_eq_end_sub_start_add_one hi hex_f,
        nthZeroRunLength_eq_end_sub_start_add_one hi' hex_g,
        zeroRunEnd_congr_zero h i, nthZeroRunStart_congr_zero h i]
    · have hex_g : ¬ ∃ k, Combinatorics.nthZeroRunStart g i < k ∧ g k ≠ 0 := by
        rintro ⟨k, hk, hnz⟩
        exact hex_f ⟨k, (nthZeroRunStart_congr_zero h i).symm ▸ hk, fun hf ↦ hnz ((h k).mp hf)⟩
      classical
      have hf_not : ¬ (1 ≤ i ∧
          (∀ hf : (Set.ofPred (Combinatorics.IsZeroRunStart f)).Finite, i - 1 < hf.toFinset.card) ∧
          ∃ b, Combinatorics.nthZeroRunStart f i ≤ b ∧ f (b + 1) ≠ 0) := by
        rintro ⟨_, _, b, hb, hfb⟩
        exact hex_f ⟨b + 1, Nat.lt_succ_of_le hb, hfb⟩
      have hg_not : ¬ (1 ≤ i ∧
          (∀ hf : (Set.ofPred (Combinatorics.IsZeroRunStart g)).Finite, i - 1 < hf.toFinset.card) ∧
          ∃ b, Combinatorics.nthZeroRunStart g i ≤ b ∧ g (b + 1) ≠ 0) := by
        rintro ⟨_, _, b, hb, hgb⟩
        exact hex_g ⟨b + 1, Nat.lt_succ_of_le hb, hgb⟩
      rw [Combinatorics.nthZeroRunLength_def, Combinatorics.nthZeroRunLength_def,
        dite_eq_right_iff.mpr fun hc ↦ False.elim (hf_not hc),
        dite_eq_right_iff.mpr fun hc ↦ False.elim (hg_not hc)]
  · have hi' : ¬ HasZeroRun g i := by simpa [hasZeroRun_def, hpred] using hi
    rw [nthZeroRunLength_of_not hi, nthZeroRunLength_of_not hi']

/-- Agreement of `Combinatorics.nthZeroRunLength` on prefixes terminated by a nonzero entry. -/
theorem nthZeroRunLength_congr_zero_le {f : ℕ → R} {g : ℕ → R'} {N i : ℕ}
    (h : ∀ n ≤ N, f n = 0 ↔ g n = 0) (hfN : f N ≠ 0)
    (hi : i ≤ numZeroRunsBefore f N) :
    Combinatorics.nthZeroRunLength f i = Combinatorics.nthZeroRunLength g i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hgN : g N ≠ 0 := by simpa [h N le_rfl] using hfN
    have hcount_eq : numZeroRunsBefore f N = numZeroRunsBefore g N :=
      numZeroRunsBefore_congr_zero fun n hn ↦ h n hn.le
    have hif := hasZeroRun_of_le_numZeroRunsBefore_of_ne_zero hfN hi1 hi
    have hig := hasZeroRun_of_le_numZeroRunsBefore_of_ne_zero hgN hi1 (hcount_eq ▸ hi)
    have hstart_eq : Combinatorics.nthZeroRunStart f i = Combinatorics.nthZeroRunStart g i := by
      classical
      have hsub : ∀ m ≤ N,
          Combinatorics.IsZeroRunStart f m ↔ Combinatorics.IsZeroRunStart g m :=
        fun m hm ↦ isZeroRunStart_congr_zero_le fun n hn ↦ h n (hn.trans hm)
      have hcount_le : ∀ a ≤ N, numZeroRunsBefore f a = numZeroRunsBefore g a :=
        fun a ha ↦ numZeroRunsBefore_congr_zero fun n hn ↦ h n (hn.le.trans ha)
      have hcf := numZeroRunsBefore_nthZeroRunStart hif.1
      have hcg := numZeroRunsBefore_nthZeroRunStart hig.1
      have hle_fg : Combinatorics.nthZeroRunStart g i ≤ Combinatorics.nthZeroRunStart f i := by
        by_contra hlt
        have hc_lt : numZeroRunsBefore g (Combinatorics.nthZeroRunStart f i) <
            numZeroRunsBefore g (Combinatorics.nthZeroRunStart g i) := by
          rw [numZeroRunsBefore_eq_count, numZeroRunsBefore_eq_count]
          exact Nat.count_strict_mono
            ((hsub _ hif.2.1.le).mp (isZeroRunStart_nthZeroRunStart hif.1)) (lt_of_not_ge hlt)
        rw [← hcount_le _ hif.2.1.le] at hc_lt
        omega
      have hle_gf : Combinatorics.nthZeroRunStart f i ≤ Combinatorics.nthZeroRunStart g i := by
        by_contra hlt
        have hc_lt : numZeroRunsBefore f (Combinatorics.nthZeroRunStart g i) <
            numZeroRunsBefore f (Combinatorics.nthZeroRunStart f i) := by
          rw [numZeroRunsBefore_eq_count, numZeroRunsBefore_eq_count]
          exact Nat.count_strict_mono
            ((hsub _ hig.2.1.le).mpr (isZeroRunStart_nthZeroRunStart hig.1)) (lt_of_not_ge hlt)
        rw [hcount_le _ hig.2.1.le] at hc_lt
        omega
      exact le_antisymm hle_gf hle_fg
    rw [hif.2.2.2.2, hig.2.2.2.2, hstart_eq]
    exact prefixZeroRunLen_congr_zero (fun n hn ↦ h n hn.le) _

end IndexedZeroRuns

section Records

/-- Positive index `k` is a `1`-based left-to-right maximum if `1 ≤ k`. -/
theorem isLeftToRightMaxAt_pos {a : ℕ → ℕ} {k : ℕ}
    (h : Combinatorics.IsLeftToRightMaxAt a k) : 1 ≤ k :=
  h.1

/-- Preceding entries `1 ≤ i < k` are at most `a k` when `k` is a left-to-right maximum. -/
theorem isLeftToRightMaxAt_le_of_lt {a : ℕ → ℕ} {k i : ℕ}
    (h : Combinatorics.IsLeftToRightMaxAt a k) (hi1 : 1 ≤ i) (hik : i < k) : a i ≤ a k :=
  h.2 i hi1 hik

/-- Any entry `1 ≤ i ≤ k` is at most `a k` when `k` is a left-to-right maximum. -/
theorem isLeftToRightMaxAt_le_of_le {a : ℕ → ℕ} {k i : ℕ}
    (h : Combinatorics.IsLeftToRightMaxAt a k) (hi1 : 1 ≤ i) (hik : i ≤ k) : a i ≤ a k :=
  hik.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) (fun hlt ↦ h.2 i hi1 hlt)

/-- Strict left-to-right maxima (`a i < a k` for `1 ≤ i < k`) satisfy `IsLeftToRightMaxAt`. -/
theorem isLeftToRightMaxAt_of_strict {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ i, 1 ≤ i → i < k → a i < a k) : Combinatorics.IsLeftToRightMaxAt a k :=
  ⟨hk, fun i hi1 hik ↦ (h i hi1 hik).le⟩

/-- An earlier larger entry `a k < a i` prevents `k` from being a left-to-right maximum. -/
theorem not_isLeftToRightMaxAt_of_lt {a : ℕ → ℕ} {i k : ℕ}
    (hi1 : 1 ≤ i) (hik : i < k) (hlt : a k < a i) : ¬ Combinatorics.IsLeftToRightMaxAt a k :=
  fun hk ↦ hlt.not_ge (hk.2 i hi1 hik)

/-- Interval characterization of `Combinatorics.IsLeftToRightMaxAt` over `Finset.Ico 1 k`. -/
private lemma isLeftToRightMaxAt_iff_forall_mem_Ico (a : ℕ → ℕ) (k : ℕ) :
    Combinatorics.IsLeftToRightMaxAt a k ↔ 1 ≤ k ∧ ∀ i ∈ Finset.Ico 1 k, a i ≤ a k := by
  simp [Combinatorics.isLeftToRightMaxAt_iff, Finset.mem_Ico]

section ZeroRunRecordBridge

variable {R : Type*} [Zero R]

/-- Left-to-right maximum criterion for the zero run `[a, b]` in terms of earlier runs. -/
theorem isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun {f : ℕ → R} {a b : ℕ}
    (hrun : Combinatorics.IsMaxZeroRun f a b) :
    Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength f)
        (numZeroRunsBefore f a + 1) ↔
      ∀ a' b', Combinatorics.IsMaxZeroRun f a' b' → a' < a → b' + 1 - a' ≤ b + 1 - a := by
  classical
  have hk_len := nthZeroRunLength_of_isMaxZeroRun hrun
  have hk_start := nthZeroRunStart_of_isMaxZeroRun hrun
  have hk_has : HasZeroRun f (numZeroRunsBefore f a + 1) := by
    refine ⟨Nat.le_add_left 1 _, fun hf ↦ ?_⟩
    rw [numZeroRunsBefore_eq_count]
    exact Nat.count_lt_card hf hrun.isZeroRunStart
  constructor
  · intro hrec a' b' hrun' ha'
    have hi_len := nthZeroRunLength_of_isMaxZeroRun hrun'
    have hik : numZeroRunsBefore f a' + 1 < numZeroRunsBefore f a + 1 := by
      rw [numZeroRunsBefore_eq_count, numZeroRunsBefore_eq_count]
      exact Nat.add_lt_add_right (Nat.count_strict_mono hrun'.isZeroRunStart ha') 1
    simpa [hi_len, hk_len] using hrec.2 (numZeroRunsBefore f a' + 1) (Nat.le_add_left 1 _) hik
  · intro hall
    refine ⟨Nat.le_add_left 1 _, fun i hi1 hik ↦ ?_⟩
    have hi_has : HasZeroRun f i := ⟨hi1, fun hf ↦ lt_of_lt_of_le (by omega) (hk_has.2 hf)⟩
    have ha'_lt : Combinatorics.nthZeroRunStart f i < a := by
      rw [← hk_start, Combinatorics.nthZeroRunStart_def, Combinatorics.nthZeroRunStart_def,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      exact Nat.nth_lt_nth' (by omega) hk_has.2
    have hapred_nz : f (a - 1) ≠ 0 :=
      isZeroRunStart_pred_ne_zero hrun.isZeroRunStart (Nat.lt_of_le_of_lt (Nat.zero_le _) ha'_lt)
    have ha'_lt_pred : Combinatorics.nthZeroRunStart f i < a - 1 := by
      rcases (by omega : Combinatorics.nthZeroRunStart f i ≤ a - 1).eq_or_lt with heq | hlt'
      · exact False.elim
          (hapred_nz (heq ▸ isZeroRunStart_eq_zero (isZeroRunStart_nthZeroRunStart hi_has)))
      · exact hlt'
    have hex : ∃ m, Combinatorics.nthZeroRunStart f i < m ∧ f m ≠ 0 :=
      ⟨a - 1, ha'_lt_pred, hapred_nz⟩
    rw [nthZeroRunLength_eq_end_sub_start_add_one hi_has hex, hk_len]
    exact hall (Combinatorics.nthZeroRunStart f i) (zeroRunEnd f i)
      (isMaxZeroRun_nthZeroRunStart_zeroRunEnd hi_has hex) ha'_lt

/-- Left-to-right maximum criterion at `k ≥ 1` when `f` has infinitely many zero-run starts. -/
theorem isLeftToRightMaxAt_nthZeroRunLength_iff_of_infinite {f : ℕ → R}
    (hinf : (Set.ofPred (Combinatorics.IsZeroRunStart f)).Infinite) {k : ℕ} (hk : 1 ≤ k) :
    Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength f) k ↔
      ∀ a' b', Combinatorics.IsMaxZeroRun f a' b' →
        a' < Combinatorics.nthZeroRunStart f k →
        b' + 1 - a' ≤ Combinatorics.nthZeroRunLength f k := by
  have has := hasZeroRun_of_infinite hinf hk
  have hex := exists_ne_zero_gt_nthZeroRunStart_of_infinite hinf hk
  have hrun := isMaxZeroRun_nthZeroRunStart_zeroRunEnd has hex
  have hlen := nthZeroRunLength_eq_end_sub_start_add_one has hex
  have hk_eq := numZeroRunsBefore_nthZeroRunStart has
  have hiff := isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun hrun
  rw [hk_eq, ← hlen] at hiff
  exact hiff

/-- Prefix-localized left-to-right maximum criterion when `f N ≠ 0`. -/
theorem isLeftToRightMaxAt_nthZeroRunLength_of_prefix_ne_zero {f : ℕ → R} {N k : ℕ}
    (hN : f N ≠ 0) (hk1 : 1 ≤ k) (hkN : k ≤ numZeroRunsBefore f N) :
    Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength f) k ↔
      ∀ a' b', IsPrefixMaxZeroRun f N a' b' → a' < Combinatorics.nthZeroRunStart f k →
        b' + 1 - a' ≤ Combinatorics.nthZeroRunLength f k := by
  have hinfo := hasZeroRun_of_le_numZeroRunsBefore_of_ne_zero hN hk1 hkN
  have hmax := hinfo.2.2.1
  have hk_eq := numZeroRunsBefore_nthZeroRunStart hinfo.1
  have hlen := nthZeroRunLength_eq_end_sub_start_add_one hinfo.1 ⟨N, hinfo.2.1, hN⟩
  have hiff := isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun hmax
  rw [hk_eq, ← hlen] at hiff
  rw [hiff]
  refine ⟨fun h a' b' hpref' ha' ↦ h a' b' (hpref'.isMaxZeroRun_of_ne_zero hN) ha',
    fun h a' b' hmax' ha' ↦ ?_⟩
  exact h a' b'
    ((isPrefixMaxZeroRun_iff_isMaxZeroRun_of_ne_zero hN).mpr ⟨lt_trans ha' hinfo.2.1, hmax'⟩) ha'

/-- Equivalence between positive record values of `Combinatorics.nthZeroRunLength f` and maximal
zero runs dominating all earlier runs. -/
theorem exists_isLeftToRightMaxAt_nthZeroRunLength_iff {f : ℕ → R} {v : ℕ} (hv : 0 < v) :
    (∃ k, Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength f) k ∧
        Combinatorics.nthZeroRunLength f k = v) ↔
      ∃ a b, Combinatorics.IsMaxZeroRun f a b ∧ b + 1 - a = v ∧
        ∀ a' b', Combinatorics.IsMaxZeroRun f a' b' → a' < a → b' + 1 - a' ≤ v := by
  constructor
  · rintro ⟨k, hrec, hlen⟩
    have hnz : Combinatorics.nthZeroRunLength f k ≠ 0 := by omega
    obtain ⟨has, hmax, hlen'⟩ := isMaxZeroRun_of_nthZeroRunLength_ne_zero hnz
    have hrec' : Combinatorics.IsLeftToRightMaxAt (Combinatorics.nthZeroRunLength f)
        (numZeroRunsBefore f (Combinatorics.nthZeroRunStart f k) + 1) :=
      (numZeroRunsBefore_nthZeroRunStart has).symm ▸ hrec
    have hall := (isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun hmax).mp hrec'
    refine ⟨Combinatorics.nthZeroRunStart f k, zeroRunEnd f k, hmax, by omega,
      fun a' b' hrun' ha' ↦ ?_⟩
    have := hall a' b' hrun' ha'
    omega
  · rintro ⟨a, b, hmax, hlen, hall⟩
    refine ⟨numZeroRunsBefore f a + 1, ?_, ?_⟩
    · exact (isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun hmax).mpr
        fun a' b' h' ha' ↦ (hall a' b' h' ha').trans_eq hlen.symm
    · rw [nthZeroRunLength_of_isMaxZeroRun hmax, hlen]

end ZeroRunRecordBridge

end Records

end Papers.arxiv_2609_25742
