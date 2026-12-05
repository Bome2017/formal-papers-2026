module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Del Gaudio, Manos Chatzakis,
   Gayathiri Ravendirane, Botao Peng, Themis Palpanas, "DaiSy: A Library for Scalable Data
   Series Similarity Search", arXiv:2603.27719, https://arxiv.org/abs/2603.27719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2603_27719.DataSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PAA, iSAX Summaries, Lower-Bounding Theorems, and Hierarchical Refinement

This module formalizes Piecewise Aggregate Approximation (PAA), variable-cardinality iSAX
summaries with strictly increasing breakpoint tables, lower-bound distances between queries
and iSAX summaries (as well as between two iSAX summaries), and monotonic tightening under
hierarchical cardinality refinement, corresponding to Sections 2 and 3.1 of Del Gaudio et al.,
*DaiSy: A Library for Scalable Data Series Similarity Search* (`arXiv:2603.27719`,
`main.tex:144, 148, 212–217, 246`).

## Main definitions

- `Papers.arxiv_2603_27719.paa`: Piecewise Aggregate Approximation dividing a series of
  length `w * s` into `w` equal segments of length `s` (`main.tex:144`).
- `Papers.arxiv_2603_27719.Breakpoints`: strictly increasing breakpoint partition of `ℝ`
  into `c > 0` symbolic regions (`main.tex:144`).
- `Papers.arxiv_2603_27719.ISAXWord`: variable-cardinality symbolic iSAX summary across
  `w` segments (`main.tex:144`).
- `Papers.arxiv_2603_27719.isaxQueryDistSq` and `Papers.arxiv_2603_27719.isaxSummaryDistSq`:
  squared lower-bound distances from a query PAA to an iSAX summary and between two iSAX
  summaries (`main.tex:148`).

## Main results

- `paa_l2Sq_le_l2Sq`: the PAA Cauchy-Schwarz lower bound `s * l2Sq (paa T) (paa S) ≤ l2Sq T S`.
- `isaxQueryDistSq_le_l2Sq` and `isaxSummaryDistSq_le_l2Sq`: exact lower-bounding of squared
  Euclidean distance by query-to-iSAX and iSAX-to-iSAX distances (`main.tex:148`).
- `isaxQueryDistSq_mono_refine` and `isaxSummaryDistSq_mono_refine`: hierarchical iSAX
  refinement monotonically tightens lower bounds while preserving admissibility
  (`main.tex:144`).
-/

public section

namespace Papers.arxiv_2603_27719

/-! ### Piecewise Aggregate Approximation (PAA) -/

/-- Piecewise Aggregate Approximation (`PAA`) of a series `S` of length `w * s`, partitioning
the x-axis into `w` equal segments of length `s` represented by their segment means
(`main.tex:144`). -/
public noncomputable def paa {w s : ℕ} (S : DataSeries (w * s)) : DataSeries w :=
  WithLp.toLp 2 (fun j : Fin w ↦
    (∑ r : Fin s, S (finProdFinEquiv (j, r))) / (s : ℝ))

/-- Segment-mean formula for the `j`-th PAA coordinate. -/
public theorem paa_apply {w s : ℕ} (S : DataSeries (w * s)) (j : Fin w) :
    paa S j = (∑ r : Fin s, S (finProdFinEquiv (j, r))) / (s : ℝ) := by
  rfl

/-- Explicit index-arithmetic formula for the `j`-th PAA coordinate. -/
public theorem paa_apply_idx {w s : ℕ} (S : DataSeries (w * s)) (j : Fin w) :
    paa S j =
      (∑ r : Fin s,
        S ⟨j.1 * s + r.1, by
          have hj : j.1 + 1 ≤ w := j.2
          have hr : r.1 < s := r.2
          calc
            j.1 * s + r.1 < j.1 * s + s := Nat.add_lt_add_left hr _
            _ = (j.1 + 1) * s := by ring
            _ ≤ w * s := Nat.mul_le_mul_right s hj⟩) / (s : ℝ) := by
  rw [paa_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine congrArg (fun idx ↦ S idx) (Fin.ext ?_)
  change r.1 + s * j.1 = j.1 * s + r.1
  ring

private theorem seg_mean_sq_le_sum_sq {s : ℕ} (hs : 0 < s) (d : Fin s → ℝ) :
    (s : ℝ) * ((∑ r : Fin s, d r) / (s : ℝ)) ^ 2 ≤ ∑ r : Fin s, (d r) ^ 2 := by
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  set μ : ℝ := (∑ r : Fin s, d r) / (s : ℝ)
  have hsum_d : ∑ r : Fin s, d r = (s : ℝ) * μ := by
    dsimp only [μ]
    field_simp [hs']
  have hvar : 0 ≤ ∑ r : Fin s, (d r - μ) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg (d r - μ)
  have hexpand :
      ∑ r : Fin s, (d r - μ) ^ 2 = (∑ r : Fin s, (d r) ^ 2) - (s : ℝ) * μ ^ 2 := by
    have h1 :
        ∑ r : Fin s, (d r - μ) ^ 2 =
          ∑ r : Fin s, ((d r) ^ 2 - 2 * μ * d r + μ ^ 2) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_d]
    ring
  linarith

/-- PAA Lower-Bounding Theorem: multiplying the squared Euclidean distance between `w`-segment
PAA summaries by the segment length `s` lower-bounds the full `L2 Squared` distance. -/
public theorem paa_l2Sq_le_l2Sq {w s : ℕ} (T S : DataSeries (w * s)) :
    (s : ℝ) * l2Sq (paa T) (paa S) ≤ l2Sq T S := by
  by_cases hs : s = 0
  · subst hs
    simp only [Nat.cast_zero, zero_mul]
    exact l2Sq_nonneg T S
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    rw [l2Sq_eq_sum (paa T) (paa S), l2Sq_eq_sum T S, Finset.mul_sum]
    have hreidx :
        ∑ i : Fin (w * s), (T i - S i) ^ 2 =
          ∑ j : Fin w, ∑ r : Fin s,
            (T (finProdFinEquiv (j, r)) - S (finProdFinEquiv (j, r))) ^ 2 := by
      rw [← Equiv.sum_comp finProdFinEquiv (fun i : Fin (w * s) ↦ (T i - S i) ^ 2),
        Fintype.sum_prod_type]
    rw [hreidx]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdiff :
        paa T j - paa S j =
          (∑ r : Fin s, (T (finProdFinEquiv (j, r)) - S (finProdFinEquiv (j, r)))) / (s : ℝ) := by
      rw [paa_apply, paa_apply, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hdiff]
    exact seg_mean_sq_le_sum_sq hs_pos
      (fun r ↦ T (finProdFinEquiv (j, r)) - S (finProdFinEquiv (j, r)))

/-! ### Breakpoint Partitions and iSAX Regions -/

/-- A strictly increasing table of `c - 1` breakpoints partitioning the y-axis `ℝ` into `c > 0`
contiguous symbolic regions (e.g., normal-distribution quantiles in iSAX, `main.tex:144`). -/
@[ext] public structure Breakpoints (c : ℕ) where
  /-- The alphabet cardinality is positive (`c ≥ 1`). -/
  cardPos : 0 < c
  /-- Strictly increasing cut points `β₀ < β₁ < ⋯ < β_{c-2}`. -/
  cut : Fin (c - 1) → ℝ
  /-- Strict monotonicity of cut points. -/
  strictMono : StrictMono cut

/-- Lower boundary of symbolic region `sym : Fin c` (`none` denotes `-∞`). -/
public def Breakpoints.regionLo {c : ℕ} (B : Breakpoints c) (sym : Fin c) : Option ℝ :=
  if h : 0 < sym.1 then some (B.cut ⟨sym.1 - 1, by omega⟩) else none

/-- Upper boundary of symbolic region `sym : Fin c` (`none` denotes `+∞`). -/
public def Breakpoints.regionHi {c : ℕ} (B : Breakpoints c) (sym : Fin c) : Option ℝ :=
  if h : sym.1 + 1 < c then some (B.cut ⟨sym.1, by omega⟩) else none

/-- The leftmost symbolic region `0` has no finite lower boundary (`-∞`). -/
public theorem Breakpoints.regionLo_zero {c : ℕ} (B : Breakpoints c) :
    B.regionLo ⟨0, B.cardPos⟩ = none := by
  unfold Breakpoints.regionLo
  simp

/-- Any positive symbolic region `sym` (`0 < sym.1`) has lower boundary `B.cut ⟨sym.1 - 1, _⟩`. -/
public theorem Breakpoints.regionLo_of_pos {c : ℕ} (B : Breakpoints c) {sym : Fin c}
    (h : 0 < sym.1) :
    B.regionLo sym = some (B.cut ⟨sym.1 - 1, by omega⟩) := by
  unfold Breakpoints.regionLo
  simp [h]

/-- The rightmost symbolic region (`sym.1 + 1 = c`) has no finite upper boundary (`+∞`). -/
public theorem Breakpoints.regionHi_last {c : ℕ} (B : Breakpoints c) {sym : Fin c}
    (h : sym.1 + 1 = c) :
    B.regionHi sym = none := by
  unfold Breakpoints.regionHi
  have hnot : ¬ (sym.1 + 1 < c) := by omega
  simp [hnot]

/-- Any non-final symbolic region (`sym.1 + 1 < c`) has upper boundary `B.cut ⟨sym.1, _⟩`. -/
public theorem Breakpoints.regionHi_of_lt {c : ℕ} (B : Breakpoints c) {sym : Fin c}
    (h : sym.1 + 1 < c) :
    B.regionHi sym = some (B.cut ⟨sym.1, by omega⟩) := by
  unfold Breakpoints.regionHi
  simp [h]

/-- Half-open membership predicate `lo ≤ x < hi` defining the exact partition of `ℝ` by `B`. -/
public def Breakpoints.inRegion {c : ℕ} (B : Breakpoints c) (sym : Fin c) (x : ℝ) : Prop :=
  (∀ a, B.regionLo sym = some a → a ≤ x) ∧ (∀ b, B.regionHi sym = some b → x < b)

/-- Closed-interval membership predicate `lo ≤ x ≤ hi` for region `sym`. -/
public def Breakpoints.inClosedRegion {c : ℕ} (B : Breakpoints c) (sym : Fin c) (x : ℝ) : Prop :=
  (∀ a, B.regionLo sym = some a → a ≤ x) ∧ (∀ b, B.regionHi sym = some b → x ≤ b)

/-- Half-open membership implies closed-interval membership. -/
public theorem Breakpoints.inRegion.toClosed {c : ℕ} {B : Breakpoints c} {sym : Fin c} {x : ℝ}
    (h : B.inRegion sym x) : B.inClosedRegion sym x :=
  ⟨h.1, fun b hb ↦ le_of_lt (h.2 b hb)⟩

/-- Symbolic iSAX discretization of a real value `x` into `Fin c` via breakpoint table `B`
(`main.tex:144`). -/
public noncomputable def Breakpoints.encodeScalar {c : ℕ} (B : Breakpoints c) (x : ℝ) : Fin c := by
  classical
  have hcard :
      (Finset.univ.filter (fun k : Fin (c - 1) ↦ B.cut k ≤ x)).card < c := by
    have hle :
        (Finset.univ.filter (fun k : Fin (c - 1) ↦ B.cut k ≤ x)).card ≤ c - 1 := by
      calc
        (Finset.univ.filter (fun k : Fin (c - 1) ↦ B.cut k ≤ x)).card
            ≤ (Finset.univ : Finset (Fin (c - 1))).card := Finset.card_filter_le _ _
        _ = c - 1 := Fintype.card_fin (c - 1)
    have hpos := B.cardPos
    omega
  exact ⟨(Finset.univ.filter (fun k : Fin (c - 1) ↦ B.cut k ≤ x)).card, hcard⟩

/-- Every real number `x` lies in the half-open iSAX region assigned by `B.encodeScalar x`. -/
public theorem Breakpoints.mem_inRegion_encodeScalar {c : ℕ} (B : Breakpoints c) (x : ℝ) :
    B.inRegion (B.encodeScalar x) x := by
  classical
  set S := Finset.univ.filter (fun k : Fin (c - 1) ↦ B.cut k ≤ x)
  have hval : (B.encodeScalar x).1 = S.card := by
    unfold Breakpoints.encodeScalar
    dsimp only [S]
  constructor
  · intro a ha
    unfold Breakpoints.regionLo at ha
    split_ifs at ha with hpos
    cases ha
    have hidx :
        (⟨(B.encodeScalar x).1 - 1, by omega⟩ : Fin (c - 1)) = ⟨S.card - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
    by_contra hnot
    have hlt : x < B.cut ⟨S.card - 1, by omega⟩ := lt_of_not_ge hnot
    have hsub : S ⊆ Finset.univ.filter (fun k : Fin (c - 1) ↦ k.1 < S.card - 1) := by
      intro k hk
      dsimp only [S] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      have hle : (⟨S.card - 1, by omega⟩ : Fin (c - 1)) ≤ k := by
        change S.card - 1 ≤ k.1
        omega
      have hcut : B.cut ⟨S.card - 1, by omega⟩ ≤ B.cut k := B.strictMono.monotone hle
      linarith
    have hcard_le : S.card ≤ S.card - 1 := by
      calc
        S.card ≤ (Finset.univ.filter (fun k : Fin (c - 1) ↦ k.1 < S.card - 1)).card :=
          Finset.card_le_card hsub
        _ ≤ (Finset.range (S.card - 1)).card := by
          refine Finset.card_le_card_of_injOn (fun k : Fin (c - 1) ↦ k.1) ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hk ⊢
            exact hk
          · intro k₁ _ k₂ _ heq
            exact Fin.ext heq
        _ = S.card - 1 := Finset.card_range _
    omega
  · intro b hb
    unfold Breakpoints.regionHi at hb
    split_ifs at hb with hltc
    cases hb
    have hidx :
        (⟨(B.encodeScalar x).1, by omega⟩ : Fin (c - 1)) = ⟨S.card, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
    by_contra hnot
    have hle : B.cut ⟨S.card, by omega⟩ ≤ x := le_of_not_gt hnot
    have hsub : Finset.univ.filter (fun k : Fin (c - 1) ↦ k.1 ≤ S.card) ⊆ S := by
      intro k hk
      dsimp only [S]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hkle : k ≤ ⟨S.card, by omega⟩ := hk
      exact le_trans (B.strictMono.monotone hkle) hle
    have hcard_ge : S.card + 1 ≤ S.card := by
      calc
        S.card + 1 = (Finset.range (S.card + 1)).card := (Finset.card_range _).symm
        _ ≤ (Finset.univ.filter (fun k : Fin (c - 1) ↦ k.1 ≤ S.card)).card := by
          refine Finset.card_le_card_of_injOn
            (fun m : ℕ ↦ if hm : m < c - 1 then ⟨m, hm⟩ else ⟨0, by omega⟩) ?_ ?_
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_range] at hm
            have hmc : m < c - 1 := by omega
            simp only [Finset.mem_coe, hmc, ↓reduceDIte, Finset.mem_filter,
              Finset.mem_univ, true_and]
            omega
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
            have h1 : m₁ < c - 1 := by omega
            have h2 : m₂ < c - 1 := by omega
            simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
            exact heq
        _ ≤ S.card := Finset.card_le_card hsub
    omega

/-- Every real number lies in the closed iSAX region assigned by `B.encodeScalar`. -/
public theorem Breakpoints.mem_inClosedRegion_encodeScalar {c : ℕ} (B : Breakpoints c) (x : ℝ) :
    B.inClosedRegion (B.encodeScalar x) x :=
  (B.mem_inRegion_encodeScalar x).toClosed

/-- Regions defined by `B.inRegion` are pairwise disjoint, so the encoding of `x` is unique. -/
public theorem Breakpoints.eq_of_inRegion {c : ℕ} (B : Breakpoints c) {sym₁ sym₂ : Fin c}
    {x : ℝ} (h₁ : B.inRegion sym₁ x) (h₂ : B.inRegion sym₂ x) :
    sym₁ = sym₂ := by
  by_contra hne
  have hlt_or : sym₁.1 < sym₂.1 ∨ sym₂.1 < sym₁.1 := by
    rcases lt_trichotomy sym₁.1 sym₂.1 with h | h | h
    · exact Or.inl h
    · exact absurd (Fin.ext h) hne
    · exact Or.inr h
  rcases hlt_or with hlt | hlt
  · have hhi : B.regionHi sym₁ = some (B.cut ⟨sym₁.1, by omega⟩) := by
      unfold Breakpoints.regionHi
      have h1 : sym₁.1 + 1 < c := by omega
      simp [h1]
    have hlo : B.regionLo sym₂ = some (B.cut ⟨sym₂.1 - 1, by omega⟩) := by
      unfold Breakpoints.regionLo
      have h2 : 0 < sym₂.1 := by omega
      simp [h2]
    have hxlt : x < B.cut ⟨sym₁.1, by omega⟩ := h₁.2 _ hhi
    have hlex : B.cut ⟨sym₂.1 - 1, by omega⟩ ≤ x := h₂.1 _ hlo
    have hmono : B.cut ⟨sym₁.1, by omega⟩ ≤ B.cut ⟨sym₂.1 - 1, by omega⟩ :=
      B.strictMono.monotone (by change sym₁.1 ≤ sym₂.1 - 1; omega)
    linarith
  · have hhi : B.regionHi sym₂ = some (B.cut ⟨sym₂.1, by omega⟩) := by
      unfold Breakpoints.regionHi
      have h1 : sym₂.1 + 1 < c := by omega
      simp [h1]
    have hlo : B.regionLo sym₁ = some (B.cut ⟨sym₁.1 - 1, by omega⟩) := by
      unfold Breakpoints.regionLo
      have h2 : 0 < sym₁.1 := by omega
      simp [h2]
    have hxlt : x < B.cut ⟨sym₂.1, by omega⟩ := h₂.2 _ hhi
    have hlex : B.cut ⟨sym₁.1 - 1, by omega⟩ ≤ x := h₁.1 _ hlo
    have hmono : B.cut ⟨sym₂.1, by omega⟩ ≤ B.cut ⟨sym₁.1 - 1, by omega⟩ :=
      B.strictMono.monotone (by change sym₂.1 ≤ sym₁.1 - 1; omega)
    linarith

/-! ### Interval Lower-Bound Distances and Refinement Monotonicity -/

/-- Distance below an optional lower bound `lo`. -/
public noncomputable def optDistBelow (lo : Option ℝ) (q : ℝ) : ℝ :=
  match lo with
  | some a => max 0 (a - q)
  | none => 0

/-- Distance above an optional upper bound `hi`. -/
public noncomputable def optDistAbove (hi : Option ℝ) (q : ℝ) : ℝ :=
  match hi with
  | some b => max 0 (q - b)
  | none => 0

/-- Minimum distance from scalar `q` to the extended closed interval `[lo, hi]`. -/
public noncomputable def pointToIntervalDist (lo hi : Option ℝ) (q : ℝ) : ℝ :=
  max (optDistBelow lo q) (optDistAbove hi q)

/-- Point-to-interval distance to a right-unbounded ray `[a, +∞)`. -/
public theorem pointToIntervalDist_some_none (a q : ℝ) :
    pointToIntervalDist (some a) none q = max 0 (a - q) := by
  unfold pointToIntervalDist optDistBelow optDistAbove
  exact max_eq_left (le_max_left 0 (a - q))

/-- Point-to-interval distance to a left-unbounded ray `(-∞, b]`. -/
public theorem pointToIntervalDist_none_some (b q : ℝ) :
    pointToIntervalDist none (some b) q = max 0 (q - b) := by
  unfold pointToIntervalDist optDistBelow optDistAbove
  exact max_eq_right (le_max_left 0 (q - b))

/-- Minimum distance between two extended closed intervals `[lo₁, hi₁]` and `[lo₂, hi₂]`. -/
public noncomputable def intervalDist (lo₁ hi₁ lo₂ hi₂ : Option ℝ) : ℝ :=
  max
    (match hi₁, lo₂ with
      | some b₁, some a₂ => max 0 (a₂ - b₁)
      | _, _ => 0)
    (match hi₂, lo₁ with
      | some b₂, some a₁ => max 0 (a₁ - b₂)
      | _, _ => 0)

/-- `pointToIntervalDist` is always nonnegative. -/
public theorem pointToIntervalDist_nonneg (lo hi : Option ℝ) (q : ℝ) :
    0 ≤ pointToIntervalDist lo hi q := by
  unfold pointToIntervalDist optDistBelow
  cases lo with
  | none => exact le_max_left 0 _
  | some a => exact le_trans (le_max_left 0 (a - q)) (le_max_left _ _)

/-- `intervalDist` is always nonnegative. -/
public theorem intervalDist_nonneg (lo₁ hi₁ lo₂ hi₂ : Option ℝ) :
    0 ≤ intervalDist lo₁ hi₁ lo₂ hi₂ := by
  unfold intervalDist
  cases hi₁ <;> cases lo₂ <;> simp

/-- `intervalDist` is symmetric in its two interval arguments. -/
public theorem intervalDist_symm (lo₁ hi₁ lo₂ hi₂ : Option ℝ) :
    intervalDist lo₁ hi₁ lo₂ hi₂ = intervalDist lo₂ hi₂ lo₁ hi₁ := by
  unfold intervalDist
  exact max_comm _ _

/-- Point-to-interval distance lower-bounds `|q - x|` for every `x` inside `[lo, hi]`. -/
public theorem pointToIntervalDist_le_abs_sub {lo hi : Option ℝ} {q x : ℝ}
    (hlo : ∀ a, lo = some a → a ≤ x) (hhi : ∀ b, hi = some b → x ≤ b) :
    pointToIntervalDist lo hi q ≤ |q - x| := by
  unfold pointToIntervalDist optDistBelow optDistAbove
  refine max_le ?_ ?_
  · cases lo with
    | none => exact abs_nonneg _
    | some a =>
        have ha : a ≤ x := hlo a rfl
        refine max_le (abs_nonneg _) ?_
        have h1 : x - q ≤ |q - x| := by
          rw [abs_sub_comm]
          exact le_abs_self (x - q)
        linarith
  · cases hi with
    | none => exact abs_nonneg _
    | some b =>
        have hb : x ≤ b := hhi b rfl
        refine max_le (abs_nonneg _) ?_
        have h1 : q - x ≤ |q - x| := le_abs_self (q - x)
        linarith

/-- Squared point-to-interval distance lower-bounds `(q - x) ^ 2` for `x ∈ [lo, hi]`. -/
public theorem pointToIntervalDist_sq_le_sq_sub {lo hi : Option ℝ} {q x : ℝ}
    (hlo : ∀ a, lo = some a → a ≤ x) (hhi : ∀ b, hi = some b → x ≤ b) :
    pointToIntervalDist lo hi q ^ 2 ≤ (q - x) ^ 2 := by
  have hnonneg : 0 ≤ pointToIntervalDist lo hi q := pointToIntervalDist_nonneg lo hi q
  have hle : pointToIntervalDist lo hi q ≤ |q - x| :=
    pointToIntervalDist_le_abs_sub hlo hhi
  calc
    pointToIntervalDist lo hi q ^ 2 ≤ |q - x| ^ 2 :=
      pow_le_pow_left₀ hnonneg hle 2
    _ = (q - x) ^ 2 := sq_abs (q - x)

/-- Interval-to-interval distance lower-bounds point-to-interval distance for any point in the
first interval. -/
public theorem intervalDist_le_pointToIntervalDist {lo₁ hi₁ lo₂ hi₂ : Option ℝ} {x₁ : ℝ}
    (hlo₁ : ∀ a, lo₁ = some a → a ≤ x₁) (hhi₁ : ∀ b, hi₁ = some b → x₁ ≤ b) :
    intervalDist lo₁ hi₁ lo₂ hi₂ ≤ pointToIntervalDist lo₂ hi₂ x₁ := by
  unfold intervalDist pointToIntervalDist optDistBelow optDistAbove
  refine max_le ?_ ?_
  · cases hi₁ with
    | none => exact pointToIntervalDist_nonneg lo₂ hi₂ x₁
    | some b₁ =>
        have hb₁ : x₁ ≤ b₁ := hhi₁ b₁ rfl
        cases lo₂ with
        | none => exact pointToIntervalDist_nonneg none hi₂ x₁
        | some a₂ =>
            refine le_trans ?_ (le_max_left _ _)
            exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
  · cases hi₂ with
    | none => exact pointToIntervalDist_nonneg lo₂ none x₁
    | some b₂ =>
        cases lo₁ with
        | none => exact pointToIntervalDist_nonneg lo₂ (some b₂) x₁
        | some a₁ =>
            have ha₁ : a₁ ≤ x₁ := hlo₁ a₁ rfl
            refine le_trans ?_ (le_max_right _ _)
            exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

/-- Lower-bound refinement relation: `lo'` is at least as tight a lower bound as `lo`. -/
public def LoRefines (lo' lo : Option ℝ) : Prop :=
  ∀ a, lo = some a → ∃ a', lo' = some a' ∧ a ≤ a'

/-- Upper-bound refinement relation: `hi'` is at least as tight an upper bound as `hi`. -/
public def HiRefines (hi' hi : Option ℝ) : Prop :=
  ∀ b, hi = some b → ∃ b', hi' = some b' ∧ b' ≤ b

/-- Refining an interval monotonically increases `pointToIntervalDist`. -/
public theorem pointToIntervalDist_mono_refine {lo' hi' lo hi : Option ℝ} (q : ℝ)
    (hlo : LoRefines lo' lo) (hhi : HiRefines hi' hi) :
    pointToIntervalDist lo hi q ≤ pointToIntervalDist lo' hi' q := by
  unfold pointToIntervalDist optDistBelow optDistAbove
  refine max_le ?_ ?_
  · cases hlo_eq : lo with
    | none => exact pointToIntervalDist_nonneg lo' hi' q
    | some a =>
        rcases hlo a hlo_eq with ⟨a', ha'_eq, ha_le⟩
        rw [ha'_eq]
        refine le_trans ?_ (le_max_left _ _)
        exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
  · cases hhi_eq : hi with
    | none => exact pointToIntervalDist_nonneg lo' hi' q
    | some b =>
        rcases hhi b hhi_eq with ⟨b', hb'_eq, hb_le⟩
        rw [hb'_eq]
        refine le_trans ?_ (le_max_right _ _)
        exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

/-- Refining either interval monotonically increases `intervalDist`. -/
public theorem intervalDist_mono_refine {lo₁' hi₁' lo₁ hi₁ lo₂' hi₂' lo₂ hi₂ : Option ℝ}
    (hlo₁ : LoRefines lo₁' lo₁) (hhi₁ : HiRefines hi₁' hi₁)
    (hlo₂ : LoRefines lo₂' lo₂) (hhi₂ : HiRefines hi₂' hi₂) :
    intervalDist lo₁ hi₁ lo₂ hi₂ ≤ intervalDist lo₁' hi₁' lo₂' hi₂' := by
  unfold intervalDist
  refine max_le ?_ ?_
  · cases hhi₁_eq : hi₁ with
    | none => exact intervalDist_nonneg lo₁' hi₁' lo₂' hi₂'
    | some b₁ =>
        cases hlo₂_eq : lo₂ with
        | none => exact intervalDist_nonneg lo₁' hi₁' lo₂' hi₂'
        | some a₂ =>
            rcases hhi₁ b₁ hhi₁_eq with ⟨b₁', hb₁'_eq, hb₁_le⟩
            rcases hlo₂ a₂ hlo₂_eq with ⟨a₂', ha₂'_eq, ha₂_le⟩
            rw [hb₁'_eq, ha₂'_eq]
            refine le_trans ?_ (le_max_left _ _)
            exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
  · cases hhi₂_eq : hi₂ with
    | none => exact intervalDist_nonneg lo₁' hi₁' lo₂' hi₂'
    | some b₂ =>
        cases hlo₁_eq : lo₁ with
        | none => exact intervalDist_nonneg lo₁' hi₁' lo₂' hi₂'
        | some a₁ =>
            rcases hhi₂ b₂ hhi₂_eq with ⟨b₂', hb₂'_eq, hb₂_le⟩
            rcases hlo₁ a₁ hlo₁_eq with ⟨a₁', ha₁'_eq, ha₁_le⟩
            rw [hb₂'_eq, ha₁'_eq]
            refine le_trans ?_ (le_max_right _ _)
            exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

/-! ### Variable-Cardinality iSAX Summaries and Lower-Bounding Theorems (`main.tex:144, 148`) -/

/-- A variable-cardinality iSAX summary word of `w` segments, where each segment `j` carries
its own alphabet cardinality, breakpoint partition, and symbolic index (`main.tex:144`). -/
@[ext] public structure ISAXWord (w : ℕ) where
  /-- Per-segment alphabet cardinality. -/
  card : Fin w → ℕ
  /-- Per-segment breakpoint partition. -/
  breakpoints : (j : Fin w) → Breakpoints (card j)
  /-- Per-segment symbolic code. -/
  symbol : (j : Fin w) → Fin (card j)

/-- A `w`-dimensional PAA point `p` lies in the closed symbolic box of `word`. -/
public def ISAXWord.Contains {w : ℕ} (word : ISAXWord w) (p : DataSeries w) : Prop :=
  ∀ j : Fin w, (word.breakpoints j).inClosedRegion (word.symbol j) (p j)

/-- A full-dimensional data series `S : DataSeries (w * s)` is summarized by `word`. -/
public def ISAXWord.ContainsSeries {w s : ℕ} (word : ISAXWord w)
    (S : DataSeries (w * s)) : Prop :=
  word.Contains (paa S)

/-- Construct `word.ContainsSeries S` from per-segment lower and upper boundary checks on
`paa S`. -/
public theorem ISAXWord.containsSeries_of_bounds {w s : ℕ} {word : ISAXWord w}
    {S : DataSeries (w * s)}
    (hlo : ∀ j : Fin w, ∀ a, (word.breakpoints j).regionLo (word.symbol j) = some a → a ≤ paa S j)
    (hhi : ∀ j : Fin w, ∀ b, (word.breakpoints j).regionHi (word.symbol j) = some b → paa S j ≤ b) :
    word.ContainsSeries S := by
  exact fun j ↦ ⟨hlo j, hhi j⟩

/-- Encode a data series `S : DataSeries (w * s)` into an `ISAXWord w` using segment-specific
breakpoint tables `bps` (`main.tex:144`). -/
public noncomputable def isaxEncode {w s : ℕ} (cards : Fin w → ℕ)
    (bps : (j : Fin w) → Breakpoints (cards j)) (S : DataSeries (w * s)) : ISAXWord w where
  card := cards
  breakpoints := bps
  symbol := fun j ↦ (bps j).encodeScalar (paa S j)

/-- Encode a data series `S` using a single shared breakpoint table `B` across all `w` segments. -/
public noncomputable def isaxEncodeUniform {w s c : ℕ} (B : Breakpoints c)
    (S : DataSeries (w * s)) : ISAXWord w :=
  isaxEncode (fun _ ↦ c) (fun _ ↦ B) S

/-- Every data series is contained in its own encoded iSAX summary. -/
public theorem isaxEncode_containsSeries {w s : ℕ} (cards : Fin w → ℕ)
    (bps : (j : Fin w) → Breakpoints (cards j)) (S : DataSeries (w * s)) :
    (isaxEncode cards bps S).ContainsSeries S := by
  intro j
  exact (bps j).mem_inClosedRegion_encodeScalar (paa S j)

/-- Hierarchical refinement relation between iSAX words: every segment interval of `child`
refines the corresponding segment interval of `parent` (`main.tex:144`). -/
public def ISAXWord.Refines {w : ℕ} (child parent : ISAXWord w) : Prop :=
  ∀ j : Fin w,
    LoRefines ((child.breakpoints j).regionLo (child.symbol j))
      ((parent.breakpoints j).regionLo (parent.symbol j)) ∧
    HiRefines ((child.breakpoints j).regionHi (child.symbol j))
      ((parent.breakpoints j).regionHi (parent.symbol j))

/-- Construct `child.Refines parent` from per-segment lower and upper bound refinements. -/
public theorem ISAXWord.refines_of_bounds {w : ℕ} {child parent : ISAXWord w}
    (hlo : ∀ j : Fin w, ∀ a,
      (parent.breakpoints j).regionLo (parent.symbol j) = some a →
      ∃ a', (child.breakpoints j).regionLo (child.symbol j) = some a' ∧ a ≤ a')
    (hhi : ∀ j : Fin w, ∀ b,
      (parent.breakpoints j).regionHi (parent.symbol j) = some b →
      ∃ b', (child.breakpoints j).regionHi (child.symbol j) = some b' ∧ b' ≤ b) :
    child.Refines parent := by
  exact fun j ↦ ⟨hlo j, hhi j⟩

/-- Refinement preserves containment of PAA summaries. -/
public theorem ISAXWord.Refines.contains {w : ℕ} {child parent : ISAXWord w}
    (href : child.Refines parent) {p : DataSeries w} (hmem : child.Contains p) :
    parent.Contains p := by
  intro j
  rcases href j with ⟨hlo, hhi⟩
  rcases hmem j with ⟨hmlo, hmhi⟩
  constructor
  · intro a ha
    rcases hlo a ha with ⟨a', ha', hale⟩
    exact le_trans hale (hmlo a' ha')
  · intro b hb
    rcases hhi b hb with ⟨b', hb', hble⟩
    exact le_trans (hmhi b' hb') hble

/-- Refinement preserves containment of full data series. -/
public theorem ISAXWord.Refines.containsSeries {w s : ℕ} {child parent : ISAXWord w}
    (href : child.Refines parent) {S : DataSeries (w * s)} (hmem : child.ContainsSeries S) :
    parent.ContainsSeries S :=
  href.contains hmem

/-- Squared iSAX lower-bound distance between a query PAA vector `Q` and an iSAX summary
`word`, scaled by segment length `s` (`main.tex:148`). -/
public noncomputable def isaxQueryDistSq {w : ℕ} (s : ℕ) (Q : DataSeries w)
    (word : ISAXWord w) : ℝ :=
  (s : ℝ) * ∑ j : Fin w,
    pointToIntervalDist
      ((word.breakpoints j).regionLo (word.symbol j))
      ((word.breakpoints j).regionHi (word.symbol j))
      (Q j) ^ 2

/-- Segment-sum formula for `isaxQueryDistSq`. -/
public theorem isaxQueryDistSq_eq_sum {w : ℕ} (s : ℕ) (Q : DataSeries w) (word : ISAXWord w) :
    isaxQueryDistSq s Q word =
      (s : ℝ) * ∑ j : Fin w,
        pointToIntervalDist
          ((word.breakpoints j).regionLo (word.symbol j))
          ((word.breakpoints j).regionHi (word.symbol j))
          (Q j) ^ 2 := by
  rfl

/-- Squared iSAX lower-bound distance between two iSAX summaries `word₁` and `word₂`, scaled by
segment length `s` (`main.tex:148`). -/
public noncomputable def isaxSummaryDistSq {w : ℕ} (s : ℕ) (word₁ word₂ : ISAXWord w) : ℝ :=
  (s : ℝ) * ∑ j : Fin w,
    intervalDist
      ((word₁.breakpoints j).regionLo (word₁.symbol j))
      ((word₁.breakpoints j).regionHi (word₁.symbol j))
      ((word₂.breakpoints j).regionLo (word₂.symbol j))
      ((word₂.breakpoints j).regionHi (word₂.symbol j)) ^ 2

/-- `isaxQueryDistSq` is nonnegative. -/
public theorem isaxQueryDistSq_nonneg {w : ℕ} (s : ℕ) (Q : DataSeries w) (word : ISAXWord w) :
    0 ≤ isaxQueryDistSq s Q word := by
  unfold isaxQueryDistSq
  exact mul_nonneg (Nat.cast_nonneg s) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- `isaxSummaryDistSq` is nonnegative. -/
public theorem isaxSummaryDistSq_nonneg {w : ℕ} (s : ℕ) (word₁ word₂ : ISAXWord w) :
    0 ≤ isaxSummaryDistSq s word₁ word₂ := by
  unfold isaxSummaryDistSq
  exact mul_nonneg (Nat.cast_nonneg s) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- `isaxSummaryDistSq` is symmetric. -/
public theorem isaxSummaryDistSq_symm {w : ℕ} (s : ℕ) (word₁ word₂ : ISAXWord w) :
    isaxSummaryDistSq s word₁ word₂ = isaxSummaryDistSq s word₂ word₁ := by
  unfold isaxSummaryDistSq
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalDist_symm]

/-- Query-to-iSAX squared distance lower-bounds the scaled PAA squared distance. -/
public theorem isaxQueryDistSq_le_paa_l2Sq {w : ℕ} (s : ℕ) (Q P : DataSeries w)
    {word : ISAXWord w} (hmem : word.Contains P) :
    isaxQueryDistSq s Q word ≤ (s : ℝ) * l2Sq Q P := by
  unfold isaxQueryDistSq
  rw [l2Sq_eq_sum Q P]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg s)
  exact pointToIntervalDist_sq_le_sq_sub (hmem j).1 (hmem j).2

/-- Query-to-iSAX Lower-Bounding Theorem (`main.tex:148`): for any query `Q` and candidate
series `T` summarized by `word`, `isaxQueryDistSq s (paa Q) word ≤ l2Sq Q T`. -/
public theorem isaxQueryDistSq_le_l2Sq {w s : ℕ} (Q T : DataSeries (w * s))
    {word : ISAXWord w} (hmem : word.ContainsSeries T) :
    isaxQueryDistSq s (paa Q) word ≤ l2Sq Q T :=
  le_trans (isaxQueryDistSq_le_paa_l2Sq s (paa Q) (paa T) hmem) (paa_l2Sq_le_l2Sq Q T)

/-- Query-to-iSAX lower bound specialized to `isaxEncode`. -/
public theorem isaxQueryDistSq_encode_le_l2Sq {w s : ℕ} (cards : Fin w → ℕ)
    (bps : (j : Fin w) → Breakpoints (cards j)) (Q T : DataSeries (w * s)) :
    isaxQueryDistSq s (paa Q) (isaxEncode cards bps T) ≤ l2Sq Q T :=
  isaxQueryDistSq_le_l2Sq Q T (isaxEncode_containsSeries cards bps T)

/-- Summary-to-summary squared iSAX distance lower-bounds query-to-summary distance. -/
public theorem isaxSummaryDistSq_le_isaxQueryDistSq {w : ℕ} (s : ℕ) {Q : DataSeries w}
    {word₁ word₂ : ISAXWord w} (hmem₁ : word₁.Contains Q) :
    isaxSummaryDistSq s word₁ word₂ ≤ isaxQueryDistSq s Q word₂ := by
  unfold isaxSummaryDistSq isaxQueryDistSq
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg s)
  have hnonneg := intervalDist_nonneg
    ((word₁.breakpoints j).regionLo (word₁.symbol j))
    ((word₁.breakpoints j).regionHi (word₁.symbol j))
    ((word₂.breakpoints j).regionLo (word₂.symbol j))
    ((word₂.breakpoints j).regionHi (word₂.symbol j))
  have hle := intervalDist_le_pointToIntervalDist
    (lo₂ := (word₂.breakpoints j).regionLo (word₂.symbol j))
    (hi₂ := (word₂.breakpoints j).regionHi (word₂.symbol j))
    (hmem₁ j).1 (hmem₁ j).2
  exact pow_le_pow_left₀ hnonneg hle 2

/-- iSAX Summary Lower-Bounding Theorem (`main.tex:148`): "The distance between iSAX summaries
provides a lower-bound to the real distance." -/
public theorem isaxSummaryDistSq_le_l2Sq {w s : ℕ} {T S : DataSeries (w * s)}
    {word₁ word₂ : ISAXWord w} (hT : word₁.ContainsSeries T) (hS : word₂.ContainsSeries S) :
    isaxSummaryDistSq s word₁ word₂ ≤ l2Sq T S :=
  le_trans (isaxSummaryDistSq_le_isaxQueryDistSq s hT) (isaxQueryDistSq_le_l2Sq T S hS)

/-- iSAX summary lower bound specialized to `isaxEncode`. -/
public theorem isaxSummaryDistSq_encode_le_l2Sq {w s : ℕ} (cards₁ cards₂ : Fin w → ℕ)
    (bps₁ : (j : Fin w) → Breakpoints (cards₁ j))
    (bps₂ : (j : Fin w) → Breakpoints (cards₂ j))
    (T S : DataSeries (w * s)) :
    isaxSummaryDistSq s (isaxEncode cards₁ bps₁ T) (isaxEncode cards₂ bps₂ S) ≤ l2Sq T S :=
  isaxSummaryDistSq_le_l2Sq
    (isaxEncode_containsSeries cards₁ bps₁ T)
    (isaxEncode_containsSeries cards₂ bps₂ S)

/-- Euclidean `L2` (square-root) lower bound from query-to-iSAX distance (`main.tex:148`). -/
public theorem sqrt_isaxQueryDistSq_le_l2Dist {w s : ℕ} (Q T : DataSeries (w * s))
    {word : ISAXWord w} (hmem : word.ContainsSeries T) :
    Real.sqrt (isaxQueryDistSq s (paa Q) word) ≤ l2Dist Q T := by
  rw [l2Dist_eq_sqrt_l2Sq]
  exact Real.sqrt_le_sqrt (isaxQueryDistSq_le_l2Sq Q T hmem)

/-- Euclidean `L2` (square-root) lower bound between two iSAX summaries (`main.tex:148`). -/
public theorem sqrt_isaxSummaryDistSq_le_l2Dist {w s : ℕ} {T S : DataSeries (w * s)}
    {word₁ word₂ : ISAXWord w} (hT : word₁.ContainsSeries T) (hS : word₂.ContainsSeries S) :
    Real.sqrt (isaxSummaryDistSq s word₁ word₂) ≤ l2Dist T S := by
  rw [l2Dist_eq_sqrt_l2Sq]
  exact Real.sqrt_le_sqrt (isaxSummaryDistSq_le_l2Sq hT hS)

/-- Hierarchical iSAX Refinement Monotonicity (`main.tex:144`): splitting/refining an iSAX node
summary into a higher-cardinality child monotonically tightens the query lower bound. -/
public theorem isaxQueryDistSq_mono_refine {w : ℕ} (s : ℕ) (Q : DataSeries w)
    {child parent : ISAXWord w} (href : child.Refines parent) :
    isaxQueryDistSq s Q parent ≤ isaxQueryDistSq s Q child := by
  unfold isaxQueryDistSq
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg s)
  have hnonneg := pointToIntervalDist_nonneg
    ((parent.breakpoints j).regionLo (parent.symbol j))
    ((parent.breakpoints j).regionHi (parent.symbol j)) (Q j)
  have hle := pointToIntervalDist_mono_refine (Q j) (href j).1 (href j).2
  exact pow_le_pow_left₀ hnonneg hle 2

/-- Hierarchical iSAX Refinement Monotonicity for pairs of iSAX summaries (`main.tex:144`). -/
public theorem isaxSummaryDistSq_mono_refine {w : ℕ} (s : ℕ)
    {child₁ parent₁ child₂ parent₂ : ISAXWord w}
    (href₁ : child₁.Refines parent₁) (href₂ : child₂.Refines parent₂) :
    isaxSummaryDistSq s parent₁ parent₂ ≤ isaxSummaryDistSq s child₁ child₂ := by
  unfold isaxSummaryDistSq
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg s)
  have hnonneg := intervalDist_nonneg
    ((parent₁.breakpoints j).regionLo (parent₁.symbol j))
    ((parent₁.breakpoints j).regionHi (parent₁.symbol j))
    ((parent₂.breakpoints j).regionLo (parent₂.symbol j))
    ((parent₂.breakpoints j).regionHi (parent₂.symbol j))
  have hle := intervalDist_mono_refine (href₁ j).1 (href₁ j).2 (href₂ j).1 (href₂ j).2
  exact pow_le_pow_left₀ hnonneg hle 2

end Papers.arxiv_2603_27719
