module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2608_22488.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Density
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gram–Schmidt Reduction, Chan Shifted-Grid Verification, and Coordinate Blocking

Deterministic geometric and measure-theoretic building blocks for Theorem 1.4 (`FastSepDecomp`):
- Gram–Schmidt isometric embedding of $X \subseteq \ell_2^d$ into $\ell_2^{\min(d, n)}$
  (`main.tex:1177` footnote),
- linear-time diameter verification (`main.tex:1168-1172`),
- Chan (1998) $d' + 1$ shifted-grid close-pairs verification (`main.tex:1174-1191`),
- coordinate-block decomposition and Cauchy–Schwarz aggregation (`main.tex:1078-1140`), and
- uniform finite measures and measure-preserving prefix projections.

## Main definitions

- `padL2`, `gramSchmidtReduce`: exact isometric dimension reduction to $\min(d, n)$.
- `diameterVerifyOk`, `chanCell`, `closePairsVerifyOk`: deterministic verification predicates.
- `extractBlock`: orthogonal coordinate-block extraction.
- `uniformFinMeasure`: uniform probability measure on a finite discrete space.

## Main results

- `dist_gramSchmidtReduce`: exact isometry of `gramSchmidtReduce`.
- `isBounded_of_diameterVerifyOk`, `diameterVerifyOk_of_isBounded_half`: soundness and
  completeness of diameter verification.
- `chanCell_exists_eq_of_dist_le`, `dist_le_of_chanCell_eq`: Chan (1998) shifted-grid collision
  and distance bounds.
- `sum_dist_extractBlock_sq`, `sum_dist_extractBlock_le`: Pythagorean identity and Cauchy–Schwarz
  bound across coordinate blocks.
- `measurePreserving_prefix_pi`: prefix projection of i.i.d. product measures.
-/

public section

namespace Papers.arxiv_2608_22488

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Gram–Schmidt isometric dimension reduction (`main.tex:1177` footnote) -/

/-- Zero-padded isometric embedding from $\ell_2^m$ into $\ell_2^{d'}$ for $m \le d'$. -/
def padL2 {m d' : ℕ} (v : L2 m) : L2 d' :=
  WithLp.toLp 2 (fun i : Fin d' => if h : i.1 < m then v ⟨i.1, h⟩ else 0)

theorem dist_padL2 {m d' : ℕ} (hm : m ≤ d') (u v : L2 m) :
    dist (padL2 (d' := d') u) (padL2 (d' := d') v) = dist u v := by
  have hsq : dist (padL2 (d' := d') u) (padL2 (d' := d') v) ^ 2 = dist u v ^ 2 := by
    rw [dist_l2_sq_eq_sum, dist_l2_sq_eq_sum]
    have hsplit : ∑ i : Fin d', (padL2 (d' := d') u i - padL2 (d' := d') v i) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d' => i.1 < m),
          (padL2 (d' := d') u i - padL2 (d' := d') v i) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [padL2, hi]
    rw [hsplit]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val (n := m)) h))
      (fun j _ => ⟨⟨j.1, j.2.trans_le hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun i hi => ?_)
    have hlt : i.1 < m := (Finset.mem_filter.1 hi).2
    simp [padL2, hlt]
  nlinarith [dist_nonneg (x := padL2 (d' := d') u) (y := padL2 (d' := d') v),
    dist_nonneg (x := u) (y := v)]

/-- Deterministic Gram–Schmidt isometric embedding of a finite dataset $X \subseteq \ell_2^d$ into
$\ell_2^{\min(d, |X|)}$ (`main.tex:1177` footnote). -/
noncomputable def gramSchmidtReduce {d : ℕ} (X : Finset (L2 d)) :
    ↥(X : Set (L2 d)) → L2 (min d X.card) := by
  classical
  let S : Submodule ℝ (L2 d) := Submodule.span ℝ (X : Set (L2 d))
  let b := stdOrthonormalBasis ℝ S
  exact fun x => padL2 (b.repr ⟨x.1, Submodule.subset_span x.2⟩)

theorem dist_gramSchmidtReduce {d : ℕ} (X : Finset (L2 d)) (x y : ↥(X : Set (L2 d))) :
    dist (gramSchmidtReduce X x) (gramSchmidtReduce X y) = dist x y := by
  classical
  unfold gramSchmidtReduce
  set S : Submodule ℝ (L2 d) := Submodule.span ℝ (X : Set (L2 d))
  have hm_d : Module.finrank ℝ S ≤ d := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le S
  have hm_n : Module.finrank ℝ S ≤ X.card := by
    have hcard : (X : Set (L2 d)).toFinset = X := by ext x; simp
    simpa [hcard] using finrank_span_le_card (R := ℝ) (X : Set (L2 d))
  have hm : Module.finrank ℝ S ≤ min d X.card := le_min hm_d hm_n
  rw [dist_padL2 hm]
  set b := stdOrthonormalBasis ℝ S
  rw [b.repr.dist_map]
  rfl

/-! ### Deterministic diameter and Chan (1998) close-pairs verification (`main.tex:1167-1191`) -/

/-- Diameter verification predicate (`main.tex:1168-1172`): every point lies within distance
$\Delta / 2$ of a cluster representative (checking one arbitrary representative per cluster takes
deterministic $O(nd)$ time). -/
def diameterVerifyOk {X : Type*} [PseudoMetricSpace X] (Δ : ℝ) (P : MetricPartition X) : Prop :=
  ∀ x : X, ∃ r : X, P.sameCluster r x ∧ ∀ y : X, P.sameCluster r y → dist r y ≤ Δ / 2

theorem diameterVerifyOk_iff {X : Type*} [PseudoMetricSpace X] (Δ : ℝ) (P : MetricPartition X) :
    diameterVerifyOk Δ P ↔
      ∀ x : X, ∃ r : X, P.sameCluster r x ∧ ∀ y : X, P.sameCluster r y → dist r y ≤ Δ / 2 :=
  Iff.rfl

theorem isBounded_of_diameterVerifyOk {X : Type*} [PseudoMetricSpace X] {Δ : ℝ}
    {P : MetricPartition X} (h : diameterVerifyOk Δ P) : P.IsBounded Δ := by
  rw [MetricPartition.isBounded_iff]
  intro x y hxy
  obtain ⟨r, hrx, hr⟩ := h x
  have hry : P.sameCluster r y := P.sameCluster_trans hrx hxy
  have h1 : dist r x ≤ Δ / 2 := hr x hrx
  have h2 : dist r y ≤ Δ / 2 := hr y hry
  calc dist x y ≤ dist x r + dist r y := dist_triangle x r y
    _ = dist r x + dist r y := by rw [dist_comm]
    _ ≤ Δ / 2 + Δ / 2 := add_le_add h1 h2
    _ = Δ := by ring

theorem diameterVerifyOk_of_isBounded_half {X : Type*} [PseudoMetricSpace X] {Δ : ℝ}
    {P : MetricPartition X} (h : P.IsBounded (Δ / 2)) : diameterVerifyOk Δ P := by
  intro x
  exact ⟨x, P.sameCluster_refl x, fun y hxy => (MetricPartition.isBounded_iff.1 h) x y hxy⟩

/-- Chan (1998) shifted grid cell index for shift $j \in \{0, \dots, d'\}$ and grid side $L > 0$
(`main.tex:1174-1190`). -/
noncomputable def chanCell (L : ℝ) (d' : ℕ) (j : Fin (d' + 1)) (x : L2 d') : Fin d' → ℤ :=
  fun i => ⌊x i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋

/-- Pigeonhole collision lemma for Chan's $d' + 1$ shifted grids: any two points at distance
$\le \tau$ collide in at least one shifted grid of side $L = 2 (d' + 1) \tau$. -/
theorem chanCell_exists_eq_of_dist_le {d' : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {x y : L2 d'} (hxy : dist x y ≤ τ) :
    let L := 2 * ((d' : ℝ) + 1) * τ
    ∃ j : Fin (d' + 1), chanCell L d' j x = chanCell L d' j y := by
  classical
  set L : ℝ := 2 * ((d' : ℝ) + 1) * τ
  have hL : 0 < L := by positivity
  -- For each coordinate `i`, at most one shift `j` separates `x i` and `y i`.
  have hbad_subsingleton : ∀ i : Fin d',
      Set.Subsingleton {j : Fin (d' + 1) |
        ⌊x i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ ≠ ⌊y i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋} := by
    intro i j₁ hj₁ j₂ hj₂
    by_contra hne
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · exact this hj₂ hj₁ (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (Fin.val_ne_of_ne hne).symm)
    have hcoord : |x i - y i| ≤ τ := by
      have h1 := PiLp.norm_apply_le (x - y) i
      simpa [dist_eq_norm, Real.norm_eq_abs] using h1.trans hxy
    set a := min (x i / L) (y i / L)
    set b := max (x i / L) (y i / L)
    have hab0 : 0 ≤ b - a := sub_nonneg.2 (min_le_max)
    have hab_le : b - a ≤ 1 / (2 * ((d' : ℝ) + 1)) := by
      have hba : b - a = |x i / L - y i / L| := by
        simp only [a, b]
        rcases le_total (x i / L) (y i / L) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle)]; ring
        · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]
      rw [hba, ← sub_div, abs_div, abs_of_pos hL]
      calc |x i - y i| / L ≤ τ / L := div_le_div_of_nonneg_right hcoord hL.le
        _ = 1 / (2 * ((d' : ℝ) + 1)) := by simp only [L]; field_simp [hτ.ne']
    -- Extract integer cut points `k₁, k₂` strictly separating `a + j/(d'+1)` and `b + j/(d'+1)`.
    have hcut : ∀ j : Fin (d' + 1),
        ⌊x i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ ≠ ⌊y i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ →
        ∃ k : ℤ, a + (j.1 : ℝ) / ((d' : ℝ) + 1) < (k : ℝ) ∧
          (k : ℝ) ≤ b + (j.1 : ℝ) / ((d' : ℝ) + 1) := by
      intro j hne_f
      have hne_ab : ⌊a + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ ≠ ⌊b + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ := by
        rcases le_total (x i / L) (y i / L) with hle | hle
        · simpa [a, b, min_eq_left hle, max_eq_right hle] using hne_f
        · simpa [a, b, min_eq_right hle, max_eq_left hle] using hne_f.symm
      have hle_ab : ⌊a + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ ≤ ⌊b + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ :=
        Int.floor_mono (by linarith)
      have hlt_ab : ⌊a + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ < ⌊b + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ :=
        lt_of_le_of_ne hle_ab hne_ab
      refine ⟨⌊b + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋, ?_, Int.floor_le _⟩
      have h1 : (⌊a + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ : ℝ) + 1 ≤
          (⌊b + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ : ℝ) := by exact_mod_cast hlt_ab
      linarith [Int.lt_floor_add_one (a + (j.1 : ℝ) / ((d' : ℝ) + 1))]
    obtain ⟨k₁, hk₁_lo, hk₁_hi⟩ := hcut j₁ hj₁
    obtain ⟨k₂, hk₂_lo, hk₂_hi⟩ := hcut j₂ hj₂
    have hdiff_lo : ((j₂.1 : ℝ) - (j₁.1 : ℝ)) / ((d' : ℝ) + 1) - (b - a) <
        ((k₂ - k₁ : ℤ) : ℝ) := by
      push_cast; rw [sub_div]; linarith
    have hdiff_hi : ((k₂ - k₁ : ℤ) : ℝ) <
        ((j₂.1 : ℝ) - (j₁.1 : ℝ)) / ((d' : ℝ) + 1) + (b - a) := by
      push_cast; rw [sub_div]; linarith
    have hj_ge1 : (1 : ℝ) ≤ (j₂.1 : ℝ) - (j₁.1 : ℝ) := by
      have hsub : 1 ≤ j₂.1 - j₁.1 := by omega
      have hsubr : (1 : ℝ) ≤ ((j₂.1 - j₁.1 : ℕ) : ℝ) := by exact_mod_cast hsub
      rw [Nat.cast_sub hlt.le] at hsubr
      exact hsubr
    have hj_led : (j₂.1 : ℝ) - (j₁.1 : ℝ) ≤ (d' : ℝ) := by
      have h2 : j₂.1 ≤ d' := Nat.lt_succ_iff.1 j₂.2
      have h2r : (j₂.1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast h2
      linarith [Nat.cast_nonneg (α := ℝ) j₁.1]
    have hdp : (0 : ℝ) < (d' : ℝ) + 1 := by positivity
    have hk_gt0 : (0 : ℝ) < ((k₂ - k₁ : ℤ) : ℝ) := by
      have h1 : 1 / ((d' : ℝ) + 1) ≤ ((j₂.1 : ℝ) - (j₁.1 : ℝ)) / ((d' : ℝ) + 1) :=
        div_le_div_of_nonneg_right hj_ge1 hdp.le
      have h2 : 1 / (2 * ((d' : ℝ) + 1)) < 1 / ((d' : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) hdp]; linarith
      linarith
    have hk_lt1 : ((k₂ - k₁ : ℤ) : ℝ) < 1 := by
      have h1 : ((j₂.1 : ℝ) - (j₁.1 : ℝ)) / ((d' : ℝ) + 1) ≤ (d' : ℝ) / ((d' : ℝ) + 1) :=
        div_le_div_of_nonneg_right hj_led hdp.le
      have h2 : (d' : ℝ) / ((d' : ℝ) + 1) + 1 / (2 * ((d' : ℝ) + 1)) < 1 := by
        have : (d' : ℝ) / ((d' : ℝ) + 1) + 1 / (2 * ((d' : ℝ) + 1)) =
            (2 * (d' : ℝ) + 1) / (2 * ((d' : ℝ) + 1)) := by field_simp [hdp.ne']
        rw [this, div_lt_one (by positivity)]; linarith
      linarith
    have hk_int1 : (1 : ℤ) ≤ k₂ - k₁ := by
      have : (0 : ℤ) < k₂ - k₁ := by exact_mod_cast hk_gt0
      omega
    have hk_int0 : k₂ - k₁ < 1 := by exact_mod_cast hk_lt1
    omega
  -- Union of `d'` sets of size `≤ 1` has size `≤ d' < d' + 1`, so some `j` avoids all of them.
  let bad : Finset (Fin (d' + 1)) :=
    Finset.univ.biUnion (fun i : Fin d' =>
      Finset.univ.filter (fun j : Fin (d' + 1) =>
        ⌊x i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ ≠ ⌊y i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋))
  have hbad_card : bad.card ≤ d' := by
    calc bad.card
        ≤ ∑ i : Fin d', (Finset.univ.filter (fun j : Fin (d' + 1) =>
            ⌊x i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ ≠
              ⌊y i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin d', 1 := Finset.sum_le_sum (fun i _ => by
            rw [Finset.card_le_one]
            intro j₁ hj₁ j₂ hj₂
            exact hbad_subsingleton i (Finset.mem_filter.1 hj₁).2 (Finset.mem_filter.1 hj₂).2)
      _ = d' := by simp
  have hlt_univ : bad.card < (Finset.univ : Finset (Fin (d' + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine ⟨j, funext (fun i => ?_)⟩
  by_contra hne
  exact hj_not (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
    Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩⟩)

/-- Upper bound on the distance of any pair colliding in Chan's shifted grid of side `L > 0`. -/
theorem dist_le_of_chanCell_eq {d' : ℕ} {L : ℝ} (hL : 0 < L) {j : Fin (d' + 1)}
    {x y : L2 d'} (h : chanCell L d' j x = chanCell L d' j y) :
    dist x y ≤ Real.sqrt d' * L := by
  have hsq : dist x y ^ 2 ≤ (Real.sqrt d' * L) ^ 2 := by
    rw [dist_l2_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d')]
    have hcoord : ∀ i : Fin d', (x i - y i) ^ 2 ≤ L ^ 2 := by
      intro i
      have hi : ⌊x i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ =
          ⌊y i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋ := congrFun h i
      set k := ⌊x i / L + (j.1 : ℝ) / ((d' : ℝ) + 1)⌋
      have hx1 : (k : ℝ) ≤ x i / L + (j.1 : ℝ) / ((d' : ℝ) + 1) := Int.floor_le _
      have hx2 : x i / L + (j.1 : ℝ) / ((d' : ℝ) + 1) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hy1 : (k : ℝ) ≤ y i / L + (j.1 : ℝ) / ((d' : ℝ) + 1) := hi ▸ Int.floor_le _
      have hy2 : y i / L + (j.1 : ℝ) / ((d' : ℝ) + 1) < (k : ℝ) + 1 := hi ▸ Int.lt_floor_add_one _
      have hdiv : |x i / L - y i / L| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos hL, div_le_one hL] at hdiv
      have h1 := (abs_le.1 hdiv).1
      have h2 := (abs_le.1 hdiv).2
      nlinarith
    calc ∑ i : Fin d', (x i - y i) ^ 2
        ≤ ∑ _i : Fin d', L ^ 2 := Finset.sum_le_sum (fun i _ => hcoord i)
      _ = (d' : ℝ) * L ^ 2 := by simp
  nlinarith [dist_nonneg (x := x) (y := y), mul_nonneg (Real.sqrt_nonneg d') hL.le]

/-- Deterministic Chan (1998) close-pairs verification predicate on $X \subseteq \ell_2^d$ after
Gram–Schmidt reduction to $d' = \min(d, |X|)$ (`main.tex:1174-1190`). -/
def closePairsVerifyOk {d : ℕ} (X : Finset (L2 d)) (τ : ℝ)
    (P : MetricPartition ↥(X : Set (L2 d))) : Prop :=
  let d' := min d X.card
  let L := 2 * ((d' : ℝ) + 1) * τ
  ∀ j : Fin (d' + 1), ∀ x y : ↥(X : Set (L2 d)),
    chanCell L d' j (gramSchmidtReduce X x) = chanCell L d' j (gramSchmidtReduce X y) →
      P.sameCluster x y

theorem closePairsVerifyOk_iff {d : ℕ} (X : Finset (L2 d)) (τ : ℝ)
    (P : MetricPartition ↥(X : Set (L2 d))) :
    closePairsVerifyOk X τ P ↔
      ∀ j : Fin (min d X.card + 1), ∀ x y : ↥(X : Set (L2 d)),
        chanCell (2 * (((min d X.card : ℕ) : ℝ) + 1) * τ) (min d X.card) j
            (gramSchmidtReduce X x) =
          chanCell (2 * (((min d X.card : ℕ) : ℝ) + 1) * τ) (min d X.card) j
            (gramSchmidtReduce X y) →
          P.sameCluster x y :=
  Iff.rfl

theorem sameCluster_of_closePairsVerifyOk_of_dist_le {d : ℕ} {X : Finset (L2 d)} {τ : ℝ}
    (hτ : 0 < τ) {P : MetricPartition ↥(X : Set (L2 d))} (hcp : closePairsVerifyOk X τ P)
    {x y : ↥(X : Set (L2 d))} (hxy : dist x y ≤ τ) : P.sameCluster x y := by
  have hxy' : dist (gramSchmidtReduce X x) (gramSchmidtReduce X y) ≤ τ := by
    rwa [dist_gramSchmidtReduce]
  obtain ⟨j, hj⟩ := chanCell_exists_eq_of_dist_le hτ hxy'
  exact hcp j x y hj

theorem exists_close_separated_of_not_closePairsVerifyOk {d : ℕ} {X : Finset (L2 d)} {τ : ℝ}
    (hτ : 0 < τ) {P : MetricPartition ↥(X : Set (L2 d))} (hnot : ¬ closePairsVerifyOk X τ P) :
    ∃ x y : ↥(X : Set (L2 d)),
      dist x y ≤ 2 * Real.sqrt (min d X.card) * ((min d X.card : ℝ) + 1) * τ ∧
      P.cluster x ≠ P.cluster y := by
  unfold closePairsVerifyOk at hnot
  dsimp only at hnot
  push Not at hnot
  obtain ⟨j, x, y, hcell, hne⟩ := hnot
  refine ⟨x, y, ?_, (P.cluster_ne_iff).2 hne⟩
  have hL : 0 < 2 * (((min d X.card : ℕ) : ℝ) + 1) * τ := by positivity
  have hle := dist_le_of_chanCell_eq hL hcell
  rw [dist_gramSchmidtReduce] at hle
  rw [Nat.cast_min] at hle
  linarith

/-! ### Coordinate blocking and uniform finite probability measure -/

/-- Extract the $j$-th coordinate block of length `b` from $\ell_2^k$ (zero-padding beyond $k$). -/
def extractBlock (k b t : ℕ) (j : Fin t) (x : L2 k) : L2 b :=
  WithLp.toLp 2 (fun r : Fin b =>
    if h : j.1 * b + r.1 < k then x ⟨j.1 * b + r.1, h⟩ else 0)

theorem sum_dist_extractBlock_sq {k b t : ℕ} (hb : 0 < b) (hkb : k ≤ t * b) (x y : L2 k) :
    ∑ j : Fin t, dist (extractBlock k b t j x) (extractBlock k b t j y) ^ 2 = dist x y ^ 2 := by
  simp_rw [dist_l2_sq_eq_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let S : Finset (Fin t × Fin b) := Finset.univ.filter (fun p => p.1.1 * b + p.2.1 < k)
  have hsub : ∑ p : Fin t × Fin b,
        (extractBlock k b t p.1 x p.2 - extractBlock k b t p.1 y p.2) ^ 2 =
      ∑ p ∈ S, (extractBlock k b t p.1 x p.2 - extractBlock k b t p.1 y p.2) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [extractBlock, hp]
  rw [hsub]
  refine Finset.sum_bij
    (fun p hp => ⟨p.1.1 * b + p.2.1, (Finset.mem_filter.1 hp).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun p₁ _ p₂ _ heq => by
      have hval : p₁.1.1 * b + p₁.2.1 = p₂.1.1 * b + p₂.2.1 := congrArg Fin.val heq
      have hq : p₁.1.1 = p₂.1.1 := by
        have h1 : (p₁.1.1 * b + p₁.2.1) / b = p₁.1.1 := by
          rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt p₁.2.2, add_zero]
        have h2 : (p₂.1.1 * b + p₂.2.1) / b = p₂.1.1 := by
          rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt p₂.2.2, add_zero]
        rw [← h1, ← h2, hval]
      have hr : p₁.2.1 = p₂.2.1 := by rw [hq] at hval; omega
      exact Prod.ext (Fin.ext hq) (Fin.ext hr))
    (fun i _ => by
      have hq_lt : i.1 / b < t := by
        have h1 : i.1 < t * b := i.2.trans_le hkb
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      refine ⟨(⟨i.1 / b, hq_lt⟩, ⟨i.1 % b, Nat.mod_lt _ hb⟩), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiv : i.1 / b * b + i.1 % b = i.1 := by
          rw [mul_comm]; exact Nat.div_add_mod i.1 b
        omega
      · apply Fin.ext
        dsimp only
        rw [mul_comm]; exact Nat.div_add_mod i.1 b)
    (fun p hp => by
      have hlt : p.1.1 * b + p.2.1 < k := (Finset.mem_filter.1 hp).2
      simp [extractBlock, hlt])

theorem sum_dist_extractBlock_le {k b t : ℕ} (hb : 0 < b) (hkb : k ≤ t * b) (x y : L2 k) :
    ∑ j : Fin t, dist (extractBlock k b t j x) (extractBlock k b t j y) ≤
      Real.sqrt t * dist x y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin t))
    (fun _ => (1 : ℝ)) (fun j => dist (extractBlock k b t j x) (extractBlock k b t j y))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sum_dist_extractBlock_sq hb hkb] at hcs
  have hsq : (∑ j : Fin t, dist (extractBlock k b t j x) (extractBlock k b t j y)) ^ 2 ≤
      (Real.sqrt t * dist x y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
    exact hcs
  have h1 : 0 ≤ ∑ j : Fin t, dist (extractBlock k b t j x) (extractBlock k b t j y) :=
    Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have h2 : 0 ≤ Real.sqrt t * dist x y := mul_nonneg (Real.sqrt_nonneg t) dist_nonneg
  nlinarith

/-- Uniform probability measure on a finite nonempty discrete space. -/
noncomputable def uniformFinMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

theorem isProbabilityMeasure_uniformFinMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (uniformFinMeasure α) := by
  refine ⟨?_⟩
  simp only [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

theorem uniformFinMeasure_real_finset {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (S : Finset α) :
    (uniformFinMeasure α).real (S : Set α) = (Finset.dens S : ℝ) := by
  rw [Measure.real, uniformFinMeasure, smul_apply, smul_eq_mul,
    Measure.count_apply_finset' S.measurableSet, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div, Finset.dens_eq_card_div_card]
  push_cast
  rfl

/-- Lebesgue integral against `uniformFinMeasure` equals the uniform average over `α`. -/
theorem lintegral_uniformFinMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(uniformFinMeasure α) = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a : α, f a := by
  simp only [uniformFinMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

/-- Prefix projection `Fin U₂ → α` to `Fin U₁ → α` ($U₁ \le U₂$) is measure-preserving for any
product of probability measures. -/
theorem measurePreserving_prefix_pi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {U₁ U₂ : ℕ} (hle : U₁ ≤ U₂) :
    MeasurePreserving (fun ω : Fin U₂ → α => fun i : Fin U₁ => ω (Fin.castLE hle i))
      (Measure.pi (fun _ : Fin U₂ => ν)) (Measure.pi (fun _ : Fin U₁ => ν)) := by
  have hm : Measurable (fun ω : Fin U₂ → α => fun i : Fin U₁ => ω (Fin.castLE hle i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (Fin.castLE hle i))
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : Fin U₁ => ν) (fun s hs => ?_)).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let T : Fin U₂ → Set α := fun j => if h : j.1 < U₁ then s ⟨j.1, h⟩ else Set.univ
  have hpre : (fun ω : Fin U₂ → α => fun i : Fin U₁ => ω (Fin.castLE hle i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi T := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, T]
    constructor
    · intro h j
      split_ifs with hj
      · exact h ⟨j.1, hj⟩
      · trivial
    · intro h i
      have hi := h (Fin.castLE hle i)
      simpa [i.2] using hi
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ j : Fin U₂, ν (T j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin U₂ => j.1 < U₁), ν (T j) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [T, hj]
  rw [hprod]
  refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.1 hj).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val (n := U₁)) h))
    (fun i _ => ⟨Fin.castLE hle i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun j hj => by simp [T, (Finset.mem_filter.1 hj).2])


end Papers.arxiv_2608_22488
