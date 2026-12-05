module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Bottleneck Matching Distance, Distance Margin, and Perfect-Matching Test

Defines the bottleneck matching distance `bottleneckDist` on `m`-subsets of a fixed mobility graph
`G_mv`, proves that it forms a metric on `{S : Finset V // S.card = m}` when `G_mv` is connected,
defines the distance margin `distanceMargin` at radius `P`, proves its minimax representation and
monotonicity in `P`, and establishes the bipartite perfect-matching characterization.

## Main declarations

- `bottleneckDist`, `bottleneckDist_le_iff_exists_equiv`, `bottleneckDist_eq_perm`: bottleneck
  matching distance `d_match(S, S')` and permutation characterization.
- `bottleneckDist_self`, `bottleneckDist_comm`, `eq_of_bottleneckDist_eq_zero`,
  `bottleneckDist_triangle`, `bottleneckMetricSpace`: metric properties of `bottleneckDist`.
- `distanceMargin`, `le_distanceMargin_iff`, `distanceMargin_le_of_far`,
  `distanceMargin_eq_sub_sup`, `distanceMargin_monotone`: distance margin `M_t(P)`, minimax
  formula, and monotonicity in `P`.
- `bottleneckDist_le_iff_exists_bipartite_matching`: equivalence between `d_match(S_star, S) ≤ P`,
  existence of a bipartite perfect matching, and Hall's condition.

## Source correspondence

`ArXivPaper1_Final.tex`:
- Definition 2.5 (`\label{def:matching_distance}`): `bottleneckDist`, `bottleneckDist_eq_perm`.
- Proposition 2.6 (`\label{prop:matching_metric}`): `bottleneckDist_self`, `bottleneckDist_comm`,
  `eq_of_bottleneckDist_eq_zero`, `bottleneckDist_triangle`, `bottleneckMetricSpace`.
- Definition 2.7 (`\label{def:margin}`): `distanceMargin`.
- Proposition 5.1 (`\label{prop:far_optimum}`): `distanceMargin_eq_sub_sup`,
  `distanceMargin_monotone`.
- Proposition 5.2 (`\label{prop:matching_test}`):
  `bottleneckDist_le_iff_exists_bipartite_matching`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2610_08152

/-! ### 1. Bottleneck Matching Distance and Metric Property (Definition 2.5, Proposition 2.6) -/

section BottleneckMatching

variable {V : Type*} [DecidableEq V]

/-- Definition 2.5 (`\label{def:matching_distance}`): Bottleneck matching distance `d_match(S, S')`
between two `m`-subsets `S, S' : Finset V` on the mobility graph `G_mv`. Defined as the minimum over
all bijections `e : S ≃ S'` of `max_{s ∈ S} G_mv.dist s.1 (e s).1` (and `0` when `S.card ≠ S'.card`
or `S = ∅`). -/
def bottleneckDist (G_mv : SimpleGraph V) (S S' : Finset V) : ℕ :=
  if hcard : S.card = S'.card then
    if hne : S.Nonempty then
      have : Nonempty S := hne.coe_sort
      have : Nonempty (S ≃ S') := ⟨Fintype.equivOfCardEq (by simpa using hcard)⟩
      Finset.univ.inf' Finset.univ_nonempty fun e : S ≃ S' ↦
        Finset.univ.sup' Finset.univ_nonempty fun s : S ↦ G_mv.dist s.1 (e s).1
    else 0
  else 0

theorem bottleneckDist_def (G_mv : SimpleGraph V) (S S' : Finset V) :
    bottleneckDist G_mv S S' =
      if hcard : S.card = S'.card then
        if hne : S.Nonempty then
          have : Nonempty S := hne.coe_sort
          have : Nonempty (S ≃ S') := ⟨Fintype.equivOfCardEq (by simpa using hcard)⟩
          Finset.univ.inf' Finset.univ_nonempty fun e : S ≃ S' ↦
            Finset.univ.sup' Finset.univ_nonempty fun s : S ↦ G_mv.dist s.1 (e s).1
        else 0
      else 0 :=
  rfl

/-- Characterization of `bottleneckDist G_mv S S' ≤ P` for equal-cardinality subsets: there exists
a bijection `e : S ≃ S'` matching every vertex within graph distance `P`. -/
theorem bottleneckDist_le_iff_exists_equiv {G_mv : SimpleGraph V} {S S' : Finset V}
    (hcard : S.card = S'.card) (P : ℕ) :
    bottleneckDist G_mv S S' ≤ P ↔ ∃ e : S ≃ S', ∀ s : S, G_mv.dist s.1 (e s).1 ≤ P := by
  by_cases hne : S.Nonempty
  · simp only [bottleneckDist_def, hcard, hne, ↓reduceDIte]
    have : Nonempty S := hne.coe_sort
    have : Nonempty (S ≃ S') := ⟨Fintype.equivOfCardEq (by simpa using hcard)⟩
    rw [Finset.inf'_le_iff]
    simp only [Finset.mem_univ, true_and, Finset.sup'_le_iff]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, fun s ↦ hb s trivial⟩, fun ⟨e, he⟩ ↦ ⟨e, fun s _ ↦ he s⟩⟩
  · simp only [bottleneckDist_def, hcard, hne, ↓reduceDIte]
    have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hS'0 : S' = ∅ := Finset.card_eq_zero.mp (by simpa [hS0] using hcard.symm)
    subst hS0; subst hS'0
    simp

/-- Equivalence with the `Equiv.Perm (Fin m)` formula of Definition 2.5 when `S` and `S'` are
enumerated by `Fin m`. -/
theorem bottleneckDist_eq_perm {G_mv : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m)
    {S S' : Finset V} (eS : Fin m ≃ S) (eS' : Fin m ≃ S') :
    bottleneckDist G_mv S S' =
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm (Fin m) ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦
          G_mv.dist (eS i).1 (eS' (π i)).1 := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hS_card : S.card = m := by simpa using (Fintype.card_congr eS).symm
  have hS'_card : S'.card = m := by simpa using (Fintype.card_congr eS').symm
  have hcard : S.card = S'.card := hS_card.trans hS'_card.symm
  have hne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hm)
  simp only [bottleneckDist_def, hcard, hne, ↓reduceDIte]
  have : Nonempty S := hne.coe_sort
  let equivPerm : Equiv.Perm (Fin m) ≃ (S ≃ S') :=
    { toFun := fun π ↦ eS.symm.trans (π.trans eS')
      invFun := fun f ↦ eS.trans (f.trans eS'.symm)
      left_inv := fun π ↦ by ext i; simp
      right_inv := fun f ↦ by ext s; simp }
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro π _
    refine Finset.inf'_le_of_le _ (Finset.mem_univ (equivPerm π)) ?_
    rw [Finset.sup'_le_iff]
    intro s _
    have h1 : (equivPerm π s).1 = (eS' (π (eS.symm s))).1 := rfl
    have h2 : s.1 = (eS (eS.symm s)).1 := by simp
    rw [h2, h1]
    exact Finset.le_sup' (fun i : Fin m ↦ G_mv.dist (eS i).1 (eS' (π i)).1)
      (Finset.mem_univ (eS.symm s))
  · rw [Finset.le_inf'_iff]
    intro f _
    refine Finset.inf'_le_of_le _ (Finset.mem_univ (equivPerm.symm f)) ?_
    rw [Finset.sup'_le_iff]
    intro i _
    have h2 : (eS' (equivPerm.symm f i)).1 = (f (eS i)).1 := by simp [equivPerm]
    rw [h2]
    exact Finset.le_sup' (fun s : S ↦ G_mv.dist s.1 (f s).1) (Finset.mem_univ (eS i))

/-- Proposition 2.6 (`\label{prop:matching_metric}`), reflexivity: `d_match(S, S) = 0`. -/
@[simp]
theorem bottleneckDist_self (G_mv : SimpleGraph V) (S : Finset V) :
    bottleneckDist G_mv S S = 0 := by
  rw [← Nat.le_zero, bottleneckDist_le_iff_exists_equiv rfl 0]
  exact ⟨Equiv.refl S, fun s ↦ by simp⟩

/-- Proposition 2.6 (`\label{prop:matching_metric}`), symmetry:
`d_match(S, S') = d_match(S', S)`. -/
theorem bottleneckDist_comm (G_mv : SimpleGraph V) (S S' : Finset V) :
    bottleneckDist G_mv S S' = bottleneckDist G_mv S' S := by
  by_cases hcard : S.card = S'.card
  · refine le_antisymm ?_ ?_
    · rw [bottleneckDist_le_iff_exists_equiv hcard]
      obtain ⟨e, he⟩ :=
        (bottleneckDist_le_iff_exists_equiv hcard.symm (bottleneckDist G_mv S' S)).mp le_rfl
      refine ⟨e.symm, fun s ↦ ?_⟩
      simpa [G_mv.dist_comm] using he (e.symm s)
    · rw [bottleneckDist_le_iff_exists_equiv hcard.symm]
      obtain ⟨e, he⟩ :=
        (bottleneckDist_le_iff_exists_equiv hcard (bottleneckDist G_mv S S')).mp le_rfl
      refine ⟨e.symm, fun s' ↦ ?_⟩
      simpa [G_mv.dist_comm] using he (e.symm s')
  · simp [bottleneckDist_def, hcard, Ne.symm hcard]

/-- Proposition 2.6 (`\label{prop:matching_metric}`), definiteness: on a connected graph `G_mv`,
`S.card = S'.card` and `d_match(S, S') = 0` imply `S = S'`. -/
theorem eq_of_bottleneckDist_eq_zero {G_mv : SimpleGraph V} (hconn : G_mv.Connected)
    {S S' : Finset V} (hcard : S.card = S'.card) (h0 : bottleneckDist G_mv S S' = 0) :
    S = S' := by
  obtain ⟨e, he⟩ := (bottleneckDist_le_iff_exists_equiv hcard 0).mp (le_of_eq h0)
  ext v
  constructor
  · intro hv
    have hd0 : G_mv.dist v (e ⟨v, hv⟩).1 = 0 := Nat.le_zero.mp (he ⟨v, hv⟩)
    have heq : v = (e ⟨v, hv⟩).1 := hconn.dist_eq_zero_iff.mp hd0
    rw [heq]
    exact (e ⟨v, hv⟩).2
  · intro hv
    let s : S := e.symm ⟨v, hv⟩
    have hd0 : G_mv.dist s.1 v = 0 := by
      simpa [s] using Nat.le_zero.mp (he s)
    have heq : s.1 = v := hconn.dist_eq_zero_iff.mp hd0
    rw [← heq]
    exact s.2

/-- Proposition 2.6 (`\label{prop:matching_metric}`), triangle inequality: on a connected graph
`G_mv`, for equal-cardinality subsets `S, T, R`,
`d_match(S, R) ≤ d_match(S, T) + d_match(T, R)`. -/
theorem bottleneckDist_triangle {G_mv : SimpleGraph V} (hconn : G_mv.Connected)
    {S T R : Finset V} (hST : S.card = T.card) (hTR : T.card = R.card) :
    bottleneckDist G_mv S R ≤ bottleneckDist G_mv S T + bottleneckDist G_mv T R := by
  rw [bottleneckDist_le_iff_exists_equiv (hST.trans hTR)]
  obtain ⟨π, hπ⟩ := (bottleneckDist_le_iff_exists_equiv hST (bottleneckDist G_mv S T)).mp le_rfl
  obtain ⟨σ, hσ⟩ := (bottleneckDist_le_iff_exists_equiv hTR (bottleneckDist G_mv T R)).mp le_rfl
  refine ⟨π.trans σ, fun s ↦ ?_⟩
  exact hconn.dist_triangle.trans (Nat.add_le_add (hπ s) (hσ (π s)))

/-- Proposition 2.6 (`\label{prop:matching_metric}`): bundled `MetricSpace` on `{S : Finset V //
S.card = m}` induced by `bottleneckDist G_mv` for a connected graph `G_mv`. -/
@[instance_reducible]
def bottleneckMetricSpace {G_mv : SimpleGraph V} (hconn : G_mv.Connected) (m : ℕ) :
    MetricSpace {S : Finset V // S.card = m} where
  dist S S' := (bottleneckDist G_mv S.1 S'.1 : ℝ)
  dist_self S := by simp
  dist_comm S S' := by simp [bottleneckDist_comm]
  dist_triangle S T R := by
    exact_mod_cast bottleneckDist_triangle hconn (S.2.trans T.2.symm) (T.2.trans R.2.symm)
  eq_of_dist_eq_zero {S S'} h := by
    have h0 : bottleneckDist G_mv S.1 S'.1 = 0 := by exact_mod_cast h
    exact Subtype.ext (eq_of_bottleneckDist_eq_zero hconn (S.2.trans S'.2.symm) h0)

end BottleneckMatching

/-! ### 2. Distance Margin and Perfect-Matching Test (Definition 2.7, Propositions 5.1 & 5.2) -/

section DistanceMargin

variable {V : Type*} [DecidableEq V]

/-- Definition 2.7 (`\label{def:margin}`): Distance margin `M_t(P)` at radius `P : ℕ` relative to a
reference maximizer `S_star`, defined as `min_{|S| = m, d_match(S, S_star) > P} [f(S_star) - f(S)]`
in `EReal` (with `⊤` when no `m`-subset has `d_match(S, S_star) > P`). -/
def distanceMargin (G_mv : SimpleGraph V) (f : Finset V → EReal) (m : ℕ)
    (S_star : Finset V) (P : ℕ) : EReal :=
  ⨅ (S : Finset V) (_ : S.card = m) (_ : P < bottleneckDist G_mv S S_star),
    (f S_star - f S)

theorem distanceMargin_def (G_mv : SimpleGraph V) (f : Finset V → EReal) (m : ℕ)
    (S_star : Finset V) (P : ℕ) :
    distanceMargin G_mv f m S_star P =
      ⨅ (S : Finset V) (_ : S.card = m) (_ : P < bottleneckDist G_mv S S_star),
        (f S_star - f S) :=
  rfl

/-- Lower-bound characterization of `distanceMargin`: `B ≤ distanceMargin G_mv f m S_star P` iff
every `m`-subset `S` with `P < bottleneckDist G_mv S S_star` satisfies `B ≤ f S_star - f S`. -/
theorem le_distanceMargin_iff {G_mv : SimpleGraph V} {f : Finset V → EReal} {m : ℕ}
    {S_star : Finset V} {P : ℕ} {B : EReal} :
    B ≤ distanceMargin G_mv f m S_star P ↔
      ∀ S : Finset V, S.card = m → P < bottleneckDist G_mv S S_star → B ≤ f S_star - f S := by
  simp [distanceMargin_def]

/-- `distanceMargin G_mv f m S_star P ≤ f S_star - f S` for every feasible competitor `S`. -/
theorem distanceMargin_le_of_far {G_mv : SimpleGraph V} (f : Finset V → EReal) {m : ℕ}
    (S_star : Finset V) {P : ℕ} {S : Finset V} (hcard : S.card = m)
    (hfar : P < bottleneckDist G_mv S S_star) :
    distanceMargin G_mv f m S_star P ≤ f S_star - f S :=
  le_distanceMargin_iff.mp le_rfl S hcard hfar

/-- Proposition 5.1 (`\label{prop:far_optimum}`), representation: when `f S_star` is finite
(`(v_star : EReal)`), `M_t(P) = f(S_star) - sup_{|S| = m, d_match(S, S_star) > P} f(S)` in `EReal`
(with `sup = ⊥` when the feasible family is empty). -/
theorem distanceMargin_eq_sub_sup (G_mv : SimpleGraph V) (f : Finset V → EReal) (m : ℕ)
    {S_star : Finset V} {v_star : ℝ} (hv_star : f S_star = (v_star : EReal)) (P : ℕ) :
    distanceMargin G_mv f m S_star P =
      (v_star : EReal) -
        ⨆ (S : Finset V) (_ : S.card = m) (_ : P < bottleneckDist G_mv S S_star), f S := by
  let supVal : EReal :=
    ⨆ (S : Finset V) (_ : S.card = m) (_ : P < bottleneckDist G_mv S S_star), f S
  change distanceMargin G_mv f m S_star P = (v_star : EReal) - supVal
  apply le_antisymm
  · cases hsup : supVal with
    | bot => simp
    | top =>
      rw [EReal.sub_top]
      cases hM : distanceMargin G_mv f m S_star P with
      | bot => rfl
      | top =>
        have hlt : (0 : EReal) < supVal := by simp [hsup]
        simp only [supVal, lt_iSup_iff] at hlt
        obtain ⟨S, hcard, hfar, hpos⟩ := hlt
        have hle := distanceMargin_le_of_far f S_star hcard hfar
        rw [hM, hv_star] at hle
        cases hfs : f S with
        | bot => rw [hfs] at hpos; exact (not_lt_of_ge bot_le hpos).elim
        | top => simp [hfs] at hle
        | coe a =>
          rw [hfs, ← EReal.coe_sub] at hle
          exact (not_le_of_gt (EReal.coe_lt_top _) hle).elim
      | coe r =>
        have hlt : ((v_star - (r - 1) : ℝ) : EReal) < supVal := by
          rw [hsup]; exact EReal.coe_lt_top _
        simp only [supVal, lt_iSup_iff] at hlt
        obtain ⟨S, hcard, hfar, hfs_gt⟩ := hlt
        have hle := distanceMargin_le_of_far f S_star hcard hfar
        rw [hM, hv_star] at hle
        cases hfs : f S with
        | bot => rw [hfs] at hfs_gt; exact (not_lt_of_ge bot_le hfs_gt).elim
        | top => simp [hfs] at hle
        | coe y =>
          rw [hfs] at hle hfs_gt
          norm_cast at hle hfs_gt
          linarith
    | coe s =>
      have hle_coe : distanceMargin G_mv f m S_star P ≤ ((v_star - s : ℝ) : EReal) := by
        cases hM : distanceMargin G_mv f m S_star P with
        | bot => simp
        | top =>
          have hall_bot : ∀ S : Finset V, S.card = m → P < bottleneckDist G_mv S S_star →
              f S = ⊥ := by
            intro S hcard hfar
            have hle := distanceMargin_le_of_far f S_star hcard hfar
            rw [hM, hv_star] at hle
            cases hfs : f S with
            | bot => rfl
            | top => simp [hfs] at hle
            | coe a =>
              rw [hfs, ← EReal.coe_sub] at hle
              exact (not_le_of_gt (EReal.coe_lt_top _) hle).elim
          have hbot : supVal = ⊥ := by
            simp only [supVal, iSup_eq_bot]
            exact hall_bot
          rw [hbot] at hsup
          exact (EReal.bot_ne_coe s hsup).elim
        | coe r =>
          norm_cast
          have hs_le : (s : EReal) ≤ ((v_star - r : ℝ) : EReal) := by
            rw [← hsup]
            refine iSup_le fun S ↦ iSup_le fun hcard ↦ iSup_le fun hfar ↦ ?_
            have hle := distanceMargin_le_of_far f S_star hcard hfar
            rw [hM, hv_star] at hle
            cases hfs : f S with
            | bot => simp
            | top => simp [hfs] at hle
            | coe y =>
              rw [hfs] at hle
              norm_cast at hle ⊢
              linarith
          norm_cast at hs_le
          linarith
      exact hle_coe.trans_eq (EReal.coe_sub v_star s)
  · rw [le_distanceMargin_iff]
    intro S hcard hfar
    have hle : f S ≤ supVal :=
      le_iSup_of_le S (le_iSup_of_le hcard (le_iSup_of_le hfar le_rfl))
    rw [hv_star]
    exact EReal.sub_le_sub le_rfl hle

/-- Proposition 5.1 (`\label{prop:far_optimum}`), monotonicity:
`distanceMargin G_mv f m S_star P` is non-decreasing in `P : ℕ`. -/
theorem distanceMargin_monotone (G_mv : SimpleGraph V) (f : Finset V → EReal) (m : ℕ)
    (S_star : Finset V) :
    Monotone (distanceMargin G_mv f m S_star) := by
  intro P₁ P₂ hP
  rw [le_distanceMargin_iff]
  intro S hcard hfar
  exact distanceMargin_le_of_far f S_star hcard (lt_of_le_of_lt hP hfar)

/-- Proposition 5.2 (`\label{prop:matching_test}`): For `m`-subsets `S_star` and `S`,
`d_match(S_star, S) ≤ P` if and only if the bipartite graph with left vertices `S_star`, right
vertices `S`, and edges `(q, s)` whenever `G_mv.dist q s ≤ P` has a perfect matching (a bijection
`π : S_star ≃ S` with `G_mv.dist q.1 (π q).1 ≤ P` for all `q`), which by Hall's theorem is also
equivalent to Hall's neighborhood condition. -/
theorem bottleneckDist_le_iff_exists_bipartite_matching {G_mv : SimpleGraph V}
    {S_star S : Finset V} (hcard : S_star.card = S.card) (P : ℕ) :
    bottleneckDist G_mv S_star S ≤ P ↔
      (∃ π : S_star ≃ S, ∀ q : S_star, G_mv.dist q.1 (π q).1 ≤ P) ∧
      (∀ A : Finset S_star,
        A.card ≤ (A.biUnion fun q ↦ S.filter (fun s ↦ G_mv.dist q.1 s ≤ P)).card) := by
  rw [bottleneckDist_le_iff_exists_equiv hcard P]
  refine ⟨fun ⟨π, hπ⟩ ↦ ⟨⟨π, hπ⟩, fun A ↦ ?_⟩, fun ⟨hmatch, _⟩ ↦ hmatch⟩
  let f : S_star → V := fun q ↦ (π q).1
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ π.injective (Subtype.ext h)
  have hsub : A.image f ⊆ A.biUnion fun q ↦ S.filter (fun s ↦ G_mv.dist q.1 s ≤ P) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, hqA, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨q, hqA, Finset.mem_filter.mpr ⟨(π q).2, hπ q⟩⟩
  calc A.card = (A.image f).card := (Finset.card_image_of_injective A hf_inj).symm
    _ ≤ (A.biUnion fun q ↦ S.filter (fun s ↦ G_mv.dist q.1 s ≤ P)).card :=
        Finset.card_le_card hsub

end DistanceMargin

end Papers.arxiv_2610_08152
