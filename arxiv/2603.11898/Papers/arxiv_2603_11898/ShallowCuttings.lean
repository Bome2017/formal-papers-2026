module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.ShallowCutting3D
public import Papers.arxiv_2603_11898.ShallowLocator

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1): 3D Bozanis Lifting, `obs:shallow` Repair, and Prefix Queries

Formalizes the first half of Section 5 of Glazenburg & Staals (`main.tex:799-858`):

* **Bozanis 3D lifting** (`bozanisLift3D`, `bozanisLift3DPoints`): maps `t` 1D weighted colored
  point sets `P_0, ..., P_{t-1}` to 3D points `(x_r, x_{r+1}, j + 1)` with prefix-sum weights,
  encoded into a single `LinearOrder` coordinate type `LiftCoord := Lex (YKey ℝ × Bool)` so that
  half-open quadrants `(-∞, x] × (y, ∞) × (-∞, i]` are exact 3D dominance queries.
* **Compiling counterexamples to `obs:shallow` (`main.tex:808-818`)**:
  * `obs_shallow_counterexample_unrestricted`: for unrestricted `x, y` (`x = 3, y = 1`), the
    quadrant contains `3 > 1 = i * φ` lifted points.
  * `obs_shallow_counterexample_diagonal_closed`: even on the diagonal `x = y = 2`, the closed
    second interval `[y, ∞)` captures both `(1, 2, 1)` and `(2, 3, 1)` (`2 > 1 = i * φ` and
    summed weight `3 ≠ 2`).
* **Sharp half-open repair** (`lemma_shallow_halfOpen`, `bozanisLift3D_colorWeight_eq`): for all
  `x ≤ y` and `1 ≤ i ≤ t`, the half-open quadrant `(-∞, x] × (y, ∞) × (-∞, i]` is `i * φ`-shallow,
  and on the diagonal `x = y = q` its color weights equal the exact prefix color weights in
  `P_0 ∪ ... ∪ P_{i-1}` on `(-∞, q]`.
* **Lemma `lem:prefix_queries`** (`PrefixQueryDS`, `lemma_prefix_queries`, `main.tex:849-858`):
  given a black-box 3D weighted dominance oracle of space `S(n)` and query time `Q(n) + C_k * k`,
  builds an `O((n / (t * φ) + 1) * S(4 * t * φ))`-space structure answering prefix 1D dominance
  queries in `O(log (n / (t * φ) + 2) + Q(4 * t * φ) + k)` time.

## Main definitions

* `LiftCoord`, `bozanisLift3D`, `bozanisLift3DPoints`, `prefixPointSet`.
* `WeightedDom3DOracle`, `PrefixQueryDS`.

## Main results

* `obs_shallow_counterexample_unrestricted`, `obs_shallow_counterexample_diagonal_closed`.
* `lemma_shallow_halfOpen`, `bozanisLift3D_colorWeight_eq`.
* `lemma_prefix_queries`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Coordinate encoding of half-open 3D quadrants into `LiftCoord^3` -/

/-- Ordered coordinate type `Lex (YKey ℝ × Bool)` encoding `(-∞, x] × (y, ∞) × (-∞, i]` as exact
3D closed dominance queries (`≤`) with `x_{m+1} = ⊤` mapped to `-⊤ = ⊥`. -/
public abbrev LiftCoord := Lex (YKey ℝ × Bool)

/-- Order-reversing negation `WithTop ℝ → YKey ℝ` mapping `⊤ ↦ ⊥` and `some r ↦ liftY (-r)`. -/
@[expose] public def negY : WithTop ℝ → YKey ℝ
  | ⊤ => ⊥
  | (r : ℝ) => liftY (-r)

/-- `negY` strictly reverses the order on `WithTop ℝ`. -/
public theorem negY_lt_iff (a b : WithTop ℝ) : negY a < negY b ↔ b < a := by
  cases a with
  | top =>
    cases b with
    | top => simp [negY]
    | coe y => simp [negY, bot_lt_liftY]
  | coe x =>
    cases b with
    | top => simp [negY, liftY_eq_coe]
    | coe y =>
      simp only [negY, liftY_lt_liftY_iff, WithTop.coe_lt_coe, neg_lt_neg_iff]

/-- Encode a lifted 3D point `(x, y, z) ∈ ℝ × WithTop ℝ × ℕ` into `Fin 3 → LiftCoord`. -/
@[expose] public def encodePoint3D (x : ℝ) (y : WithTop ℝ) (z : ℕ) : Fin 3 → LiftCoord
  | ⟨0, _⟩ => toLex (liftY x, false)
  | ⟨1, _⟩ => toLex (negY y, true)
  | ⟨2, _⟩ => toLex (liftY (z : ℝ), false)

/-- Encode a half-open query `(-∞, qx] × (qy, ∞) × (-∞, qi]` into a 3D dominance corner
`Fin 3 → LiftCoord`. -/
@[expose] public def encodeQuery3D (qx qy : ℝ) (qi : ℕ) : Fin 3 → LiftCoord
  | ⟨0, _⟩ => toLex (liftY qx, true)
  | ⟨1, _⟩ => toLex (negY (qy : WithTop ℝ), false)
  | ⟨2, _⟩ => toLex (liftY (qi : ℝ), true)

/-- Exact equivalence between dominance in `LiftCoord^3` and membership in the half-open quadrant
`(-∞, qx] × (qy, ∞) × (-∞, qi]`. -/
public theorem encodePoint3D_le_encodeQuery3D_iff (x : ℝ) (y : WithTop ℝ) (z : ℕ)
    (qx qy : ℝ) (qi : ℕ) :
    (∀ ax : Fin 3, encodePoint3D x y z ax ≤ encodeQuery3D qx qy qi ax) ↔
      x ≤ qx ∧ (qy : WithTop ℝ) < y ∧ z ≤ qi := by
  have h0 : encodePoint3D x y z 0 ≤ encodeQuery3D qx qy qi 0 ↔ x ≤ qx := by
    simp only [encodePoint3D, encodeQuery3D, Prod.Lex.le_iff, ofLex_toLex, liftY_lt_liftY_iff,
      liftY_inj, Bool.false_le, and_true, ← le_iff_lt_or_eq]
  have h1 : encodePoint3D x y z 1 ≤ encodeQuery3D qx qy qi 1 ↔ (qy : WithTop ℝ) < y := by
    simp only [encodePoint3D, encodeQuery3D, Prod.Lex.le_iff, ofLex_toLex, negY_lt_iff]
    constructor
    · rintro (hlt | ⟨_, hf⟩)
      · exact hlt
      · exact absurd (hf rfl) (by decide)
    · exact Or.inl
  have h2 : encodePoint3D x y z 2 ≤ encodeQuery3D qx qy qi 2 ↔ z ≤ qi := by
    simp only [encodePoint3D, encodeQuery3D, Prod.Lex.le_iff, ofLex_toLex, liftY_lt_liftY_iff,
      liftY_inj, Bool.false_le, and_true, ← le_iff_lt_or_eq, Nat.cast_le]
  constructor
  · intro hall
    exact ⟨h0.mp (hall 0), h1.mp (hall 1), h2.mp (hall 2)⟩
  · rintro ⟨hx, hy, hz⟩ ax
    rcases (show ax = 0 ∨ ax = 1 ∨ ax = 2 by fin_cases ax <;> decide) with rfl | rfl | rfl
    · exact h0.mpr hx
    · exact h1.mpr hy
    · exact h2.mpr hz

/-! ### Bozanis 3D lifting of `t` 1D weighted colored point sets -/

/-- A raw lifted 3D point `(x, y, z, color, prefixWeight)` from the Bozanis transformation. -/
public structure LiftedPoint (φ : ℕ) where
  /-- Current point coordinate `x_r`. -/
  x : ℝ
  /-- Next point coordinate `x_{r+1}` of the same color in the same set (`⊤` for the last point). -/
  y : WithTop ℝ
  /-- `1`-based set index `j ∈ {1, ..., t}`. -/
  setIdx : ℕ
  /-- Color `c : Fin φ`. -/
  color : Fin φ
  /-- Cumulative weight `w_1 + ... + w_r` of the prefix of color `c` in `P_j`. -/
  weight : ℕ

/-- Emit the lifted chain `(x_r, x_{r+1}, j, c, W_r)` from a `x`-sorted monochromatic list. -/
public def bozanisChain {φ : ℕ} (setIdx : ℕ) (c : Fin φ) (accW : ℕ) :
    List (ColoredPoint 1 φ ℝ ℕ) → List (LiftedPoint φ)
  | [] => []
  | [p] => [⟨p.coord 0, ⊤, setIdx, c, accW + p.weight⟩]
  | p :: p' :: rest =>
    ⟨p.coord 0, (p'.coord 0 : WithTop ℝ), setIdx, c, accW + p.weight⟩ ::
      bozanisChain setIdx c (accW + p.weight) (p' :: rest)

/-- Lift a single 1D point set `P` at `1`-based set index `setIdx` by sorting each color class and
applying `bozanisChain`. -/
public noncomputable def bozanisLiftOne {φ : ℕ} (setIdx : ℕ) (P : PointSet 1 φ ℝ ℕ) :
    List (LiftedPoint φ) :=
  (List.finRange φ).flatMap fun c ↦
    let Pc := P.filter fun p ↦ decide (p.color = c)
    let sorted := (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0) Pc).val
    bozanisChain setIdx c 0 sorted

/-- Bozanis 3D lifting `P̃` of `t` 1D point sets `Ps : Fin t → PointSet 1 φ ℝ ℕ`
(`main.tex:799-806`). -/
public noncomputable def bozanisLift3D {t φ : ℕ} (Ps : Fin t → PointSet 1 φ ℝ ℕ) :
    List (LiftedPoint φ) :=
  (List.finRange t).flatMap fun j ↦ bozanisLiftOne (j.val + 1) (Ps j)

/-- Convert a `LiftedPoint φ` into a `ColoredPoint 3 φ LiftCoord ℕ`. -/
@[expose] public def LiftedPoint.toColoredPoint {φ : ℕ} (lp : LiftedPoint φ) :
    ColoredPoint 3 φ LiftCoord ℕ :=
  ⟨encodePoint3D lp.x lp.y lp.setIdx, lp.color, lp.weight⟩

/-- Encoded 3D `PointSet 3 φ LiftCoord ℕ` corresponding to `bozanisLift3D Ps`. -/
public noncomputable def bozanisLift3DPoints {t φ : ℕ} (Ps : Fin t → PointSet 1 φ ℝ ℕ) :
    PointSet 3 φ LiftCoord ℕ :=
  (bozanisLift3D Ps).map LiftedPoint.toColoredPoint

/-- Prefix union `P_{≤ j} = P_0 ++ ... ++ P_j` of `t` 1D point sets (`main.tex:856`). -/
@[expose] public def prefixPointSet {t φ : ℕ} (Ps : Fin t → PointSet 1 φ ℝ ℕ) (j : Fin t) :
    PointSet 1 φ ℝ ℕ :=
  ((List.finRange t).filter fun u ↦ decide (u.val ≤ j.val)).flatMap Ps

/-- Explicit `flatMap` formula for `prefixPointSet`. -/
public theorem prefixPointSet_eq_flatMap {t φ : ℕ} (Ps : Fin t → PointSet 1 φ ℝ ℕ) (j : Fin t) :
    prefixPointSet Ps j =
      ((List.finRange t).filter fun u ↦ decide (u.val ≤ j.val)).flatMap Ps := rfl

/-- Total number of points across `Ps : Fin t → PointSet 1 φ ℝ ℕ`. -/
@[expose] public def totalPrefixSize {t φ : ℕ} (Ps : Fin t → PointSet 1 φ ℝ ℕ) : ℕ :=
  ((List.finRange t).map fun j ↦ (Ps j).length).sum

/-- Sum-of-lengths formula for `totalPrefixSize`. -/
public theorem totalPrefixSize_eq_sum {t φ : ℕ} (Ps : Fin t → PointSet 1 φ ℝ ℕ) :
    totalPrefixSize Ps = ((List.finRange t).map fun j ↦ (Ps j).length).sum := rfl

/-! ### Exact properties of `bozanisChain`, `bozanisLiftOne`, and `bozanisLift3D` -/

private lemma bozanisChain_length {φ : ℕ} (setIdx : ℕ) (c : Fin φ) :
    ∀ (accW : ℕ) (xs : List (ColoredPoint 1 φ ℝ ℕ)),
      (bozanisChain setIdx c accW xs).length = xs.length
  | _, [] => rfl
  | _, [_] => rfl
  | accW, p :: p' :: rest => by
    simp only [bozanisChain, List.length_cons]
    have := bozanisChain_length setIdx c (accW + p.weight) (p' :: rest)
    simpa using congrArg Nat.succ this

private lemma bozanisChain_mem_fields {φ : ℕ} (setIdx : ℕ) (c : Fin φ) :
    ∀ (accW : ℕ) (xs : List (ColoredPoint 1 φ ℝ ℕ)) (e : LiftedPoint φ),
      e ∈ bozanisChain setIdx c accW xs →
      e.setIdx = setIdx ∧ e.color = c ∧ ∃ p ∈ xs, p.coord 0 = e.x
  | _, [], _, h => by simp [bozanisChain] at h
  | _, [p], e, h => by
    simp only [bozanisChain, List.mem_singleton] at h; subst h
    exact ⟨rfl, rfl, p, List.mem_singleton_self p, rfl⟩
  | accW, p :: p' :: rest, e, h => by
    simp only [bozanisChain, List.mem_cons] at h
    rcases h with rfl | htl
    · exact ⟨rfl, rfl, p, List.mem_cons_self, rfl⟩
    · obtain ⟨hs, hc, q, hq, hqx⟩ := bozanisChain_mem_fields setIdx c (accW + p.weight)
        (p' :: rest) e htl
      exact ⟨hs, hc, q, List.mem_cons_of_mem p hq, hqx⟩

private lemma colorWeight_eq_filter_sum {d φ : ℕ} {α : Type*}
    (P : PointSet d φ α ℕ) (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (c : Fin φ) :
    colorWeight P inQ c =
      ((P.filter fun p ↦ decide (inQ p.coord ∧ p.color = c)).map ColoredPoint.weight).sum := by
  induction P with
  | nil => simp [colorWeight_nil]
  | cons p ps ih =>
    have hcons : p :: ps = [p] ++ ps := rfl
    conv_lhs => rw [hcons, colorWeight_append, colorWeight_singleton]
    rw [ih, List.filter_cons]
    by_cases h : inQ p.coord ∧ p.color = c <;> simp [h]

private lemma bozanisChain_halfOpen_card_le_one {φ : ℕ} (setIdx : ℕ) (c : Fin φ)
    {x y : ℝ} (hxy : x ≤ y) :
    ∀ (accW : ℕ) (xs : List (ColoredPoint 1 φ ℝ ℕ)),
      xs.Pairwise (fun a b ↦ a.coord 0 ≤ b.coord 0) →
      ((bozanisChain setIdx c accW xs).filter fun e ↦
        decide (e.x ≤ x ∧ (y : WithTop ℝ) < e.y)).length ≤ 1
  | _, [], _ => by simp [bozanisChain]
  | _, [p], _ => by
    simp only [bozanisChain, List.filter_cons, List.filter_nil]
    split_ifs <;> simp
  | accW, p :: p' :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    simp only [bozanisChain, List.filter_cons]
    by_cases hmatch : p.coord 0 ≤ x ∧ (y : WithTop ℝ) < (p'.coord 0 : WithTop ℝ)
    · have htail_nil :
          ((bozanisChain setIdx c (accW + p.weight) (p' :: rest)).filter fun e ↦
            decide (e.x ≤ x ∧ (y : WithTop ℝ) < e.y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        obtain ⟨_, _, q, hq, hqx⟩ := bozanisChain_mem_fields setIdx c _ _ e he
        have hp'_le_q : p'.coord 0 ≤ q.coord 0 := by
          rcases List.mem_cons.mp hq with rfl | hrest
          · exact le_rfl
          · exact (List.pairwise_cons.mp hpw.2).1 q hrest
        have hy_lt : y < p'.coord 0 := WithTop.coe_lt_coe.mp hmatch.2
        have hnot : ¬(e.x ≤ x) := by linarith
        simp [hnot]
      simp only [decide_eq_true hmatch, ↓reduceIte, htail_nil, List.length_cons, List.length_nil]
      exact le_rfl
    · simp only [decide_eq_false hmatch, Bool.false_eq_true, ↓reduceIte]
      exact bozanisChain_halfOpen_card_le_one setIdx c hxy (accW + p.weight) (p' :: rest) hpw.2

private lemma bozanisChain_diag_weight_sum {φ : ℕ} (setIdx : ℕ) (c : Fin φ) (q : ℝ) :
    ∀ (accW : ℕ) (xs : List (ColoredPoint 1 φ ℝ ℕ)),
      xs.Pairwise (fun a b ↦ a.coord 0 ≤ b.coord 0) →
      (((bozanisChain setIdx c accW xs).filter fun e ↦
        decide (e.x ≤ q ∧ (q : WithTop ℝ) < e.y)).map LiftedPoint.weight).sum =
      if ∃ p ∈ xs, p.coord 0 ≤ q then
        accW + ((xs.filter fun p ↦ decide (p.coord 0 ≤ q)).map ColoredPoint.weight).sum
      else 0
  | _, [], _ => by simp [bozanisChain]
  | accW, [p], _ => by
    simp only [bozanisChain, List.filter_cons, List.filter_nil, WithTop.coe_lt_top, and_true]
    by_cases hp : p.coord 0 ≤ q <;> simp [hp]
  | accW, p :: p' :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    have ih := bozanisChain_diag_weight_sum setIdx c q (accW + p.weight) (p' :: rest) hpw.2
    conv_lhs => rw [bozanisChain, List.filter_cons]
    by_cases hp : p.coord 0 ≤ q
    · by_cases hp' : q < p'.coord 0
      · have htail_nil :
            ((bozanisChain setIdx c (accW + p.weight) (p' :: rest)).filter fun e ↦
              decide (e.x ≤ q ∧ (q : WithTop ℝ) < e.y)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          obtain ⟨_, _, u, hu, hux⟩ := bozanisChain_mem_fields setIdx c _ _ e he
          have hp'_le_u : p'.coord 0 ≤ u.coord 0 := by
            rcases List.mem_cons.mp hu with rfl | hrest
            · exact le_rfl
            · exact (List.pairwise_cons.mp hpw.2).1 u hrest
          have hnot : ¬(e.x ≤ q) := by linarith
          simp [hnot]
        have hxs_tail_nil : ((p' :: rest).filter fun u ↦ decide (u.coord 0 ≤ q)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu
          have hp'_le_u : p'.coord 0 ≤ u.coord 0 := by
            rcases List.mem_cons.mp hu with rfl | hrest
            · exact le_rfl
            · exact (List.pairwise_cons.mp hpw.2).1 u hrest
          simp [show ¬(u.coord 0 ≤ q) by linarith]
        have hmatch : p.coord 0 ≤ q ∧ (q : WithTop ℝ) < (p'.coord 0 : WithTop ℝ) :=
          ⟨hp, WithTop.coe_lt_coe.mpr hp'⟩
        have hex : ∃ u ∈ p :: p' :: rest, u.coord 0 ≤ q := ⟨p, List.mem_cons_self, hp⟩
        conv_rhs => simp only [hex, ↓reduceIte]; rw [List.filter_cons]
        simp only [decide_eq_true hmatch, ↓reduceIte, htail_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, decide_eq_true hp, hxs_tail_nil]
      · have hp'_le : p'.coord 0 ≤ q := le_of_not_gt hp'
        have hnomatch : ¬(p.coord 0 ≤ q ∧ (q : WithTop ℝ) < (p'.coord 0 : WithTop ℝ)) := by
          simp [hp']
        have hex1 : ∃ u ∈ p :: p' :: rest, u.coord 0 ≤ q := ⟨p, List.mem_cons_self, hp⟩
        have hex2 : ∃ u ∈ p' :: rest, u.coord 0 ≤ q := ⟨p', List.mem_cons_self, hp'_le⟩
        conv_rhs => simp only [hex1, ↓reduceIte]; rw [List.filter_cons]
        simp only [decide_eq_false hnomatch, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true hp, List.map_cons, List.sum_cons]
        rw [ih]; simp only [hex2, ↓reduceIte]; omega
    · have hnot_all : ∀ u ∈ p :: p' :: rest, ¬(u.coord 0 ≤ q) := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | htl
        · exact hp
        · have := hpw.1 u htl; linarith
      have hnot_ex : ¬∃ u ∈ p :: p' :: rest, u.coord 0 ≤ q := by
        rintro ⟨u, hu, hle⟩; exact hnot_all u hu hle
      have hnot_ex2 : ¬∃ u ∈ p' :: rest, u.coord 0 ≤ q := by
        rintro ⟨u, hu, hle⟩; exact hnot_all u (List.mem_cons_of_mem p hu) hle
      have hnomatch : ¬(p.coord 0 ≤ q ∧ (q : WithTop ℝ) < (p'.coord 0 : WithTop ℝ)) := by
        simp [hp]
      simp only [decide_eq_false hnomatch, Bool.false_eq_true, ↓reduceIte, hnot_ex]
      rw [ih]; simp only [hnot_ex2, ↓reduceIte]

/-- Total number of points emitted by `bozanisLiftOne` equals `P.length`. -/
public theorem bozanisLiftOne_length {φ : ℕ} (setIdx : ℕ) (P : PointSet 1 φ ℝ ℕ) :
    (bozanisLiftOne setIdx P).length = P.length := by
  dsimp only [bozanisLiftOne]
  rw [List.length_flatMap]
  have hmap : ((List.finRange φ).map fun c ↦
      (bozanisChain setIdx c 0
        (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
          (P.filter fun p ↦ decide (p.color = c))).val).length) =
      (List.finRange φ).map fun c ↦ (P.filter fun p ↦ decide (p.color = c)).length := by
    apply List.map_congr_left; intro c _
    rw [bozanisChain_length]
    exact (mergeSortTimed_spec (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0) _).1.length_eq
  rw [hmap]
  clear hmap
  induction P with
  | nil => simp
  | cons p rest ih =>
    have hsplit : ((List.finRange φ).map fun c ↦
          ((p :: rest).filter fun x ↦ decide (x.color = c)).length).sum =
        ((List.finRange φ).map fun c ↦ if p.color = c then 1 else 0).sum +
        ((List.finRange φ).map fun c ↦ (rest.filter fun x ↦ decide (x.color = c)).length).sum := by
      have haux : ∀ (cs : List (Fin φ)),
          (cs.map fun c ↦ ((p :: rest).filter fun x ↦ decide (x.color = c)).length).sum =
          (cs.map fun c ↦ if p.color = c then 1 else 0).sum +
          (cs.map fun c ↦ (rest.filter fun x ↦ decide (x.color = c)).length).sum := by
        intro cs
        induction cs with
        | nil => simp
        | cons c tl ihcs =>
          simp only [List.map_cons, List.sum_cons]
          rw [ihcs, List.filter_cons]
          by_cases hpc : p.color = c
          · simp only [hpc, decide_true, ↓reduceIte, List.length_cons]; omega
          · simp only [hpc, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      exact haux (List.finRange φ)
    have hone : ((List.finRange φ).map fun c ↦ if p.color = c then 1 else 0).sum = 1 := by
      have haux : ∀ (cs : List (Fin φ)), cs.Nodup →
          (cs.map fun c ↦ if p.color = c then 1 else 0).sum =
            if p.color ∈ cs then 1 else 0 := by
        intro cs
        induction cs with
        | nil => intro _; simp
        | cons c tl ihcs =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons, ihcs hnd.2]
          by_cases hpc : p.color = c
          · subst hpc; simp [hnd.1]
          · simp [hpc]
      rw [haux _ (List.nodup_finRange φ)]
      simp [List.mem_finRange]
    rw [hsplit, hone, ih, List.length_cons]; omega

/-- Total length of `bozanisLift3D Ps` equals `totalPrefixSize Ps`. -/
public theorem bozanisLift3D_length {t φ : ℕ} (Ps : Fin t → PointSet 1 φ ℝ ℕ) :
    (bozanisLift3D Ps).length = totalPrefixSize Ps := by
  dsimp only [bozanisLift3D, totalPrefixSize]
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left; intro j _
  exact bozanisLiftOne_length (j.val + 1) (Ps j)

/-! ### Compiling counterexamples to `obs:shallow` (`main.tex:808-818`) and sharp repair -/

/-- Literal closed-quadrant membership predicate `(-∞, x] × [y, ∞) × (-∞, i]` from
`main.tex:804-812`. -/
public abbrev closedQuadContains {φ : ℕ} (x y : ℝ) (i : ℕ) (lp : LiftedPoint φ) : Prop :=
  lp.x ≤ x ∧ (y : WithTop ℝ) ≤ lp.y ∧ lp.setIdx ≤ i

/-- Half-open quadrant membership predicate `(-∞, x] × (y, ∞) × (-∞, i]` (the sharp repair). -/
public abbrev halfOpenQuadContains {φ : ℕ} (x y : ℝ) (i : ℕ) (lp : LiftedPoint φ) : Prop :=
  lp.x ≤ x ∧ (y : WithTop ℝ) < lp.y ∧ lp.setIdx ≤ i

/-- Concrete 3-point monochromatic 1D dataset `P_0 = {1, 2, 3}` (color `0`, weight `1`, `t = 1`,
`φ = 1`) witnessing both counterexamples to `obs:shallow` (`main.tex:808-818`). -/
public def obsShallowCounterexamplePs : Fin 1 → PointSet 1 1 ℝ ℕ :=
  fun _ ↦ [⟨fun _ ↦ 1, 0, 1⟩, ⟨fun _ ↦ 2, 0, 1⟩, ⟨fun _ ↦ 3, 0, 1⟩]

private lemma obsShallowCounterexample_lift :
    bozanisLift3D obsShallowCounterexamplePs =
      [⟨1, (2 : ℝ), 1, 0, 1⟩, ⟨2, (3 : ℝ), 1, 0, 2⟩, ⟨3, ⊤, 1, 0, 3⟩] := by
  let p1 : ColoredPoint 1 1 ℝ ℕ := ⟨fun _ ↦ 1, 0, 1⟩
  let p2 : ColoredPoint 1 1 ℝ ℕ := ⟨fun _ ↦ 2, 0, 1⟩
  let p3 : ColoredPoint 1 1 ℝ ℕ := ⟨fun _ ↦ 3, 0, 1⟩
  have hsorted :
      (mergeSortTimed (fun p : ColoredPoint 1 1 ℝ ℕ ↦ p.coord 0) [p1, p2, p3]).val =
        [p1, p2, p3] := by
    have hsp := mergeSortTimed_spec (fun p : ColoredPoint 1 1 ℝ ℕ ↦ p.coord 0) [p1, p2, p3]
    set s := (mergeSortTimed (fun p : ColoredPoint 1 1 ℝ ℕ ↦ p.coord 0) [p1, p2, p3]).val
    have hperm : s.Perm [p1, p2, p3] := hsp.1
    have hpw : s.Pairwise (fun a b ↦ a.coord 0 ≤ b.coord 0) := hsp.2.1
    have hlen : s.length = 3 := hperm.length_eq
    rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have h12 : p1 ≠ p2 := fun h ↦ by
        have := congrArg (fun x : ColoredPoint 1 1 ℝ ℕ ↦ x.coord 0) h; norm_num [p1, p2] at this
      have h13 : p1 ≠ p3 := fun h ↦ by
        have := congrArg (fun x : ColoredPoint 1 1 ℝ ℕ ↦ x.coord 0) h; norm_num [p1, p3] at this
      have h23 : p2 ≠ p3 := fun h ↦ by
        have := congrArg (fun x : ColoredPoint 1 1 ℝ ℕ ↦ x.coord 0) h; norm_num [p2, p3] at this
      have hnd_orig : ([p1, p2, p3] : List (ColoredPoint 1 1 ℝ ℕ)).Nodup := by
        simp [h12, h13, h23]
      have hnd : ([a, b, c] : List (ColoredPoint 1 1 ℝ ℕ)).Nodup := hperm.nodup_iff.mpr hnd_orig
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hab_ne : a ≠ b := hnd.1.1
      have hac_ne : a ≠ c := hnd.1.2
      have hbc_ne : b ≠ c := hnd.2.1
      have hab : a.coord 0 ≤ b.coord 0 := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      have hbc : b.coord 0 ≤ c.coord 0 :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c List.mem_cons_self
      have ha : a ∈ [p1, p2, p3] := hperm.mem_iff.mp (by simp)
      have hb : b ∈ [p1, p2, p3] := hperm.mem_iff.mp (by simp)
      have hc : c ∈ [p1, p2, p3] := hperm.mem_iff.mp (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl
      all_goals
        first
        | rfl
        | exact absurd rfl hab_ne
        | exact absurd rfl hac_ne
        | exact absurd rfl hbc_ne
        | (refine absurd hab ?_; dsimp [p1, p2, p3]; norm_num; done)
        | (refine absurd hbc ?_; dsimp [p1, p2, p3]; norm_num)
    · simp at hlen
  have hfilt : ((obsShallowCounterexamplePs 0).filter fun p ↦ decide (p.color = 0)) =
      [p1, p2, p3] := by
    simp [obsShallowCounterexamplePs, p1, p2, p3]
  unfold bozanisLift3D bozanisLiftOne
  have hfr : List.finRange 1 = [0] := by decide
  rw [hfr]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfilt, hsorted, bozanisChain]
  rfl

/-- **Counterexample 1 to `obs:shallow` (`main.tex:808-818`, unrestricted `x, y`)**:
With `t = 1`, `φ = 1`, `i = 1`, `P_0 = {1, 2, 3}`, and `x = 3, y = 1`, the quadrant
`(-∞, 3] × [1, ∞) × (-∞, 1]` contains all `3` lifted points (`3 > 1 = i * φ`), even with strict
`(1, ∞)`! -/
public theorem obs_shallow_counterexample_unrestricted :
    ((bozanisLift3D obsShallowCounterexamplePs).filter fun lp ↦
      decide (closedQuadContains 3 1 1 lp)).length = 3 ∧
    3 > 1 * 1 := by
  rw [obsShallowCounterexample_lift]
  have h1 : closedQuadContains (φ := 1) 3 1 1 ⟨1, (2 : ℝ), 1, 0, 1⟩ :=
    ⟨by norm_num, WithTop.coe_le_coe.mpr (by norm_num), le_rfl⟩
  have h2 : closedQuadContains (φ := 1) 3 1 1 ⟨2, (3 : ℝ), 1, 0, 2⟩ :=
    ⟨by norm_num, WithTop.coe_le_coe.mpr (by norm_num), le_rfl⟩
  have h3 : closedQuadContains (φ := 1) 3 1 1 ⟨3, ⊤, 1, 0, 3⟩ :=
    ⟨by norm_num, le_top, le_rfl⟩
  refine ⟨?_, by omega⟩
  rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_nil]
  simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, ↓reduceIte,
    List.length_cons, List.length_nil]

/-- **Counterexample 2 to `obs:shallow` (`main.tex:808-818`, diagonal `x = y`, closed `[y, ∞)`)**:
Even on the diagonal `x = y = 2` (`i = 1`), the closed quadrant `(-∞, 2] × [2, ∞) × (-∞, 1]`
contains BOTH `(1, 2, 1)` and `(2, 3, 1)`: count is `2 > 1 = i * φ`, and the summed weights equal
`1 + 2 = 3 ≠ 2 = colorWeight P_0 (· 0 ≤ 2) 0`. -/
public theorem obs_shallow_counterexample_diagonal_closed :
    ((bozanisLift3D obsShallowCounterexamplePs).filter fun lp ↦
      decide (closedQuadContains 2 2 1 lp)).length = 2 ∧
    (((bozanisLift3D obsShallowCounterexamplePs).filter fun lp ↦
      decide (closedQuadContains 2 2 1 lp)).map LiftedPoint.weight).sum = 3 ∧
    colorWeight (obsShallowCounterexamplePs 0) (fun p ↦ p 0 ≤ 2) 0 = 2 := by
  rw [obsShallowCounterexample_lift]
  have h1 : closedQuadContains (φ := 1) 2 2 1 ⟨1, (2 : ℝ), 1, 0, 1⟩ :=
    ⟨by norm_num, WithTop.coe_le_coe.mpr le_rfl, le_rfl⟩
  have h2 : closedQuadContains (φ := 1) 2 2 1 ⟨2, (3 : ℝ), 1, 0, 2⟩ :=
    ⟨by norm_num, WithTop.coe_le_coe.mpr (by norm_num), le_rfl⟩
  have h3 : ¬closedQuadContains (φ := 1) 2 2 1 ⟨3, ⊤, 1, 0, 3⟩ := by
    intro h; have := h.1; norm_num at this
  have hfilt_eq :
      (([⟨1, (2 : ℝ), 1, 0, 1⟩, ⟨2, (3 : ℝ), 1, 0, 2⟩, ⟨3, ⊤, 1, 0, 3⟩] :
          List (LiftedPoint 1)).filter fun lp ↦ decide (closedQuadContains 2 2 1 lp)) =
      [⟨1, (2 : ℝ), 1, 0, 1⟩, ⟨2, (3 : ℝ), 1, 0, 2⟩] := by
    rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_nil]
    simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3,
      Bool.false_eq_true, ↓reduceIte]
  refine ⟨by rw [hfilt_eq]; rfl, by rw [hfilt_eq]; rfl, ?_⟩
  rw [colorWeight_eq_filter_sum]
  dsimp only [obsShallowCounterexamplePs]
  have h1le : (1 : ℝ) ≤ 2 := by norm_num
  have h3nle : ¬((3 : ℝ) ≤ 2) := by norm_num
  simp [h1le, h3nle]

/-- **Sharp Repaired `obs:shallow` (`main.tex:808-818`)**:
For any `t` 1D point sets `Ps : Fin t → PointSet 1 φ ℝ ℕ`, any `i ≤ t`, and any `x ≤ y`, the
half-open quadrant `(-∞, x] × (y, ∞) × (-∞, i]` is `i * φ`-shallow for `bozanisLift3D Ps`
(`domConflictCount` of the encoded 3D points at `encodeQuery3D x y i` is `≤ i * φ`). -/
public theorem lemma_shallow_halfOpen {t φ : ℕ} (Ps : Fin t → PointSet 1 φ ℝ ℕ)
    (i : ℕ) (x y : ℝ) (hxy : x ≤ y) :
    ((bozanisLift3D Ps).filter fun lp ↦ decide (halfOpenQuadContains x y i lp)).length ≤ i * φ ∧
    domConflictCount ((bozanisLift3DPoints Ps).map ColoredPoint.coord) (encodeQuery3D x y i) ≤
      i * φ := by
  -- First show `domConflictCount` equals the `halfOpenQuadContains` filter length.
  have hdom_eq :
      domConflictCount ((bozanisLift3DPoints Ps).map ColoredPoint.coord) (encodeQuery3D x y i) =
        ((bozanisLift3D Ps).filter fun lp ↦ decide (halfOpenQuadContains x y i lp)).length := by
    rw [domConflictCount_eq_filter_length]
    unfold bozanisLift3DPoints
    rw [List.map_map, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro lp _
    simp only [Function.comp_def, LiftedPoint.toColoredPoint, halfOpenQuadContains,
      decide_eq_decide]
    exact encodePoint3D_le_encodeQuery3D_iff lp.x lp.y lp.setIdx x y i
  rw [hdom_eq]
  suffices h : ((bozanisLift3D Ps).filter fun lp ↦
      decide (halfOpenQuadContains x y i lp)).length ≤ i * φ from ⟨h, h⟩
  dsimp only [bozanisLift3D]
  rw [List.filter_flatMap, List.length_flatMap]
  -- Each set `j` with `j.val + 1 ≤ i` contributes `≤ φ` points; sets with `j.val + 1 > i` give `0`.
  have hper_j : ∀ j : Fin t,
      ((bozanisLiftOne (j.val + 1) (Ps j)).filter fun lp ↦
        decide (halfOpenQuadContains x y i lp)).length ≤ if j.val < i then φ else 0 := by
    intro j
    dsimp only [bozanisLiftOne]
    rw [List.filter_flatMap, List.length_flatMap]
    by_cases hj : j.val < i
    · simp only [hj, ↓reduceIte]
      have hterm : ∀ c : Fin φ,
          ((bozanisChain (j.val + 1) c 0
              (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                ((Ps j).filter fun p ↦ decide (p.color = c))).val).filter fun lp ↦
            decide (halfOpenQuadContains x y i lp)).length ≤ 1 := by
        intro c
        have hsort :=
          mergeSortTimed_spec (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
            ((Ps j).filter fun p ↦ decide (p.color = c))
        have hfeq :
            ((bozanisChain (j.val + 1) c 0
                (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                  ((Ps j).filter fun p ↦ decide (p.color = c))).val).filter fun lp ↦
              decide (halfOpenQuadContains x y i lp)) =
            ((bozanisChain (j.val + 1) c 0
                (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                  ((Ps j).filter fun p ↦ decide (p.color = c))).val).filter fun lp ↦
              decide (lp.x ≤ x ∧ (y : WithTop ℝ) < lp.y)) := by
          apply List.filter_congr; intro lp hlp
          have hset := (bozanisChain_mem_fields _ _ _ _ lp hlp).1
          simp [halfOpenQuadContains, hset, show j.val + 1 ≤ i by omega]
        rw [hfeq]
        exact bozanisChain_halfOpen_card_le_one (j.val + 1) c hxy 0 _ hsort.2.1
      have hsum_le : ∀ (cs : List (Fin φ)),
          (cs.map fun c ↦
            ((bozanisChain (j.val + 1) c 0
                (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                  ((Ps j).filter fun p ↦ decide (p.color = c))).val).filter fun lp ↦
              decide (halfOpenQuadContains x y i lp)).length).sum ≤ cs.length := by
        intro cs
        induction cs with
        | nil => simp
        | cons c tl ihcs =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := hterm c; omega
      simpa using hsum_le (List.finRange φ)
    · simp only [hj, ↓reduceIte]
      have hnil : ∀ c : Fin φ,
          ((bozanisChain (j.val + 1) c 0
              (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                ((Ps j).filter fun p ↦ decide (p.color = c))).val).filter fun lp ↦
            decide (halfOpenQuadContains x y i lp)) = [] := by
        intro c
        rw [List.filter_eq_nil_iff]
        intro lp hlp
        have hset := (bozanisChain_mem_fields _ _ _ _ lp hlp).1
        simp [halfOpenQuadContains, hset, show ¬(j.val + 1 ≤ i) by omega]
      have hmap0 : ((List.finRange φ).map fun c ↦
          ((bozanisChain (j.val + 1) c 0
              (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                ((Ps j).filter fun p ↦ decide (p.color = c))).val).filter fun lp ↦
            decide (halfOpenQuadContains x y i lp)).length) =
          (List.finRange φ).map fun _ ↦ 0 := by
        apply List.map_congr_left; intro c _; rw [hnil c]; rfl
      rw [hmap0]; simp
  have hsum_j :
      ((List.finRange t).map fun j ↦
        ((bozanisLiftOne (j.val + 1) (Ps j)).filter fun lp ↦
          decide (halfOpenQuadContains x y i lp)).length).sum ≤
      ((List.finRange t).map fun j ↦ if j.val < i then φ else 0).sum := by
    have haux : ∀ (js : List (Fin t)),
        (js.map fun j ↦
          ((bozanisLiftOne (j.val + 1) (Ps j)).filter fun lp ↦
            decide (halfOpenQuadContains x y i lp)).length).sum ≤
        (js.map fun j ↦ if j.val < i then φ else 0).sum := by
      intro js
      induction js with
      | nil => simp
      | cons j tl ihjs =>
        simp only [List.map_cons, List.sum_cons]
        have := hper_j j; omega
    exact haux (List.finRange t)
  have hcnt_lt : ((List.finRange t).map fun j ↦ if j.val < i then φ else 0).sum ≤ i * φ := by
    have h1 : ((List.finRange t).map fun j ↦ if j.val < i then φ else 0).sum =
        ((List.finRange t).filter fun j ↦ decide (j.val < i)).length * φ := by
      have haux : ∀ (js : List (Fin t)),
          (js.map fun j ↦ if j.val < i then φ else 0).sum =
          (js.filter fun j ↦ decide (j.val < i)).length * φ := by
        intro js
        induction js with
        | nil => simp
        | cons j tl ihjs =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hj : j.val < i
          · simp only [hj, ↓reduceIte, decide_true, List.length_cons, ihjs]; ring
          · simp only [hj, ↓reduceIte, decide_false, Bool.false_eq_true, ihjs]; omega
      exact haux (List.finRange t)
    rw [h1]
    apply Nat.mul_le_mul_right
    have hcard : ((List.finRange t).filter fun j ↦ decide (j.val < i)).length ≤ i := by
      have hsub : ((List.finRange t).filter fun j ↦ decide (j.val < i)).map Fin.val ⊆
          List.range i := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
        exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hj).2)
      have hnd : (((List.finRange t).filter fun j ↦ decide (j.val < i)).map Fin.val).Nodup :=
        ((List.nodup_finRange t).filter _).map Fin.val_injective
      have hle := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
      simpa using hle
    exact hcard
  exact le_trans hsum_j hcnt_lt

/-- **Exact Diagonal Weight Equivalence** (`main.tex:845-847`):
For any `j : Fin t`, query threshold `q : ℝ`, and color `c : Fin φ`, the total weight of color `c`
in `bozanisLift3DPoints Ps` dominated by `encodeQuery3D q q (j.val + 1)` equals the exact color
weight of `c` in `prefixPointSet Ps j` on `(-∞, q]`. -/
public theorem bozanisLift3D_colorWeight_eq {t φ : ℕ} (Ps : Fin t → PointSet 1 φ ℝ ℕ)
    (j : Fin t) (q : ℝ) (c : Fin φ) :
    colorWeight (bozanisLift3DPoints Ps)
        (DominanceQuery.mk (encodeQuery3D q q (j.val + 1))).contains c =
      colorWeight (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q) c := by
  rw [colorWeight_eq_filter_sum, colorWeight_eq_filter_sum]
  dsimp only [bozanisLift3DPoints, bozanisLift3D, prefixPointSet]
  rw [List.filter_map, List.map_map]
  have hfilt_eq :
      (((List.finRange t).flatMap fun u ↦ bozanisLiftOne (u.val + 1) (Ps u)).filter
        ((fun p : ColoredPoint 3 φ LiftCoord ℕ ↦
            decide ((DominanceQuery.mk (encodeQuery3D q q (j.val + 1))).contains p.coord ∧
              p.color = c)) ∘ LiftedPoint.toColoredPoint)) =
      (((List.finRange t).flatMap fun u ↦ bozanisLiftOne (u.val + 1) (Ps u)).filter fun lp ↦
        decide (halfOpenQuadContains q q (j.val + 1) lp ∧ lp.color = c)) := by
    apply List.filter_congr; intro lp _
    simp only [Function.comp_def, DominanceQuery.contains_iff, LiftedPoint.toColoredPoint,
      halfOpenQuadContains]
    exact decide_eq_decide.mpr (and_congr_left fun _ ↦
      encodePoint3D_le_encodeQuery3D_iff lp.x lp.y lp.setIdx q q (j.val + 1))
  rw [hfilt_eq, List.filter_flatMap, List.map_flatMap, List.flatMap_def, List.sum_flatten,
    List.map_map]
  rw [List.filter_flatMap, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  simp only [Function.comp_def, LiftedPoint.toColoredPoint]
  -- Match each `u : Fin t` term-by-term!
  have hper_u : ∀ u : Fin t,
      (((bozanisLiftOne (u.val + 1) (Ps u)).filter fun lp ↦
          decide (halfOpenQuadContains q q (j.val + 1) lp ∧ lp.color = c)).map
          (fun lp ↦ lp.weight)).sum =
      if u.val ≤ j.val then
        (((Ps u).filter fun p ↦ decide (p.coord 0 ≤ q ∧ p.color = c)).map
          ColoredPoint.weight).sum
      else 0 := by
    intro u
    dsimp only [bozanisLiftOne]
    rw [List.filter_flatMap, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    simp only [Function.comp_def]
    by_cases huj : u.val ≤ j.val
    · simp only [huj, ↓reduceIte]
      -- Only color `c` contributes; every `c' ≠ c` gives `0`!
      have hterm : ∀ c' : Fin φ,
          (((bozanisChain (u.val + 1) c' 0
              (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                ((Ps u).filter fun p ↦ decide (p.color = c'))).val).filter fun lp ↦
            decide (halfOpenQuadContains q q (j.val + 1) lp ∧ lp.color = c)).map
            LiftedPoint.weight).sum =
          if c' = c then
            (((Ps u).filter fun p ↦ decide (p.coord 0 ≤ q ∧ p.color = c)).map
              ColoredPoint.weight).sum
          else 0 := by
        intro c'
        by_cases hcc : c' = c
        · subst hcc
          simp only [↓reduceIte]
          set Pc := (Ps u).filter fun p ↦ decide (p.color = c')
          set sorted := (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0) Pc).val
          have hsort := mergeSortTimed_spec (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0) Pc
          have hfeq :
              ((bozanisChain (u.val + 1) c' 0 sorted).filter fun lp ↦
                decide (halfOpenQuadContains q q (j.val + 1) lp ∧ lp.color = c')) =
              ((bozanisChain (u.val + 1) c' 0 sorted).filter fun lp ↦
                decide (lp.x ≤ q ∧ (q : WithTop ℝ) < lp.y)) := by
            apply List.filter_congr; intro lp hlp
            obtain ⟨hset, hcol, _⟩ := bozanisChain_mem_fields _ _ _ _ lp hlp
            simp [halfOpenQuadContains, hset, hcol, show u.val + 1 ≤ j.val + 1 by omega]
          rw [hfeq, bozanisChain_diag_weight_sum (u.val + 1) c' q 0 sorted hsort.2.1]
          have hsum_perm :
              ((sorted.filter fun p ↦ decide (p.coord 0 ≤ q)).map ColoredPoint.weight).sum =
              ((Pc.filter fun p ↦ decide (p.coord 0 ≤ q)).map ColoredPoint.weight).sum :=
            ((hsort.1.filter _).map _).sum_eq
          have hPc_filt : (Pc.filter fun p ↦ decide (p.coord 0 ≤ q)) =
              ((Ps u).filter fun p ↦ decide (p.coord 0 ≤ q ∧ p.color = c')) := by
            dsimp only [Pc]; rw [List.filter_filter]
            apply List.filter_congr; intro p _
            by_cases h1 : p.color = c' <;> by_cases h2 : p.coord 0 ≤ q <;> simp [h1, h2]
          rw [hsum_perm, hPc_filt]
          split_ifs with hex
          · omega
          · symm
            have hnil : ((Ps u).filter fun p ↦ decide (p.coord 0 ≤ q ∧ p.color = c')) = [] := by
              rw [← hPc_filt, List.filter_eq_nil_iff]
              intro p hp
              have hps : p ∈ sorted := hsort.1.mem_iff.mpr hp
              have hnot : ¬(p.coord 0 ≤ q) := fun hle ↦ hex ⟨p, hps, hle⟩
              simp [hnot]
            rw [hnil]; rfl
        · simp only [hcc, ↓reduceIte]
          have hnil :
              ((bozanisChain (u.val + 1) c' 0
                  (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                    ((Ps u).filter fun p ↦ decide (p.color = c'))).val).filter fun lp ↦
                decide (halfOpenQuadContains q q (j.val + 1) lp ∧ lp.color = c)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro lp hlp
            have hcol := (bozanisChain_mem_fields _ _ _ _ lp hlp).2.1
            simp [hcol, hcc]
          rw [hnil]; rfl
      have hmap_c :
          ((List.finRange φ).map fun c' ↦
            (((bozanisChain (u.val + 1) c' 0
                (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                  ((Ps u).filter fun p ↦ decide (p.color = c'))).val).filter fun lp ↦
              decide (halfOpenQuadContains q q (j.val + 1) lp ∧ lp.color = c)).map
              LiftedPoint.weight).sum) =
          (List.finRange φ).map fun c' ↦
            if c' = c then
              (((Ps u).filter fun p ↦ decide (p.coord 0 ≤ q ∧ p.color = c)).map
                ColoredPoint.weight).sum
            else 0 := by
        apply List.map_congr_left; intro c' _; exact hterm c'
      change ((List.finRange φ).map _).sum = _
      rw [hmap_c]
      have hsum_delta : ∀ (cs : List (Fin φ)) (v : ℕ), cs.Nodup →
          (cs.map fun c' ↦ if c' = c then v else 0).sum = if c ∈ cs then v else 0 := by
        intro cs v
        induction cs with
        | nil => intro _; simp
        | cons x tl ihcs =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons, ihcs hnd.2]
          by_cases hxc : x = c
          · subst hxc; simp [hnd.1]
          · simp [hxc, Ne.symm hxc]
      rw [hsum_delta _ _ (List.nodup_finRange φ)]
      simp [List.mem_finRange]
    · simp only [huj, ↓reduceIte]
      have hnil : ∀ c' : Fin φ,
          ((bozanisChain (u.val + 1) c' 0
              (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                ((Ps u).filter fun p ↦ decide (p.color = c'))).val).filter fun lp ↦
            decide (halfOpenQuadContains q q (j.val + 1) lp ∧ lp.color = c)) = [] := by
        intro c'
        rw [List.filter_eq_nil_iff]
        intro lp hlp
        have hset := (bozanisChain_mem_fields _ _ _ _ lp hlp).1
        simp [halfOpenQuadContains, hset, show ¬(u.val + 1 ≤ j.val + 1) by omega]
      have hmap0 :
          ((List.finRange φ).map fun c' ↦
            (((bozanisChain (u.val + 1) c' 0
                (mergeSortTimed (fun p : ColoredPoint 1 φ ℝ ℕ ↦ p.coord 0)
                  ((Ps u).filter fun p ↦ decide (p.color = c'))).val).filter fun lp ↦
              decide (halfOpenQuadContains q q (j.val + 1) lp ∧ lp.color = c)).map
              LiftedPoint.weight).sum) =
          (List.finRange φ).map fun _ ↦ 0 := by
        apply List.map_congr_left; intro c' _; rw [hnil c']; rfl
      change ((List.finRange φ).map _).sum = 0
      rw [hmap0]; simp
  have hLHS_eq :
      ((List.finRange t).map fun u ↦
        (((bozanisLiftOne (u.val + 1) (Ps u)).filter fun lp ↦
            decide (halfOpenQuadContains q q (j.val + 1) lp ∧ lp.color = c)).map
            LiftedPoint.weight).sum) =
      (List.finRange t).map fun u ↦
        if u.val ≤ j.val then
          (((Ps u).filter fun p ↦ decide (p.coord 0 ≤ q ∧ p.color = c)).map
            ColoredPoint.weight).sum
        else 0 := by
    apply List.map_congr_left; intro u _; exact hper_u u
  change ((List.finRange t).map _).sum = _
  rw [hLHS_eq]
  -- Sum over `u ∈ finRange t` of `if u.val ≤ j.val then f u else 0` equals sum over filtered list.
  have hfilt_sum : ∀ (us : List (Fin t)) (f : Fin t → ℕ),
      (us.map fun u ↦ if u.val ≤ j.val then f u else 0).sum =
      ((us.filter fun u ↦ decide (u.val ≤ j.val)).map f).sum := by
    intro us f
    induction us with
    | nil => simp
    | cons u tl ihus =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases huj : u.val ≤ j.val
      · simp only [huj, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]; rw [ihus]
      · simp only [huj, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]; rw [ihus]
  exact hfilt_sum (List.finRange t) _

/-! ### Black-box 3D weighted dominance oracle and Lemma `lem:prefix_queries` -/

/-- Black-box 3D weighted color frequency dominance data structure oracle (`main.tex:851-853`,
`885-887`): supports any 3D weighted point set over `α` of size `m` in space `≤ S m` and query
time `≤ Q m + C_k * k`. -/
public structure WeightedDom3DOracle (α : Type*) [LinearOrder α] (φ : ℕ)
    (S Q : ℕ → ℕ) (C_k : ℕ) where
  /-- Representation type of a built 3D data structure. -/
  Carrier : Type
  /-- Construct a 3D weighted dominance structure on `P`. -/
  build : PointSet 3 φ α ℕ → Carrier
  /-- Space usage of a built structure. -/
  size : Carrier → ℕ
  /-- Query a built structure at a 3D dominance query `q`. -/
  query : Carrier → DominanceQuery 3 α → Timed (List (Fin φ × ℕ))
  /-- Space bound `≤ S P.length`. -/
  size_le : ∀ P : PointSet 3 φ α ℕ, size (build P) ≤ S P.length
  /-- Correctness and query-time bound `≤ Q P.length + C_k * k`. -/
  query_spec : ∀ (P : PointSet 3 φ α ℕ) (q : DominanceQuery 3 α),
    CorrectReport P q.contains (query (build P) q).val ∧
      (query (build P) q).steps ≤ Q P.length + C_k * outputComplexity P q.contains

/-- Data structure for simultaneous 1D dominance queries on prefixes `P_0, ..., P_j` of `t` 1D
point sets (`lem:prefix_queries`, `main.tex:849-858`). -/
public inductive PrefixQueryDS (φ : ℕ) (S Q : ℕ → ℕ) (C_k : ℕ)
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k) where
  /-- Small-input mode (`n ≤ 4 * r`): a single 3D structure directly on `bozanisLift3DPoints Ps`. -/
  | direct (ds : oracle.Carrier)
  /-- Cutting mode (`4 * r < n`): an `r`-shallow cutting locator paired with one 3D structure per
  cell conflict list. -/
  | cutting {m : ℕ} (locator : ShallowLocator LiftCoord m) (cells : Array oracle.Carrier)

/-- Space usage of a `PrefixQueryDS`. -/
@[expose] public def PrefixQueryDS.size {φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k} :
    PrefixQueryDS φ S Q C_k oracle → ℕ
  | .direct ds => oracle.size ds + 1
  | .cutting loc cells => loc.size + (cells.toList.map oracle.size).sum + 1

private def evalCuttingQuery {φ m : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k}
    (cells : Array oracle.Carrier) (q3 : DominanceQuery 3 LiftCoord)
    (locRes : Timed (Option (Fin m))) : Timed (List (Fin φ × ℕ)) :=
  match locRes.val with
  | none => ⟨[], locRes.steps + 1⟩
  | some idx =>
    match cells[idx.val]? with
    | none => ⟨[], locRes.steps + 1⟩
    | some c =>
      let r := oracle.query c q3
      ⟨r.val, locRes.steps + r.steps + 1⟩

/-- Query a `PrefixQueryDS` at `(q, j)` (`j : Fin t`), returning color frequencies in
`prefixPointSet Ps j` on `(-∞, q]`. -/
public noncomputable def PrefixQueryDS.query {t φ : ℕ} {S Q : ℕ → ℕ} {C_k : ℕ}
    {oracle : WeightedDom3DOracle LiftCoord φ S Q C_k}
    (ds : PrefixQueryDS φ S Q C_k oracle) (q : ℝ) (j : Fin t) : Timed (List (Fin φ × ℕ)) :=
  let q3 : DominanceQuery 3 LiftCoord := ⟨encodeQuery3D q q (j.val + 1)⟩
  match ds with
  | .direct c =>
    let r := oracle.query c q3
    ⟨r.val, r.steps + 1⟩
  | .cutting loc cells => evalCuttingQuery cells q3 (loc.query q3.corner)

/-- **Lemma `lem:prefix_queries` (generalized shallowness threshold `r ≥ t * φ`)**
(`main.tex:849-858`):
Given a 3D weighted dominance oracle of space `S(n)` and query time `Q(n) + C_k * k` (with `S` and
`Q` non-decreasing), for any `t ≥ 1` 1D weighted colored point sets `Ps : Fin t → PointSet 1 φ ℝ ℕ`
with `φ ≥ 1`, total size `n = totalPrefixSize Ps`, and any threshold `r ≥ t * φ`, there exists a
`PrefixQueryDS` with:
1. **Space**:
   - if `n ≤ 4 * r`, `ds.size ≤ S n + 1`,
   - if `4 * r < n`, `ds.size ≤ 2 * 10^14 * (n / r) * (S (4 * r) + 10) + 7`,
   and in all cases `ds.size ≤ 10^14 * (n / r + 1) * (S (4 * r) + 10) + 7`;
2. **Correctness & query time**: for every `q : ℝ` and `j : Fin t`, `ds.query q j` returns a
   `CorrectReport` for `prefixPointSet Ps j` on `(-∞, q]` in at most
   `3 * Nat.clog 2 (n / r + 2) + 150 + Q (4 * r) + C_k * k` steps. -/
public theorem lemma_prefix_queries_with_threshold {t φ : ℕ} (ht : 1 ≤ t) (hφ : 1 ≤ φ)
    {S Q : ℕ → ℕ} {C_k : ℕ} (hS_mono : Monotone S) (hQ_mono : Monotone Q)
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k)
    (Ps : Fin t → PointSet 1 φ ℝ ℕ) (r : ℕ) (hr_ge : t * φ ≤ r) :
    let n := totalPrefixSize Ps
    ∃ ds : PrefixQueryDS φ S Q C_k oracle,
      (n ≤ 4 * r → ds.size ≤ S n + 1) ∧
      (4 * r < n → ds.size ≤ 2 * 10 ^ 14 * (n / r) * (S (4 * r) + 10) + 7) ∧
      ds.size ≤ 10 ^ 14 * (n / r + 1) * (S (4 * r) + 10) + 7 ∧
      ∀ (q : ℝ) (j : Fin t),
        let res := ds.query q j
        let k := outputComplexity (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q)
        CorrectReport (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q) res.val ∧
        res.steps ≤ 3 * Nat.clog 2 (n / r + 2) + 150 + Q (4 * r) + C_k * k := by
  let n := totalPrefixSize Ps
  have hr : 1 ≤ r := le_trans (Nat.mul_pos ht hφ) hr_ge
  let tildeP : PointSet 3 φ LiftCoord ℕ := bozanisLift3DPoints Ps
  have htilde_len : tildeP.length = n := by
    dsimp only [tildeP, bozanisLift3DPoints, n]
    rw [List.length_map, bozanisLift3D_length]
  -- Helper: `CorrectReport` and `outputComplexity` transfer from `tildeP` to `prefixPointSet Ps j`.
  have htransfer : ∀ (q : ℝ) (j : Fin t) (L : PointSet 3 φ LiftCoord ℕ),
      (∀ c : Fin φ,
        colorWeight L (DominanceQuery.mk (encodeQuery3D q q (j.val + 1))).contains c =
          colorWeight tildeP (DominanceQuery.mk (encodeQuery3D q q (j.val + 1))).contains c) →
      outputComplexity L (DominanceQuery.mk (encodeQuery3D q q (j.val + 1))).contains =
        outputComplexity (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q) ∧
      ∀ out, CorrectReport L (DominanceQuery.mk (encodeQuery3D q q (j.val + 1))).contains out →
        CorrectReport (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q) out := by
    intro q j L hcw
    have hcw' : ∀ c : Fin φ,
        colorWeight L (DominanceQuery.mk (encodeQuery3D q q (j.val + 1))).contains c =
          colorWeight (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q) c := fun c ↦
      (hcw c).trans (bozanisLift3D_colorWeight_eq Ps j q c)
    refine ⟨outputComplexity_congr_colorWeight hcw', fun out hout ↦ ?_⟩
    exact ⟨hout.nodup_colors,
      fun c w hmem ↦ by
        obtain ⟨h1, h2⟩ := hout.sound c w hmem
        exact ⟨h1.trans (hcw' c), h2⟩,
      fun c hne ↦ by
        rw [← hcw' c] at hne ⊢; exact hout.complete c hne⟩
  by_cases hsmall : n ≤ 4 * r
  · -- Direct mode: store a single 3D structure on `tildeP` (`tildeP.length = n ≤ 4 * r`).
    refine ⟨.direct (oracle.build tildeP), ?_, fun h ↦ by dsimp only [n] at hsmall; omega, ?_, ?_⟩
    · intro _
      simp only [PrefixQueryDS.size]
      have hsz := oracle.size_le tildeP
      rw [htilde_len] at hsz; dsimp only [n] at hsz ⊢; omega
    · simp only [PrefixQueryDS.size]
      have hsz := oracle.size_le tildeP
      rw [htilde_len] at hsz
      have hS_le : S n ≤ S (4 * r) := hS_mono hsmall
      have hmul : S (4 * r) + 10 ≤ 10 ^ 14 * (n / r + 1) * (S (4 * r) + 10) := by
        have h14 : 1 ≤ 10 ^ 14 * (n / r + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
        exact Nat.le_mul_of_pos_left _ h14
      dsimp only [n] at hsz hS_le hmul ⊢; omega
    · intro q j
      obtain ⟨hcorr, hst⟩ := oracle.query_spec tildeP ⟨encodeQuery3D q q (j.val + 1)⟩
      obtain ⟨hk_eq, htr⟩ := htransfer q j tildeP (fun _ ↦ rfl)
      rw [htilde_len, hk_eq] at hst
      have hQ_le : Q n ≤ Q (4 * r) := hQ_mono hsmall
      refine ⟨htr _ hcorr, ?_⟩
      simp only [PrefixQueryDS.query]; dsimp only [n] at hst hQ_le; omega
  · -- Cutting mode (`4 * r < n`): build an unconditional `r`-shallow cutting `Ξ` + locator.
    push Not at hsmall
    obtain ⟨Ξ, hΞ_len, hΞ_conf, hΞ_cov⟩ :=
      exists_shallow_cutting_3d (tildeP.map ColoredPoint.coord) r hr
    rw [List.length_map, htilde_len] at hΞ_len
    let loc := ShallowLocator.build Ξ
    obtain ⟨hloc_sz, hloc_q⟩ := ShallowLocator.build_spec Ξ
    let confList (γ : OpenCorner LiftCoord) : PointSet 3 φ LiftCoord ℕ :=
      tildeP.filter fun p ↦ decide (inOpenCorner γ p.coord)
    have hconf_len : ∀ γ ∈ Ξ, (confList γ).length ≤ 4 * r := by
      intro γ hγ
      have hc := hΞ_conf γ hγ
      rw [openCornerConflictCount_eq_filter_length, List.filter_map, List.length_map] at hc
      exact hc
    let cells : Array oracle.Carrier := (Ξ.map fun γ ↦ oracle.build (confList γ)).toArray
    have hcells_sz : cells.size = Ξ.length := by simp [cells]
    have hcells_sum : (cells.toList.map oracle.size).sum ≤ Ξ.length * S (4 * r) := by
      have haux : ∀ (l : List (OpenCorner LiftCoord)), (∀ γ ∈ l, (confList γ).length ≤ 4 * r) →
          ((l.map fun γ ↦ oracle.build (confList γ)).map oracle.size).sum ≤
            l.length * S (4 * r) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons γ tl ihl =>
          intro hle
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := le_trans (oracle.size_le (confList γ))
            (hS_mono (hle γ List.mem_cons_self))
          have h2 := ihl fun γ' hγ' ↦ hle γ' (List.mem_cons_of_mem γ hγ')
          have hmul : (tl.length + 1) * S (4 * r) = S (4 * r) + tl.length * S (4 * r) := by ring
          omega
      simpa [cells] using haux Ξ hconf_len
    have hloc_sz' : loc.size ≤ 9 * Ξ.length + 6 := hloc_sz
    have hds_sz : (PrefixQueryDS.cutting loc cells).size ≤
        Ξ.length * (S (4 * r) + 10) + 7 := by
      simp only [PrefixQueryDS.size]
      have hmul : Ξ.length * (S (4 * r) + 10) =
          9 * Ξ.length + Ξ.length * S (4 * r) + Ξ.length := by
        ring
      omega
    have hnr_ge4 : 4 ≤ n / r := by
      have h1 : 4 * r ≤ n := by omega
      have h2 := Nat.div_le_div_right (c := r) h1
      rw [Nat.mul_div_cancel _ hr] at h2
      exact h2
    refine ⟨.cutting loc cells, fun h ↦ by dsimp only [n] at hsmall; omega, ?_, ?_, ?_⟩
    · intro _
      have hΞ_2 : Ξ.length ≤ 2 * 10 ^ 14 * (n / r) := by
        have h1 : n / r + 1 ≤ 2 * (n / r) := by omega
        have h2 := Nat.mul_le_mul_left (10 ^ 14) h1
        have h3 : 10 ^ 14 * (2 * (n / r)) = 2 * 10 ^ 14 * (n / r) := by ring
        omega
      exact le_trans hds_sz (Nat.add_le_add_right (Nat.mul_le_mul_right _ hΞ_2) 7)
    · exact le_trans hds_sz (Nat.add_le_add_right (Nat.mul_le_mul_right _ hΞ_len) 7)
    · intro q j
      let q3 : DominanceQuery 3 LiftCoord := ⟨encodeQuery3D q q (j.val + 1)⟩
      obtain ⟨hlq_st, hlq_snd, hlq_comp⟩ := hloc_q q3.corner
      have hsh : domConflictCount (tildeP.map ColoredPoint.coord) q3.corner ≤ r := by
        have h1 := (lemma_shallow_halfOpen Ps (j.val + 1) q q le_rfl).2
        have hle : (j.val + 1) * φ ≤ r := le_trans (Nat.mul_le_mul_right φ j.isLt) hr_ge
        exact le_trans h1 hle
      obtain ⟨γ, hγΞ, hγq⟩ := hΞ_cov q3.corner hsh
      obtain ⟨idx0, hidx0_eq⟩ := List.mem_iff_getElem.mp hγΞ
      have hisSome : (loc.query q3.corner).val.isSome :=
        hlq_comp ⟨⟨idx0, hidx0_eq.1⟩, hidx0_eq.2 ▸ hγq⟩
      cases hres : (loc.query q3.corner).val with
      | none => rw [hres] at hisSome; simp at hisSome
      | some idx =>
        have hin_idx : inOpenCorner Ξ[idx] q3.corner := hlq_snd idx hres
        have hcell_get : cells[idx.val]? = some (oracle.build (confList Ξ[idx])) := by
          have hlt : idx.val < cells.size := by rw [hcells_sz]; exact idx.isLt
          rw [Array.getElem?_eq_getElem hlt]
          simp [cells]
        -- Any point of `tildeP` dominated by `q3` lies strictly inside `Ξ[idx]`, so in `confList`.
        have hcw_eq : ∀ c : Fin φ,
            colorWeight (confList Ξ[idx]) q3.contains c = colorWeight tildeP q3.contains c := by
          intro c
          rw [colorWeight_eq_filter_sum, colorWeight_eq_filter_sum]
          dsimp only [confList]
          rw [List.filter_filter]
          congr 2
          apply List.filter_congr; intro p _
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · exact fun h ↦ h.1
          · intro h
            exact ⟨h, fun ax ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr (h.1 ax)) (hin_idx ax)⟩
        obtain ⟨hcorr, hq_st⟩ := oracle.query_spec (confList Ξ[idx]) q3
        obtain ⟨hk_eq, htr⟩ := htransfer q j (confList Ξ[idx]) hcw_eq
        have hQ_le : Q (confList Ξ[idx]).length ≤ Q (4 * r) :=
          hQ_mono (hconf_len Ξ[idx] (List.getElem_mem idx.isLt))
        -- Bound `Nat.clog 2 (Ξ.length + 1) ≤ Nat.clog 2 (n / r + 2) + 47` (`10^14 < 2^47`)!
        have hclog_le : Nat.clog 2 (Ξ.length + 1) ≤ Nat.clog 2 (n / r + 2) + 47 := by
          have h1 : Ξ.length + 1 ≤ 2 ^ 47 * (n / r + 2) := by
            have h247 : 10 ^ 14 ≤ 2 ^ 47 := by decide
            have hmul := Nat.mul_le_mul_right (n / r + 1) h247
            have hadd : 2 ^ 47 * (n / r + 1) + 1 ≤ 2 ^ 47 * (n / r + 2) := by
              have : 2 ^ 47 * (n / r + 2) = 2 ^ 47 * (n / r + 1) + 2 ^ 47 := by ring
              omega
            omega
          have hpow : 2 ^ 47 * (n / r + 2) ≤ 2 ^ (Nat.clog 2 (n / r + 2) + 47) := by
            rw [pow_add, mul_comm (2 ^ Nat.clog 2 (n / r + 2)) (2 ^ 47)]
            exact Nat.mul_le_mul_left (2 ^ 47) (Nat.le_pow_clog (b := 2) (by decide) (n / r + 2))
          exact (Nat.clog_le_iff_le_pow (by decide)).mpr (le_trans h1 hpow)
        have hq_unfold :
            (PrefixQueryDS.cutting loc cells).query q j =
              Timed.mk (oracle.query (oracle.build (confList Ξ[idx])) q3).val
                ((loc.query q3.corner).steps +
                  (oracle.query (oracle.build (confList Ξ[idx])) q3).steps + 1) := by
          change evalCuttingQuery cells q3 (loc.query q3.corner) = _
          dsimp only [evalCuttingQuery]
          rw [hres]; dsimp only; rw [hcell_get]
        refine ⟨?_, ?_⟩
        · rw [hq_unfold]; exact htr _ hcorr
        · rw [hq_unfold]
          dsimp only
          have hlq_st' : (loc.query q3.corner).steps ≤ 3 * Nat.clog 2 (Ξ.length + 1) + 5 := hlq_st
          rw [hk_eq] at hq_st
          dsimp only [n] at hclog_le
          omega

/-- **Lemma `lem:prefix_queries`** (`main.tex:849-858`):
Given a 3D weighted dominance oracle of space `S(n)` and query time `Q(n) + C_k * k` (with `S` and
`Q` non-decreasing), for any `t ≥ 1` 1D weighted colored point sets `Ps : Fin t → PointSet 1 φ ℝ ℕ`
with `φ ≥ 1` and total size `n = totalPrefixSize Ps` (`r = t * φ`), there exists a `PrefixQueryDS`
with:
1. **Space**:
   - if `n ≤ 4 * r`, `ds.size ≤ S n + 1`,
   - if `4 * r < n`, `ds.size ≤ 2 * 10^14 * (n / r) * (S (4 * r) + 10) + 7`,
   and in all cases `ds.size ≤ 10^14 * (n / r + 1) * (S (4 * r) + 10) + 7`;
2. **Correctness & query time**: for every `q : ℝ` and `j : Fin t`, `ds.query q j` returns a
   `CorrectReport` for `prefixPointSet Ps j` on `(-∞, q]` in at most
   `3 * Nat.clog 2 (n / r + 2) + 150 + Q (4 * r) + C_k * k` steps. -/
public theorem lemma_prefix_queries {t φ : ℕ} (ht : 1 ≤ t) (hφ : 1 ≤ φ)
    {S Q : ℕ → ℕ} {C_k : ℕ} (hS_mono : Monotone S) (hQ_mono : Monotone Q)
    (oracle : WeightedDom3DOracle LiftCoord φ S Q C_k)
    (Ps : Fin t → PointSet 1 φ ℝ ℕ) :
    let n := totalPrefixSize Ps
    let r := t * φ
    ∃ ds : PrefixQueryDS φ S Q C_k oracle,
      (n ≤ 4 * r → ds.size ≤ S n + 1) ∧
      (4 * r < n → ds.size ≤ 2 * 10 ^ 14 * (n / r) * (S (4 * r) + 10) + 7) ∧
      ds.size ≤ 10 ^ 14 * (n / r + 1) * (S (4 * r) + 10) + 7 ∧
      ∀ (q : ℝ) (j : Fin t),
        let res := ds.query q j
        let k := outputComplexity (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q)
        CorrectReport (prefixPointSet Ps j) (fun p ↦ p 0 ≤ q) res.val ∧
        res.steps ≤ 3 * Nat.clog 2 (n / r + 2) + 150 + Q (4 * r) + C_k * k :=
  lemma_prefix_queries_with_threshold ht hφ hS_mono hQ_mono oracle Ps (t * φ) le_rfl

end Papers.arxiv_2603_11898
