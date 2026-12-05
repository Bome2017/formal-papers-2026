module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine
   Systems", arXiv:2608.19530, https://arxiv.org/abs/2608.19530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19530.CitocDynamics
public import Papers.arxiv_2608_19530.PolyhedralPwa

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier–Motzkin Elimination and Multi-Parametric Linear Programming

Formalizes single-variable and multi-variable Fourier–Motzkin elimination for finite systems of
non-strict (`≤`) and strict (`<`) linear inequalities, polyhedral coordinate projection,
piecewise-affinity of finite pointwise minima of PWA functions, and piecewise-affinity of the
parametric linear program value function (`[Borrelli et al., Automatica 2005, Theorem 3]`,
`[Borrelli et al., Predictive Control for Linear and Hybrid Systems 2017, Section 9.2]`).

## Main definitions

* `Papers.«arxiv-2608.19530».LinIneq1`: a linear inequality `a ⬝ᵥ x + b * u ≤ c` (or `< c`) in
  `(x, u) : (Fin n → ℝ) × ℝ`.
* `Papers.«arxiv-2608.19530».fmElimOne`: single-variable Fourier–Motzkin elimination of `u ∈ ℝ`.
* `Papers.«arxiv-2608.19530».lexArgminCell`: lexicographic argmin cell partition for a finite
  family of scalar functions.

## Main results

* `Papers.«arxiv-2608.19530».exists_real_satisfies_iff_fmElimOne`: soundness and completeness of
  single-variable Fourier–Motzkin elimination for mixed (`≤` and `<`) linear inequalities.
* `Papers.«arxiv-2608.19530».isMixedPolyhedron_proj_fst`: coordinate projection of a mixed
  polyhedron in `Fin (n + m) → ℝ` onto `Fin n → ℝ` is a mixed polyhedron.
* `Papers.«arxiv-2608.19530».isPiecewiseAffineOn_finsetInf`: finite pointwise minimum of PWA
  functions over a polyhedral set is PWA.

## Source correspondence

* `root.tex`:
  - Section 4.1 (line 326): existence of a continuous PWA optimizer for parametric
    $\ell_1$/$\ell_\infty$ optimization (`[Borrelli et al. 2017, Section 9.2]`).
  - Section 4.2 (line 439): finite-horizon dynamic programming preserves PWA structure of the
    value function and optimal policy (`[Borrelli et al. 2005, Theorem 3]`,
    `[He et al. 2024, Theorem 1]`).
-/

@[expose] public section

open Set Matrix

namespace Papers.arxiv_2608_19530

/-! ### Single-Variable Fourier–Motzkin Elimination -/

/-- A linear inequality `a ⬝ᵥ x + b * u ≤ c` (when `isStrict = false`) or `< c`
(when `isStrict = true`) in `(x, u) : (Fin n → ℝ) × ℝ`. -/
structure LinIneq1 (n : ℕ) where
  /-- Coefficient vector $a \in \mathbb{R}^n$ of the parameter $x$. -/
  stateCoeff : Fin n → ℝ
  /-- Scalar coefficient $b \in \mathbb{R}$ of the eliminated variable $u$. -/
  inputCoeff : ℝ
  /-- Right-hand side constant $c \in \mathbb{R}$. -/
  rhs : ℝ
  /-- Whether the inequality is strict (`true` for `< c`, `false` for `≤ c`). -/
  isStrict : Bool

/-- Satisfaction of a single linear inequality by `(x, u)`. -/
def LinIneq1.Holds {n : ℕ} (ineq : LinIneq1 n) (x : Fin n → ℝ) (u : ℝ) : Prop :=
  if ineq.isStrict then
    ineq.stateCoeff ⬝ᵥ x + ineq.inputCoeff * u < ineq.rhs
  else
    ineq.stateCoeff ⬝ᵥ x + ineq.inputCoeff * u ≤ ineq.rhs

/-- Satisfaction of a list of linear inequalities by `(x, u)`. -/
def HoldsAll {n : ℕ} (ineqs : List (LinIneq1 n)) (x : Fin n → ℝ) (u : ℝ) : Prop :=
  ∀ ineq ∈ ineqs, ineq.Holds x u

/-- Combine one positive-coefficient inequality (`b₁ > 0`) and one negative-coefficient inequality
(`b₂ < 0`) to eliminate `u`. -/
def LinIneq1.combinePosNeg {n : ℕ} (p q : LinIneq1 n) : LinIneq1 n :=
  { stateCoeff := (-q.inputCoeff) • p.stateCoeff + p.inputCoeff • q.stateCoeff
    inputCoeff := 0
    rhs := (-q.inputCoeff) * p.rhs + p.inputCoeff * q.rhs
    isStrict := p.isStrict || q.isStrict }

/-- Single-variable Fourier–Motzkin elimination of `u ∈ ℝ` from `ineqs`. -/
noncomputable def fmElimOne {n : ℕ} (ineqs : List (LinIneq1 n)) : List (LinIneq1 n) :=
  let zeros := ineqs.filter fun q ↦ decide (q.inputCoeff = 0)
  let pos := ineqs.filter fun q ↦ decide (0 < q.inputCoeff)
  let neg := ineqs.filter fun q ↦ decide (q.inputCoeff < 0)
  let pairs := pos.flatMap fun p ↦ neg.map fun q ↦ LinIneq1.combinePosNeg p q
  zeros ++ pairs

private theorem combinePosNeg_dot {n : ℕ} (p q : LinIneq1 n) (x : Fin n → ℝ) :
    ((-q.inputCoeff) • p.stateCoeff + p.inputCoeff • q.stateCoeff) ⬝ᵥ x =
      (-q.inputCoeff) * (p.stateCoeff ⬝ᵥ x) + p.inputCoeff * (q.stateCoeff ⬝ᵥ x) := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring

private theorem combinePosNeg_holds_of_exists {n : ℕ} {p q : LinIneq1 n}
    (hp_pos : 0 < p.inputCoeff) (hq_neg : q.inputCoeff < 0)
    {x : Fin n → ℝ} {u : ℝ} (hp : p.Holds x u) (hq : q.Holds x u) :
    (LinIneq1.combinePosNeg p q).Holds x 0 := by
  have hneg_pos : 0 < -q.inputCoeff := neg_pos.mpr hq_neg
  dsimp [LinIneq1.Holds, LinIneq1.combinePosNeg] at hp hq ⊢
  rw [zero_mul, add_zero, combinePosNeg_dot]
  cases hp_s : p.isStrict <;> cases hq_s : q.isStrict <;>
    simp only [hp_s, hq_s, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true] at hp hq ⊢
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

private theorem le_foldr_max {α : Type*} (f : α → ℝ) (l : List α) (x₀ : ℝ) :
    x₀ ≤ l.foldr (fun y acc ↦ max (f y) acc) x₀ := by
  induction l with
  | nil => exact le_rfl
  | cons b t ih => exact le_trans ih (le_max_right _ _)

private theorem foldr_max_le {α : Type*} (f : α → ℝ) (l : List α) (x₀ : ℝ) {a : α} (ha : a ∈ l) :
    f a ≤ l.foldr (fun y acc ↦ max (f y) acc) x₀ := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private theorem exists_mem_foldr_max_self {α : Type*} (f : α → ℝ) (c : α) (u : List α) :
    ∃ a ∈ c :: u, u.foldr (fun y acc ↦ max (f y) acc) (f c) = f a := by
  induction u with
  | nil => exact ⟨c, List.mem_cons_self, rfl⟩
  | cons d v ih =>
    obtain ⟨a, ha, ha_eq⟩ := ih
    dsimp [List.foldr]
    rw [ha_eq]
    rcases le_total (f d) (f a) with hle | hge
    · have ha' : a ∈ c :: d :: v := by
        rcases List.mem_cons.mp ha with rfl | hav
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hav)
      exact ⟨a, ha', max_eq_right hle⟩
    · exact ⟨d, List.mem_cons_of_mem _ List.mem_cons_self, max_eq_left hge⟩

private theorem foldr_min_le_self {α : Type*} (f : α → ℝ) (l : List α) (x₀ : ℝ) :
    l.foldr (fun y acc ↦ min (f y) acc) x₀ ≤ x₀ := by
  induction l with
  | nil => exact le_rfl
  | cons b t ih => exact le_trans (min_le_right _ _) ih

private theorem foldr_min_le {α : Type*} (f : α → ℝ) (l : List α) (x₀ : ℝ) {a : α} (ha : a ∈ l) :
    l.foldr (fun y acc ↦ min (f y) acc) x₀ ≤ f a := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih ht)

private theorem exists_mem_foldr_min_self {α : Type*} (f : α → ℝ) (c : α) (u : List α) :
    ∃ a ∈ c :: u, u.foldr (fun y acc ↦ min (f y) acc) (f c) = f a := by
  induction u with
  | nil => exact ⟨c, List.mem_cons_self, rfl⟩
  | cons d v ih =>
    obtain ⟨a, ha, ha_eq⟩ := ih
    dsimp [List.foldr]
    rw [ha_eq]
    rcases le_total (f d) (f a) with hle | hge
    · exact ⟨d, List.mem_cons_of_mem _ List.mem_cons_self, min_eq_left hle⟩
    · have ha' : a ∈ c :: d :: v := by
        rcases List.mem_cons.mp ha with rfl | hav
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hav)
      exact ⟨a, ha', min_eq_right hge⟩

/-- Soundness and completeness of single-variable Fourier–Motzkin elimination (`fmElimOne`). -/
theorem exists_real_satisfies_iff_fmElimOne {n : ℕ} (ineqs : List (LinIneq1 n)) (x : Fin n → ℝ) :
    (∃ u : ℝ, HoldsAll ineqs x u) ↔ HoldsAll (fmElimOne ineqs) x 0 := by
  constructor
  · rintro ⟨u, hu⟩ r hr
    dsimp [fmElimOne] at hr
    rw [List.mem_append, List.mem_filter, List.mem_flatMap] at hr
    rcases hr with ⟨hr_in, hr_zero⟩ | ⟨p, hp_mem, hr_map⟩
    · have hb : r.inputCoeff = 0 := of_decide_eq_true hr_zero
      have hru := hu r hr_in
      dsimp [LinIneq1.Holds] at hru ⊢
      rw [hb, zero_mul, add_zero] at hru ⊢
      exact hru
    · rw [List.mem_filter] at hp_mem
      rw [List.mem_map] at hr_map
      rcases hr_map with ⟨q, hq_mem, rfl⟩
      rw [List.mem_filter] at hq_mem
      exact combinePosNeg_holds_of_exists (of_decide_eq_true hp_mem.2)
        (of_decide_eq_true hq_mem.2) (hu p hp_mem.1) (hu q hq_mem.1)
  · intro hfm
    let pos := ineqs.filter fun q ↦ decide (0 < q.inputCoeff)
    let neg := ineqs.filter fun q ↦ decide (q.inputCoeff < 0)
    have hzero_holds : ∀ r ∈ ineqs, r.inputCoeff = 0 → ∀ u : ℝ, r.Holds x u := by
      intro r hr hb u
      have hmem : r ∈ fmElimOne ineqs := by
        dsimp [fmElimOne]
        rw [List.mem_append, List.mem_filter]
        exact Or.inl ⟨hr, decide_eq_true hb⟩
      have h0 := hfm r hmem
      dsimp [LinIneq1.Holds] at h0 ⊢
      rw [hb, zero_mul, add_zero] at h0 ⊢
      exact h0
    let ubOf (p : LinIneq1 n) : ℝ := (p.rhs - p.stateCoeff ⬝ᵥ x) / p.inputCoeff
    let lbOf (q : LinIneq1 n) : ℝ := (q.rhs - q.stateCoeff ⬝ᵥ x) / q.inputCoeff
    have hpair_le : ∀ p ∈ pos, ∀ q ∈ neg,
        lbOf q ≤ ubOf p ∧ ((p.isStrict || q.isStrict) = true → lbOf q < ubOf p) := by
      intro p hp q hq
      have hp' := List.mem_filter.mp hp
      have hq' := List.mem_filter.mp hq
      have hp_pos : 0 < p.inputCoeff := of_decide_eq_true hp'.2
      have hq_neg : q.inputCoeff < 0 := of_decide_eq_true hq'.2
      have hneg_pos : 0 < -q.inputCoeff := neg_pos.mpr hq_neg
      have hcomb_mem : LinIneq1.combinePosNeg p q ∈ fmElimOne ineqs := by
        dsimp [fmElimOne]
        rw [List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
      have hcomb := hfm _ hcomb_mem
      dsimp [LinIneq1.Holds, LinIneq1.combinePosNeg] at hcomb
      rw [zero_mul, add_zero, combinePosNeg_dot] at hcomb
      have hdiff : ubOf p - lbOf q =
          ((-q.inputCoeff) * p.rhs + p.inputCoeff * q.rhs -
            ((-q.inputCoeff) * (p.stateCoeff ⬝ᵥ x) + p.inputCoeff * (q.stateCoeff ⬝ᵥ x))) /
            (p.inputCoeff * (-q.inputCoeff)) := by
        dsimp [ubOf, lbOf]
        have hq0 : q.inputCoeff ≠ 0 := hq_neg.ne
        have hp0 : p.inputCoeff ≠ 0 := hp_pos.ne'
        field_simp
        ring
      have hdenom_pos : 0 < p.inputCoeff * (-q.inputCoeff) := mul_pos hp_pos hneg_pos
      cases hs : p.isStrict || q.isStrict
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hcomb
        have hle : lbOf q ≤ ubOf p := by
          rw [← sub_nonneg, hdiff]
          exact div_nonneg (sub_nonneg.mpr hcomb) hdenom_pos.le
        exact ⟨hle, fun h ↦ by simp at h⟩
      · simp only [hs, ↓reduceIte] at hcomb
        have hlt : lbOf q < ubOf p := by
          rw [← sub_pos, hdiff]
          exact div_pos (sub_pos.mpr hcomb) hdenom_pos
        exact ⟨hlt.le, fun _ ↦ hlt⟩
    generalize hpos_case : pos = posL
    generalize hneg_case : neg = negL
    rcases posL with _ | ⟨p₀, tpos⟩
    · rcases negL with _ | ⟨q₀, tneg⟩
      · refine ⟨0, fun r hr ↦ ?_⟩
        rcases lt_trichotomy r.inputCoeff 0 with hlt | heq | hgt
        · have : r ∈ neg := List.mem_filter.mpr ⟨hr, decide_eq_true hlt⟩
          rw [hneg_case] at this
          cases this
        · exact hzero_holds r hr heq 0
        · have : r ∈ pos := List.mem_filter.mpr ⟨hr, decide_eq_true hgt⟩
          rw [hpos_case] at this
          cases this
      · let L : ℝ := tneg.foldr (fun q acc ↦ max (lbOf q) acc) (lbOf q₀)
        have hL_ge : ∀ q ∈ neg, lbOf q ≤ L := by
          intro q hq
          rw [hneg_case] at hq
          rcases List.mem_cons.mp hq with rfl | ht
          · exact le_foldr_max lbOf tneg (lbOf q)
          · exact foldr_max_le lbOf tneg (lbOf q₀) ht
        refine ⟨L + 1, fun r hr ↦ ?_⟩
        rcases lt_trichotomy r.inputCoeff 0 with hlt | heq | hgt
        · have hr_neg : r ∈ neg := List.mem_filter.mpr ⟨hr, decide_eq_true hlt⟩
          have hrl : lbOf r < L + 1 := by linarith [hL_ge r hr_neg]
          dsimp [lbOf] at hrl
          have hneg_pos : 0 < -r.inputCoeff := neg_pos.mpr hlt
          have h1 : (r.stateCoeff ⬝ᵥ x - r.rhs) / (-r.inputCoeff) < L + 1 := by
            convert hrl using 1
            have : r.inputCoeff ≠ 0 := hlt.ne
            field_simp
            ring
          have h2 : r.stateCoeff ⬝ᵥ x + r.inputCoeff * (L + 1) < r.rhs := by
            have := (div_lt_iff₀ hneg_pos).mp h1
            linarith
          dsimp [LinIneq1.Holds]
          split_ifs <;> linarith
        · exact hzero_holds r hr heq (L + 1)
        · have : r ∈ pos := List.mem_filter.mpr ⟨hr, decide_eq_true hgt⟩
          rw [hpos_case] at this
          cases this
    · rcases negL with _ | ⟨q₀, tneg⟩
      · let U : ℝ := tpos.foldr (fun p acc ↦ min (ubOf p) acc) (ubOf p₀)
        have hU_le : ∀ p ∈ pos, U ≤ ubOf p := by
          intro p hp
          rw [hpos_case] at hp
          rcases List.mem_cons.mp hp with rfl | ht
          · exact foldr_min_le_self ubOf tpos (ubOf p)
          · exact foldr_min_le ubOf tpos (ubOf p₀) ht
        refine ⟨U - 1, fun r hr ↦ ?_⟩
        rcases lt_trichotomy r.inputCoeff 0 with hlt | heq | hgt
        · have : r ∈ neg := List.mem_filter.mpr ⟨hr, decide_eq_true hlt⟩
          rw [hneg_case] at this
          cases this
        · exact hzero_holds r hr heq (U - 1)
        · have hr_pos : r ∈ pos := List.mem_filter.mpr ⟨hr, decide_eq_true hgt⟩
          have hru : U - 1 < ubOf r := by linarith [hU_le r hr_pos]
          dsimp [ubOf] at hru
          have h2 : r.stateCoeff ⬝ᵥ x + r.inputCoeff * (U - 1) < r.rhs := by
            have := (lt_div_iff₀ hgt).mp hru
            linarith
          dsimp [LinIneq1.Holds]
          split_ifs <;> linarith
      · let L : ℝ := tneg.foldr (fun q acc ↦ max (lbOf q) acc) (lbOf q₀)
        let U : ℝ := tpos.foldr (fun p acc ↦ min (ubOf p) acc) (ubOf p₀)
        have hL_ge : ∀ q ∈ neg, lbOf q ≤ L := by
          intro q hq
          rw [hneg_case] at hq
          rcases List.mem_cons.mp hq with rfl | ht
          · exact le_foldr_max lbOf tneg (lbOf q)
          · exact foldr_max_le lbOf tneg (lbOf q₀) ht
        have hU_le : ∀ p ∈ pos, U ≤ ubOf p := by
          intro p hp
          rw [hpos_case] at hp
          rcases List.mem_cons.mp hp with rfl | ht
          · exact foldr_min_le_self ubOf tpos (ubOf p)
          · exact foldr_min_le ubOf tpos (ubOf p₀) ht
        obtain ⟨qStar, hqStar_mem, hL_eq⟩ := exists_mem_foldr_max_self lbOf q₀ tneg
        obtain ⟨pStar, hpStar_mem, hU_eq⟩ := exists_mem_foldr_min_self ubOf p₀ tpos
        rw [← hneg_case] at hqStar_mem
        rw [← hpos_case] at hpStar_mem
        have hLU : L ≤ U := by
          dsimp [L, U]
          rw [hL_eq, hU_eq]
          exact (hpair_le pStar hpStar_mem qStar hqStar_mem).1
        let u := (L + U) / 2
        refine ⟨u, fun r hr ↦ ?_⟩
        rcases lt_trichotomy r.inputCoeff 0 with hlt | heq | hgt
        · have hr_neg : r ∈ neg := List.mem_filter.mpr ⟨hr, decide_eq_true hlt⟩
          have hneg_pos : 0 < -r.inputCoeff := neg_pos.mpr hlt
          have hrl : lbOf r ≤ u := by
            have hle := hL_ge r hr_neg
            dsimp [u]
            linarith
          dsimp [LinIneq1.Holds]
          split_ifs with hstr
          · have hlt_rU : lbOf r < U := by
              dsimp [U]
              rw [hU_eq]
              exact (hpair_le pStar hpStar_mem r hr_neg).2 (by simp [hstr])
            have hrl_str : lbOf r < u := by
              have hle := hL_ge r hr_neg
              dsimp [u]
              linarith
            dsimp [lbOf] at hrl_str
            have h1 : (r.stateCoeff ⬝ᵥ x - r.rhs) / (-r.inputCoeff) < u := by
              convert hrl_str using 1
              have : r.inputCoeff ≠ 0 := hlt.ne
              field_simp
              ring
            have h2 := (div_lt_iff₀ hneg_pos).mp h1
            linarith
          · dsimp [lbOf] at hrl
            have h1 : (r.stateCoeff ⬝ᵥ x - r.rhs) / (-r.inputCoeff) ≤ u := by
              convert hrl using 1
              have : r.inputCoeff ≠ 0 := hlt.ne
              field_simp
              ring
            have h2 := (div_le_iff₀ hneg_pos).mp h1
            linarith
        · exact hzero_holds r hr heq u
        · have hr_pos : r ∈ pos := List.mem_filter.mpr ⟨hr, decide_eq_true hgt⟩
          have hru : u ≤ ubOf r := by
            have hle := hU_le r hr_pos
            dsimp [u]
            linarith
          dsimp [LinIneq1.Holds]
          split_ifs with hstr
          · have hlt_Lr : L < ubOf r := by
              dsimp [L]
              rw [hL_eq]
              exact (hpair_le r hr_pos qStar hqStar_mem).2 (by simp [hstr])
            have hru_str : u < ubOf r := by
              have hle := hU_le r hr_pos
              dsimp [u]
              linarith
            dsimp [ubOf] at hru_str
            have h2 := (lt_div_iff₀ hgt).mp hru_str
            linarith
          · dsimp [ubOf] at hru
            have h2 := (le_div_iff₀ hgt).mp hru
            linarith

/-- Coordinate projection of a mixed polyhedron in `Fin (n + m) → ℝ` onto `Fin n → ℝ` is a
mixed polyhedron. -/
theorem isMixedPolyhedron_proj_fst {n m : ℕ} {P : Set (Fin (n + m) → ℝ)}
    (hP : IsMixedPolyhedron P) :
    IsMixedPolyhedron {x : Fin n → ℝ | ∃ u : Fin m → ℝ, stackStateInput x u ∈ P} := by
  induction m with
  | zero =>
    have heq : {x : Fin n → ℝ | ∃ u : Fin 0 → ℝ, stackStateInput x u ∈ P} =
        {x : Fin n → ℝ | (1 : Matrix (Fin (n + 0)) (Fin n) ℝ) *ᵥ x + 0 ∈ P} := by
      ext x
      simp only [mem_ofPred_eq, one_mulVec, add_zero]
      constructor
      · rintro ⟨u, hu⟩
        have hxu : stackStateInput x u = x := by
          ext i
          refine Fin.addCases (m := n) (n := 0) (fun j ↦ ?_) (fun j ↦ Fin.elim0 j) i
          exact stackStateInput_castAdd x u j
        rwa [hxu] at hu
      · intro hx
        refine ⟨Fin.elim0, ?_⟩
        have hxu : stackStateInput x (Fin.elim0 : Fin 0 → ℝ) = x := by
          ext i
          refine Fin.addCases (m := n) (n := 0) (fun j ↦ ?_) (fun j ↦ Fin.elim0 j) i
          exact stackStateInput_castAdd x Fin.elim0 j
        rwa [hxu]
    rw [heq]
    exact isMixedPolyhedron_preimage_affine hP 1 0
  | succ m ih =>
    obtain ⟨k₁, k₂, D, d, D', d', rfl⟩ := isMixedPolyhedron_iff.mp hP
    let toIneqLe (r : Fin k₁) : LinIneq1 (n + m) :=
      { stateCoeff := fun i ↦ D r (Fin.castSucc i)
        inputCoeff := D r (Fin.last (n + m))
        rhs := d r
        isStrict := false }
    let toIneqLt (r : Fin k₂) : LinIneq1 (n + m) :=
      { stateCoeff := fun i ↦ D' r (Fin.castSucc i)
        inputCoeff := D' r (Fin.last (n + m))
        rhs := d' r
        isStrict := true }
    let ineqs : List (LinIneq1 (n + m)) :=
      (List.ofFn toIneqLe) ++ (List.ofFn toIneqLt)
    let elim := fmElimOne ineqs
    let leList := elim.filter fun q ↦ !q.isStrict
    let ltList := elim.filter fun q ↦ q.isStrict
    let P' : Set (Fin (n + m) → ℝ) :=
      {z : Fin (n + m) → ℝ |
        (∀ i : Fin leList.length,
          ((Matrix.of fun r : Fin leList.length ↦ leList[r.1].stateCoeff) *ᵥ z) i ≤
            leList[i.1].rhs) ∧
        (∀ j : Fin ltList.length,
          ((Matrix.of fun r : Fin ltList.length ↦ ltList[r.1].stateCoeff) *ᵥ z) j <
            ltList[j.1].rhs)}
    have hP'_poly : IsMixedPolyhedron P' :=
      isMixedPolyhedron_of_finite _ _ _ _
    have hset_eq : {x : Fin n → ℝ | ∃ u : Fin (m + 1) → ℝ,
        stackStateInput x u ∈
          {y : Fin (n + (m + 1)) → ℝ | (∀ r, (D *ᵥ y) r ≤ d r) ∧ (∀ r, (D' *ᵥ y) r < d' r)}} =
        {x : Fin n → ℝ | ∃ u : Fin m → ℝ, stackStateInput x u ∈ P'} := by
      ext x
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨u, huLe, huLt⟩
        let uInit : Fin m → ℝ := fun j ↦ u (Fin.castSucc j)
        let uLast : ℝ := u (Fin.last m)
        refine ⟨uInit, ?_⟩
        have hholds : HoldsAll ineqs (stackStateInput x uInit) uLast := by
          intro q hq
          dsimp [ineqs] at hq
          rw [List.mem_append, List.mem_ofFn, List.mem_ofFn] at hq
          have hstack : ∀ i : Fin (n + m),
              stackStateInput x uInit i = stackStateInput x u (Fin.castSucc i) := by
            intro i
            refine Fin.addCases (m := n) (n := m) (fun a ↦ ?_) (fun b ↦ ?_) i
            · rw [Fin.castSucc_castAdd, stackStateInput_castAdd, stackStateInput_castAdd]
            · rw [Fin.castSucc_natAdd, stackStateInput_natAdd, stackStateInput_natAdd]
          have hlast_eq : uLast = stackStateInput x u (Fin.last (n + m)) := by
            have hfl : Fin.last (n + m) = Fin.natAdd n (Fin.last m) := by
              ext
              simp
            rw [hfl, stackStateInput_natAdd]
          rcases hq with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · dsimp [LinIneq1.Holds, toIneqLe]
            convert huLe r using 1
            simp only [dotProduct, mulVec, hstack, hlast_eq]
            exact (Fin.sum_univ_castSucc (n := n + m)
              (fun i : Fin ((n + m) + 1) ↦ D r i * stackStateInput x u i)).symm
          · dsimp [LinIneq1.Holds, toIneqLt]
            convert huLt r using 1
            simp only [dotProduct, mulVec, hstack, hlast_eq]
            exact (Fin.sum_univ_castSucc (n := n + m)
              (fun i : Fin ((n + m) + 1) ↦ D' r i * stackStateInput x u i)).symm
        have hfm := (exists_real_satisfies_iff_fmElimOne ineqs (stackStateInput x uInit)).mp
          ⟨uLast, hholds⟩
        refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
        · have hmem := List.getElem_mem idx.2
          have hmem' := List.mem_filter.mp hmem
          have hq := hfm leList[idx.1] hmem'.1
          dsimp [LinIneq1.Holds] at hq
          have hstr : leList[idx.1].isStrict = false := by simpa using hmem'.2
          simp only [hstr, Bool.false_eq_true, ↓reduceIte] at hq
          simpa [mulVec, dotProduct] using hq
        · have hmem := List.getElem_mem idx.2
          have hmem' := List.mem_filter.mp hmem
          have hq := hfm ltList[idx.1] hmem'.1
          dsimp [LinIneq1.Holds] at hq
          have hstr : ltList[idx.1].isStrict = true := hmem'.2
          simp only [hstr, ↓reduceIte] at hq
          simpa [mulVec, dotProduct] using hq
      · rintro ⟨uInit, hLe, hLt⟩
        have hfm : HoldsAll elim (stackStateInput x uInit) 0 := by
          intro q hq
          dsimp [LinIneq1.Holds]
          simp only [mul_zero, add_zero]
          cases hstr : q.isStrict
          · have hmem : q ∈ leList := List.mem_filter.mpr ⟨hq, by simp [hstr]⟩
            obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp hmem
            have hi := hLe ⟨idx, hlt_len⟩
            simp only [mulVec, dotProduct, Matrix.of_apply, hidx] at hi
            exact hi
          · have hmem : q ∈ ltList := List.mem_filter.mpr ⟨hq, hstr⟩
            obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp hmem
            have hi := hLt ⟨idx, hlt_len⟩
            simp only [mulVec, dotProduct, Matrix.of_apply, hidx] at hi
            exact hi
        obtain ⟨uLast, hholds⟩ :=
          (exists_real_satisfies_iff_fmElimOne ineqs (stackStateInput x uInit)).mpr hfm
        let u : Fin (m + 1) → ℝ := Fin.snoc uInit uLast
        have hstack : ∀ i : Fin (n + m),
            stackStateInput x uInit i = stackStateInput x u (Fin.castSucc i) := by
          intro i
          refine Fin.addCases (m := n) (n := m) (fun a ↦ ?_) (fun b ↦ ?_) i
          · rw [Fin.castSucc_castAdd, stackStateInput_castAdd, stackStateInput_castAdd]
          · rw [Fin.castSucc_natAdd, stackStateInput_natAdd, stackStateInput_natAdd]
            simp [u]
        have hlast_eq : uLast = stackStateInput x u (Fin.last (n + m)) := by
          have hfl : Fin.last (n + m) = Fin.natAdd n (Fin.last m) := by
            ext
            simp
          rw [hfl, stackStateInput_natAdd]
          simp [u]
        refine ⟨u, fun r ↦ ?_, fun r ↦ ?_⟩
        · have hq := hholds (toIneqLe r)
            (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨r, rfl⟩)))
          dsimp [LinIneq1.Holds, toIneqLe] at hq
          convert hq using 1
          simp only [dotProduct, mulVec, hstack, hlast_eq]
          exact Fin.sum_univ_castSucc (n := n + m)
            (fun i : Fin ((n + m) + 1) ↦ D r i * stackStateInput x u i)
        · have hq := hholds (toIneqLt r)
            (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨r, rfl⟩)))
          dsimp [LinIneq1.Holds, toIneqLt] at hq
          convert hq using 1
          simp only [dotProduct, mulVec, hstack, hlast_eq]
          exact Fin.sum_univ_castSucc (n := n + m)
            (fun i : Fin ((n + m) + 1) ↦ D' r i * stackStateInput x u i)
    rw [hset_eq]
    exact ih hP'_poly

/-! ### Finite Pointwise Minima of PWA Functions -/

/-- Lexicographic argmin cell for a finite family of functions `f : Fin K → (Fin n → ℝ) → ℝ`:
`x` belongs to cell `k` iff `f k x < f j x` for all `j < k` and `f k x ≤ f j x` for all `j ≥ k`. -/
def lexArgminCell {n K : ℕ} (f : Fin K → (Fin n → ℝ) → ℝ) (k : Fin K) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ j : Fin K, j < k → f k x < f j x) ∧ (∀ j : Fin K, k ≤ j → f k x ≤ f j x)}

theorem lexArgminCell_disjoint {n K : ℕ} (f : Fin K → (Fin n → ℝ) → ℝ)
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) :
    Disjoint (lexArgminCell f k₁) (lexArgminCell f k₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have h1 := hx₁.2 k₂ hlt.le
    have h2 := hx₂.1 k₁ hlt
    linarith
  · exact hne heq
  · have h1 := hx₁.1 k₂ hgt
    have h2 := hx₂.2 k₁ hgt.le
    linarith

theorem lexArgminCell_covers {n K : ℕ} (hK : 0 < K) (f : Fin K → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    ∃ k : Fin K, x ∈ lexArgminCell f k ∧ ∀ j : Fin K, f k x ≤ f j x := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let m := Finset.inf' Finset.univ hne (fun j ↦ f j x)
  let S : Finset (Fin K) := Finset.univ.filter fun j ↦ f j x = m
  have hS : S.Nonempty := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ f j x)
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀.symm⟩⟩
  let k := S.min' hS
  have hk_mem : k ∈ S := Finset.min'_mem S hS
  have hk_eq : f k x = m := (Finset.mem_filter.mp hk_mem).2
  have hk_le_all : ∀ j : Fin K, f k x ≤ f j x := by
    intro j
    rw [hk_eq]
    exact Finset.inf'_le (fun i ↦ f i x) (Finset.mem_univ j)
  refine ⟨k, ⟨fun j hjlt ↦ ?_, fun j _ ↦ hk_le_all j⟩, hk_le_all⟩
  by_contra hnot
  push Not at hnot
  have hj_eq : f j x = m := le_antisymm (le_trans hnot (hk_eq.le)) (hk_eq ▸ hk_le_all j)
  have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq⟩
  exact absurd (Finset.min'_le S j hj_mem) (not_le.mpr hjlt)

/-- Pointwise finite minimum of scalar PWA functions on a polyhedral set `S` is PWA on `S`. -/
theorem isPiecewiseAffineOn_finsetInf {n K : ℕ} (hK : 0 < K)
    {f : Fin K → (Fin n → ℝ) → (Fin 1 → ℝ)} {S : Set (Fin n → ℝ)}
    (hf : ∀ k : Fin K, IsPiecewiseAffineOn (f k) S) :
    IsPiecewiseAffineOn
      (fun x ↦ ![Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ f k x 0)]) S := by
  have hex : ∀ k : Fin K, ∃ (Nk : ℕ) (Pk : Fin Nk → Set (Fin n → ℝ))
      (Ek : Fin Nk → Matrix (Fin 1) (Fin n) ℝ) (dk : Fin Nk → (Fin 1 → ℝ)),
      IsPolyhedralPartition Pk S ∧ ∀ i, ∀ x ∈ Pk i, f k x = Ek i *ᵥ x + dk i :=
    fun k ↦ isPiecewiseAffineOn_iff.mp (hf k)
  choose N P E d hpart heq using hex
  let β := ∀ j : Fin K, Fin (N j)
  let rcell (k : Fin K) (b : β) : Set (Fin n → ℝ) :=
    (⋂ j : Fin K, P j (b j)) ∩ {x : Fin n → ℝ |
      (∀ j : Fin K, j < k → (E k (b k) *ᵥ x + d k (b k)) 0 < (E j (b j) *ᵥ x + d j (b j)) 0) ∧
      (∀ j : Fin K, k ≤ j → (E k (b k) *ᵥ x + d k (b k)) 0 ≤ (E j (b j) *ᵥ x + d j (b j)) 0)}
  let idx := {p : Fin K × β // (rcell p.1 p.2).Nonempty}
  have hfin : Finite idx := Subtype.finite
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin idx
  have hMpos : 0 < M := by
    have hp0 := isPolyhedralPartition_iff.mp (hpart ⟨0, hK⟩)
    obtain ⟨x₀, hx₀⟩ := hp0.2.2.1 ⟨0, hp0.1⟩
    have hx₀S : x₀ ∈ S := by
      rw [hp0.2.2.2.2]
      exact mem_iUnion.mpr ⟨⟨0, hp0.1⟩, hx₀⟩
    have hb_ex : ∀ j : Fin K, ∃ i : Fin (N j), x₀ ∈ P j i := by
      intro j
      have hxS' := hx₀S
      rw [(isPolyhedralPartition_iff.mp (hpart j)).2.2.2.2] at hxS'
      exact mem_iUnion.mp hxS'
    choose b hb using hb_ex
    obtain ⟨k₀, hk₀_cell, _⟩ := lexArgminCell_covers hK (fun j x ↦ f j x 0) x₀
    have hne : (rcell k₀ b).Nonempty := by
      refine ⟨x₀, mem_iInter.mpr hb, ?_⟩
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hk_eq := congr_fun (heq k₀ (b k₀) x₀ (hb k₀)) 0
        have hj_eq := congr_fun (heq j (b j) x₀ (hb j)) 0
        rw [← hk_eq, ← hj_eq]
        exact hk₀_cell.1 j hj
      · have hk_eq := congr_fun (heq k₀ (b k₀) x₀ (hb k₀)) 0
        have hj_eq := congr_fun (heq j (b j) x₀ (hb j)) 0
        rw [← hk_eq, ← hj_eq]
        exact hk₀_cell.2 j hj
    exact Fin.pos (e ⟨(k₀, b), hne⟩)
  refine isPiecewiseAffineOn_iff.mpr ⟨M, fun m ↦ rcell (e.symm m).1.1 (e.symm m).1.2,
    fun m ↦ E (e.symm m).1.1 ((e.symm m).1.2 (e.symm m).1.1),
    fun m ↦ d (e.symm m).1.1 ((e.symm m).1.2 (e.symm m).1.1), ?_, ?_⟩
  · refine isPolyhedralPartition_iff.mpr ⟨hMpos, fun m ↦ ?_, fun m ↦ (e.symm m).2,
      fun m₁ m₂ hm ↦ ?_, ?_⟩
    · let k := (e.symm m).1.1
      let b := (e.symm m).1.2
      have hinter_poly : IsMixedPolyhedron (⋂ j : Fin K, P j (b j)) := by
        have haux : ∀ s : Finset (Fin K), IsMixedPolyhedron (⋂ j ∈ s, P j (b j)) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simpa using isMixedPolyhedron_univ n
          | @insert a s' _ ih =>
            rw [Finset.set_biInter_insert]
            exact isMixedPolyhedron_inter ((isPolyhedralPartition_iff.mp (hpart a)).2.1 (b a)) ih
        have huniv :
            (⋂ j : Fin K, P j (b j)) = ⋂ j ∈ (Finset.univ : Finset (Fin K)), P j (b j) := by
          ext x
          simp
        rw [huniv]
        exact haux Finset.univ
      let Dle : Matrix {j : Fin K // k ≤ j} (Fin n) ℝ :=
        Matrix.of fun j c ↦ E k (b k) 0 c - E j.1 (b j.1) 0 c
      let dle : {j : Fin K // k ≤ j} → ℝ := fun j ↦ d j.1 (b j.1) 0 - d k (b k) 0
      let Dlt : Matrix {j : Fin K // j < k} (Fin n) ℝ :=
        Matrix.of fun j c ↦ E k (b k) 0 c - E j.1 (b j.1) 0 c
      let dlt : {j : Fin K // j < k} → ℝ := fun j ↦ d j.1 (b j.1) 0 - d k (b k) 0
      have hcond_poly : IsMixedPolyhedron {x : Fin n → ℝ |
          (∀ j : Fin K, j < k → (E k (b k) *ᵥ x + d k (b k)) 0 < (E j (b j) *ᵥ x + d j (b j)) 0) ∧
          (∀ j : Fin K, k ≤ j →
            (E k (b k) *ᵥ x + d k (b k)) 0 ≤ (E j (b j) *ᵥ x + d j (b j)) 0)} := by
        have heq_set : {x : Fin n → ℝ |
            (∀ j : Fin K, j < k →
              (E k (b k) *ᵥ x + d k (b k)) 0 < (E j (b j) *ᵥ x + d j (b j)) 0) ∧
            (∀ j : Fin K, k ≤ j →
              (E k (b k) *ᵥ x + d k (b k)) 0 ≤ (E j (b j) *ᵥ x + d j (b j)) 0)} =
            {x : Fin n → ℝ | (∀ j, (Dle *ᵥ x) j ≤ dle j) ∧ (∀ j, (Dlt *ᵥ x) j < dlt j)} := by
          ext x
          simp only [mem_ofPred_eq, Dle, dle, Dlt, dlt, mulVec, dotProduct, Matrix.of_apply,
            Pi.add_apply, sub_mul, Finset.sum_sub_distrib]
          constructor
          · rintro ⟨hlt, hle⟩
            exact ⟨fun j ↦ by linarith [hle j.1 j.2], fun j ↦ by linarith [hlt j.1 j.2]⟩
          · rintro ⟨hle, hlt⟩
            exact ⟨fun j hj ↦ by linarith [hlt ⟨j, hj⟩], fun j hj ↦ by linarith [hle ⟨j, hj⟩]⟩
        rw [heq_set]
        exact isMixedPolyhedron_of_finite Dle dle Dlt dlt
      exact isMixedPolyhedron_inter hinter_poly hcond_poly
    · rw [disjoint_left]
      intro x hx₁ hx₂
      have hne : e.symm m₁ ≠ e.symm m₂ := fun h ↦ hm (e.symm.injective h)
      have hp : (e.symm m₁).1 ≠ (e.symm m₂).1 := fun h ↦ hne (Subtype.ext h)
      let k₁ := (e.symm m₁).1.1
      let b₁ := (e.symm m₁).1.2
      let k₂ := (e.symm m₂).1.1
      let b₂ := (e.symm m₂).1.2
      by_cases hb : b₁ = b₂
      · have hk : k₁ ≠ k₂ := fun h ↦ hp (Prod.ext h hb)
        have hx1' : x ∈ lexArgminCell (fun j y ↦ f j y 0) k₁ := by
          refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · have h1 := hx₁.2.1 j hj
            rw [← congr_fun (heq k₁ (b₁ k₁) x (mem_iInter.mp hx₁.1 k₁)) 0,
              ← congr_fun (heq j (b₁ j) x (mem_iInter.mp hx₁.1 j)) 0] at h1
            exact h1
          · have h1 := hx₁.2.2 j hj
            rw [← congr_fun (heq k₁ (b₁ k₁) x (mem_iInter.mp hx₁.1 k₁)) 0,
              ← congr_fun (heq j (b₁ j) x (mem_iInter.mp hx₁.1 j)) 0] at h1
            exact h1
        have hx2' : x ∈ lexArgminCell (fun j y ↦ f j y 0) k₂ := by
          refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · have h2 := hx₂.2.1 j hj
            rw [← congr_fun (heq k₂ (b₂ k₂) x (mem_iInter.mp hx₂.1 k₂)) 0,
              ← congr_fun (heq j (b₂ j) x (mem_iInter.mp hx₂.1 j)) 0] at h2
            exact h2
          · have h2 := hx₂.2.2 j hj
            rw [← congr_fun (heq k₂ (b₂ k₂) x (mem_iInter.mp hx₂.1 k₂)) 0,
              ← congr_fun (heq j (b₂ j) x (mem_iInter.mp hx₂.1 j)) 0] at h2
            exact h2
        exact disjoint_left.mp (lexArgminCell_disjoint _ hk) hx1' hx2'
      · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb
        exact disjoint_left.mp ((isPolyhedralPartition_iff.mp (hpart j₀)).2.2.2.1 _ _ hj₀)
          (mem_iInter.mp hx₁.1 j₀) (mem_iInter.mp hx₂.1 j₀)
    · ext x
      simp only [mem_iUnion]
      constructor
      · intro hxS
        have hb_ex : ∀ j : Fin K, ∃ i : Fin (N j), x ∈ P j i := by
          intro j
          have hxS' := hxS
          rw [(isPolyhedralPartition_iff.mp (hpart j)).2.2.2.2] at hxS'
          exact mem_iUnion.mp hxS'
        choose b hb using hb_ex
        obtain ⟨k₀, hk₀_cell, _⟩ := lexArgminCell_covers hK (fun j y ↦ f j y 0) x
        have hx_rcell : x ∈ rcell k₀ b := by
          refine ⟨mem_iInter.mpr hb, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · rw [← congr_fun (heq k₀ (b k₀) x (hb k₀)) 0, ← congr_fun (heq j (b j) x (hb j)) 0]
            exact hk₀_cell.1 j hj
          · rw [← congr_fun (heq k₀ (b k₀) x (hb k₀)) 0, ← congr_fun (heq j (b j) x (hb j)) 0]
            exact hk₀_cell.2 j hj
        refine ⟨e ⟨(k₀, b), ⟨x, hx_rcell⟩⟩, ?_⟩
        simpa using hx_rcell
      · rintro ⟨m, hxm⟩
        rw [(isPolyhedralPartition_iff.mp (hpart (e.symm m).1.1)).2.2.2.2]
        exact mem_iUnion.mpr ⟨_, mem_iInter.mp hxm.1 _⟩
  · intro m x hxm
    ext r
    fin_cases r
    have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0]
    simp only [Matrix.cons_val_fin_one]
    have hfk : f (e.symm m).1.1 x 0 =
        (E (e.symm m).1.1 ((e.symm m).1.2 (e.symm m).1.1) *ᵥ x +
          d (e.symm m).1.1 ((e.symm m).1.2 (e.symm m).1.1)) 0 :=
      congr_fun (heq (e.symm m).1.1 ((e.symm m).1.2 (e.symm m).1.1) x (mem_iInter.mp hxm.1 _)) 0
    rw [← hfk]
    apply le_antisymm
    · exact Finset.inf'_le (fun j ↦ f j x 0) (Finset.mem_univ _)
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [hfk, congr_fun (heq j ((e.symm m).1.2 j) x (mem_iInter.mp hxm.1 j)) 0]
      rcases lt_or_ge j (e.symm m).1.1 with hlt | hle
      · exact (hxm.2.1 j hlt).le
      · exact hxm.2.2 j hle

/-! ### Parametric Linear Programs over Mixed Polyhedra -/

/-- Negating a scalar PWA function on `S` preserves piecewise-affinity on `S`. -/
theorem isPiecewiseAffineOn_neg_scalar {n : ℕ} {f : (Fin n → ℝ) → (Fin 1 → ℝ)}
    {S : Set (Fin n → ℝ)} (hf : IsPiecewiseAffineOn f S) :
    IsPiecewiseAffineOn (fun x ↦ ![-f x 0]) S := by
  obtain ⟨N, P, E, d, hpart, heq⟩ := isPiecewiseAffineOn_iff.mp hf
  refine isPiecewiseAffineOn_iff.mpr ⟨N, P, fun i ↦ -E i, fun i ↦ -d i, hpart, ?_⟩
  intro i x hx
  ext r
  fin_cases r
  have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
  rw [h0]
  have hfx := congr_fun (heq i x hx) 0
  simp only [Matrix.cons_val_fin_one, hfx, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply]
  ring

/-- Parametric linear program value function over a mixed polyhedron `P` (`[Borrelli et al.,
Automatica 2005, Theorem 3]`, `[Borrelli et al., Predictive Control for Linear and Hybrid Systems
2017, Section 9.2]`): if `P ⊆ ℝ^n × ℝ^m` is a mixed polyhedron, `S ⊆ ℝ^n` is a nonempty polyhedral
set, and for every `x ∈ S` the infimum `V(x) = inf {cx ⬝ᵥ x + cu ⬝ᵥ u | (x, u) ∈ P}` is attained
at some feasible `u⋆`, then `x ↦ ![V(x)]` is piecewise affine on `S`. -/
theorem parametricLp_isPiecewiseAffineOn {n m : ℕ}
    {P : Set (Fin (n + m) → ℝ)} (hP : IsMixedPolyhedron P)
    {S : Set (Fin n → ℝ)} (hS : IsPolyhedralSet S) (hSne : S.Nonempty)
    (cx : Fin n → ℝ) (cu : Fin m → ℝ)
    (V : (Fin n → ℝ) → ℝ)
    (hV_att : ∀ x ∈ S, ∃ u : Fin m → ℝ,
      stackStateInput x u ∈ P ∧ V x = cx ⬝ᵥ x + cu ⬝ᵥ u)
    (hV_le : ∀ x ∈ S, ∀ u : Fin m → ℝ,
      stackStateInput x u ∈ P → V x ≤ cx ⬝ᵥ x + cu ⬝ᵥ u) :
    IsPiecewiseAffineOn (fun x ↦ ![V x]) S := by
  let projMat : Matrix (Fin (n + m)) (Fin ((n + 1) + m)) ℝ :=
    Matrix.of fun i j ↦
      Fin.addCases (m := n) (n := m)
        (fun a ↦ if j = Fin.castAdd m a.castSucc then 1 else 0)
        (fun b ↦ if j = Fin.natAdd (n + 1) b then 1 else 0) i
  have hproj_apply : ∀ (x : Fin n → ℝ) (t : ℝ) (u : Fin m → ℝ),
      projMat *ᵥ stackStateInput (Fin.snoc x t) u = stackStateInput x u := by
    intro x t u
    ext i
    simp only [mulVec, dotProduct, projMat, Matrix.of_apply]
    refine Fin.addCases (m := n) (n := m) (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [Fin.addCases_left, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, stackStateInput_castAdd, Fin.snoc_castSucc]
    · simp only [Fin.addCases_right, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, stackStateInput_natAdd]
  let epiRow : Matrix (Fin 1) (Fin ((n + 1) + m)) ℝ :=
    Matrix.of fun _ j ↦
      Fin.addCases (m := n + 1) (n := m)
        (fun xtIdx ↦ Fin.lastCases (-1) (fun a ↦ cx a) xtIdx)
        (fun b ↦ cu b) j
  have hepiRow_apply : ∀ (x : Fin n → ℝ) (t : ℝ) (u : Fin m → ℝ),
      (epiRow *ᵥ stackStateInput (Fin.snoc x t) u) 0 = cx ⬝ᵥ x + cu ⬝ᵥ u - t := by
    intro x t u
    simp only [mulVec, dotProduct, epiRow, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin (n + 1),
        Fin.addCases (m := n + 1) (n := m) (Fin.lastCases (-1) cx) cu (Fin.castAdd m i) *
          stackStateInput (Fin.snoc x t) u (Fin.castAdd m i)) = cx ⬝ᵥ x - t := by
      simp only [Fin.addCases_left, stackStateInput_castAdd, dotProduct]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.lastCases_last, Fin.snoc_last]
      ring
    have h2 : (∑ i : Fin m,
        Fin.addCases (m := n + 1) (n := m) (Fin.lastCases (-1) cx) cu (Fin.natAdd (n + 1) i) *
          stackStateInput (Fin.snoc x t) u (Fin.natAdd (n + 1) i)) = cu ⬝ᵥ u := by
      simp [dotProduct]
    dsimp [dotProduct] at h1 h2
    rw [h1, h2]
    ring
  let zMat0 : Matrix (Fin 0) (Fin ((n + 1) + m)) ℝ := 0
  let zVec0 : Fin 0 → ℝ := 0
  let ELift : Set (Fin ((n + 1) + m) → ℝ) :=
    {z | projMat *ᵥ z + 0 ∈ P} ∩
      {z | (∀ r : Fin 1, (epiRow *ᵥ z) r ≤ (0 : Fin 1 → ℝ) r) ∧
        (∀ r : Fin 0, (zMat0 *ᵥ z) r < zVec0 r)}
  have hELift_poly : IsMixedPolyhedron ELift :=
    isMixedPolyhedron_inter (isMixedPolyhedron_preimage_affine hP projMat 0)
      (isMixedPolyhedron_of_finite epiRow 0 zMat0 zVec0)
  have hEpi_poly : IsMixedPolyhedron
      {xt : Fin (n + 1) → ℝ | ∃ u : Fin m → ℝ, stackStateInput xt u ∈ ELift} :=
    isMixedPolyhedron_proj_fst hELift_poly
  obtain ⟨k₁, k₂, D, d, D', d', hEpi_eq⟩ := isMixedPolyhedron_iff.mp hEpi_poly
  have hepi_iff : ∀ x ∈ S, ∀ t : ℝ,
      ((∀ i : Fin k₁, (D *ᵥ Fin.snoc x t) i ≤ d i) ∧
       (∀ j : Fin k₂, (D' *ᵥ Fin.snoc x t) j < d' j)) ↔ V x ≤ t := by
    intro x hx t
    have hmem_iff : ((∀ i : Fin k₁, (D *ᵥ Fin.snoc x t) i ≤ d i) ∧
        (∀ j : Fin k₂, (D' *ᵥ Fin.snoc x t) j < d' j)) ↔
        ∃ u : Fin m → ℝ, stackStateInput (Fin.snoc x t) u ∈ ELift := by
      have hset := Set.ext_iff.mp hEpi_eq (Fin.snoc x t)
      simpa using hset.symm
    rw [hmem_iff]
    constructor
    · rintro ⟨u, huP, huCost, _⟩
      have huP' : stackStateInput x u ∈ P := by
        simpa [hproj_apply x t u] using huP
      have hle := huCost 0
      rw [hepiRow_apply] at hle
      dsimp [Pi.zero_apply] at hle
      linarith [hV_le x hx u huP']
    · intro hVt
      obtain ⟨uStar, huP, hVu⟩ := hV_att x hx
      refine ⟨uStar, ?_, fun r ↦ ?_, fun r ↦ Fin.elim0 r⟩
      · simpa [hproj_apply x t uStar] using huP
      · fin_cases r
        have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
        rw [h0, hepiRow_apply]
        dsimp [Pi.zero_apply]
        linarith
  have hD_apply : ∀ (r : Fin k₁) (x : Fin n → ℝ) (t : ℝ),
      (D *ᵥ Fin.snoc x t) r =
        (∑ a : Fin n, D r a.castSucc * x a) + D r (Fin.last n) * t := by
    intro r x t
    simp only [mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc]
    simp
  have hD'_apply : ∀ (r : Fin k₂) (x : Fin n → ℝ) (t : ℝ),
      (D' *ᵥ Fin.snoc x t) r =
        (∑ a : Fin n, D' r a.castSucc * x a) + D' r (Fin.last n) * t := by
    intro r x t
    simp only [mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc]
    simp
  obtain ⟨x₀, hx₀⟩ := hSne
  have hx₀_epi := (hepi_iff x₀ hx₀ (V x₀)).mpr le_rfl
  have hD_nonpos : ∀ i : Fin k₁, D i (Fin.last n) ≤ 0 := by
    intro i
    by_contra hpos
    push Not at hpos
    let t := max (V x₀) ((d i - ∑ a : Fin n, D i a.castSucc * x₀ a) / D i (Fin.last n) + 1)
    have h1 := ((hepi_iff x₀ hx₀ t).mpr (le_max_left _ _)).1 i
    rw [hD_apply] at h1
    have hgt : (d i - ∑ a : Fin n, D i a.castSucc * x₀ a) / D i (Fin.last n) < t := by
      have : (d i - ∑ a : Fin n, D i a.castSucc * x₀ a) / D i (Fin.last n) + 1 ≤ t :=
        le_max_right _ _
      linarith
    have hmul := (div_lt_iff₀ hpos).mp hgt
    linarith
  have hD'_nonpos : ∀ j : Fin k₂, D' j (Fin.last n) ≤ 0 := by
    intro j
    by_contra hpos
    push Not at hpos
    let t := max (V x₀) ((d' j - ∑ a : Fin n, D' j a.castSucc * x₀ a) / D' j (Fin.last n) + 1)
    have h1 := ((hepi_iff x₀ hx₀ t).mpr (le_max_left _ _)).2 j
    rw [hD'_apply] at h1
    have hgt : (d' j - ∑ a : Fin n, D' j a.castSucc * x₀ a) / D' j (Fin.last n) < t := by
      have : (d' j - ∑ a : Fin n, D' j a.castSucc * x₀ a) / D' j (Fin.last n) + 1 ≤ t :=
        le_max_right _ _
      linarith
    have hmul := (div_lt_iff₀ hpos).mp hgt
    linarith
  let negLe : Finset (Fin k₁) := Finset.univ.filter fun i ↦ D i (Fin.last n) < 0
  have hnegLe_ne : negLe.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hD_zero : ∀ i : Fin k₁, D i (Fin.last n) = 0 := by
      intro i
      have hnot : ¬ D i (Fin.last n) < 0 := by
        intro hlt
        have : i ∈ negLe := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      linarith [hD_nonpos i]
    let negLt0 : Finset (Fin k₂) := Finset.univ.filter fun j ↦ D' j (Fin.last n) < 0
    let affLt0 (j : Fin k₂) : ℝ :=
      ((∑ a : Fin n, D' j a.castSucc * x₀ a) - d' j) / (-D' j (Fin.last n))
    let t0 := if hltNe : negLt0.Nonempty then
        (Finset.sup' negLt0 hltNe affLt0 + V x₀) / 2
      else V x₀ - 1
    have ht0_lt : t0 < V x₀ := by
      dsimp [t0]
      split_ifs with hltNe
      · have hsup_lt : Finset.sup' negLt0 hltNe affLt0 < V x₀ := by
          rw [Finset.sup'_lt_iff]
          intro j hj
          have hj_pos : 0 < -D' j (Fin.last n) := neg_pos.mpr (Finset.mem_filter.mp hj).2
          rw [div_lt_iff₀ hj_pos]
          have hj0 := hx₀_epi.2 j
          rw [hD'_apply] at hj0
          linarith
        linarith
      · linarith
    have ht0_ge : V x₀ ≤ t0 := by
      refine (hepi_iff x₀ hx₀ t0).mp ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [hD_apply, hD_zero i, zero_mul, add_zero]
        have hi0 := hx₀_epi.1 i
        rw [hD_apply, hD_zero i, zero_mul, add_zero] at hi0
        exact hi0
      · rw [hD'_apply]
        rcases lt_or_eq_of_le (hD'_nonpos j) with hneg | hzero
        · have hj_mem : j ∈ negLt0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
          have hltNe : negLt0.Nonempty := ⟨j, hj_mem⟩
          have h1 : affLt0 j ≤ Finset.sup' negLt0 hltNe affLt0 := Finset.le_sup' affLt0 hj_mem
          have hj0 := hx₀_epi.2 j
          rw [hD'_apply] at hj0
          have hj_pos : 0 < -D' j (Fin.last n) := neg_pos.mpr hneg
          have haff_lt : affLt0 j < V x₀ := by
            rw [div_lt_iff₀ hj_pos]
            linarith
          have hlt_t0 : affLt0 j < t0 := by
            dsimp [t0]
            split_ifs
            linarith
          have hmul := (div_lt_iff₀ hj_pos).mp hlt_t0
          linarith
        · rw [hzero, zero_mul, add_zero]
          have hj0 := hx₀_epi.2 j
          rw [hD'_apply, hzero, zero_mul, add_zero] at hj0
          exact hj0
    linarith
  let slopeLe (i : Fin k₁) (a : Fin n) : ℝ := D i a.castSucc / (-D i (Fin.last n))
  let offLe (i : Fin k₁) : ℝ := -d i / (-D i (Fin.last n))
  let affLe (i : Fin k₁) (x : Fin n → ℝ) : ℝ :=
    ((∑ a : Fin n, D i a.castSucc * x a) - d i) / (-D i (Fin.last n))
  have hV_eq_sup : ∀ x ∈ S, V x = Finset.sup' negLe hnegLe_ne (fun i ↦ affLe i x) := by
    intro x hx
    have hx_epi := (hepi_iff x hx (V x)).mpr le_rfl
    apply le_antisymm
    · by_contra hlt_sup
      push Not at hlt_sup
      let M := Finset.sup' negLe hnegLe_ne (fun i ↦ affLe i x)
      let negLt : Finset (Fin k₂) := Finset.univ.filter fun j ↦ D' j (Fin.last n) < 0
      let affLt (j : Fin k₂) : ℝ :=
        ((∑ a : Fin n, D' j a.castSucc * x a) - d' j) / (-D' j (Fin.last n))
      let t := if hltNe : negLt.Nonempty then
          max M ((Finset.sup' negLt hltNe affLt + V x) / 2)
        else M
      have ht_lt_V : t < V x := by
        dsimp [t]
        split_ifs with hltNe
        · refine max_lt hlt_sup ?_
          have hsup_lt : Finset.sup' negLt hltNe affLt < V x := by
            rw [Finset.sup'_lt_iff]
            intro j hj
            have hj_neg : 0 < -D' j (Fin.last n) := neg_pos.mpr (Finset.mem_filter.mp hj).2
            rw [div_lt_iff₀ hj_neg]
            have hj_epi := hx_epi.2 j
            rw [hD'_apply] at hj_epi
            linarith
          linarith
        · exact hlt_sup
      have ht_epi : V x ≤ t := by
        refine (hepi_iff x hx t).mp ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · rw [hD_apply]
          rcases lt_or_eq_of_le (hD_nonpos i) with hneg | hzero
          · have hi_mem : i ∈ negLe := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
            have hM_ge : affLe i x ≤ t := by
              have h1 : affLe i x ≤ M := Finset.le_sup' (fun r ↦ affLe r x) hi_mem
              dsimp [t]
              split_ifs
              · exact le_trans h1 (le_max_left _ _)
              · exact h1
            have hneg_pos : 0 < -D i (Fin.last n) := neg_pos.mpr hneg
            have hmul := (div_le_iff₀ hneg_pos).mp hM_ge
            linarith
          · rw [hzero, zero_mul, add_zero]
            have hi_epi := hx_epi.1 i
            rw [hD_apply, hzero, zero_mul, add_zero] at hi_epi
            exact hi_epi
        · rw [hD'_apply]
          rcases lt_or_eq_of_le (hD'_nonpos j) with hneg | hzero
          · have hj_mem : j ∈ negLt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
            have hltNe : negLt.Nonempty := ⟨j, hj_mem⟩
            have hU_lt : affLt j < t := by
              have h1 : affLt j ≤ Finset.sup' negLt hltNe affLt := Finset.le_sup' affLt hj_mem
              have hj_epi := hx_epi.2 j
              rw [hD'_apply] at hj_epi
              have hj_pos : 0 < -D' j (Fin.last n) := neg_pos.mpr hneg
              have haff_lt : affLt j < V x := by
                rw [div_lt_iff₀ hj_pos]
                linarith
              dsimp [t]
              split_ifs
              exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
            have hj_pos : 0 < -D' j (Fin.last n) := neg_pos.mpr hneg
            have hmul := (div_lt_iff₀ hj_pos).mp hU_lt
            linarith
          · rw [hzero, zero_mul, add_zero]
            have hj_epi := hx_epi.2 j
            rw [hD'_apply, hzero, zero_mul, add_zero] at hj_epi
            exact hj_epi
      linarith
    · rw [Finset.sup'_le_iff]
      intro i hi
      have hneg_pos : 0 < -D i (Fin.last n) := neg_pos.mpr (Finset.mem_filter.mp hi).2
      rw [div_le_iff₀ hneg_pos]
      have hi_epi := hx_epi.1 i
      rw [hD_apply] at hi_epi
      linarith
  have hcard_pos : 0 < negLe.card := Finset.card_pos.mpr hnegLe_ne
  let eIdx : Fin negLe.card ≃ {i : Fin k₁ // i ∈ negLe} := (Finset.equivFin negLe).symm
  let negPieces : Fin negLe.card → (Fin n → ℝ) → (Fin 1 → ℝ) :=
    fun idx x ↦ ![-affLe (eIdx idx).1 x]
  have hpieces_pwa : ∀ idx : Fin negLe.card, IsPiecewiseAffineOn (negPieces idx) S := by
    intro idx
    have heq_aff : negPieces idx =
        fun x ↦ (Matrix.of fun (_ : Fin 1) (a : Fin n) ↦ -slopeLe (eIdx idx).1 a) *ᵥ x +
          ![-offLe (eIdx idx).1] := by
      ext x r
      fin_cases r
      simp only [negPieces, affLe, slopeLe, offLe, Matrix.cons_val_fin_one, Pi.add_apply,
        mulVec, dotProduct, Matrix.of_apply]
      have hneg_ne : -D (eIdx idx).1 (Fin.last n) ≠ 0 :=
        ne_of_gt (neg_pos.mpr (Finset.mem_filter.mp (eIdx idx).2).2)
      field_simp
      rw [sub_div, Finset.sum_div]
      ring
    rw [heq_aff]
    exact isPiecewiseAffineOn_affine _ _ hS
  have hneg_inf_pwa := isPiecewiseAffineOn_finsetInf hcard_pos hpieces_pwa
  have hneg_neg_pwa := isPiecewiseAffineOn_neg_scalar hneg_inf_pwa
  refine hneg_neg_pwa.congr fun x hx ↦ ?_
  ext r
  fin_cases r
  have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
  rw [h0]
  simp only [Matrix.cons_val_fin_one, hV_eq_sup x hx]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i hi
    have hle := Finset.inf'_le (fun idx : Fin negLe.card ↦ negPieces idx x 0)
      (Finset.mem_univ (eIdx.symm ⟨i, hi⟩))
    dsimp [negPieces] at hle
    simp only [Equiv.apply_symm_apply] at hle
    change (Finset.univ.inf' _ fun k ↦ -affLe (eIdx k).1 x) ≤ -affLe i x at hle
    dsimp [negPieces]
    linarith
  · rw [neg_le]
    refine Finset.le_inf' _ _ fun idx _ ↦ ?_
    dsimp [negPieces]
    have hle := Finset.le_sup' (fun i ↦ affLe i x) (eIdx idx).2
    linarith

end Papers.arxiv_2608_19530
