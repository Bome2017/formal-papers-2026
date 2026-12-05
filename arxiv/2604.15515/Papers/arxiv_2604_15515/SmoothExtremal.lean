module

/- Source paper attribution (adapted work):
   Creator: Nikola Veselinov.
   Title: "Extremal densities for forbidden configurations in S-smooth numbers",
   arXiv:2604.15515 (v1, https://arxiv.org/abs/2604.15515v1).
   Copyright © 2026 Nikola Veselinov.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original author is implied. -/

public import Papers.arxiv_2604_15515.SimplexCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

/-!
# Extremal Densities for Forbidden Configurations in $S$-Smooth Numbers

This module formalizes the modular coloring lower bound, the backward-shift identity and face
upper bound for unit-corner-free sets in weighted lattice simplices, and the main asymptotic
formulas for $g_S(u)$, $F_S(X)$, and $f_S(k)$ from Sections 1 and 3 of Nikola Veselinov,
*"Extremal densities for forbidden configurations in $S$-smooth numbers"*
(`arXiv:2604.15515v1`):
* the modular coloring `simplexColor` $\chi : \mathbb{N}^S \to \mathbb{Z}/(|S|+1)\mathbb{Z}$ and
  color classes `colorClass`, proving that every unit corner hits each color once
  (`unitCorner_color_bijective`), removing any color class leaves a corner-free set
  (`isCornerFree_sdiff_colorClass`), and $g_S(u) \ge \frac{|S|}{|S|+1}|\Sigma_S(u)|$
  (`extremalSimplex_ge_ratio_mul_card`) with
  $|C_j(u)| = \frac{1}{|S|+1}|\Sigma_S(u)| + O_S(u^{|S|-1})$ (`colorClass_card_isBigO`);
* the coordinate backward shifts `backwardShift` $A^{(p)}$, zero-coordinate counts
  `zeroCoordCount` $Z_p(A)$, corner multiplicities `cornerMultiplicity` $m_A(x)$, and corner
  defect `cornerDefect` $D(A)$, establishing the exact identity
  $(|S|+1)|A| = |S||\Sigma_S(u)| + \sum_{p \in S} Z_p(A) - D(A)$ (`exact_shift_identity`) and
  the face upper bound (`extremalSimplex_le_face_bound`, `extremalSimplex_upper_isBigO`);
* the main asymptotic theorems for $g_S(u)$, $F_S(X)$, and $f_S(k)$ (`extremalSimplex_isBigO`,
  `extremalSmoothReal_isBigO`, `extremalSmoothReal_explicit_isBigO`, `extremalSmoothSeq_isBigO`).

## Main declarations

- `simplexColor`, `simplexColor_def`, `simplexColor_zero`, `simplexColor_add_single`,
  `simplexColor_update`, `unitCorner_color_bijective`: modular coloring $\chi$ on $\mathbb{N}^S$
- `colorClass`, `colorClass_def`, `isCornerFree_sdiff_colorClass`,
  `extremalSimplex_ge_ratio_mul_card`, `colorClass_card_isBigO`, `extremalSimplex_lower_isBigO`,
  `exists_extremalSimplex_lower_bound`: color classes and lower bounds for $g_S(u)$
- `backwardShift`, `backwardShift_def`, `mem_backwardShift`, `backwardShift_subset_weightedSimplex`,
  `zeroCoordCount`, `zeroCoordCount_def`, `zeroCoordCount_le_card`, `card_backwardShift_eq`:
  coordinate backward shifts and zero-coordinate counts
- `cornerMultiplicity`, `cornerMultiplicity_def`, `cornerDefect`, `cornerDefect_def`,
  `cornerMultiplicity_le_card_of_isCornerFree`, `cornerDefect_le`,
  `exact_shift_identity`, `exact_shift_identity_real`: exact shift identity for corner-free sets
- `simplexFace`, `simplexFace_def`, `card_simplexFace_eq`, `extremalSimplex_le_face_bound`,
  `simplexFace_card_isBigO`, `extremalSimplex_upper_isBigO`: simplex faces and upper bounds
- `extremalSimplex_isBigO`, `extremalSmoothReal_isBigO`, `extremalSmoothReal_explicit_isBigO`,
  `extremalSmoothSeq_isBigO`: main asymptotic formulas for $g_S(u)$, $F_S(X)$, and $f_S(k)$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.15515v1`, Sections 1 and 3):
- Section 1: `extremalSmoothReal_isBigO`,
  `extremalSmoothReal_explicit_isBigO`, `extremalSmoothSeq_isBigO`
- Section 3.1: `simplexColor`,
  `colorClass`, `unitCorner_color_bijective`, `isCornerFree_sdiff_colorClass`,
  `extremalSimplex_ge_ratio_mul_card`, `colorClass_card_isBigO`, `extremalSimplex_lower_isBigO`,
  `exists_extremalSimplex_lower_bound`
- Section 3.2 (`\label{prop:exact-shift}`, proof of
  `\label{thm:intro-smooth}`): `backwardShift`, `zeroCoordCount`, `cornerMultiplicity`,
  `cornerDefect`, `exact_shift_identity`, `exact_shift_identity_real`, `simplexFace`,
  `extremalSimplex_le_face_bound`, `simplexFace_card_isBigO`, `extremalSimplex_upper_isBigO`,
  `extremalSimplex_isBigO`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15515

/-! ### Modular Coloring and Lower Bound -/

section LowerBound

/-- The modular coloring $\chi(a) = \sum_{i=0}^{|S|-1} (i + 1) a_{p_i} \pmod{|S| + 1}$ on
exponent vectors `a : S → ℕ`, using the canonical order equivalence `S.equivFin`. -/
noncomputable def simplexColor (S : Finset ℕ) (a : S → ℕ) : ZMod (S.card + 1) :=
  let e := S.equivFin
  ∑ i : Fin S.card, ((i.1 + 1 : ℕ) : ZMod (S.card + 1)) * (a (e.symm i) : ZMod (S.card + 1))

/-- Explicit definition of `simplexColor`. -/
theorem simplexColor_def (S : Finset ℕ) (a : S → ℕ) :
    simplexColor S a =
      let e := S.equivFin
      ∑ i : Fin S.card,
        ((i.1 + 1 : ℕ) : ZMod (S.card + 1)) * (a (e.symm i) : ZMod (S.card + 1)) := by
  rfl

/-- The zero exponent vector has color `0`. -/
@[simp, grind =]
theorem simplexColor_zero (S : Finset ℕ) : simplexColor S 0 = 0 := by
  simp [simplexColor_def]

/-- Updating coordinate `p` of `a` to `v` shifts `simplexColor S a` by
`((S.equivFin p).1 + 1) * (v - a p)` in `ZMod (S.card + 1)`. -/
theorem simplexColor_update (S : Finset ℕ) (a : S → ℕ) (p : S) (v : ℕ) :
    simplexColor S (Function.update a p v) =
      simplexColor S a +
        (((S.equivFin p).1 + 1 : ℕ) : ZMod (S.card + 1)) *
          ((v : ZMod (S.card + 1)) - (a p : ZMod (S.card + 1))) := by
  rw [simplexColor_def, simplexColor_def]
  dsimp only
  let e := S.equivFin
  let ip : Fin S.card := e p
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ip),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ip)]
  have herase :
      ∑ i ∈ Finset.univ.erase ip,
        ((i.1 + 1 : ℕ) : ZMod (S.card + 1)) *
          (Function.update a p v (e.symm i) : ZMod (S.card + 1)) =
      ∑ i ∈ Finset.univ.erase ip,
        ((i.1 + 1 : ℕ) : ZMod (S.card + 1)) * (a (e.symm i) : ZMod (S.card + 1)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hip : i ≠ ip := (Finset.mem_erase.mp hi).1
    have hqp : e.symm i ≠ p := fun h ↦ hip (by simpa [ip] using congrArg e h)
    rw [Function.update_of_ne hqp]
  rw [herase]
  have hsymm : e.symm ip = p := e.symm_apply_apply p
  rw [hsymm, Function.update_self]
  ring

/-- Stepping from `a` by one unit in coordinate `p` shifts `simplexColor S a` by
`((S.equivFin p).1 + 1) : ZMod (S.card + 1)`. -/
theorem simplexColor_add_single (S : Finset ℕ) (a : S → ℕ) (p : S) :
    simplexColor S (a + Pi.single p 1) =
      simplexColor S a + (((S.equivFin p).1 + 1 : ℕ) : ZMod (S.card + 1)) := by
  have hupd : a + Pi.single p 1 = Function.update a p (a p + 1) := by
    ext q
    rcases eq_or_ne q p with rfl | hqp
    · simp
    · simp [Pi.single_eq_of_ne hqp, Function.update_of_ne hqp]
  rw [hupd, simplexColor_update]
  push_cast
  ring

/-- Every unit corner $\{a\} \cup \{a + e_p : p \in S\}$ hits each residue class in
`ZMod (S.card + 1)` exactly once under `simplexColor S`. -/
theorem unitCorner_color_bijective (S : Finset ℕ) (a : S → ℕ) :
    Function.Bijective
      (fun x : Option S ↦ simplexColor S (Option.elim x a (fun p ↦ a + Pi.single p 1))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [ZMod.card]⟩
  let e := S.equivFin
  let g : Option S → ZMod (S.card + 1) :=
    fun x ↦ Option.elim x 0 (fun p ↦ (((e p).1 + 1 : ℕ) : ZMod (S.card + 1)))
  have hshift : ∀ x : Option S,
      simplexColor S (Option.elim x a (fun p ↦ a + Pi.single p 1)) = simplexColor S a + g x := by
    intro x
    cases x with
    | none => simp [g]
    | some p => simpa [g, e] using simplexColor_add_single S a p
  intro x y hxy
  dsimp only at hxy
  rw [hshift, hshift] at hxy
  have hgx : g x = g y := add_left_cancel hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some q =>
      have hq_lt : (e q).1 + 1 < S.card + 1 := Nat.succ_lt_succ (e q).2
      have hval := congrArg ZMod.val hgx
      simp only [g, Option.elim_none, Option.elim_some, ZMod.val_zero,
        ZMod.val_natCast_of_lt hq_lt] at hval
      omega
  | some p =>
    cases y with
    | none =>
      have hp_lt : (e p).1 + 1 < S.card + 1 := Nat.succ_lt_succ (e p).2
      have hval := congrArg ZMod.val hgx
      simp only [g, Option.elim_none, Option.elim_some, ZMod.val_zero,
        ZMod.val_natCast_of_lt hp_lt] at hval
      omega
    | some q =>
      have hp_lt : (e p).1 + 1 < S.card + 1 := Nat.succ_lt_succ (e p).2
      have hq_lt : (e q).1 + 1 < S.card + 1 := Nat.succ_lt_succ (e q).2
      have hval := congrArg ZMod.val hgx
      simp only [g, Option.elim_some, ZMod.val_natCast_of_lt hp_lt,
        ZMod.val_natCast_of_lt hq_lt] at hval
      congr 1
      exact e.injective (Fin.ext (by omega))

/-- The color class $C_j(u) = \{a \in \Sigma_S(u) : \chi(a) = j\}$ in `ZMod (S.card + 1)`. -/
noncomputable def colorClass (S : Finset ℕ) (u : ℝ) (j : ZMod (S.card + 1)) : Finset (S → ℕ) :=
  (weightedSimplex S u).filter (fun a ↦ simplexColor S a = j)

/-- Explicit definition of `colorClass`. -/
theorem colorClass_def (S : Finset ℕ) (u : ℝ) (j : ZMod (S.card + 1)) :
    colorClass S u j = (weightedSimplex S u).filter (fun a ↦ simplexColor S a = j) := by
  rfl

/-- Removing any single color class `colorClass S u j` from `weightedSimplex S u` leaves a
unit-corner-free set. -/
theorem isCornerFree_sdiff_colorClass (S : Finset ℕ) (u : ℝ) (j : ZMod (S.card + 1)) :
    IsCornerFree S (weightedSimplex S u \ colorClass S u j) := by
  rw [isCornerFree_iff]
  intro a ⟨ha, hpa⟩
  obtain ⟨x, hx⟩ := (unitCorner_color_bijective S a).2 j
  cases x with
  | none =>
    simp only [Option.elim_none] at hx
    rw [Finset.mem_sdiff, colorClass_def, Finset.mem_filter] at ha
    exact ha.2 ⟨ha.1, hx⟩
  | some p =>
    simp only [Option.elim_some] at hx
    have hp := hpa p
    rw [Finset.mem_sdiff, colorClass_def, Finset.mem_filter] at hp
    exact hp.2 ⟨hp.1, hx⟩

/-- Exact lower bound $g_S(u) \ge \frac{|S|}{|S|+1} |\Sigma_S(u)|$ for all `u : ℝ`. -/
theorem extremalSimplex_ge_ratio_mul_card (S : Finset ℕ) (u : ℝ) :
    ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (weightedSimplex S u).card ≤
      extremalSimplex S u := by
  by_cases hu : 0 ≤ u
  · have hstep : ∀ j : ZMod (S.card + 1),
        (weightedSimplex S u).card ≤ extremalSimplex S u + (colorClass S u j).card := by
      intro j
      have hfree := isCornerFree_sdiff_colorClass S u j
      have hle := le_extremalSimplex hu (Finset.sdiff_subset) hfree
      have hsub : colorClass S u j ⊆ weightedSimplex S u := Finset.filter_subset _ _
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      omega
    have hsum_le :
        ∑ _j : ZMod (S.card + 1), (weightedSimplex S u).card ≤
          ∑ j : ZMod (S.card + 1), (extremalSimplex S u + (colorClass S u j).card) :=
      Finset.sum_le_sum fun j _ ↦ hstep j
    have hpart :
        ∑ j : ZMod (S.card + 1), (colorClass S u j).card = (weightedSimplex S u).card := by
      simpa [colorClass_def] using
        (Finset.card_eq_sum_card_fiberwise (f := simplexColor S) (s := weightedSimplex S u)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
      hpart] at hsum_le
    have hmul_w : (S.card + 1) * (weightedSimplex S u).card =
        S.card * (weightedSimplex S u).card + (weightedSimplex S u).card := by ring
    have hmul_g : (S.card + 1) * extremalSimplex S u =
        S.card * extremalSimplex S u + extremalSimplex S u := by ring
    have hnat : S.card * (weightedSimplex S u).card ≤ (S.card + 1) * extremalSimplex S u := by
      omega
    have hreal :
        (S.card : ℝ) * ((weightedSimplex S u).card : ℝ) ≤
          ((S.card + 1 : ℕ) : ℝ) * (extremalSimplex S u : ℝ) := by
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < ((S.card + 1 : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  · have hlt : u < 0 := not_le.mp hu
    simp [weightedSimplex_of_lt_zero S hlt, extremalSimplex_of_lt_zero S hlt]

private lemma card_range_filter_mod_eq {m r₀ : ℕ} (hm : 0 < m) (hr₀ : r₀ < m) (N : ℕ) :
    ((Finset.range N).filter (fun t : ℕ ↦ t % m = r₀)).card =
      N / m + if r₀ < N % m then 1 else 0 := by
  let q := N / m
  let rem := N % m
  have hdiv : m * q + rem = N := Nat.div_add_mod N m
  have hrem : rem < m := Nat.mod_lt N hm
  let target : Finset ℕ :=
    Finset.range q ∪ (if r₀ < rem then {q} else ∅)
  have hdisj : Disjoint (Finset.range q) (if r₀ < rem then ({q} : Finset ℕ) else ∅) := by
    split_ifs with h
    · simp
    · exact Finset.disjoint_empty_right _
  have htarget_card : target.card = q + if r₀ < rem then 1 else 0 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range]
    split_ifs <;> simp
  rw [← htarget_card]
  refine Finset.card_bij (fun t _ ↦ t / m) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    have hdecomp : m * (t / m) + r₀ = t := by
      rw [← ht.2]
      exact Nat.div_add_mod t m
    have hlt_decomp : m * (t / m) + r₀ < m * q + rem := by omega
    rw [Finset.mem_union, Finset.mem_range]
    by_cases hk : t / m < q
    · exact Or.inl hk
    · right
      have hge : q ≤ t / m := Nat.not_lt.mp hk
      have heq : t / m = q := by
        by_contra hne
        have hgt : q + 1 ≤ t / m := by omega
        have hmul : m * (q + 1) ≤ m * (t / m) := Nat.mul_le_mul_left m hgt
        have : m * (q + 1) = m * q + m := by ring
        omega
      have hlt_rem : r₀ < rem := by
        rw [heq] at hlt_decomp
        omega
      simp [hlt_rem, heq]
  · intro t₁ ht₁ t₂ ht₂ hdiv_eq
    rw [Finset.mem_filter] at ht₁ ht₂
    have h1 := Nat.div_add_mod t₁ m
    have h2 := Nat.div_add_mod t₂ m
    rw [ht₁.2] at h1
    rw [ht₂.2] at h2
    rw [hdiv_eq] at h1
    omega
  · intro k hk
    refine ⟨m * k + r₀, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_union, Finset.mem_range] at hk
        rcases hk with hk_lt | hk_rem
        · have hk1 : k + 1 ≤ q := hk_lt
          have hmul : m * (k + 1) ≤ m * q := Nat.mul_le_mul_left m hk1
          have : m * (k + 1) = m * k + m := by ring
          omega
        · split_ifs at hk_rem with hlt_rem
          · rw [Finset.mem_singleton] at hk_rem
            rw [hk_rem]
            omega
          · simp at hk_rem
      · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr₀]
    · rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr₀, add_zero]

private lemma card_range_filter_zmod_sub_bound (m : ℕ) (hm : 0 < m) (c j : ZMod m) (N : ℕ) :
    |(m : ℝ) * (((Finset.range N).filter (fun t : ℕ ↦ c - (t : ZMod m) = j)).card : ℝ) -
        (N : ℝ)| ≤ (m : ℝ) := by
  have : NeZero m := ⟨hm.ne'⟩
  let r₀ : ℕ := (c - j).val
  have hr₀ : r₀ < m := ZMod.val_lt (c - j)
  have hfilter :
      (Finset.range N).filter (fun t : ℕ ↦ c - (t : ZMod m) = j) =
        (Finset.range N).filter (fun t : ℕ ↦ t % m = r₀) := by
    ext t
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    have heq_iff : c - (t : ZMod m) = j ↔ (t : ZMod m) = c - j := by
      constructor
      · intro h
        calc
          (t : ZMod m) = c - (c - (t : ZMod m)) := by ring
          _ = c - j := by rw [h]
      · intro h
        rw [h]
        ring
    rw [heq_iff]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast] at hv
    · intro h
      have hv : (t : ZMod m).val = (c - j).val := by
        rw [ZMod.val_natCast]
        exact h
      exact ZMod.val_injective m hv
  rw [hfilter, card_range_filter_mod_eq hm hr₀ N]
  let q := N / m
  let rem := N % m
  have hdiv : (m : ℝ) * (q : ℝ) + (rem : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N m
  have hrem_nonneg : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
  have hrem_lt : (rem : ℝ) < (m : ℝ) := by
    exact_mod_cast Nat.mod_lt N hm
  rw [← hdiv]
  split_ifs with hlt
  · push_cast
    rw [abs_le]
    constructor <;> linarith
  · push_cast
    rw [abs_le]
    constructor <;> linarith

private lemma weightedSimplex_card_isBigO_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (fun u : ℝ ↦ ((weightedSimplex S u).card : ℝ)) =O[Filter.atTop] (fun u : ℝ ↦ u ^ S.card) := by
  have h1 := weightedSimplex_card_isBigO hS
  have h2 : (fun u : ℝ ↦ simplexConst S * u ^ S.card) =O[Filter.atTop] (fun u : ℝ ↦ u ^ S.card) :=
    (Asymptotics.isBigO_refl (fun u : ℝ ↦ u ^ S.card) Filter.atTop).const_mul_left _
  have h3 : (fun u : ℝ ↦ u ^ (S.card - 1)) =O[Filter.atTop] (fun u : ℝ ↦ u ^ S.card) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩⟩
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu_pos.le _),
      abs_of_nonneg (pow_nonneg hu_pos.le _), one_mul]
    exact pow_le_pow_right₀ hu (Nat.sub_le S.card 1)
  have hsum := (h1.trans h3).add h2
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun u ↦ sub_add_cancel _ _

/-- Asymptotic count of each color class:
$|C_j(u)| = \frac{1}{|S|+1}|\Sigma_S(u)| + O_S(u^{|S|-1})$ as $u \to \infty$. -/
theorem colorClass_card_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty)
    (j : ZMod (S.card + 1)) :
    (fun u : ℝ ↦ ((colorClass S u j).card : ℝ) -
        (1 / ((S.card + 1 : ℕ) : ℝ)) * (weightedSimplex S u).card)
      =O[Filter.atTop] (fun u : ℝ ↦ u ^ (S.card - 1)) := by
  classical
  have hr_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  let e := S.equivFin
  let ip₀ : Fin S.card := ⟨S.card - 1, Nat.sub_lt hr_pos zero_lt_one⟩
  let p₀ : S := e.symm ip₀
  let S' : Finset ℕ := S.erase p₀.1
  have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_of_mem_erase hq)
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem p₀.2
  have hp₀_prime : (p₀ : ℕ).Prime := hS p₀.1 p₀.2
  have hp₀_gt : (1 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_prime.one_lt
  have hlam : 0 < Real.log (p₀ : ℝ) := Real.log_pos hp₀_gt
  let cons : ℕ → (S' → ℕ) → (S → ℕ) := fun t b q ↦
    if h : q.1 = p₀.1 then t else b ⟨q.1, Finset.mem_erase.mpr ⟨h, q.2⟩⟩
  have hcons_p₀ : ∀ t b, cons t b p₀ = t := fun t b ↦
    dite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hcons_tail : ∀ t b (q : S'), cons t b ⟨q.1, Finset.mem_of_mem_erase q.2⟩ = b q := by
    intro t b q
    have hne : q.1 ≠ p₀.1 := (Finset.mem_erase.mp q.2).1
    dsimp only [cons]
    split_ifs with h
    · exact absurd h hne
    · rfl
  have hcons_inj : ∀ b, Function.Injective (fun t ↦ cons t b) := by
    intro b t₁ t₂ h
    have hp := congrFun h p₀
    dsimp only at hp
    rwa [hcons_p₀, hcons_p₀] at hp
  have hcolor_cons : ∀ (b : S' → ℕ) (t : ℕ),
      simplexColor S (cons t b) = simplexColor S (cons 0 b) - (t : ZMod (S.card + 1)) := by
    intro b t
    have hupd : cons t b = Function.update (cons 0 b) p₀ t := by
      ext q
      rcases eq_or_ne q p₀ with rfl | hqp
      · simp [hcons_p₀]
      · have hne : q.1 ≠ p₀.1 := fun h ↦ hqp (Subtype.ext h)
        dsimp only [cons]
        rw [Function.update_of_ne hqp]
        split_ifs with h
        · exact absurd h hne
        · rfl
    rw [hupd, simplexColor_update, hcons_p₀]
    have hip₀ : e p₀ = ip₀ := e.apply_symm_apply ip₀
    have hval : (e p₀).1 + 1 = S.card := by
      rw [hip₀]
      dsimp [ip₀]
      omega
    rw [hval]
    have hscard : (S.card : ZMod (S.card + 1)) = -1 := by
      have h0 : ((S.card + 1 : ℕ) : ZMod (S.card + 1)) = 0 := ZMod.natCast_self (S.card + 1)
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [hscard]
    push_cast
    ring
  let emb : S' ↪ S :=
    ⟨fun q ↦ ⟨q.1, Finset.mem_of_mem_erase q.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) h)⟩
  have huniv_erase : Finset.univ.erase p₀ = Finset.univ.map emb := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Subtype.exists, emb]
    constructor
    · intro hq
      have hne : q.1 ≠ p₀.1 := fun h ↦ hq (Subtype.ext h)
      exact ⟨q.1, Finset.mem_erase.mpr ⟨hne, q.2⟩, ⟨trivial, Subtype.ext rfl⟩⟩
    · rintro ⟨x, hxS', ⟨_, hxq⟩⟩ hqp
      have hx_eq : x = p₀.1 := (congrArg Subtype.val hxq).trans (congrArg Subtype.val hqp)
      exact (Finset.mem_erase.mp hxS').1 hx_eq
  have hsum_split : ∀ a : S → ℕ,
      (∑ q : S, (a q : ℝ) * Real.log (q : ℝ)) =
        (a p₀ : ℝ) * Real.log (p₀ : ℝ) +
          ∑ q : S', (a ⟨q.1, Finset.mem_of_mem_erase q.2⟩ : ℝ) * Real.log (q : ℝ) := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀), huniv_erase, Finset.sum_map]
    rfl
  have hbound : ∀ u : ℝ, 0 ≤ u →
      |((colorClass S u j).card : ℝ) -
          (1 / ((S.card + 1 : ℕ) : ℝ)) * (weightedSimplex S u).card| ≤
        ((weightedSimplex S' u).card : ℝ) := by
    intro u hu
    let M : (S' → ℕ) → ℕ := fun b ↦
      ⌊(u - ∑ q : S', (b q : ℝ) * Real.log (q : ℝ)) / Real.log (p₀ : ℝ)⌋₊
    have hpart : weightedSimplex S u =
        (weightedSimplex S' u).biUnion fun b ↦
          (Finset.range (M b + 1)).image (fun t ↦ cons t b) := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ha
        have ha_le := (mem_weightedSimplex hS hu).mp ha
        let b : S' → ℕ := fun q ↦ a ⟨q.1, Finset.mem_of_mem_erase q.2⟩
        have hb_sum_le : ∑ q : S', (b q : ℝ) * Real.log (q : ℝ) ≤ u := by
          have hp₀_nonneg : 0 ≤ (a p₀ : ℝ) * Real.log (p₀ : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) hlam.le
          linarith [hsum_split a]
        have hb_mem : b ∈ weightedSimplex S' u := (mem_weightedSimplex hS' hu).mpr hb_sum_le
        have ht_lt : a p₀ < M b + 1 := by
          refine Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hlam).mpr ?_))
          linarith [hsum_split a]
        refine ⟨b, hb_mem, a p₀, ht_lt, ?_⟩
        ext q
        dsimp only [cons, b]
        split_ifs with hq
        · exact congrArg a (Subtype.ext hq.symm)
        · rfl
      · rintro ⟨b, hb, t, ht_lt, rfl⟩
        have hb_le := (mem_weightedSimplex hS' hu).mp hb
        have hrem_nonneg : 0 ≤ u - ∑ q : S', (b q : ℝ) * Real.log (q : ℝ) :=
          sub_nonneg.mpr hb_le
        have ht_div : (t : ℝ) ≤ (u - ∑ q : S', (b q : ℝ) * Real.log (q : ℝ)) / Real.log (p₀ : ℝ) :=
          (Nat.le_floor_iff (div_nonneg hrem_nonneg hlam.le)).mp (Nat.lt_succ_iff.mp ht_lt)
        have ht_le := (le_div_iff₀ hlam).mp ht_div
        rw [mem_weightedSimplex hS hu, hsum_split (cons t b), hcons_p₀]
        simp only [hcons_tail]
        linarith
    have hdisj : Set.PairwiseDisjoint (weightedSimplex S' u : Set (S' → ℕ)) fun b ↦
        (Finset.range (M b + 1)).image (fun t ↦ cons t b) := by
      intro b₁ _ b₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      rcases Finset.mem_image.mp ha₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨t₂, _, h_eq⟩
      apply hne
      ext q
      have hq := congrFun h_eq ⟨q.1, Finset.mem_of_mem_erase q.2⟩
      simp only [hcons_tail] at hq
      exact hq.symm
    have hcard_total :
        (weightedSimplex S u).card = ∑ b ∈ weightedSimplex S' u, (M b + 1) := by
      rw [hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.card_image_of_injective _ (hcons_inj b), Finset.card_range]
    have hcard_color :
        (colorClass S u j).card =
          ∑ b ∈ weightedSimplex S' u,
            ((Finset.range (M b + 1)).filter
              (fun t : ℕ ↦ simplexColor S (cons 0 b) - (t : ZMod (S.card + 1)) = j)).card := by
      rw [colorClass_def, hpart, Finset.filter_biUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.filter_image, Finset.card_image_of_injective _ (hcons_inj b)]
        congr 1
        ext t
        rw [Finset.mem_filter, Finset.mem_filter, hcolor_cons]
      · intro b₁ hb₁ b₂ hb₂ hne
        exact (hdisj hb₁ hb₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    let m := S.card + 1
    have hm_pos : 0 < m := Nat.succ_pos S.card
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hscaled :
        |(m : ℝ) * ((colorClass S u j).card : ℝ) - ((weightedSimplex S u).card : ℝ)| ≤
          (m : ℝ) * ((weightedSimplex S' u).card : ℝ) := by
      rw [hcard_color, hcard_total, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      calc
        |∑ b ∈ weightedSimplex S' u,
            ((m : ℝ) *
                (((Finset.range (M b + 1)).filter
                  (fun t : ℕ ↦ simplexColor S (cons 0 b) - (t : ZMod m) = j)).card : ℝ) -
              ((M b + 1 : ℕ) : ℝ))| ≤
            ∑ b ∈ weightedSimplex S' u,
              |(m : ℝ) *
                  (((Finset.range (M b + 1)).filter
                    (fun t : ℕ ↦ simplexColor S (cons 0 b) - (t : ZMod m) = j)).card : ℝ) -
                ((M b + 1 : ℕ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ weightedSimplex S' u, (m : ℝ) :=
          Finset.sum_le_sum fun b _ ↦
            card_range_filter_zmod_sub_bound m hm_pos (simplexColor S (cons 0 b)) j (M b + 1)
        _ = (m : ℝ) * ((weightedSimplex S' u).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hdiv :
        |((colorClass S u j).card : ℝ) - (1 / (m : ℝ)) * ((weightedSimplex S u).card : ℝ)| =
          |(m : ℝ) * ((colorClass S u j).card : ℝ) - ((weightedSimplex S u).card : ℝ)| /
            (m : ℝ) := by
      have heq :
          ((colorClass S u j).card : ℝ) - (1 / (m : ℝ)) * ((weightedSimplex S u).card : ℝ) =
            ((m : ℝ) * ((colorClass S u j).card : ℝ) - ((weightedSimplex S u).card : ℝ)) /
              (m : ℝ) := by
        field_simp [hm_real_pos.ne']
      rw [heq, abs_div, abs_of_pos hm_real_pos]
    rw [hdiv, div_le_iff₀ hm_real_pos]
    linarith
  have hS'_bigO :
      (fun u : ℝ ↦ ((weightedSimplex S' u).card : ℝ)) =O[Filter.atTop]
        (fun u : ℝ ↦ u ^ (S.card - 1)) := by
    rw [← hS'_card]
    exact weightedSimplex_card_isBigO_pow S' hS'
  rw [Asymptotics.isBigO_iff] at hS'_bigO ⊢
  obtain ⟨C, hC⟩ := hS'_bigO
  refine ⟨C, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop (0 : ℝ)] with u huC hu0
  rw [Real.norm_eq_abs] at huC ⊢
  have habs_nonneg : 0 ≤ ((weightedSimplex S' u).card : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg habs_nonneg] at huC
  exact (hbound u hu0).trans huC

/-- Asymptotic lower-bound error for `extremalSimplex`:
`max 0 ((|S| / (|S| + 1)) * |Σ_S(u)| - g_S(u)) = O_S(u^{|S|-1})` as $u \to \infty$. -/
theorem extremalSimplex_lower_isBigO (S : Finset ℕ) :
    (fun u : ℝ ↦ max 0 (((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) *
        (weightedSimplex S u).card - extremalSimplex S u))
      =O[Filter.atTop] (fun u : ℝ ↦ u ^ (S.card - 1)) := by
  refine (Asymptotics.isBigO_zero (fun u : ℝ ↦ u ^ (S.card - 1)) Filter.atTop).congr'
    (Filter.Eventually.of_forall fun u ↦ ?_) Filter.EventuallyEq.rfl
  exact (max_eq_left (sub_nonpos.mpr (extremalSimplex_ge_ratio_mul_card S u))).symm

/-- Explicit asymptotic lower bound: there exists `C > 0` such that eventually as $u \to \infty$,
$\frac{|S|}{|S|+1}|\Sigma_S(u)| - C u^{|S|-1} \le g_S(u)$. -/
theorem exists_extremalSimplex_lower_bound (S : Finset ℕ) :
    ∃ C > 0, ∀ᶠ u in Filter.atTop,
      ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (weightedSimplex S u).card -
        C * u ^ (S.card - 1) ≤ extremalSimplex S u := by
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
  have hpow : 0 ≤ 1 * u ^ (S.card - 1) := mul_nonneg zero_le_one (pow_nonneg hu _)
  linarith [extremalSimplex_ge_ratio_mul_card S u]

end LowerBound

/-! ### Backward Shifts, Exact Identity, and Upper Bound -/

section UpperBound

/-- The backward shift $A^{(p)} = \{x \in \mathbb{N}^S : x + e_p \in A\}$ of a finite set
`A : Finset (S → ℕ)` in coordinate direction `p : S`. -/
def backwardShift (S : Finset ℕ) (p : S) (A : Finset (S → ℕ)) : Finset (S → ℕ) :=
  A.biUnion fun a ↦ if 1 ≤ a p then {Function.update a p (a p - 1)} else ∅

/-- Explicit definition of `backwardShift`. -/
theorem backwardShift_def (S : Finset ℕ) (p : S) (A : Finset (S → ℕ)) :
    backwardShift S p A =
      A.biUnion fun a ↦ if 1 ≤ a p then {Function.update a p (a p - 1)} else ∅ := by
  rfl

/-- Membership characterization for `backwardShift`: `x ∈ backwardShift S p A` if and only if
`x + Pi.single p 1 ∈ A`. -/
@[simp, grind =]
theorem mem_backwardShift {S : Finset ℕ} {p : S} {A : Finset (S → ℕ)} {x : S → ℕ} :
    x ∈ backwardShift S p A ↔ x + Pi.single p 1 ∈ A := by
  rw [backwardShift_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, haA, hx⟩
    split_ifs at hx with hap
    · rw [Finset.mem_singleton] at hx
      have hxeq : x + Pi.single p 1 = a := by
        ext q
        rw [hx]
        rcases eq_or_ne q p with rfl | hqp
        · simp [Nat.sub_add_cancel hap]
        · simp [Pi.single_eq_of_ne hqp, Function.update_of_ne hqp]
      rwa [hxeq]
    · simp at hx
  · intro hxA
    refine ⟨x + Pi.single p 1, hxA, ?_⟩
    have hap : 1 ≤ ((x + Pi.single p 1 : S → ℕ) p) := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hap h), Finset.mem_singleton]
    ext q
    rcases eq_or_ne q p with rfl | hqp
    · simp
    · simp [Pi.single_eq_of_ne hqp, Function.update_of_ne hqp]

/-- Because `weightedSimplex S u` is downward closed in the coordinatewise order, every backward
shift of a subset of `weightedSimplex S u` remains inside `weightedSimplex S u`. -/
theorem backwardShift_subset_weightedSimplex {S : Finset ℕ} {u : ℝ} {p : S}
    {A : Finset (S → ℕ)} (hA : A ⊆ weightedSimplex S u) :
    backwardShift S p A ⊆ weightedSimplex S u := by
  intro x hx
  have hx1 : x + Pi.single p 1 ∈ weightedSimplex S u := hA (mem_backwardShift.mp hx)
  rw [weightedSimplex_def] at hx1 ⊢
  split_ifs at hx1 with hu2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu2 h)]
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx1 ⊢
    refine ⟨fun q ↦ ?_, ?_⟩
    · have hq_le : x q ≤ ((x + Pi.single p 1 : S → ℕ) q) := by simp
      exact Finset.mem_Iic.mpr (hq_le.trans (Finset.mem_Iic.mp (hx1.1 q)))
    · refine (Finset.sum_le_sum fun q _ ↦ ?_).trans hx1.2
      have hq_gt : (1 : ℝ) < (q : ℝ) := by
        have := hu2.2 q.1 q.2
        exact_mod_cast (by omega : 1 < (q : ℕ))
      have hlog_nonneg : 0 ≤ Real.log (q : ℝ) := (Real.log_pos hq_gt).le
      have hq_cast : (x q : ℝ) ≤ (((x + Pi.single p 1 : S → ℕ) q) : ℝ) := by
        exact_mod_cast (by simp : x q ≤ ((x + Pi.single p 1 : S → ℕ) q))
      exact mul_le_mul_of_nonneg_right hq_cast hlog_nonneg
  · simp at hx1

/-- The number $Z_p(A) = |\{a \in A : a(p) = 0\}|$ of elements in `A` whose `p`-coordinate is
zero. -/
def zeroCoordCount (S : Finset ℕ) (p : S) (A : Finset (S → ℕ)) : ℕ :=
  (A.filter (fun a ↦ a p = 0)).card

/-- Explicit definition of `zeroCoordCount`. -/
theorem zeroCoordCount_def (S : Finset ℕ) (p : S) (A : Finset (S → ℕ)) :
    zeroCoordCount S p A = (A.filter (fun a ↦ a p = 0)).card := by
  rfl

/-- `zeroCoordCount S p A` is bounded above by `A.card`. -/
theorem zeroCoordCount_le_card (S : Finset ℕ) (p : S) (A : Finset (S → ℕ)) :
    zeroCoordCount S p A ≤ A.card :=
  by rw [zeroCoordCount_def]; exact Finset.card_filter_le _ _

/-- The cardinality of the backward shift $A^{(p)}$ satisfies
$|A^{(p)}| = |A| - Z_p(A)$. -/
theorem card_backwardShift_eq (S : Finset ℕ) (p : S) (A : Finset (S → ℕ)) :
    (backwardShift S p A).card = A.card - zeroCoordCount S p A := by
  have hsplit :
      (A.filter (fun a ↦ a p = 0)).card + (A.filter (fun a ↦ ¬ a p = 0)).card = A.card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have hpt : ∀ a ∈ A, (if a p = 0 then 1 else 0) + (if ¬ a p = 0 then 1 else 0) = 1 := by
      intro a _
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
  have hbij : (backwardShift S p A).card = (A.filter (fun a ↦ ¬ a p = 0)).card := by
    refine Finset.card_bij (fun x _ ↦ x + Pi.single p 1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter]
      exact ⟨mem_backwardShift.mp hx, by simp⟩
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨Function.update a p (a p - 1), mem_backwardShift.mpr ?_, ?_⟩
      · have hap : 1 ≤ a p := Nat.one_le_iff_ne_zero.mpr ha.2
        have hupd : Function.update a p (a p - 1) + Pi.single p 1 = a := by
          ext q
          rcases eq_or_ne q p with rfl | hqp
          · simp [Nat.sub_add_cancel hap]
          · simp [Pi.single_eq_of_ne hqp, Function.update_of_ne hqp]
        rw [hupd]
        exact ha.1
      · have hap : 1 ≤ a p := Nat.one_le_iff_ne_zero.mpr ha.2
        ext q
        rcases eq_or_ne q p with rfl | hqp
        · simp [Nat.sub_add_cancel hap]
        · simp [Pi.single_eq_of_ne hqp, Function.update_of_ne hqp]
  rw [hbij, zeroCoordCount_def]
  omega

/-- The corner multiplicity $m_A(x) = \mathbf{1}_A(x) + \sum_{p \in S} \mathbf{1}_{A^{(p)}}(x)$
of a point `x : S → ℕ` with respect to `A`. -/
def cornerMultiplicity (S : Finset ℕ) (A : Finset (S → ℕ)) (x : S → ℕ) : ℕ :=
  (if x ∈ A then 1 else 0) + ∑ p : S, (if x ∈ backwardShift S p A then 1 else 0)

/-- Explicit definition of `cornerMultiplicity`. -/
theorem cornerMultiplicity_def (S : Finset ℕ) (A : Finset (S → ℕ)) (x : S → ℕ) :
    cornerMultiplicity S A x =
      (if x ∈ A then 1 else 0) + ∑ p : S, (if x ∈ backwardShift S p A then 1 else 0) := by
  rfl

/-- The corner defect $D(A) = \sum_{x \in \Sigma_S(u)} (|S| - m_A(x))$ on `weightedSimplex S u`. -/
noncomputable def cornerDefect (S : Finset ℕ) (u : ℝ) (A : Finset (S → ℕ)) : ℕ :=
  ∑ x ∈ weightedSimplex S u, (S.card - cornerMultiplicity S A x)

/-- Explicit definition of `cornerDefect`. -/
theorem cornerDefect_def (S : Finset ℕ) (u : ℝ) (A : Finset (S → ℕ)) :
    cornerDefect S u A = ∑ x ∈ weightedSimplex S u, (S.card - cornerMultiplicity S A x) := by
  rfl

/-- If `A` is unit-corner-free, then $m_A(x) \le |S|$ for every $x \in \mathbb{N}^S$. -/
theorem cornerMultiplicity_le_card_of_isCornerFree {S : Finset ℕ} {A : Finset (S → ℕ)}
    (hA : IsCornerFree S A) (x : S → ℕ) :
    cornerMultiplicity S A x ≤ S.card := by
  by_contra hgt
  have h0_le : (if x ∈ A then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hp_le : ∀ p : S, (if x ∈ backwardShift S p A then 1 else 0) ≤ 1 := by
    intro p
    split_ifs <;> omega
  have hsum_le : ∑ p : S, (if x ∈ backwardShift S p A then 1 else 0) ≤ S.card := by
    calc
      ∑ p : S, (if x ∈ backwardShift S p A then 1 else 0) ≤ ∑ _p : S, 1 :=
        Finset.sum_le_sum fun p _ ↦ hp_le p
      _ = S.card := by simp
  rw [cornerMultiplicity_def] at hgt
  have h0_eq : (if x ∈ A then 1 else 0) = 1 := by omega
  have hsum_eq : ∑ p : S, (if x ∈ backwardShift S p A then 1 else 0) = ∑ _p : S, 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
    omega
  have hall_one : ∀ p ∈ (Finset.univ : Finset S),
      (if x ∈ backwardShift S p A then 1 else 0) = 1 :=
    (Finset.sum_eq_sum_iff_of_le fun p _ ↦ hp_le p).mp hsum_eq
  have hxA : x ∈ A := by
    by_contra hx_not
    simp [hx_not] at h0_eq
  refine (isCornerFree_iff.mp hA) x ⟨hxA, fun p ↦ ?_⟩
  have hp1 := hall_one p (Finset.mem_univ p)
  rw [← mem_backwardShift]
  by_contra hp_not
  simp [hp_not] at hp1

private lemma cornerDefect_add_eq {S : Finset ℕ} {u : ℝ} {A : Finset (S → ℕ)}
    (hA_sub : A ⊆ weightedSimplex S u) (hA_free : IsCornerFree S A) :
    cornerDefect S u A + (S.card + 1) * A.card =
      S.card * (weightedSimplex S u).card + ∑ p : S, zeroCoordCount S p A := by
  have hsum_mult :
      ∑ x ∈ weightedSimplex S u, cornerMultiplicity S A x =
        A.card + ∑ p : S, (A.card - zeroCoordCount S p A) := by
    simp only [cornerMultiplicity_def, Finset.sum_add_distrib]
    have h0 : ∑ x ∈ weightedSimplex S u, (if x ∈ A then 1 else 0) = A.card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA_sub]
    rw [h0, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp_sub : backwardShift S p A ⊆ weightedSimplex S u :=
      backwardShift_subset_weightedSimplex hA_sub
    have hp_sum : ∑ x ∈ weightedSimplex S u, (if x ∈ backwardShift S p A then 1 else 0) =
        (backwardShift S p A).card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hp_sub]
    rw [hp_sum, card_backwardShift_eq]
  have hdefect_add :
      cornerDefect S u A + ∑ x ∈ weightedSimplex S u, cornerMultiplicity S A x =
        S.card * (weightedSimplex S u).card := by
    rw [cornerDefect_def, ← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ weightedSimplex S u,
        (S.card - cornerMultiplicity S A x) + cornerMultiplicity S A x = S.card := fun x _ ↦
      Nat.sub_add_cancel (cornerMultiplicity_le_card_of_isCornerFree hA_free x)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  have hzero_add :
      (∑ p : S, (A.card - zeroCoordCount S p A)) + ∑ p : S, zeroCoordCount S p A =
        S.card * A.card := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ p ∈ (Finset.univ : Finset S),
        (A.card - zeroCoordCount S p A) + zeroCoordCount S p A = A.card := fun p _ ↦
      Nat.sub_add_cancel (zeroCoordCount_le_card S p A)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul]
  have hmul_id : (S.card + 1) * A.card = S.card * A.card + A.card := by ring
  omega

/-- Upper bound on the corner defect $D(A)$ ensuring non-truncation in the natural-number shift
identity. -/
theorem cornerDefect_le {S : Finset ℕ} {u : ℝ} {A : Finset (S → ℕ)}
    (hA_sub : A ⊆ weightedSimplex S u) (hA_free : IsCornerFree S A) :
    cornerDefect S u A ≤
      S.card * (weightedSimplex S u).card + ∑ p : S, zeroCoordCount S p A := by
  have h := cornerDefect_add_eq hA_sub hA_free
  omega

/-- Exact natural-number shift identity for unit-corner-free subsets $A \subseteq \Sigma_S(u)$:
$(|S| + 1)|A| = |S||\Sigma_S(u)| + \sum_{p \in S} Z_p(A) - D(A)$. -/
theorem exact_shift_identity {S : Finset ℕ} {u : ℝ} {A : Finset (S → ℕ)}
    (hA_sub : A ⊆ weightedSimplex S u) (hA_free : IsCornerFree S A) :
    (S.card + 1) * A.card =
      S.card * (weightedSimplex S u).card + ∑ p : S, zeroCoordCount S p A - cornerDefect S u A := by
  have h := cornerDefect_add_eq hA_sub hA_free
  omega

/-- Real-valued shift identity for unit-corner-free subsets $A \subseteq \Sigma_S(u)$:
$|A| = \frac{|S|}{|S|+1}|\Sigma_S(u)| + \frac{1}{|S|+1}\sum_{p \in S} Z_p(A) -
\frac{1}{|S|+1} D(A)$. -/
theorem exact_shift_identity_real {S : Finset ℕ} {u : ℝ} {A : Finset (S → ℕ)}
    (hA_sub : A ⊆ weightedSimplex S u) (hA_free : IsCornerFree S A) :
    (A.card : ℝ) =
      ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (weightedSimplex S u).card +
        (1 / ((S.card + 1 : ℕ) : ℝ)) * ∑ p : S, (zeroCoordCount S p A : ℝ) -
        (1 / ((S.card + 1 : ℕ) : ℝ)) * (cornerDefect S u A : ℝ) := by
  have hnat :
      (cornerDefect S u A : ℝ) + ((S.card + 1 : ℕ) : ℝ) * (A.card : ℝ) =
        (S.card : ℝ) * ((weightedSimplex S u).card : ℝ) +
          ∑ p : S, (zeroCoordCount S p A : ℝ) := by
    exact_mod_cast cornerDefect_add_eq hA_sub hA_free
  have hden_pos : (0 : ℝ) < ((S.card + 1 : ℕ) : ℝ) := by positivity
  rw [eq_sub_iff_add_eq]
  apply mul_left_cancel₀ hden_pos.ne'
  calc
    ((S.card + 1 : ℕ) : ℝ) *
        ((A.card : ℝ) + (1 / ((S.card + 1 : ℕ) : ℝ)) * (cornerDefect S u A : ℝ)) =
        (cornerDefect S u A : ℝ) + ((S.card + 1 : ℕ) : ℝ) * (A.card : ℝ) := by
      field_simp [hden_pos.ne']
      ring
    _ = (S.card : ℝ) * ((weightedSimplex S u).card : ℝ) +
          ∑ p : S, (zeroCoordCount S p A : ℝ) := hnat
    _ = ((S.card + 1 : ℕ) : ℝ) *
          (((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (weightedSimplex S u).card +
            (1 / ((S.card + 1 : ℕ) : ℝ)) * ∑ p : S, (zeroCoordCount S p A : ℝ)) := by
      field_simp [hden_pos.ne']

/-- The coordinate face $F_p(u) = \{a \in \Sigma_S(u) : a(p) = 0\}$ of the weighted lattice
simplex $\Sigma_S(u)$. -/
noncomputable def simplexFace (S : Finset ℕ) (u : ℝ) (p : S) : Finset (S → ℕ) :=
  (weightedSimplex S u).filter (fun a ↦ a p = 0)

/-- Explicit definition of `simplexFace`. -/
theorem simplexFace_def (S : Finset ℕ) (u : ℝ) (p : S) :
    simplexFace S u p = (weightedSimplex S u).filter (fun a ↦ a p = 0) := by
  rfl

/-- Identifying `simplexFace S u p` with the lower-dimensional weighted lattice simplex
`weightedSimplex (S.erase p.1) u`. -/
theorem card_simplexFace_eq {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (u : ℝ) (p : S) :
    (simplexFace S u p).card = (weightedSimplex (S.erase p.1) u).card := by
  by_cases hu : 0 ≤ u
  · let S' := S.erase p.1
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_of_mem_erase hq)
    let emb : S' ↪ S :=
      ⟨fun q ↦ ⟨q.1, Finset.mem_of_mem_erase q.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) h)⟩
    have huniv_erase : Finset.univ.erase p = Finset.univ.map emb := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Subtype.exists, emb]
      constructor
      · intro hq
        have hne : q.1 ≠ p.1 := fun h ↦ hq (Subtype.ext h)
        exact ⟨q.1, Finset.mem_erase.mpr ⟨hne, q.2⟩, ⟨trivial, Subtype.ext rfl⟩⟩
      · rintro ⟨x, hxS', ⟨_, hxq⟩⟩ hqp
        have hx_eq : x = p.1 := (congrArg Subtype.val hxq).trans (congrArg Subtype.val hqp)
        exact (Finset.mem_erase.mp hxS').1 hx_eq
    refine Finset.card_bij
      (fun a _ (q : S') ↦ a ⟨q.1, Finset.mem_of_mem_erase q.2⟩) ?_ ?_ ?_
    · intro a ha
      rw [simplexFace_def, Finset.mem_filter, mem_weightedSimplex hS hu] at ha
      rw [mem_weightedSimplex hS' hu]
      have hsum := ha.1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), ha.2, Nat.cast_zero,
        zero_mul, zero_add, huniv_erase, Finset.sum_map] at hsum
      exact hsum
    · intro a₁ ha₁ a₂ ha₂ h
      rw [simplexFace_def, Finset.mem_filter] at ha₁ ha₂
      ext q
      rcases eq_or_ne q p with rfl | hqp
      · rw [ha₁.2, ha₂.2]
      · have hne : q.1 ≠ p.1 := fun hq ↦ hqp (Subtype.ext hq)
        exact congrFun h ⟨q.1, Finset.mem_erase.mpr ⟨hne, q.2⟩⟩
    · intro b hb
      rw [mem_weightedSimplex hS' hu] at hb
      let a : S → ℕ := fun q ↦
        if h : q.1 = p.1 then 0 else b ⟨q.1, Finset.mem_erase.mpr ⟨h, q.2⟩⟩
      have hap : a p = 0 := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
      refine ⟨a, ?_, ?_⟩
      · rw [simplexFace_def, Finset.mem_filter, mem_weightedSimplex hS hu]
        refine ⟨?_, hap⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hap, Nat.cast_zero,
          zero_mul, zero_add, huniv_erase, Finset.sum_map]
        convert hb using 2 with q
        dsimp only [a, emb]
        have hne : q.1 ≠ p.1 := (Finset.mem_erase.mp q.2).1
        split_ifs with h
        · exact absurd h hne
        · rfl
      · ext q
        dsimp only [a]
        have hne : q.1 ≠ p.1 := (Finset.mem_erase.mp q.2).1
        split_ifs with h
        · exact absurd h hne
        · rfl
  · have hlt : u < 0 := not_le.mp hu
    simp [simplexFace_def, weightedSimplex_of_lt_zero _ hlt]

/-- Exact face upper bound for `extremalSimplex`:
$g_S(u) \le \frac{|S|}{|S|+1}|\Sigma_S(u)| + \frac{1}{|S|+1}\sum_{p \in S} |F_p(u)|$. -/
theorem extremalSimplex_le_face_bound (S : Finset ℕ) (u : ℝ) :
    (extremalSimplex S u : ℝ) ≤
      ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (weightedSimplex S u).card +
        (1 / ((S.card + 1 : ℕ) : ℝ)) * ∑ p : S, ((simplexFace S u p).card : ℝ) := by
  by_cases hu : 0 ≤ u
  · obtain ⟨A, hA_sub, hA_free, hA_card⟩ := exists_isCornerFree_card_eq_extremalSimplex S hu
    rw [← hA_card, exact_shift_identity_real hA_sub hA_free]
    have hden_nonneg : 0 ≤ 1 / ((S.card + 1 : ℕ) : ℝ) := by positivity
    have hdef_nonneg : 0 ≤ (1 / ((S.card + 1 : ℕ) : ℝ)) * (cornerDefect S u A : ℝ) :=
      mul_nonneg hden_nonneg (Nat.cast_nonneg _)
    have hzero_le : ∀ p : S, (zeroCoordCount S p A : ℝ) ≤ ((simplexFace S u p).card : ℝ) := by
      intro p
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hA_sub)
    have hsum_le :
        ∑ p : S, (zeroCoordCount S p A : ℝ) ≤ ∑ p : S, ((simplexFace S u p).card : ℝ) :=
      Finset.sum_le_sum fun p _ ↦ hzero_le p
    linarith [mul_le_mul_of_nonneg_left hsum_le hden_nonneg]
  · have hlt : u < 0 := not_le.mp hu
    simp [extremalSimplex_of_lt_zero S hlt, weightedSimplex_of_lt_zero S hlt, simplexFace_def]

/-- Each simplex face satisfies $|F_p(u)| = O_S(u^{|S|-1})$ as $u \to \infty$. -/
theorem simplexFace_card_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (p : S) :
    (fun u : ℝ ↦ ((simplexFace S u p).card : ℝ)) =O[Filter.atTop]
      (fun u : ℝ ↦ u ^ (S.card - 1)) := by
  have hS' : ∀ q ∈ S.erase p.1, q.Prime := fun q hq ↦ hS q (Finset.mem_of_mem_erase hq)
  have hcard : (S.erase p.1).card = S.card - 1 := Finset.card_erase_of_mem p.2
  have hbig := weightedSimplex_card_isBigO_pow (S.erase p.1) hS'
  rw [hcard] at hbig
  refine hbig.congr' ?_ Filter.EventuallyEq.rfl
  refine Filter.Eventually.of_forall fun u ↦ ?_
  dsimp only
  exact_mod_cast (card_simplexFace_eq hS u p).symm

/-- Asymptotic upper-bound error for `extremalSimplex`:
`max 0 (g_S(u) - (|S| / (|S| + 1)) * |Σ_S(u)|) = O_S(u^{|S|-1})` as $u \to \infty$. -/
theorem extremalSimplex_upper_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (fun u : ℝ ↦ max 0 ((extremalSimplex S u : ℝ) -
        ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (weightedSimplex S u).card))
      =O[Filter.atTop] (fun u : ℝ ↦ u ^ (S.card - 1)) := by
  have hsum_raw :
      (∑ p : S, fun u : ℝ ↦ ((simplexFace S u p).card : ℝ)) =O[Filter.atTop]
        (fun u : ℝ ↦ u ^ (S.card - 1)) :=
    Asymptotics.IsBigO.sum fun p _ ↦ simplexFace_card_isBigO hS p
  have hsum :
      (fun u : ℝ ↦ (1 / ((S.card + 1 : ℕ) : ℝ)) * ∑ p : S, ((simplexFace S u p).card : ℝ))
        =O[Filter.atTop] (fun u : ℝ ↦ u ^ (S.card - 1)) :=
    (hsum_raw.congr'
      (Filter.Eventually.of_forall fun u ↦ by simp [Finset.sum_apply])
      Filter.EventuallyEq.rfl).const_mul_left _
  rw [Asymptotics.isBigO_iff] at hsum ⊢
  obtain ⟨C, hC⟩ := hsum
  refine ⟨C, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop (0 : ℝ)] with u huC hu0
  have hnonneg :
      0 ≤ (1 / ((S.card + 1 : ℕ) : ℝ)) * ∑ p : S, ((simplexFace S u p).card : ℝ) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at huC
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  refine (max_le hnonneg ?_).trans huC
  linarith [extremalSimplex_le_face_bound S u]

end UpperBound

/-! ### Main Asymptotic Formulas for $g_S(u)$, $F_S(X)$, and $f_S(k)$ -/

section MainTheorem

/-- Main simplex asymptotic:
$g_S(u) = \frac{|S|}{|S|+1}|\Sigma_S(u)| + O_S(u^{|S|-1})$ as $u \to \infty$. -/
theorem extremalSimplex_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (fun u : ℝ ↦ (extremalSimplex S u : ℝ) -
        ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (weightedSimplex S u).card)
      =O[Filter.atTop] (fun u : ℝ ↦ u ^ (S.card - 1)) := by
  refine (extremalSimplex_upper_isBigO hS).congr' ?_ Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun u ↦
    max_eq_right (sub_nonneg.mpr (extremalSimplex_ge_ratio_mul_card S u))

/-- Main smooth-number extremal asymptotic in terms of $\Psi_S(X)$:
$F_S(X) = \frac{|S|}{|S|+1}\Psi_S(X) + O_S((\log X)^{|S|-1})$ as $X \to \infty$. -/
theorem extremalSmoothReal_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (fun X : ℝ ↦ (extremalSmoothReal S X : ℝ) -
        ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (smoothCount S X : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ (Real.log X) ^ (S.card - 1)) := by
  have hcomp := (extremalSimplex_isBigO hS).comp_tendsto Real.tendsto_log_atTop
  refine hcomp.congr' ?_ Filter.EventuallyEq.rfl
  refine Filter.eventually_atTop.mpr ⟨1, fun X hX ↦ ?_⟩
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  dsimp only [Function.comp_apply]
  rw [← extremalSmoothReal_exp hS hlog, ← smoothCount_exp hS hlog,
    Real.exp_log (zero_lt_one.trans_le hX)]

/-- Explicit main smooth-number extremal asymptotic:
$F_S(X) = \frac{|S|}{|S|+1} \kappa_S (\log X)^{|S|} + O_S((\log X)^{|S|-1})$ as $X \to \infty$. -/
theorem extremalSmoothReal_explicit_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (fun X : ℝ ↦ (extremalSmoothReal S X : ℝ) -
        ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * simplexConst S * (Real.log X) ^ S.card)
      =O[Filter.atTop] (fun X : ℝ ↦ (Real.log X) ^ (S.card - 1)) := by
  have h1 := extremalSmoothReal_isBigO hS
  have h2 := (smoothCount_isBigO hS).const_mul_left
    ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ))
  refine (h1.add h2).congr' (Filter.Eventually.of_forall fun X ↦ ?_) Filter.EventuallyEq.rfl
  ring

private lemma le_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty) :
    ∀ k : ℕ, 1 ≤ k → k ≤ smoothSeq S k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact (smoothSeq_one S).ge
  | succ m hm ih =>
    have hlt : smoothSeq S m < smoothSeq S (m + 1) :=
      strictMonoOn_smoothSeq hS hS_ne hm (Nat.le_add_right_of_le hm) (Nat.lt_succ_self m)
    exact Nat.lt_of_le_of_lt ih hlt

private lemma tendsto_smoothSeq_atTop {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) :
    Filter.Tendsto (fun k : ℕ ↦ (smoothSeq S k : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
  refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
  dsimp only
  exact_mod_cast le_smoothSeq hS hS_ne k hk

/-- Sequential extremal asymptotic on the first $k$ $S$-smooth numbers:
$f_S(k) = \frac{|S|}{|S|+1} k + O_S\bigl(k^{(|S|-1)/|S|}\bigr)$ as $k \to \infty$. -/
theorem extremalSmoothSeq_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hr : 2 ≤ S.card) :
    (fun k : ℕ ↦ (extremalSmoothSeq S k : ℝ) -
        ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (k : ℝ))
      =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (((S.card : ℝ) - 1) / (S.card : ℝ))) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have htend := tendsto_smoothSeq_atTop hS hS_ne
  have h1 :
      (fun k : ℕ ↦ (extremalSmoothSeq S k : ℝ) -
          ((S.card : ℝ) / ((S.card + 1 : ℕ) : ℝ)) * (k : ℝ))
        =O[Filter.atTop] (fun k : ℕ ↦ (Real.log (smoothSeq S k)) ^ (S.card - 1)) := by
    refine ((extremalSmoothReal_isBigO hS).comp_tendsto htend).congr' ?_
      Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    dsimp only [Function.comp_apply]
    rw [extremalSmoothReal_smoothSeq hS hS_ne hk, smoothCount_smoothSeq hS hS_ne hk]
  have htheta_comp :=
    (weightedSimplex_card_isTheta hS hS_ne).comp_tendsto Real.tendsto_log_atTop
  have htheta_real :
      (fun X : ℝ ↦ (smoothCount S X : ℝ)) =Θ[Filter.atTop]
        (fun X : ℝ ↦ (Real.log X) ^ S.card) := by
    have hev : ∀ᶠ X : ℝ in Filter.atTop,
        ((fun u ↦ ((weightedSimplex S u).card : ℝ)) ∘ Real.log) X =
          (smoothCount S X : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun X hX ↦ ?_⟩
      dsimp only [Function.comp_apply]
      rw [← smoothCount_exp hS (Real.log_nonneg hX), Real.exp_log (zero_lt_one.trans_le hX)]
    exact ⟨htheta_comp.1.congr' hev Filter.EventuallyEq.rfl,
      htheta_comp.2.congr' Filter.EventuallyEq.rfl hev⟩
  have htheta_seq_comp := htheta_real.comp_tendsto htend
  have htheta_seq :
      (fun k : ℕ ↦ (k : ℝ)) =Θ[Filter.atTop]
        (fun k : ℕ ↦ (Real.log (smoothSeq S k)) ^ S.card) := by
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        ((fun X ↦ (smoothCount S X : ℝ)) ∘ fun k ↦ (smoothSeq S k : ℝ)) k = (k : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      dsimp only [Function.comp_apply]
      rw [smoothCount_smoothSeq hS hS_ne hk]
    exact ⟨htheta_seq_comp.1.congr' hev Filter.EventuallyEq.rfl,
      htheta_seq_comp.2.congr' Filter.EventuallyEq.rfl hev⟩
  have hlog_bigO :
      (fun k : ℕ ↦ (Real.log (smoothSeq S k)) ^ (S.card - 1)) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (((S.card : ℝ) - 1) / (S.card : ℝ))) := by
    obtain ⟨C, hC_pos, hC⟩ := htheta_seq.isBigO_symm.exists_pos
    rw [Asymptotics.isBigO_iff]
    let r : ℕ := S.card
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    let α : ℝ := ((r : ℝ) - 1) / (r : ℝ)
    have hα_nonneg : 0 ≤ α := div_nonneg (by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith) hr_pos.le
    refine ⟨C ^ α, ?_⟩
    filter_upwards [hC.bound, Filter.eventually_ge_atTop 1] with k hkC hk1
    have hseq1 : (1 : ℝ) ≤ (smoothSeq S k : ℝ) := by
      exact_mod_cast smoothSeq_pos hS hS_ne hk1
    have hlog_nonneg : 0 ≤ Real.log (smoothSeq S k) := Real.log_nonneg hseq1
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg hk_nonneg] at hkC
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hk_nonneg _)]
    have hrpow_lhs :
        ((Real.log (smoothSeq S k)) ^ r) ^ α = (Real.log (smoothSeq S k)) ^ (r - 1) := by
      rw [← Real.rpow_natCast (Real.log (smoothSeq S k)) r,
        ← Real.rpow_mul hlog_nonneg]
      have hexp : (r : ℝ) * α = ((r - 1 : ℕ) : ℝ) := by
        dsimp [α]
        rw [mul_div_cancel₀ _ hr_pos.ne', Nat.cast_sub (by omega), Nat.cast_one]
      rw [hexp, Real.rpow_natCast]
    calc
      (Real.log (smoothSeq S k)) ^ (r - 1) = ((Real.log (smoothSeq S k)) ^ r) ^ α :=
        hrpow_lhs.symm
      _ ≤ (C * (k : ℝ)) ^ α :=
        Real.rpow_le_rpow (pow_nonneg hlog_nonneg r) hkC hα_nonneg
      _ = C ^ α * (k : ℝ) ^ α :=
        Real.mul_rpow hC_pos.le hk_nonneg
  exact h1.trans hlog_bigO

end MainTheorem

end Papers.arxiv_2604_15515
