module

/- Source paper attribution (adapted work):
   Adapted from: John M. Campbell, "Group maps on initial intervals",
   arXiv:2610.12087 (arXiv:2610.12087v1), https://arxiv.org/abs/2610.12087v1.
   Copyright (c) 2026 John M. Campbell. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode);
   provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval

/-!
# Triangular Cardinality Lower Bound for the Coprime Rectangle

This module formalizes the combinatorial injection and cardinality lower bound on the coprime
rectangle from Section 2 of John M. Campbell, *Group maps on initial intervals*
(`arXiv:2610.12087v1`).

For an integer $t$, let
$$\mathcal{R}_t = \{(a, b) \in \mathbb{Z}^2 :
  1 \le a \le t,\; 1 \le b \le t - 1,\; \gcd(a, b) = 1\}$$
denote the coprime rectangle and let
$$\Delta_t = \{(x, y) \in \mathbb{Z}^2 : 1 \le x \le y \le t\}$$
denote the upper triangle of cardinality $t(t + 1) / 2$ for $t \ge 0$. Writing
$\delta = \gcd(x, y)$, $x = \delta r$, and $y = \delta s$ for $(x, y) \in \Delta_t$, the GCD-shift
map $F_t(x, y) = (r + (\delta - 1)s, s) = (u, v)$ produces a coprime pair from which $\delta$ and
$(x, y)$ are uniquely recovered by Euclidean division of $u - 1$ by $v$. Adjusting $F_t$ on the
corner $(t, t)$ and along the fiber $v = t$ yields an explicit injection
$\Psi_t : \Delta_t \to \mathcal{R}_t$ whenever $t \ge 5$, proving
$|\mathcal{R}_t| \ge t(t + 1) / 2$.

## Main declarations

- `coprimeRect`, `mem_coprimeRect`, `coprimeRect_eq_empty_of_le_one`:
  the coprime rectangle $\mathcal{R}_t$ and its membership characterization.
- `upperTriangle`, `mem_upperTriangle`, `two_mul_card_upperTriangle`,
  `card_upperTriangle_real`: the upper triangle $\Delta_t$ and its exact triangular
  cardinality $t(t + 1) / 2$ for $t \ge 0$.
- `gcdShiftMap`, `gcdShiftMap_bounds`, `gcdShiftMap_gcd_eq_one`,
  `gcd_eq_one_add_ediv`, `gcd_eq_one_add_floor_div`, `gcdShiftMap_injective`,
  `gcdShiftMap_fst_eq_iff`: the auxiliary coprime shift map $F_t$, Euclidean division
  recovery of $\gcd(x, y)$, injectivity of $F_t$, and the characterization
  $(F_t(x, y))_1 = t \iff (x, y) = (t, t)$.
- `psiPair`, `psiPair_mem_coprimeRect`, `psiMap`, `psiMap_injective`:
  the piecewise map $\Psi_t : \Delta_t \to \mathcal{R}_t$ and its 6-case injectivity proof for
  $t \ge 5$.
- `card_upperTriangle_le_card_coprimeRect`, `two_mul_card_coprimeRect_ge`,
  `card_coprimeRect_ge`: the triangular lower bound $|\mathcal{R}_t| \ge t(t + 1) / 2$ for
  $t \ge 5$.
- `card_coprimeRect_four`, `not_card_coprimeRect_ge_four`,
  `card_coprimeRect_five`: sharpness at $t = 4$ ($|\mathcal{R}_4| = 9 < 10$) and exact
  attainment at $t = 5$ ($|\mathcal{R}_5| = 15$).

## Source correspondence

- Coprime rectangle $\mathcal{R}_t$ (Section 2, lines 202–204): `coprimeRect`.
- Upper triangle $\Delta_t$ (Eq. `\label{defineDeltat}`): `Papers.arxiv_2610_12087.upperTriangle`,
  `two_mul_card_upperTriangle`, `card_upperTriangle_real`.
- Auxiliary map $F_t$ and Euclidean division recovery (Eqs. `\label{xandy}`, `\label{gcdrs1}`,
  `\label{originalFt}`, `\label{rewriteFtxy}`, `\label{fromrleqs}`, `\label{displayEuclidean}`,
  `\label{quotientremainder}`, `\label{Fttt}`): `gcdShiftMap`, `gcdShiftMap_bounds`,
  `gcdShiftMap_gcd_eq_one`, `gcd_eq_one_add_ediv`, `gcd_eq_one_add_floor_div`,
  `Papers.arxiv_2610_12087.gcdShiftMap_injective`, `Papers.arxiv_2610_12087.gcdShiftMap_fst_eq_iff`.
- Piecewise injection $\Psi_t : \Delta_t \to \mathcal{R}_t$ and Lemma 4 (Eqs. `\label{definePsit}`,
  `\label{Psitcolon}`, `\label{equalsfirstcase}`, Lemma `\label{lemtriangular}`):
  `psiPair`, `psiPair_mem_coprimeRect`, `psiMap`, `psiMap_injective`,
  `card_upperTriangle_le_card_coprimeRect`, `two_mul_card_coprimeRect_ge`,
  `Papers.arxiv_2610_12087.card_coprimeRect_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2610_12087

/-! ### Coprime rectangle $\mathcal{R}_t$ -/

/-- The coprime rectangle
$\mathcal{R}_t = \{(a, b) \in \mathbb{Z}^2 : 1 \le a \le t,\; 1 \le b \le t - 1,\; \gcd(a, b) = 1\}$
of ordered pairs of positive integers with first coordinate at most $t$, second coordinate at most
$t - 1$, and greatest common divisor $1$. -/
def coprimeRect (t : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 t ×ˢ Finset.Icc 1 (t - 1)).filter fun p ↦ Int.gcd p.1 p.2 = 1

theorem coprimeRect_def (t : ℤ) :
    coprimeRect t =
      (Finset.Icc 1 t ×ˢ Finset.Icc 1 (t - 1)).filter fun p ↦ Int.gcd p.1 p.2 = 1 :=
  rfl

@[simp, grind =]
theorem mem_coprimeRect {t : ℤ} {p : ℤ × ℤ} :
    p ∈ coprimeRect t ↔ 1 ≤ p.1 ∧ p.1 ≤ t ∧ 1 ≤ p.2 ∧ p.2 ≤ t - 1 ∧ Int.gcd p.1 p.2 = 1 := by
  simp only [coprimeRect, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- When $t \le 1$, the second-coordinate interval $\{1, \dots, t - 1\}$ is empty, so
$\mathcal{R}_t = \emptyset$. -/
theorem coprimeRect_eq_empty_of_le_one {t : ℤ} (ht : t ≤ 1) : coprimeRect t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_coprimeRect] at hp
  omega

/-! ### Upper triangle $\Delta_t$ -/

/-- The upper triangle $\Delta_t = \{(x, y) \in \mathbb{Z}^2 : 1 \le x \le y \le t\}$ of ordered
pairs of integers between $1$ and $t$ in nondecreasing order. -/
def upperTriangle (t : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun p ↦ p.1 ≤ p.2

theorem upperTriangle_def (t : ℤ) :
    upperTriangle t = (Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun p ↦ p.1 ≤ p.2 :=
  rfl

@[simp, grind =]
theorem mem_upperTriangle {t : ℤ} {p : ℤ × ℤ} :
    p ∈ upperTriangle t ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t := by
  simp only [upperTriangle, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma upperTriangle_natCast_succ (n : ℕ) :
    upperTriangle ((n + 1 : ℕ) : ℤ) =
      upperTriangle (n : ℤ) ∪
        (Finset.range (n + 1)).image (fun i : ℕ ↦ ((i : ℤ) + 1, (n : ℤ) + 1)) := by
  ext ⟨x, y⟩
  simp only [mem_upperTriangle, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨hx, hxy, hy⟩
    rcases (show y ≤ (n : ℤ) ∨ y = (n : ℤ) + 1 by omega) with hyn | rfl
    · exact Or.inl ⟨hx, hxy, hyn⟩
    · refine Or.inr ?_
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - 1)
      exact ⟨i, by omega, by omega, rfl⟩
  · rintro (⟨hx, hxy, hy⟩ | ⟨i, hi, rfl, rfl⟩)
    · omega
    · omega

/-- Twice the cardinality of $\Delta_t$ equals $t(t + 1)$ for every nonnegative integer $t$. -/
theorem two_mul_card_upperTriangle {t : ℤ} (ht : 0 ≤ t) :
    2 * ((upperTriangle t).card : ℤ) = t * (t + 1) := by
  lift t to ℕ using ht
  induction t with
  | zero =>
    have hempty : upperTriangle (0 : ℤ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_upperTriangle] at hp
      omega
    simp [hempty]
  | succ n ih =>
    have hinj : Function.Injective (fun i : ℕ ↦ ((i : ℤ) + 1, (n : ℤ) + 1)) := by
      intro a b hab
      have h1 : (a : ℤ) + 1 = (b : ℤ) + 1 := (Prod.mk.inj hab).1
      omega
    have hdisj :
        Disjoint (upperTriangle (n : ℤ))
          ((Finset.range (n + 1)).image (fun i : ℕ ↦ ((i : ℤ) + 1, (n : ℤ) + 1))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_upperTriangle] at hp1
      rw [Finset.mem_image] at hp2
      rcases hp2 with ⟨i, _, rfl⟩
      omega
    rw [upperTriangle_natCast_succ, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
    push_cast
    linarith

/-- Over $\mathbb{R}$, the cardinality of $\Delta_t$ equals $t(t + 1) / 2$ for every integer
$t \ge 0$. -/
theorem card_upperTriangle_real {t : ℤ} (ht : 0 ≤ t) :
    ((upperTriangle t).card : ℝ) = (t : ℝ) * (t + 1) / 2 := by
  have h := congrArg (Int.cast (R := ℝ)) (two_mul_card_upperTriangle ht)
  push_cast at h
  linarith

/-! ### Auxiliary coprime shift map $F_t$ -/

/-- For $(x, y) \in \Delta_t$ with $\delta = \gcd(x, y)$, $r = x / \delta$, and $s = y / \delta$,
the shift map $F_t(x, y) = (r + (\delta - 1)s, s)$. -/
def gcdShiftMap (t : ℤ) (p : upperTriangle t) : ℤ × ℤ :=
  let δ : ℤ := Int.gcd p.1.1 p.1.2
  (p.1.1 / δ + (δ - 1) * (p.1.2 / δ), p.1.2 / δ)

theorem gcdShiftMap_def (t : ℤ) (p : upperTriangle t) :
    gcdShiftMap t p =
      let δ : ℤ := Int.gcd p.1.1 p.1.2
      (p.1.1 / δ + (δ - 1) * (p.1.2 / δ), p.1.2 / δ) :=
  rfl

private lemma upperTriangle_gcd_pos {t : ℤ} (p : upperTriangle t) :
    0 < Int.gcd p.1.1 p.1.2 := by
  have hp := (mem_upperTriangle.mp p.2).1
  have hne : Int.gcd p.1.1 p.1.2 ≠ 0 := Int.gcd_ne_zero_left (by omega)
  omega

private lemma upperTriangle_decomp {t : ℤ} (p : upperTriangle t) :
    let δ : ℤ := Int.gcd p.1.1 p.1.2
    let r : ℤ := p.1.1 / δ
    let s : ℤ := p.1.2 / δ
    1 ≤ δ ∧ δ * r = p.1.1 ∧ δ * s = p.1.2 ∧ 1 ≤ r ∧ r ≤ s ∧ s ≤ p.1.2 ∧ Int.gcd r s = 1 := by
  have ⟨hx1, hxy, _⟩ := mem_upperTriangle.mp p.2
  have hpos : 0 < Int.gcd p.1.1 p.1.2 := upperTriangle_gcd_pos p
  set δ : ℤ := (Int.gcd p.1.1 p.1.2 : ℤ)
  set r : ℤ := p.1.1 / δ
  set s : ℤ := p.1.2 / δ
  have hδ1 : 1 ≤ δ := by omega
  have hxr : δ * r = p.1.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left p.1.1 p.1.2)
  have hys : δ * s = p.1.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right p.1.1 p.1.2)
  have hr1 : 1 ≤ r := by nlinarith
  have hrs : r ≤ s := by nlinarith
  have hsy : s ≤ p.1.2 := by nlinarith
  have hcop : Int.gcd r s = 1 := Int.gcd_ediv_gcd_ediv_gcd hpos
  exact ⟨hδ1, hxr, hys, hr1, hrs, hsy, hcop⟩

/-- Coordinate bounds for $F_t(x, y) = (u, v)$ on $(x, y) \in \Delta_t$: both $u$ and $v$ lie in
$\{1, \dots, y\}$ with $y \le t$. -/
theorem gcdShiftMap_bounds {t : ℤ} (p : upperTriangle t) :
    1 ≤ (gcdShiftMap t p).1 ∧ (gcdShiftMap t p).1 ≤ p.1.2 ∧ p.1.2 ≤ t ∧
      1 ≤ (gcdShiftMap t p).2 ∧ (gcdShiftMap t p).2 ≤ p.1.2 := by
  have ⟨_, _, hyt⟩ := mem_upperTriangle.mp p.2
  obtain ⟨hδ1, _, hys, hr1, hrs, hsy, _⟩ := upperTriangle_decomp p
  dsimp only [gcdShiftMap]
  set δ : ℤ := (Int.gcd p.1.1 p.1.2 : ℤ)
  set r : ℤ := p.1.1 / δ
  set s : ℤ := p.1.2 / δ
  refine ⟨by nlinarith, by nlinarith, hyt, by omega, hsy⟩

/-- For every $(x, y) \in \Delta_t$, the coordinates of $F_t(x, y)$ are relatively prime. -/
theorem gcdShiftMap_gcd_eq_one {t : ℤ} (p : upperTriangle t) :
    Int.gcd (gcdShiftMap t p).1 (gcdShiftMap t p).2 = 1 := by
  obtain ⟨_, _, _, _, _, _, hcop⟩ := upperTriangle_decomp p
  dsimp only [gcdShiftMap]
  rw [Int.gcd_add_mul_right_left]
  exact hcop

/-- Euclidean division of $(F_t(x, y))_1 - 1$ by $(F_t(x, y))_2$ recovers $\gcd(x, y) - 1$, so
$\gcd(x, y) = 1 + ((F_t(x, y))_1 - 1) / (F_t(x, y))_2$. -/
theorem gcd_eq_one_add_ediv {t : ℤ} (p : upperTriangle t) :
    (Int.gcd p.1.1 p.1.2 : ℤ) = 1 + ((gcdShiftMap t p).1 - 1) / (gcdShiftMap t p).2 := by
  obtain ⟨hδ1, _, _, hr1, hrs, _, _⟩ := upperTriangle_decomp p
  dsimp only [gcdShiftMap]
  set δ : ℤ := (Int.gcd p.1.1 p.1.2 : ℤ)
  set r : ℤ := p.1.1 / δ
  set s : ℤ := p.1.2 / δ
  have hrew : r + (δ - 1) * s - 1 = (r - 1) + (δ - 1) * s := by ring
  have hs_ne : s ≠ 0 := by omega
  have hr_div : (r - 1) / s = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [hrew, Int.add_mul_ediv_right _ _ hs_ne, hr_div]
  omega

/-- Floor-division formulation of GCD recovery from $F_t(x, y) = (u, v)$:
$\gcd(x, y) = 1 + \lfloor (u - 1) / v \rfloor$. -/
theorem gcd_eq_one_add_floor_div {t : ℤ} (p : upperTriangle t) :
    (Int.gcd p.1.1 p.1.2 : ℤ) =
      1 + ⌊(((gcdShiftMap t p).1 : ℝ) - 1) / ((gcdShiftMap t p).2 : ℝ)⌋ := by
  have hv : 0 ≤ (gcdShiftMap t p).2 := by
    have hb := gcdShiftMap_bounds p
    omega
  have hsub : (((gcdShiftMap t p).1 : ℝ) - 1) = (((gcdShiftMap t p).1 - 1 : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hsub, Int.floor_div_cast_of_nonneg hv, Int.floor_intCast]
  exact gcd_eq_one_add_ediv p

/-- The auxiliary shift map $F_t$ on $\Delta_t$ is injective for every integer $t$. -/
theorem gcdShiftMap_injective (t : ℤ) : Function.Injective (gcdShiftMap t) := by
  intro p q hpq
  have hδ : (Int.gcd p.1.1 p.1.2 : ℤ) = (Int.gcd q.1.1 q.1.2 : ℤ) := by
    rw [gcd_eq_one_add_ediv p, gcd_eq_one_add_ediv q, hpq]
  obtain ⟨_, hxp, hyp, _, _, _, _⟩ := upperTriangle_decomp p
  obtain ⟨_, hxq, hyq, _, _, _, _⟩ := upperTriangle_decomp q
  have hs : p.1.2 / (Int.gcd p.1.1 p.1.2 : ℤ) = q.1.2 / (Int.gcd q.1.1 q.1.2 : ℤ) :=
    congrArg Prod.snd hpq
  have hu :
      p.1.1 / (Int.gcd p.1.1 p.1.2 : ℤ) +
          ((Int.gcd p.1.1 p.1.2 : ℤ) - 1) * (p.1.2 / (Int.gcd p.1.1 p.1.2 : ℤ)) =
        q.1.1 / (Int.gcd q.1.1 q.1.2 : ℤ) +
          ((Int.gcd q.1.1 q.1.2 : ℤ) - 1) * (q.1.2 / (Int.gcd q.1.1 q.1.2 : ℤ)) :=
    congrArg Prod.fst hpq
  rw [hs] at hu
  nth_rw 2 [hδ] at hu
  have hr : p.1.1 / (Int.gcd p.1.1 p.1.2 : ℤ) = q.1.1 / (Int.gcd q.1.1 q.1.2 : ℤ) := by
    linarith
  apply Subtype.ext
  apply Prod.ext
  · rw [← hxp, ← hxq, hr, hδ]
  · rw [← hyp, ← hyq, hs, hδ]

/-- For $(x, y) \in \Delta_t$, the first coordinate of $F_t(x, y)$ equals $t$ if and only if
$(x, y) = (t, t)$. -/
theorem gcdShiftMap_fst_eq_iff {t : ℤ} (p : upperTriangle t) :
    (gcdShiftMap t p).1 = t ↔ p.1 = (t, t) := by
  have ⟨hx1, hxy, hyt⟩ := mem_upperTriangle.mp p.2
  obtain ⟨hδ1, hxr, hys, hr1, hrs, _, hcop⟩ := upperTriangle_decomp p
  constructor
  · intro hu
    dsimp only [gcdShiftMap] at hu
    set δ : ℤ := (Int.gcd p.1.1 p.1.2 : ℤ)
    set r : ℤ := p.1.1 / δ
    set s : ℤ := p.1.2 / δ
    have hy_eq : p.1.2 = t := by nlinarith
    have hrs_eq : r = s := by nlinarith
    rw [hrs_eq, Int.gcd_self] at hcop
    have hs_eq : s = 1 := by omega
    have hr_eq : r = 1 := by omega
    have hx_eq : p.1.1 = t := by nlinarith
    exact Prod.ext hx_eq hy_eq
  · intro hp
    have hx_eq : p.1.1 = t := congrArg Prod.fst hp
    have hy_eq : p.1.2 = t := congrArg Prod.snd hp
    dsimp only [gcdShiftMap]
    rw [hx_eq, hy_eq, Int.gcd_self]
    have ht_abs : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg (by omega)
    rw [ht_abs, Int.ediv_self (by omega)]
    ring

/-! ### Piecewise injection $\Psi_t : \Delta_t \to \mathcal{R}_t$ and the triangular bound -/

/-- Piecewise coordinate formula for $\Psi_t$ on $(x, y) \in \Delta_t$, mapping $(t, t)$ to
$(t - 1, t - 2)$, pairs with second $F_t$-coordinate $t$ to $(t, (F_t(x, y))_1)$, and all other
pairs to $F_t(x, y)$. -/
def psiPair (t : ℤ) (p : upperTriangle t) : ℤ × ℤ :=
  if p.1 = (t, t) then (t - 1, t - 2)
  else if (gcdShiftMap t p).2 = t then (t, (gcdShiftMap t p).1)
  else gcdShiftMap t p

theorem psiPair_def (t : ℤ) (p : upperTriangle t) :
    psiPair t p =
      if p.1 = (t, t) then (t - 1, t - 2)
      else if (gcdShiftMap t p).2 = t then (t, (gcdShiftMap t p).1)
      else gcdShiftMap t p :=
  rfl

/-- Whenever $t \ge 3$, every image $\Psi_t(x, y)$ of $(x, y) \in \Delta_t$ lies in the coprime
rectangle $\mathcal{R}_t$. -/
theorem psiPair_mem_coprimeRect {t : ℤ} (ht : 3 ≤ t) (p : upperTriangle t) :
    psiPair t p ∈ coprimeRect t := by
  rw [psiPair_def]
  split_ifs with hptt hvt
  · rw [mem_coprimeRect]
    have hcop : Int.gcd (t - 1) (t - 2) = 1 := by
      have hrew : t - 1 = 1 + 1 * (t - 2) := by ring
      rw [hrew, Int.gcd_add_mul_right_left, Int.gcd_one_left]
    refine ⟨by omega, by omega, by omega, by omega, hcop⟩
  · rw [mem_coprimeRect]
    have ⟨hu1, huy, hyt, _, _⟩ := gcdShiftMap_bounds p
    have hu_ne_t : (gcdShiftMap t p).1 ≠ t :=
      fun hut ↦ hptt ((gcdShiftMap_fst_eq_iff p).mp hut)
    have hcop : Int.gcd t (gcdShiftMap t p).1 = 1 := by
      have hcop0 := gcdShiftMap_gcd_eq_one p
      rw [hvt, Int.gcd_comm] at hcop0
      exact hcop0
    refine ⟨by omega, le_rfl, hu1, by omega, hcop⟩
  · rw [mem_coprimeRect]
    have ⟨hu1, huy, hyt, hv1, hvy⟩ := gcdShiftMap_bounds p
    exact ⟨hu1, by omega, hv1, by omega, gcdShiftMap_gcd_eq_one p⟩

/-- For $t \ge 5$, the piecewise map $\Psi_t : \Delta_t \to \mathcal{R}_t$ valued in the coprime
rectangle. -/
def psiMap {t : ℤ} (ht : 5 ≤ t) (p : upperTriangle t) : coprimeRect t :=
  ⟨psiPair t p, psiPair_mem_coprimeRect (by omega) p⟩

theorem psiMap_def {t : ℤ} (ht : 5 ≤ t) (p : upperTriangle t) :
    psiMap ht p = ⟨psiPair t p, psiPair_mem_coprimeRect (by omega) p⟩ :=
  rfl

@[simp, grind =]
theorem coe_psiMap {t : ℤ} (ht : 5 ≤ t) (p : upperTriangle t) :
    (psiMap ht p : ℤ × ℤ) = psiPair t p :=
  rfl

private lemma gcdShiftMap_ne_pred_pair {t : ℤ} (ht : 5 ≤ t) (p : upperTriangle t) :
    gcdShiftMap t p ≠ (t - 1, t - 2) := by
  intro h
  have hδ : (Int.gcd p.1.1 p.1.2 : ℤ) = 2 := by
    have hed := gcd_eq_one_add_ediv p
    rw [h] at hed
    dsimp only at hed
    have hdiv : (t - 1 - 1) / (t - 2) = 1 := by
      have hrew : t - 1 - 1 = t - 2 := by ring
      rw [hrew]
      exact Int.ediv_self (by omega)
    omega
  obtain ⟨_, _, hys, _, _, _, _⟩ := upperTriangle_decomp p
  have hs : p.1.2 / (Int.gcd p.1.1 p.1.2 : ℤ) = t - 2 := congrArg Prod.snd h
  have hy_eq : p.1.2 = 2 * (t - 2) := by
    calc
      p.1.2 = (Int.gcd p.1.1 p.1.2 : ℤ) * (p.1.2 / (Int.gcd p.1.1 p.1.2 : ℤ)) := hys.symm
      _ = 2 * (t - 2) := by rw [hs, hδ]
  have hyt : p.1.2 ≤ t := (mem_upperTriangle.mp p.2).2.2
  omega

/-- For every integer $t \ge 5$, the piecewise map $\Psi_t : \Delta_t \to \mathcal{R}_t$ is
injective. -/
theorem psiMap_injective {t : ℤ} (ht : 5 ≤ t) : Function.Injective (psiMap ht) := by
  intro p q hpq
  have hpair : psiPair t p = psiPair t q := congrArg Subtype.val hpq
  rw [psiPair_def, psiPair_def] at hpair
  by_cases hp1 : p.1 = (t, t)
  · rw [ite_eq_left hp1] at hpair
    by_cases hq1 : q.1 = (t, t)
    · -- Case 1: p.1 = (t, t) and q.1 = (t, t)
      exact Subtype.ext (hp1.trans hq1.symm)
    · rw [ite_eq_right hq1] at hpair
      by_cases hq2 : (gcdShiftMap t q).2 = t
      · -- Cases 1 & 2: (t - 1, t - 2) = (t, u_q)
        rw [ite_eq_left hq2] at hpair
        have h1 : t - 1 = t := congrArg Prod.fst hpair
        omega
      · -- Cases 1 & 3: (t - 1, t - 2) = F_t(q)
        rw [ite_eq_right hq2] at hpair
        exact False.elim (gcdShiftMap_ne_pred_pair ht q hpair.symm)
  · rw [ite_eq_right hp1] at hpair
    by_cases hp2 : (gcdShiftMap t p).2 = t
    · rw [ite_eq_left hp2] at hpair
      by_cases hq1 : q.1 = (t, t)
      · -- Cases 1 & 2 (symmetric): (t, u_p) = (t - 1, t - 2)
        rw [ite_eq_left hq1] at hpair
        have h1 : t = t - 1 := congrArg Prod.fst hpair
        omega
      · rw [ite_eq_right hq1] at hpair
        by_cases hq2 : (gcdShiftMap t q).2 = t
        · -- Case 2: (t, u_p) = (t, u_q) with v_p = t and v_q = t
          rw [ite_eq_left hq2] at hpair
          apply gcdShiftMap_injective t
          exact Prod.ext (congrArg Prod.snd hpair) (hp2.trans hq2.symm)
        · -- Cases 2 & 3: (t, u_p) = F_t(q) with q.1 ≠ (t, t)
          rw [ite_eq_right hq2] at hpair
          have hq_fst : (gcdShiftMap t q).1 = t := (congrArg Prod.fst hpair).symm
          exact False.elim (hq1 ((gcdShiftMap_fst_eq_iff q).mp hq_fst))
    · rw [ite_eq_right hp2] at hpair
      by_cases hq1 : q.1 = (t, t)
      · -- Cases 1 & 3 (symmetric): F_t(p) = (t - 1, t - 2)
        rw [ite_eq_left hq1] at hpair
        exact False.elim (gcdShiftMap_ne_pred_pair ht p hpair)
      · rw [ite_eq_right hq1] at hpair
        by_cases hq2 : (gcdShiftMap t q).2 = t
        · -- Cases 2 & 3 (symmetric): F_t(p) = (t, u_q) with p.1 ≠ (t, t)
          rw [ite_eq_left hq2] at hpair
          have hp_fst : (gcdShiftMap t p).1 = t := congrArg Prod.fst hpair
          exact False.elim (hp1 ((gcdShiftMap_fst_eq_iff p).mp hp_fst))
        · -- Case 3: F_t(p) = F_t(q)
          rw [ite_eq_right hq2] at hpair
          exact gcdShiftMap_injective t hpair

/-- For every integer $t \ge 5$, the upper triangle $\Delta_t$ has cardinality at most that of the
coprime rectangle $\mathcal{R}_t$. -/
theorem card_upperTriangle_le_card_coprimeRect {t : ℤ} (ht : 5 ≤ t) :
    (upperTriangle t).card ≤ (coprimeRect t).card := by
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (psiMap ht) (psiMap_injective ht)

/-- Integer-form triangular lower bound: for every integer $t \ge 5$,
$t(t + 1) \le 2 |\mathcal{R}_t|$. -/
theorem two_mul_card_coprimeRect_ge {t : ℤ} (ht : 5 ≤ t) :
    t * (t + 1) ≤ 2 * ((coprimeRect t).card : ℤ) := by
  have htri : 2 * ((upperTriangle t).card : ℤ) = t * (t + 1) :=
    two_mul_card_upperTriangle (by omega)
  have hle : ((upperTriangle t).card : ℤ) ≤ ((coprimeRect t).card : ℤ) :=
    Nat.cast_le.mpr (card_upperTriangle_le_card_coprimeRect ht)
  omega

/-- Real-valued triangular lower bound: for every integer $t \ge 5$,
$t(t + 1) / 2 \le |\mathcal{R}_t|$. -/
theorem card_coprimeRect_ge {t : ℤ} (ht : 5 ≤ t) :
    (t : ℝ) * (t + 1) / 2 ≤ ((coprimeRect t).card : ℝ) := by
  rw [← card_upperTriangle_real (by omega)]
  exact Nat.cast_le.mpr (card_upperTriangle_le_card_coprimeRect ht)

/-! ### Sharpness at $t = 4$ and exactness at $t = 5$ -/

/-- At $t = 4$, the coprime rectangle $\mathcal{R}_4$ has cardinality $9$. -/
theorem card_coprimeRect_four : (coprimeRect 4).card = 9 := by
  decide

/-- The bound $t(t + 1) / 2 \le |\mathcal{R}_t|$ fails at $t = 4$, since
$4 \cdot 5 / 2 = 10 > 9 = |\mathcal{R}_4|$. -/
theorem not_card_coprimeRect_ge_four :
    ¬ ((4 : ℝ) * (4 + 1) / 2 ≤ ((coprimeRect 4).card : ℝ)) := by
  rw [card_coprimeRect_four]
  norm_num

/-- At $t = 5$, the coprime rectangle $\mathcal{R}_5$ has cardinality $15 = 5 \cdot 6 / 2$, so the
triangular lower bound holds with equality. -/
theorem card_coprimeRect_five : (coprimeRect 5).card = 15 := by
  decide

end Papers.arxiv_2610_12087
