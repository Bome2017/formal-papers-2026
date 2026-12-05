module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "Sharp Bounds for Discrete
   Cube Skeletons", arXiv:2607.15502v2, https://arxiv.org/abs/2607.15502. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_15502.Defs

import Papers.arxiv_2607_15502.LowerBound
import Papers.arxiv_2607_15502.UpperBound

/-!
# Sharp Endpoint Bounds and Planar Square-Boundary Corollary for Discrete Cube Skeleta

This module combines the local--global strong-induction lower bound and the base-$h$ zero-digit
carrier construction to establish the two-sided endpoint cardinality theorem
$c_{n,k} N^{1 - (n - k)/(2n^2)} \le F_{n,k}(N) \le C_{n,k} N^{1 - (n - k)/(2n^2)}$ for filled
axis-parallel discrete $k$-skeleta in $\mathbb{Z}^n$ ($0 \le k < n$), proves the optimality of the
exponent $1 - (n - k)/(2n^2)$, derives the planar square-boundary corollary ($n = 2$, $k = 1$,
exponent $7/8$) and its sharpness, and records exact small-$N$ evaluations together with explicit
multi-center planar and spatial witnesses, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.15502».endpoint_skeleton_card_bounds`: for $0 \le k < n$, existence of
  constants $c, C > 0$ such that
  $c\,N^{1 - (n - k)/(2n^2)} \le F_{n,k}(N) \le C\,N^{1 - (n - k)/(2n^2)}$ for all $N \ge 1$.
* `Papers.«arxiv-2607.15502».skeleton_exponent_sharp`: no exponent
  $\theta > 1 - (n - k)/(2n^2)$ admits a uniform positive constant lower bound
  $c\,N^\theta \le F_{n,k}(N)$ for all $N \ge 1$.
* `Papers.«arxiv-2607.15502».planar_square_boundary_lower`,
  `Papers.«arxiv-2607.15502».planar_square_boundary_upper`,
  `Papers.«arxiv-2607.15502».planar_square_boundary_exponent_sharp`: the planar square-boundary
  lower bound $|B| \ge c\,|S|^{7/8}$, matching upper-bound family, and sharpness of $7/8$.
* `Papers.«arxiv-2607.15502».minSkeletonCard_zero_one`,
  `Papers.«arxiv-2607.15502».minSkeletonCard_two_one_one`,
  `Papers.«arxiv-2607.15502».skeletonExponent_three_one`,
  `Papers.«arxiv-2607.15502».skeletonExponent_three_two`: exact benchmark values
  $F_{n,0}(1) = 2^n$, $F_{2,1}(1) = 8$, $\beta(3,1) = 8/9$, and $\beta(3,2) = 17/18$.
* `Papers.«arxiv-2607.15502».exists_planar_four_centers_square_boundary_witness`,
  `Papers.«arxiv-2607.15502».exists_spatial_edge_skeleton_bounds`,
  `Papers.«arxiv-2607.15502».exists_spatial_cube_boundary_bounds`: multi-center planar and spatial
  non-vacuity witnesses with genuine skeleton overlap and two-sided bounds.

## Source correspondence

In `main.tex` (`arXiv:2607.15502v2`):
* Section 1, `\label{thm:main}` and Section 5, proof of `\label{thm:main}`:
  `endpoint_skeleton_card_bounds`, `skeleton_exponent_sharp`.
* Section 1, planar square-boundary specialization following `\label{thm:main}`:
  `planar_square_boundary_lower`, `planar_square_boundary_upper`,
  `planar_square_boundary_exponent_sharp`, `minSkeletonCard_two_one_one`,
  `exists_planar_four_centers_square_boundary_witness`.
* Section 1, vertex specialization and three-dimensional specializations of `\label{thm:main}`:
  `minSkeletonCard_zero_one`, `skeletonExponent_three_one`,
  `skeletonExponent_three_two`, `exists_spatial_edge_skeleton_bounds`,
  `exists_spatial_cube_boundary_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15502

/-! ### Asymptotic power comparison helper -/

/-- Whenever `0 < c`, `0 < C`, and `β < θ`, there exists a positive integer `N ≥ 1` for which
`C * N ^ β < c * N ^ θ`. -/
private lemma exists_nat_one_le_mul_rpow_lt {c C β θ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hβθ : β < θ) :
    ∃ N : ℕ, 1 ≤ N ∧ C * (N : ℝ) ^ β < c * (N : ℝ) ^ θ := by
  have hδ : 0 < θ - β := sub_pos.mpr hβθ
  have hCc_pos : 0 < C / c := div_pos hC hc
  let x : ℝ := (C / c) ^ (1 / (θ - β))
  have hx_nn : 0 ≤ x := Real.rpow_nonneg hCc_pos.le _
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 x)
  have h1_lt_N : (1 : ℝ) < (N : ℝ) := (le_max_left 1 x).trans_lt hN_gt
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_one : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.mp hN_pos)
  have hx_lt_N : x < (N : ℝ) := (le_max_right 1 x).trans_lt hN_gt
  have hrpow : x ^ (θ - β) < (N : ℝ) ^ (θ - β) := Real.rpow_lt_rpow hx_nn hx_lt_N hδ
  have hx_pow : x ^ (θ - β) = C / c := by
    change ((C / c) ^ (1 / (θ - β))) ^ (θ - β) = C / c
    rw [← Real.rpow_mul hCc_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  rw [hx_pow] at hrpow
  have hC_lt : C < c * (N : ℝ) ^ (θ - β) := by
    have hmul : C < (N : ℝ) ^ (θ - β) * c := (div_lt_iff₀ hc).mp hrpow
    linarith
  have hNβ_pos : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hN_pos β
  refine ⟨N, hN_one, ?_⟩
  calc
    C * (N : ℝ) ^ β < (c * (N : ℝ) ^ (θ - β)) * (N : ℝ) ^ β :=
      mul_lt_mul_of_pos_right hC_lt hNβ_pos
    _ = c * ((N : ℝ) ^ (θ - β) * (N : ℝ) ^ β) := by ring
    _ = c * (N : ℝ) ^ (θ - β + β) := by rw [← Real.rpow_add hN_pos]
    _ = c * (N : ℝ) ^ θ := by rw [sub_add_cancel]

/-! ### Main two-sided endpoint cardinality theorem and sharpness -/

/-- For fixed integers `0 ≤ k < n`, there exist positive constants `c > 0` and `C > 0` depending
only on `n` and `k` such that for every integer `N ≥ 1`, the minimum cardinality
`minSkeletonCard n k N` of a finite lattice set in `ℤⁿ` containing a filled axis-parallel discrete
`k`-skeleton of positive integer half-side around each point of some `N`-element center set
satisfies `c * N ^ (1 - (n - k) / (2n^2)) ≤ minSkeletonCard n k N ≤
C * N ^ (1 - (n - k) / (2n^2))`. -/
theorem endpoint_skeleton_card_bounds {n k : ℕ} (hkn : k < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      c * (N : ℝ) ^ (1 - ((n : ℝ) - (k : ℝ)) / (2 * (n : ℝ) ^ 2)) ≤
        (minSkeletonCard n k N : ℝ) ∧
      (minSkeletonCard n k N : ℝ) ≤
        C * (N : ℝ) ^ (1 - ((n : ℝ) - (k : ℝ)) / (2 * (n : ℝ) ^ 2)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_const_minSkeletonCard_lower hkn
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_const_minSkeletonCard_upper hkn
  refine ⟨c, C, hc_pos, hC_pos, fun N hN ↦ ?_⟩
  rw [← skeletonExponent_def n k]
  exact ⟨hc N hN, hC N hN⟩

/-- Sharpness of the endpoint skeleton exponent `1 - (n - k) / (2n^2)`: for fixed integers
`0 ≤ k < n` and any exponent `θ > 1 - (n - k) / (2n^2)`, there is no positive constant `c > 0`
such that `c * N ^ θ ≤ minSkeletonCard n k N` holds for all positive integers `N ≥ 1`. -/
theorem skeleton_exponent_sharp {n k : ℕ} (hkn : k < n) {θ : ℝ}
    (hθ : 1 - ((n : ℝ) - (k : ℝ)) / (2 * (n : ℝ) ^ 2) < θ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      c * (N : ℝ) ^ θ ≤ (minSkeletonCard n k N : ℝ) := by
  rintro ⟨c, hc_pos, hc⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_const_minSkeletonCard_upper hkn
  rw [← skeletonExponent_def n k] at hθ
  obtain ⟨N, hN, hlt⟩ := exists_nat_one_le_mul_rpow_lt hc_pos hC_pos hθ
  have hle : c * (N : ℝ) ^ θ ≤ C * (N : ℝ) ^ skeletonExponent n k :=
    (hc N hN).trans (hC N hN)
  linarith

/-! ### Planar square-boundary corollary and sharpness -/

/-- Planar square-boundary lower bound: there exists an absolute constant `c > 0` such that if
`B, S ⊆ ℤ²` are finite lattice sets and every center `x ∈ S` admits a positive integer half-side
`r ≥ 1` whose square boundary `discreteCubeSkeleton 1 x r` is contained in `B`, then
`c * |S| ^ (7 / 8) ≤ |B|`. -/
theorem planar_square_boundary_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ B S : Finset (Fin 2 → ℤ),
      (∀ x ∈ S, ∃ r : ℕ, 1 ≤ r ∧ discreteCubeSkeleton 1 x r ⊆ B) →
        c * (S.card : ℝ) ^ ((7 : ℝ) / 8) ≤ (B.card : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_const_skeleton_card_lower_exists_radius (by omega : 1 < 2)
  rw [skeletonExponent_two_one] at hc
  exact ⟨c, hc_pos, hc⟩

/-- Planar square-boundary upper-bound construction: there exists an absolute constant `C > 0`
such that for every integer `N ≥ 1`, there exist finite sets `B, S ⊆ ℤ²` with `|S| = N` such that
each `x ∈ S` admits a positive integer half-side `r ≥ 1` with `discreteCubeSkeleton 1 x r ⊆ B`
and `|B| ≤ C * N ^ (7 / 8)`. -/
theorem planar_square_boundary_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ B S : Finset (Fin 2 → ℤ), S.card = N ∧
        (∀ x ∈ S, ∃ r : ℕ, 1 ≤ r ∧ discreteCubeSkeleton 1 x r ⊆ B) ∧
        (B.card : ℝ) ≤ C * (N : ℝ) ^ ((7 : ℝ) / 8) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_const_minSkeletonCard_upper (by omega : 1 < 2)
  rw [skeletonExponent_two_one] at hC
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  obtain ⟨B, S, r, hScard, hr, hB, hBcard⟩ :=
    exists_admissible_eq_minSkeletonCard (by omega : 1 ≤ 2) 1 N
  refine ⟨B, S, hScard, fun x hx ↦ ⟨r x, hr x hx, hB x hx⟩, ?_⟩
  rw [hBcard]
  exact hC N hN

/-- Sharpness of the planar square-boundary exponent `7 / 8`: for any exponent `θ > 7 / 8`, there
is no positive constant `c > 0` such that `c * |S| ^ θ ≤ |B|` holds for all finite sets
`B, S ⊆ ℤ²` containing a square boundary of positive integer half-side around every `x ∈ S`. -/
theorem planar_square_boundary_exponent_sharp {θ : ℝ} (hθ : (7 : ℝ) / 8 < θ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ B S : Finset (Fin 2 → ℤ),
      (∀ x ∈ S, ∃ r : ℕ, 1 ≤ r ∧ discreteCubeSkeleton 1 x r ⊆ B) →
        c * (S.card : ℝ) ^ θ ≤ (B.card : ℝ) := by
  rintro ⟨c, hc_pos, hc⟩
  obtain ⟨C, hC_pos, hC⟩ := planar_square_boundary_upper
  obtain ⟨N, hN, hlt⟩ := exists_nat_one_le_mul_rpow_lt hc_pos hC_pos hθ
  obtain ⟨B, S, hScard, hBS, hB_le⟩ := hC N hN
  have hc_le : c * (N : ℝ) ^ θ ≤ (B.card : ℝ) := by
    rw [← hScard]
    exact hc B S hBS
  linarith

/-! ### Exact benchmark evaluations and multi-center witnesses -/

/-- In any positive ambient dimension `1 ≤ n`, the minimum size of a finite lattice set in `ℤⁿ`
containing the `0`-skeleton (vertex set) of positive integer half-side around a single center is
`2 ^ n`. -/
theorem minSkeletonCard_zero_one {n : ℕ} (hn : 1 ≤ n) :
    minSkeletonCard n 0 1 = 2 ^ n := by
  apply le_antisymm
  · have hle := minSkeletonCard_le_of_card_eq
      (B := discreteCubeSkeleton 0 (0 : Fin n → ℤ) 1)
      (S := ({(0 : Fin n → ℤ)} : Finset (Fin n → ℤ)))
      (r := fun _ ↦ 1)
      (Finset.card_singleton (0 : Fin n → ℤ))
      (fun _ _ ↦ le_rfl)
      (fun x hx ↦ by rw [Finset.mem_singleton.mp hx])
    exact hle.trans_eq (card_discreteCubeSkeleton_zero (0 : Fin n → ℤ) le_rfl)
  · refine (le_minSkeletonCard_iff hn).mpr fun B S r hS hr hB ↦ ?_
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    calc
      2 ^ n = (discreteCubeSkeleton 0 x (r x)).card :=
        (card_discreteCubeSkeleton_zero x (hr x hx)).symm
      _ ≤ B.card := Finset.card_le_card (hB x hx)

/-- The minimum size of a finite planar lattice set in `ℤ²` containing a square boundary of
positive integer half-side around a single center is `8`. -/
@[simp, grind =]
theorem minSkeletonCard_two_one_one : minSkeletonCard 2 1 1 = 8 := by
  apply le_antisymm
  · have hle := minSkeletonCard_le_of_card_eq
      (B := discreteCubeSkeleton 1 (0 : Fin 2 → ℤ) 1)
      (S := ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)))
      (r := fun _ ↦ 1)
      (Finset.card_singleton (0 : Fin 2 → ℤ))
      (fun _ _ ↦ le_rfl)
      (fun x hx ↦ by rw [Finset.mem_singleton.mp hx])
    have hcard : (discreteCubeSkeleton 1 (0 : Fin 2 → ℤ) 1).card = 8 := by
      simpa using card_discreteCubeSkeleton_two_one (0 : Fin 2 → ℤ) le_rfl
    exact hle.trans_eq hcard
  · refine (le_minSkeletonCard_iff (by omega : 1 ≤ 2)).mpr fun B S r hS hr hB ↦ ?_
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hrx : 1 ≤ r x := hr x hx
    have hcard : (discreteCubeSkeleton 1 x (r x)).card = 8 * r x :=
      card_discreteCubeSkeleton_two_one x hrx
    have hsub : (discreteCubeSkeleton 1 x (r x)).card ≤ B.card := Finset.card_le_card (hB x hx)
    omega

/-- For spatial cube edge skeleta (`n = 3`, `k = 1`), the endpoint scaling exponent equals
`8 / 9`. -/
@[simp, grind =]
theorem skeletonExponent_three_one : skeletonExponent 3 1 = 8 / 9 := by
  rw [skeletonExponent_def]
  norm_num

/-- For spatial cube surface boundaries (`n = 3`, `k = 2`), the endpoint scaling exponent equals
`17 / 18`. -/
@[simp, grind =]
theorem skeletonExponent_three_two : skeletonExponent 3 2 = 17 / 18 := by
  rw [skeletonExponent_def]
  norm_num

/-- Helper constructor for planar lattice points `(a, b) ∈ ℤ²`. -/
private def planarPt (a b : ℤ) : Fin 2 → ℤ :=
  fun i ↦ if i = 0 then a else b

private lemma planarPt_ne {a₁ b₁ a₂ b₂ : ℤ} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    planarPt a₁ b₁ ≠ planarPt a₂ b₂ := by
  intro heq
  rcases h with ha | hb
  · exact ha (congr_fun heq 0)
  · exact hb (congr_fun heq 1)

/-- Explicit multi-center planar witness: there exist a universal planar constant `c > 0`, a
four-center set `S ⊆ ℤ²`, a non-constant positive integer radius assignment `r` taking both values
`1` and `2` on `S`, and an overlapping carrier `B ⊆ ℤ²` containing `discreteCubeSkeleton 1 x (r x)`
for all `x ∈ S` such that `16 ≤ |B| < ∑_{x ∈ S} |discreteCubeSkeleton 1 x (r x)|` and
`c * |S| ^ (7 / 8) ≤ |B|`. -/
theorem exists_planar_four_centers_square_boundary_witness :
    ∃ c : ℝ, 0 < c ∧
      (∀ B' S' : Finset (Fin 2 → ℤ),
        (∀ x ∈ S', ∃ r : ℕ, 1 ≤ r ∧ discreteCubeSkeleton 1 x r ⊆ B') →
          c * (S'.card : ℝ) ^ ((7 : ℝ) / 8) ≤ (B'.card : ℝ)) ∧
      ∃ (B S : Finset (Fin 2 → ℤ)) (r : (Fin 2 → ℤ) → ℕ),
        S.card = 4 ∧
        (∀ x ∈ S, 1 ≤ r x) ∧
        (∃ x ∈ S, r x = 1) ∧
        (∃ x ∈ S, 2 ≤ r x) ∧
        (∀ x ∈ S, discreteCubeSkeleton 1 x (r x) ⊆ B) ∧
        c * (S.card : ℝ) ^ ((7 : ℝ) / 8) ≤ (B.card : ℝ) ∧
        16 ≤ B.card ∧
        B.card < ∑ x ∈ S, (discreteCubeSkeleton 1 x (r x)).card := by
  obtain ⟨c, hc_pos, hc⟩ := planar_square_boundary_lower
  refine ⟨c, hc_pos, hc, ?_⟩
  let x₀ : Fin 2 → ℤ := planarPt 0 0
  let x₁ : Fin 2 → ℤ := planarPt 2 0
  let x₂ : Fin 2 → ℤ := planarPt 0 2
  let x₃ : Fin 2 → ℤ := planarPt 1 1
  have hx01 : x₀ ≠ x₁ := planarPt_ne (Or.inl (by omega))
  have hx02 : x₀ ≠ x₂ := planarPt_ne (Or.inr (by omega))
  have hx03 : x₀ ≠ x₃ := planarPt_ne (Or.inl (by omega))
  have hx12 : x₁ ≠ x₂ := planarPt_ne (Or.inl (by omega))
  have hx13 : x₁ ≠ x₃ := planarPt_ne (Or.inl (by omega))
  have hx23 : x₂ ≠ x₃ := planarPt_ne (Or.inl (by omega))
  let S : Finset (Fin 2 → ℤ) := {x₀, x₁, x₂, x₃}
  have hS_card : S.card = 4 := by
    change (insert x₀ (insert x₁ (insert x₂ ({x₃} : Finset (Fin 2 → ℤ))))).card = 4
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hx23]
    · simp [hx12, hx13]
    · simp [hx01, hx02, hx03]
  let r : (Fin 2 → ℤ) → ℕ := fun x ↦ if x = x₃ then 2 else 1
  have hr_pos : ∀ x ∈ S, 1 ≤ r x := by
    intro x _
    change 1 ≤ (if x = x₃ then 2 else 1)
    split_ifs <;> omega
  have hx₀_mem : x₀ ∈ S := by simp [S]
  have hx₁_mem : x₁ ∈ S := by simp [S]
  have hx₃_mem : x₃ ∈ S := by simp [S]
  have hr_x₀ : r x₀ = 1 := ite_eq_right hx03
  have hr_x₁ : r x₁ = 1 := ite_eq_right hx13
  have hr_x₃ : r x₃ = 2 := ite_eq_left rfl
  let f : (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := fun x ↦ discreteCubeSkeleton 1 x (r x)
  let B : Finset (Fin 2 → ℤ) := S.biUnion f
  have hB_sub : ∀ x ∈ S, discreteCubeSkeleton 1 x (r x) ⊆ B :=
    fun x hx ↦ Finset.subset_biUnion_of_mem f hx
  have hB_ge : 16 ≤ B.card := by
    have hcard3 : (discreteCubeSkeleton 1 x₃ (r x₃)).card = 16 := by
      rw [hr_x₃, card_discreteCubeSkeleton_two_one x₃ (by omega : 1 ≤ 2)]
    exact hcard3 ▸ Finset.card_le_card (hB_sub x₃ hx₃_mem)
  let p : Fin 2 → ℤ := planarPt 1 0
  have hp_x₀ : p ∈ f x₀ := by
    change p ∈ discreteCubeSkeleton 1 x₀ (r x₀)
    rw [hr_x₀, mem_discreteCubeSkeleton]
    refine ⟨({1} : Finset (Fin 2)), Finset.card_singleton (1 : Fin 2), ?_, ?_⟩
    · intro j hj
      rw [Finset.mem_singleton.mp hj]
      decide
    · intro i hi
      fin_cases i
      · decide
      · exact absurd (Finset.mem_singleton_self (1 : Fin 2)) hi
  have hp_x₁ : p ∈ f x₁ := by
    change p ∈ discreteCubeSkeleton 1 x₁ (r x₁)
    rw [hr_x₁, mem_discreteCubeSkeleton]
    refine ⟨({1} : Finset (Fin 2)), Finset.card_singleton (1 : Fin 2), ?_, ?_⟩
    · intro j hj
      rw [Finset.mem_singleton.mp hj]
      decide
    · intro i hi
      fin_cases i
      · decide
      · exact absurd (Finset.mem_singleton_self (1 : Fin 2)) hi
  have hB_lt : B.card < ∑ x ∈ S, (f x).card := by
    let S' : Finset (Fin 2 → ℤ) := S.erase x₀
    have hS_ins : insert x₀ S' = S := Finset.insert_erase hx₀_mem
    have hx₀_not : x₀ ∉ S' := Finset.notMem_erase x₀ S
    have hx₁_S' : x₁ ∈ S' := Finset.mem_erase.mpr ⟨hx01.symm, hx₁_mem⟩
    have hB_eq : B = f x₀ ∪ S'.biUnion f := by
      change S.biUnion f = f x₀ ∪ S'.biUnion f
      rw [← hS_ins, Finset.biUnion_insert]
    have hsum_eq : ∑ x ∈ S, (f x).card = (f x₀).card + ∑ x ∈ S', (f x).card := by
      rw [← hS_ins, Finset.sum_insert hx₀_not]
    have hp_inter : p ∈ f x₀ ∩ S'.biUnion f :=
      Finset.mem_inter.mpr ⟨hp_x₀, Finset.mem_biUnion.mpr ⟨x₁, hx₁_S', hp_x₁⟩⟩
    have hinter_pos : 1 ≤ (f x₀ ∩ S'.biUnion f).card := Finset.card_pos.mpr ⟨p, hp_inter⟩
    have hunion := Finset.card_union_add_card_inter (f x₀) (S'.biUnion f)
    have hbiU_le : (S'.biUnion f).card ≤ ∑ x ∈ S', (f x).card := Finset.card_biUnion_le
    rw [hB_eq, hsum_eq]
    omega
  refine ⟨B, S, r, hS_card, hr_pos, ⟨x₀, hx₀_mem, hr_x₀⟩, ⟨x₃, hx₃_mem, by omega⟩, hB_sub,
    hc B S (fun x hx ↦ ⟨r x, hr_pos x hx, hB_sub x hx⟩), hB_ge, hB_lt⟩

/-- Two-sided spatial edge-skeleton bounds (`n = 3`, `k = 1`, exponent `8 / 9`) together with a
multi-center witness (`4 ≤ |S|`) attaining both bounds simultaneously. -/
theorem exists_spatial_edge_skeleton_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N : ℕ, 1 ≤ N →
        c * (N : ℝ) ^ ((8 : ℝ) / 9) ≤ (minSkeletonCard 3 1 N : ℝ) ∧
        (minSkeletonCard 3 1 N : ℝ) ≤ C * (N : ℝ) ^ ((8 : ℝ) / 9)) ∧
      ∃ (B S : Finset (Fin 3 → ℤ)) (r : (Fin 3 → ℤ) → ℕ),
        4 ≤ S.card ∧
        (∀ x ∈ S, 1 ≤ r x) ∧
        (∀ x ∈ S, discreteCubeSkeleton 1 x (r x) ⊆ B) ∧
        c * (S.card : ℝ) ^ ((8 : ℝ) / 9) ≤ (B.card : ℝ) ∧
        (B.card : ℝ) ≤ C * (S.card : ℝ) ^ ((8 : ℝ) / 9) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_const_minSkeletonCard_lower (by omega : 1 < 3)
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_const_minSkeletonCard_upper (by omega : 1 < 3)
  rw [skeletonExponent_three_one] at hc hC
  obtain ⟨B, S, r, hScard, hr, hB, hBcard⟩ :=
    exists_admissible_eq_minSkeletonCard (by omega : 1 ≤ 3) 1 4
  refine ⟨c, C, hc_pos, hC_pos, fun N hN ↦ ⟨hc N hN, hC N hN⟩,
    B, S, r, by omega, hr, hB, ?_, ?_⟩
  · rw [hScard, hBcard]
    exact hc 4 (by omega)
  · rw [hScard, hBcard]
    exact hC 4 (by omega)

/-- Two-sided spatial cube-boundary bounds (`n = 3`, `k = 2`, exponent `17 / 18`) together with a
multi-center witness (`4 ≤ |S|`) attaining both bounds simultaneously. -/
theorem exists_spatial_cube_boundary_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N : ℕ, 1 ≤ N →
        c * (N : ℝ) ^ ((17 : ℝ) / 18) ≤ (minSkeletonCard 3 2 N : ℝ) ∧
        (minSkeletonCard 3 2 N : ℝ) ≤ C * (N : ℝ) ^ ((17 : ℝ) / 18)) ∧
      ∃ (B S : Finset (Fin 3 → ℤ)) (r : (Fin 3 → ℤ) → ℕ),
        4 ≤ S.card ∧
        (∀ x ∈ S, 1 ≤ r x) ∧
        (∀ x ∈ S, discreteCubeSkeleton 2 x (r x) ⊆ B) ∧
        c * (S.card : ℝ) ^ ((17 : ℝ) / 18) ≤ (B.card : ℝ) ∧
        (B.card : ℝ) ≤ C * (S.card : ℝ) ^ ((17 : ℝ) / 18) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_const_minSkeletonCard_lower (by omega : 2 < 3)
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_const_minSkeletonCard_upper (by omega : 2 < 3)
  rw [skeletonExponent_three_two] at hc hC
  obtain ⟨B, S, r, hScard, hr, hB, hBcard⟩ :=
    exists_admissible_eq_minSkeletonCard (by omega : 1 ≤ 3) 2 4
  refine ⟨c, C, hc_pos, hC_pos, fun N hN ↦ ⟨hc N hN, hC N hN⟩,
    B, S, r, by omega, hr, hB, ?_, ?_⟩
  · rw [hScard, hBcard]
    exact hc 4 (by omega)
  · rw [hScard, hBcard]
    exact hC 4 (by omega)

end Papers.arxiv_2607_15502
