module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Schönfelder, "The 1/3-phenomenon of
   placement probabilities of tilings in the semiregular hexagon", arXiv:2607.10449 (v2),
   https://arxiv.org/abs/2607.10449v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10449.AsymptoticShape
public import Papers.arxiv_2607_10449.FischerFormula

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter Reductions and Reduction to the Centre

Formalizes Section 3 (Theorem 3.1, `\eqref{diffeq}`, Theorem 3.7 `\label{pararedA}`, Theorem 3.8
`\label{pararedB}`, Corollary 3.9, and Theorem 3.10 `\label{pararedC}`) and Section 4
(`\label{centreproof}`: the multisum kernel $H(x,y,n,j,i,s)$, `\eqref{xrec}`, Corollary 4.1,
the $y$-difference recurrence, and Corollary 4.2) of Marcus Schönfelder, *The 1/3-phenomenon of
placement probabilities of tilings in the semiregular hexagon* (`arXiv:2607.10449v2`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_10449.placementProb_rot120_general`: general $120^\circ$ cyclic sum-to-$1$
  identity for arbitrary integer parameters.
- `Papers.arxiv_2607_10449.isEventuallyRatMul_placementProb_sub_one_a`: asymptotic shape of the
  first-parameter difference $\mathbb{P}(a,b,c,x,y; n) - \mathbb{P}(a-1,b,c,x,y; n)$
  (`\eqref{diffeq}`).
- `Papers.arxiv_2607_10449.hasOneThirdShape_placementProb_iff_zero_a`,
  `Papers.arxiv_2607_10449.hasOneThirdShape_placementProb_of_zero_a`: Theorem 3.7
  (`\label{pararedA}`, reduction of parameter $a$).
- `Papers.arxiv_2607_10449.hasOneThirdShape_placementProb_of_zero_b`: Theorem 3.8
  (`\label{pararedB}`, reduction of parameter $b$).
- `Papers.arxiv_2607_10449.hasOneThirdShape_placementProb_of_zero_ab`: Corollary 3.9 (joint
  reduction of $a$ and $b$).
- `Papers.arxiv_2607_10449.hasOneThirdShape_placementProb_of_regular`: Theorem 3.1 and
  Theorem 3.10 (`\label{pararedC}`, reduction of parameter $c$ to the regular hexagon
  $a = b = c = 0$).
- `Papers.arxiv_2607_10449.holoSummand`,
  `Papers.arxiv_2607_10449.sum_holoSummand_eq_sumI_mul_sumF`,
  `Papers.arxiv_2607_10449.placementProb_zero_eq_sum_holoSummand`: the Section 4 multisum
  kernel $H(x,y,n,j,i,s)$ (`main.tex` lines 688--719, 781).
- `Papers.arxiv_2607_10449.isEventuallyRatMul_placementProb_zero_step_x`,
  `Papers.arxiv_2607_10449.hasOneThirdShape_placementProb_zero_of_zero_x`,
  `Papers.arxiv_2607_10449.isEventuallyRatMul_placementProb_zero_step_y`,
  `Papers.arxiv_2607_10449.hasOneThirdShape_placementProb_zero_of_origin`: `\eqref{xrec}`,
  Corollary 4.1, the $y$-difference recurrence, and Corollary 4.2.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`):

- Theorem 3.1 (lines 310--312) and Theorem 3.10 `\label{pararedC}` (lines 661--680):
  `hasOneThirdShape_placementProb_of_regular`.
- Theorem 3.7 `\label{pararedA}` and `\eqref{diffeq}` (lines 601--625):
  `isEventuallyRatMul_placementProb_sub_one_a`, `hasOneThirdShape_placementProb_of_zero_a`,
  `hasOneThirdShape_placementProb_iff_zero_a`.
- Theorem 3.8 `\label{pararedB}` and Corollary 3.9 (lines 629--657):
  `hasOneThirdShape_placementProb_of_zero_b`, `hasOneThirdShape_placementProb_of_zero_ab`.
- Section 4 `\label{centreproof}`, `\eqref{xrec}`, Corollary 4.1, $y$-difference recurrence, and
  Corollary 4.2 (lines 684--843): `holoSummand`, `sum_holoSummand_eq_sumI_mul_sumF`,
  `placementProb_zero_eq_sum_holoSummand`, `isEventuallyRatMul_placementProb_zero_step_x`,
  `hasOneThirdShape_placementProb_zero_of_zero_x`, `isEventuallyRatMul_placementProb_zero_step_y`,
  `hasOneThirdShape_placementProb_zero_of_origin`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_10449

open Finset Polynomial

/-! ### General $120^\circ$ Rotation Cover Identity and Parameter Reductions (Sections 3.3--3.5) -/

/-- General scaled $120^\circ$ cyclic rotation sum-to-$1$ identity for arbitrary parameters
$a, b, c, x, y \in \mathbb{Z}$ whenever $T_R(x + 2n, y + 2n)$ lies in
$H_{a + 2n, b + 2n, c + 2n}$. -/
theorem placementProb_rot120_general {a b c x y : ℤ} {n : ℕ}
    (ha : 0 ≤ a + 2 * (n : ℤ)) (hb : 0 ≤ b + 2 * (n : ℤ)) (hc : 0 ≤ c + 2 * (n : ℤ))
    (hx0 : 0 ≤ x + 2 * (n : ℤ)) (hx1 : x + 2 * (n : ℤ) ≤ a + b + 4 * (n : ℤ) - 1)
    (hy0 : 0 ≤ y + 2 * (n : ℤ)) (hy1 : y + 2 * (n : ℤ) ≤ a + c + 4 * (n : ℤ) - 1)
    (hd1 : 1 - (c + 2 * (n : ℤ)) ≤ x - y) (hd2 : x - y ≤ b + 2 * (n : ℤ)) :
    placementProb a b c x y n +
      placementProb b c a (b - x + y) (a + b - 1 - x) n +
      placementProb c a b (a + c - 1 - y) (c + x - 1 - y) n = 1 := by
  rw [placementProb_def, ite_eq_left ⟨ha, hb, hc⟩,
    placementProb_def, ite_eq_left ⟨hb, hc, ha⟩,
    placementProb_def, ite_eq_left ⟨hc, ha, hb⟩]
  have ha_eq : (((a + 2 * (n : ℤ)).toNat : ℕ) : ℤ) = a + 2 * (n : ℤ) := Int.toNat_of_nonneg ha
  have hb_eq : (((b + 2 * (n : ℤ)).toNat : ℕ) : ℤ) = b + 2 * (n : ℤ) := Int.toNat_of_nonneg hb
  have hc_eq : (((c + 2 * (n : ℤ)).toNat : ℕ) : ℤ) = c + 2 * (n : ℤ) := Int.toNat_of_nonneg hc
  have hmain := hexHorizProb_rot120_sum_eq_one
    (a := (a + 2 * (n : ℤ)).toNat) (b := (b + 2 * (n : ℤ)).toNat)
    (c := (c + 2 * (n : ℤ)).toNat) (x := x + 2 * (n : ℤ)) (y := y + 2 * (n : ℤ))
    hx0 (by omega) hy0 (by omega) (by omega) (by omega)
  rwa [show (((b + 2 * (n : ℤ)).toNat : ℕ) : ℤ) - (x + 2 * (n : ℤ)) + (y + 2 * (n : ℤ)) =
        b - x + y + 2 * (n : ℤ) by rw [hb_eq]; ring,
    show (((a + 2 * (n : ℤ)).toNat : ℕ) : ℤ) + ((b + 2 * (n : ℤ)).toNat : ℕ) - 1 -
        (x + 2 * (n : ℤ)) = a + b - 1 - x + 2 * (n : ℤ) by rw [ha_eq, hb_eq]; ring,
    show (((a + 2 * (n : ℤ)).toNat : ℕ) : ℤ) + ((c + 2 * (n : ℤ)).toNat : ℕ) - 1 -
        (y + 2 * (n : ℤ)) = a + c - 1 - y + 2 * (n : ℤ) by rw [ha_eq, hc_eq]; ring,
    show (((c + 2 * (n : ℤ)).toNat : ℕ) : ℤ) + (x + 2 * (n : ℤ)) - 1 - (y + 2 * (n : ℤ)) =
        c + x - 1 - y + 2 * (n : ℤ) by rw [hc_eq]; ring] at hmain

private theorem isEventuallyRatMul_placementProb_sub_one_a_nat (a b c : ℕ) (x y : ℤ) :
    IsEventuallyRatMul
      (fun n ↦ placementProb (a : ℤ) (b : ℤ) (c : ℤ) x y n -
        placementProb ((a : ℤ) - 1) (b : ℤ) (c : ℤ) x y n)
      binomScale := by
  have h1 := isEventuallyRatMul_factorial_div_pochhammerQ b c
  have h2 := isEventuallyRatMul_sumI_top a b c x y
  have h3 := isEventuallyRatMul_sumF_top a b c x y
  have hcomb : IsEventuallyRatMul
      (fun n ↦ ((Nat.factorial (c + 2 * n) : ℚ) /
        pochhammerQ ((b + 2 * n + 1 : ℕ) : ℚ) (c + 2 * n)) *
        sumI_top a b c x y n * sumF_top a b c x y n) binomScale := by
    refine isEventuallyRatMul_binomScale_of_three_factors h1 ?_ ?_
    · rwa [funext scaleI_def] at h2
    · rwa [funext scaleF_def] at h3
  obtain ⟨N₀, hN₀⟩ := placementProb_sub_sub_one_a (a : ℤ) (b : ℤ) (c : ℤ) x y
  refine hcomb.congr_eventually ⟨N₀, fun n hn _ ↦ ?_⟩
  rw [hN₀ n hn]
  have hc_toNat : ((c : ℤ) + 2 * (n : ℤ)).toNat = c + 2 * n := by omega
  have hb_cast : (((b : ℤ) + 2 * (n : ℤ) + 1 : ℤ) : ℚ) = ((b + 2 * n + 1 : ℕ) : ℚ) := by
    push_cast; ring
  rw [hc_toNat, hb_cast, ← sumI_top_def, ← sumF_top_def]

/-- **Equation `\eqref{diffeq}` asymptotic shape** (`main.tex` lines 607--623): for all integer
parameters $a, b, c, x, y \in \mathbb{Z}$, the first-parameter difference
$\mathbb{P}(a,b,c,x,y; n) - \mathbb{P}(a-1,b,c,x,y; n)$ is an eventual rational multiple of
`binomScale`. -/
theorem isEventuallyRatMul_placementProb_sub_one_a (a b c x y : ℤ) :
    IsEventuallyRatMul
      (fun n ↦ placementProb a b c x y n - placementProb (a - 1) b c x y n)
      binomScale := by
  let n₀ : ℕ := (max 0 (max (-a) (max (-b) (-c)))).toNat
  let a' : ℕ := (a + 2 * (n₀ : ℤ)).toNat
  let b' : ℕ := (b + 2 * (n₀ : ℤ)).toNat
  let c' : ℕ := (c + 2 * (n₀ : ℤ)).toNat
  have ha' : (a' : ℤ) = a + 2 * (n₀ : ℤ) := Int.toNat_of_nonneg (by omega)
  have hb' : (b' : ℤ) = b + 2 * (n₀ : ℤ) := Int.toNat_of_nonneg (by omega)
  have hc' : (c' : ℤ) = c + 2 * (n₀ : ℤ) := Int.toNat_of_nonneg (by omega)
  have hshift := (isEventuallyRatMul_placementProb_sub_one_a_nat a' b' c'
    (x + 2 * (n₀ : ℤ)) (y + 2 * (n₀ : ℤ))).comp_sub n₀ (isEventuallyRatMul_binomScale_sub n₀)
  refine hshift.congr_eventually ⟨n₀, fun n hn _ ↦ ?_⟩
  have hn_eq : n - n₀ + n₀ = n := Nat.sub_add_cancel hn
  have hs1 := placementProb_add_shift a b c x y (n - n₀) n₀
  have hs2 := placementProb_add_shift (a - 1) b c x y (n - n₀) n₀
  rw [hn_eq, ← ha', ← hb', ← hc'] at hs1
  rw [hn_eq, show a - 1 + 2 * (n₀ : ℤ) = (a' : ℤ) - 1 by omega, ← hb', ← hc'] at hs2
  rw [hs1, hs2]

/-- **Theorem 3.7**, equivalence form: for all $a, b, c, x, y \in \mathbb{Z}$,
$\mathbb{P}(a, b, c, x, y; n)$ satisfies the $1/3$-phenomenon if and only if
$\mathbb{P}(0, b, c, x, y; n)$ does. -/
theorem hasOneThirdShape_placementProb_iff_zero_a (a b c x y : ℤ) :
    HasOneThirdShape (placementProb a b c x y) ↔
      HasOneThirdShape (placementProb 0 b c x y) := by
  have hpos : ∀ k : ℕ,
      HasOneThirdShape (placementProb (k : ℤ) b c x y) ↔
        HasOneThirdShape (placementProb 0 b c x y) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff := isEventuallyRatMul_placementProb_sub_one_a ((k : ℤ) + 1) b c x y
      rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring] at hdiff
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      exact ⟨fun h ↦ ih.mp (h.of_sub_mem (hdiff.neg.congr_eventually ⟨0, fun _ _ _ ↦ by ring⟩)),
        fun h ↦ (ih.mpr h).of_sub_mem hdiff⟩
  have hneg : ∀ k : ℕ,
      HasOneThirdShape (placementProb (-(k : ℤ)) b c x y) ↔
        HasOneThirdShape (placementProb 0 b c x y) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff := isEventuallyRatMul_placementProb_sub_one_a (-(k : ℤ)) b c x y
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega]
      exact ⟨fun h ↦ ih.mp (h.of_sub_mem hdiff),
        fun h ↦ (ih.mpr h).of_sub_mem (hdiff.neg.congr_eventually ⟨0, fun _ _ _ ↦ by ring⟩)⟩
  rcases Int.eq_nat_or_neg a with ⟨k, rfl | rfl⟩
  · exact hpos k
  · exact hneg k

/-- **Theorem 3.7** (`main.tex` lines 601--625): $\mathbb{P}(a,b,c,x,y; n)$
satisfies the $1/3$-phenomenon whenever $\mathbb{P}(0,b,c,x,y; n)$ does. -/
theorem hasOneThirdShape_placementProb_of_zero_a {a b c x y : ℤ}
    (h0 : HasOneThirdShape (placementProb 0 b c x y)) :
    HasOneThirdShape (placementProb a b c x y) :=
  (hasOneThirdShape_placementProb_iff_zero_a a b c x y).mpr h0

/-- **Theorem 3.8** (`main.tex` lines 629--647): if
$\mathbb{P}(a, 0, c, x', y'; n)$ satisfies the $1/3$-phenomenon for all $x', y' \in \mathbb{Z}$,
then $\mathbb{P}(a, b, c, x, y; n)$ satisfies it for all $b, x, y \in \mathbb{Z}$. -/
theorem hasOneThirdShape_placementProb_of_zero_b {a c : ℤ}
    (h0 : ∀ x' y' : ℤ, HasOneThirdShape (placementProb a 0 c x' y')) (b x y : ℤ) :
    HasOneThirdShape (placementProb a b c x y) := by
  have href1 : placementProb a b c x y = placementProb b a c (a + b - x) (b + y - x) := by
    ext n; exact placementProb_reflect a b c x y n
  have href2 : placementProb 0 a c (a + b - x) (b + y - x) =
      placementProb a 0 c (-b + x) y := by
    ext n
    rw [placementProb_reflect, show (0 : ℤ) + a - (a + b - x) = -b + x by ring,
      show a + (b + y - x) - (a + b - x) = y by ring]
  rw [href1]
  exact hasOneThirdShape_placementProb_of_zero_a (href2 ▸ h0 (-b + x) y)

/-- **Corollary 3.9** (`main.tex` lines 651--657): if $\mathbb{P}(0, 0, c, x', y'; n)$ satisfies
the $1/3$-phenomenon for all $x', y' \in \mathbb{Z}$, then $\mathbb{P}(a, b, c, x, y; n)$ satisfies
it for all $a, b, x, y \in \mathbb{Z}$. -/
theorem hasOneThirdShape_placementProb_of_zero_ab {c : ℤ}
    (h0 : ∀ x' y' : ℤ, HasOneThirdShape (placementProb 0 0 c x' y')) (a b x y : ℤ) :
    HasOneThirdShape (placementProb a b c x y) :=
  hasOneThirdShape_placementProb_of_zero_b
    (fun x' y' ↦ hasOneThirdShape_placementProb_of_zero_a (h0 x' y')) b x y

/-- **Theorem 3.1** (`main.tex` lines 310--312) and **Theorem 3.10**
(`main.tex` lines 661--680): if $\mathbb{P}(0, 0, 0, x', y'; n)$ satisfies the $1/3$-phenomenon
for all $x', y' \in \mathbb{Z}$, then $\mathbb{P}(a, b, c, x, y; n)$ satisfies it for all
$a, b, c, x, y \in \mathbb{Z}$. -/
theorem hasOneThirdShape_placementProb_of_regular
    (h0 : ∀ x' y' : ℤ, HasOneThirdShape (placementProb 0 0 0 x' y')) (a b c x y : ℤ) :
    HasOneThirdShape (placementProb a b c x y) := by
  refine hasOneThirdShape_placementProb_of_zero_ab (fun x' y' ↦ ?_) a b x y
  have h2 : HasOneThirdShape (placementProb 0 c 0 (y' - x') (-x' - 1)) :=
    hasOneThirdShape_placementProb_of_zero_ab h0 0 c (y' - x') (-x' - 1)
  have h3 : HasOneThirdShape (placementProb c 0 0 (c - 1 - y') (c + x' - 1 - y')) :=
    hasOneThirdShape_placementProb_of_zero_ab h0 c 0 (c - 1 - y') (c + x' - 1 - y')
  refine HasOneThirdShape.of_sum_eq_one ⟨(max 1 (max (-c) (max (-x') (max (x' + 1)
    (max (-y') (max (y' - c + 1) (max (1 - c - x' + y') (x' - y')))))))).toNat,
    fun n hn ↦ ?_⟩ h2 h3
  exact placementProb_rot120_sum_eq_one (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-! ### Section 4: Multisum Kernel and Reduction to the Origin -/

/-- Section 4 multisum kernel $H(x, y, n, j, i, s)$ (`main.tex` lines 694--697), supported on
$1 \le i \le j$ and $1 \le s \le j$. -/
noncomputable def holoSummand (x y : ℤ) (n : ℕ) (j i s : ℤ) : ℚ :=
  if (1 ≤ i ∧ i ≤ j) ∧ (1 ≤ s ∧ s ≤ j) then
    (-1 : ℚ) ^ (i.toNat + s.toNat) *
      intBinom (j - 1) (s - 1) *
      intBinom (2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) *
      intBinom (2 * (n : ℤ) + s - x + y - 1) (s - x - 1) *
      pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat *
      pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
      pochhammerQ ((4 * (n : ℤ) + i : ℤ) : ℚ) (j - i).toNat /
      (pochhammerQ ((4 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat *
        (Nat.factorial (i - 1).toNat : ℚ) * (Nat.factorial (j - i).toNat : ℚ))
  else 0

/-- Definitional unfolding of `holoSummand`. -/
theorem holoSummand_def (x y : ℤ) (n : ℕ) (j i s : ℤ) :
    holoSummand x y n j i s =
      if (1 ≤ i ∧ i ≤ j) ∧ (1 ≤ s ∧ s ≤ j) then
        (-1 : ℚ) ^ (i.toNat + s.toNat) *
          intBinom (j - 1) (s - 1) *
          intBinom (2 * (n : ℤ) + i + x - y - 2) (x + 2 * (n : ℤ) - 1) *
          intBinom (2 * (n : ℤ) + s - x + y - 1) (s - x - 1) *
          pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat *
          pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (i - 1).toNat *
          pochhammerQ ((4 * (n : ℤ) + i : ℤ) : ℚ) (j - i).toNat /
          (pochhammerQ ((4 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat *
            (Nat.factorial (i - 1).toNat : ℚ) * (Nat.factorial (j - i).toNat : ℚ))
      else 0 := by rfl

/-- `holoSummand` vanishes outside $1 \le s \le j$ (`main.tex` lines 717, 725). -/
theorem holoSummand_of_s_not_mem {x y : ℤ} {n : ℕ} {j i s : ℤ} (hs : ¬(1 ≤ s ∧ s ≤ j)) :
    holoSummand x y n j i s = 0 := by
  rw [holoSummand_def, ite_eq_right_iff]; tauto

/-- `holoSummand` vanishes outside $1 \le i \le j$ (`main.tex` line 719). -/
theorem holoSummand_of_i_not_mem {x y : ℤ} {n : ℕ} {j i s : ℤ} (hi : ¬(1 ≤ i ∧ i ≤ j)) :
    holoSummand x y n j i s = 0 := by
  rw [holoSummand_def, ite_eq_right_iff]; tauto

/-- Exact factorization $H(x, y, n, j, i, s) = \mathrm{termI}(0,0,x,y,j,n,i) \cdot
\mathrm{termF}(0,0,x,y,j,n,s)$. -/
theorem holoSummand_eq_termI_mul_termF (x y : ℤ) (n : ℕ) (j i s : ℤ) :
    holoSummand x y n j i s = termI 0 0 x y j n i * termF 0 0 x y j n s := by
  rw [holoSummand_def, termI_def, termF_def]
  by_cases hi : 1 ≤ i ∧ i ≤ j
  · by_cases hs : 1 ≤ s ∧ s ≤ j
    · rw [ite_eq_left ⟨hi, hs⟩, ite_eq_left hi, ite_eq_left hs, pow_add]
      simp only [zero_add]
      have hfi : (Nat.factorial (i - 1).toNat : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfj : (Nat.factorial (j - i).toNat : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp : pochhammerQ ((4 * (n : ℤ) + 1 : ℤ) : ℚ) (s - 1).toNat ≠ 0 :=
        pochhammerQ_ne_zero_of_pos (by positivity) _
      field_simp [hfi, hfj, hp]
    · rw [ite_eq_right (fun h ↦ hs h.2), ite_eq_right hs, mul_zero]
  · rw [ite_eq_right (fun h ↦ hi h.1), ite_eq_right hi, zero_mul]

/-- Double-sum factorization $\sum_{i=1}^j \sum_{s=1}^j H(x,y,n,j,i,s) =
I_{a,0,0,x,y}(j; n) F_{0,0,x,y}(j; n)$ whenever $j \le a + 2n$ (`main.tex` line 781). -/
theorem sum_holoSummand_eq_sumI_mul_sumF {a x y j : ℤ} {n : ℕ} (hj : j ≤ a + 2 * (n : ℤ)) :
    (∑ i ∈ Icc (1 : ℤ) j, ∑ s ∈ Icc (1 : ℤ) j, holoSummand x y n j i s) =
      sumI a 0 0 x y j n * sumF 0 0 x y j n := by
  simp_rw [holoSummand_eq_termI_mul_termF, ← mul_sum, ← sum_mul]
  congr 1
  · rw [sumI_eq_sum_Icc]
    exact sum_subset (Icc_subset_Icc_right hj) fun i hi hnot ↦
      termI_of_gt (by rw [mem_Icc] at hi hnot; omega)
  · rw [sumF_eq_sum_Icc]

/-- Top-index specialization $\sum_{i=1}^{a+2n} \sum_{s=1}^{a+2n} H(x,y,n,a+2n,i,s) =
I_{a,0,0,x,y}(a+2n; n) F_{a,0,0,x,y}(a+2n; n)$ (`main.tex` line 781). -/
theorem sum_holoSummand_top_eq (a x y : ℤ) (n : ℕ) :
    (∑ i ∈ Icc (1 : ℤ) (a + 2 * (n : ℤ)),
      ∑ s ∈ Icc (1 : ℤ) (a + 2 * (n : ℤ)), holoSummand x y n (a + 2 * (n : ℤ)) i s) =
      sumI_top a 0 0 x y n * sumF_top a 0 0 x y n := by
  rw [sum_holoSummand_eq_sumI_mul_sumF le_rfl, sumI_top_def, sumF_top_def]

/-- Triple-sum representation of $\mathbb{P}(0, 0, 0, x, y; n)$ via `holoSummand` (`main.tex`
lines 688--692). -/
theorem placementProb_zero_eq_sum_holoSummand {x y : ℤ} {n : ℕ}
    (hx0 : 0 ≤ x + 2 * (n : ℤ)) (hx1 : x + 2 * (n : ℤ) ≤ 4 * (n : ℤ) - 1)
    (hy0 : 0 ≤ y + 2 * (n : ℤ)) (hy1 : y + 2 * (n : ℤ) ≤ 4 * (n : ℤ) - 1) :
    placementProb 0 0 0 x y n =
      ((Nat.factorial (2 * n) : ℚ) / pochhammerQ ((2 * (n : ℤ) + 1 : ℤ) : ℚ) (2 * n)) *
      ∑ j ∈ Icc (1 : ℤ) (2 * (n : ℤ)),
        ∑ i ∈ Icc (1 : ℤ) j, ∑ s ∈ Icc (1 : ℤ) j, holoSummand x y n j i s := by
  have h := placementProb_eq_sum_sumI_mul_sumF (a := 0) (b := 0) (c := 0) (x := x) (y := y)
    (n := n) (by positivity) (by positivity) (by positivity) hx0 (by omega) hy0 (by omega)
  have htn : (2 * (n : ℤ)).toNat = 2 * n := by omega
  simp only [zero_add] at h
  rw [htn] at h
  rw [h]
  congr 1
  exact sum_congr rfl fun j hj ↦
    (sum_holoSummand_eq_sumI_mul_sumF (a := 0) (by rw [mem_Icc] at hj; omega)).symm

/-- Exact diagonal-shift identity in the regular hexagon: for all $x, y \in \mathbb{Z}$ and
$n \in \mathbb{N}$, $\mathbb{P}(0,0,0,x+1,y+1; n) - \mathbb{P}(0,0,0,x,y; n)$ decomposes into two
parameter-$a$ steps between $a = 0$ and $a = 1$. -/
theorem placementProb_zero_diag_step (x y : ℤ) (n : ℕ) :
    placementProb 0 0 0 (x + 1) (y + 1) n - placementProb 0 0 0 x y n =
      (placementProb 0 0 0 (x + 1) (y + 1) n - placementProb 1 0 0 (x + 1) (y + 1) n) +
        (placementProb 1 0 0 (-x) (-1 - y) n - placementProb 0 0 0 (-x) (-1 - y) n) := by
  have hr1 : placementProb 1 0 0 (x + 1) (y + 1) n = placementProb 1 0 0 (-x) (-1 - y) n := by
    rw [placementProb_rot180, show (1 : ℤ) + 0 - (x + 1) = -x by ring,
      show (1 : ℤ) + 0 - 1 - (y + 1) = -1 - y by ring]
  have hr0 : placementProb 0 0 0 x y n = placementProb 0 0 0 (-x) (-1 - y) n := by
    rw [placementProb_rot180, show (0 : ℤ) + 0 - x = -x by ring,
      show (0 : ℤ) + 0 - 1 - y = -1 - y by ring]
  linear_combination hr1 - hr0

/-- Exact horizontal-shift identity in the regular hexagon (`\eqref{xrec}` decomposition): for all
$x, y \in \mathbb{Z}$ and $n \in \mathbb{N}$,
$\mathbb{P}(0,0,0,x+1,y; n) - \mathbb{P}(0,0,0,x,y; n)$ decomposes into two parameter-$a$ steps
between $a = 0$ and $a = 1$. -/
theorem placementProb_zero_step_x (x y : ℤ) (n : ℕ) :
    placementProb 0 0 0 (x + 1) y n - placementProb 0 0 0 x y n =
      (placementProb 0 0 0 (x + 1) (x - y) n - placementProb 1 0 0 (x + 1) (x - y) n) +
        (placementProb 1 0 0 (-x) (y - x) n - placementProb 0 0 0 (-x) (y - x) n) := by
  have h1 : placementProb 0 1 0 (x + 1) y n = placementProb 1 0 0 (-x) (y - x) n := by
    rw [placementProb_reflect, show (0 : ℤ) + 1 - (x + 1) = -x by ring,
      show (1 : ℤ) + y - (x + 1) = y - x by ring]
  have h2 : placementProb 0 1 0 (x + 1) y n = placementProb 0 1 0 (-x) (-1 - y) n := by
    rw [placementProb_rot180, show (0 : ℤ) + 1 - (x + 1) = -x by ring,
      show (0 : ℤ) + 0 - 1 - y = -1 - y by ring]
  have h3 : placementProb 0 1 0 (-x) (-1 - y) n = placementProb 1 0 0 (x + 1) (x - y) n := by
    rw [placementProb_reflect, show (0 : ℤ) + 1 - (-x) = x + 1 by ring,
      show (1 : ℤ) + (-1 - y) - (-x) = x - y by ring]
  have h4 : placementProb 0 0 0 (-x) (y - x) n = placementProb 0 0 0 x y n := by
    rw [placementProb_reflect, show (0 : ℤ) + 0 - (-x) = x by ring,
      show (0 : ℤ) + (y - x) - (-x) = y by ring]
  have h5 : placementProb 0 0 0 (x + 1) (x - y) n = placementProb 0 0 0 (-x - 1) (-1 - y) n := by
    rw [placementProb_reflect, show (0 : ℤ) + 0 - (x + 1) = -x - 1 by ring,
      show (0 : ℤ) + (x - y) - (x + 1) = -1 - y by ring]
  have h6 : placementProb 0 0 0 (-x - 1) (-1 - y) n = placementProb 0 0 0 (x + 1) y n := by
    rw [placementProb_rot180, show (0 : ℤ) + 0 - (-x - 1) = x + 1 by ring,
      show (0 : ℤ) + 0 - 1 - (-1 - y) = y by ring]
  linear_combination h1 - h2 - h3 + h4 - h5 - h6

/-- **Equation `\eqref{xrec}` asymptotic shape** (`main.tex` lines 768, 789): for all
$x, y \in \mathbb{Z}$, $\mathbb{P}(0,0,0,x+1,y; n) - \mathbb{P}(0,0,0,x,y; n)$ is an eventual
rational multiple of `binomScale`. -/
theorem isEventuallyRatMul_placementProb_zero_step_x (x y : ℤ) :
    IsEventuallyRatMul
      (fun n ↦ placementProb 0 0 0 (x + 1) y n - placementProb 0 0 0 x y n)
      binomScale := by
  have hA := (isEventuallyRatMul_placementProb_sub_one_a 1 0 0 (x + 1) (x - y)).neg
  have hB := isEventuallyRatMul_placementProb_sub_one_a 1 0 0 (-x) (y - x)
  rw [show (1 : ℤ) - 1 = 0 by ring] at hA hB
  refine (hA.add hB).congr_eventually ⟨0, fun n _ _ ↦ ?_⟩
  rw [placementProb_zero_step_x]; ring

/-- **Corollary 4.1** (`main.tex` lines 791--793): for all $x, y \in \mathbb{Z}$,
$\mathbb{P}(0, 0, 0, x, y; n)$ satisfies the $1/3$-phenomenon if $\mathbb{P}(0, 0, 0, 0, y; n)$
does. -/
theorem hasOneThirdShape_placementProb_zero_of_zero_x {x y : ℤ}
    (h0 : HasOneThirdShape (placementProb 0 0 0 0 y)) :
    HasOneThirdShape (placementProb 0 0 0 x y) := by
  have hpos : ∀ k : ℕ, HasOneThirdShape (placementProb 0 0 0 (k : ℤ) y) := fun k ↦ by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      exact ih.of_sub_mem (isEventuallyRatMul_placementProb_zero_step_x (k : ℤ) y)
  have hneg : ∀ k : ℕ, HasOneThirdShape (placementProb 0 0 0 (-(k : ℤ)) y) := fun k ↦ by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hstep := isEventuallyRatMul_placementProb_zero_step_x (-(k : ℤ) - 1) y
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hstep
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega]
      exact ih.of_sub_mem (hstep.neg.congr_eventually ⟨0, fun _ _ _ ↦ by ring⟩)
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
  · exact hpos k
  · exact hneg k

/-- **Section 4 $y$-difference asymptotic shape** (`main.tex` lines 835, 839): for all
$y \in \mathbb{Z}$, $\mathbb{P}(0,0,0,0,y+1; n) - \mathbb{P}(0,0,0,0,y; n)$ is an eventual
rational multiple of `binomScale`. -/
theorem isEventuallyRatMul_placementProb_zero_step_y (y : ℤ) :
    IsEventuallyRatMul
      (fun n ↦ placementProb 0 0 0 0 (y + 1) n - placementProb 0 0 0 0 y n)
      binomScale := by
  have hdiag : IsEventuallyRatMul
      (fun n ↦ placementProb 0 0 0 0 (y + 1) n - placementProb 0 0 0 (-1) y n) binomScale := by
    have hA := (isEventuallyRatMul_placementProb_sub_one_a 1 0 0 0 (y + 1)).neg
    have hB := isEventuallyRatMul_placementProb_sub_one_a 1 0 0 1 (-1 - y)
    rw [show (1 : ℤ) - 1 = 0 by ring] at hA hB
    refine (hA.add hB).congr_eventually ⟨0, fun n _ _ ↦ ?_⟩
    have hd := placementProb_zero_diag_step (-1) y n
    rw [show (-1 : ℤ) + 1 = 0 by ring, show -(-1 : ℤ) = 1 by ring] at hd
    rw [hd]; ring
  have hx := isEventuallyRatMul_placementProb_zero_step_x (-1) y
  rw [show (-1 : ℤ) + 1 = 0 by ring] at hx
  exact (hdiag.sub hx).congr_eventually ⟨0, fun _ _ _ ↦ by ring⟩

/-- **Corollary 4.2** (`main.tex` lines 841--843): for all $x, y \in \mathbb{Z}$,
$\mathbb{P}(0, 0, 0, x, y; n)$ satisfies the $1/3$-phenomenon if $\mathbb{P}(0, 0, 0, 0, 0; n)$
does. -/
theorem hasOneThirdShape_placementProb_zero_of_origin
    (h0 : HasOneThirdShape (placementProb 0 0 0 0 0)) (x y : ℤ) :
    HasOneThirdShape (placementProb 0 0 0 x y) := by
  refine hasOneThirdShape_placementProb_zero_of_zero_x ?_
  have hpos : ∀ k : ℕ, HasOneThirdShape (placementProb 0 0 0 0 (k : ℤ)) := fun k ↦ by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      exact ih.of_sub_mem (isEventuallyRatMul_placementProb_zero_step_y (k : ℤ))
  have hneg : ∀ k : ℕ, HasOneThirdShape (placementProb 0 0 0 0 (-(k : ℤ))) := fun k ↦ by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hstep := isEventuallyRatMul_placementProb_zero_step_y (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hstep
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega]
      exact ih.of_sub_mem (hstep.neg.congr_eventually ⟨0, fun _ _ _ ↦ by ring⟩)
  rcases Int.eq_nat_or_neg y with ⟨k, rfl | rfl⟩
  · exact hpos k
  · exact hneg k

end Papers.arxiv_2607_10449
