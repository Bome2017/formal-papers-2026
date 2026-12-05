module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Volume Growth and Relative Isoperimetric Inequality on $\mathbb{Z}^D$

Geometric estimates on closed $\ell_1$-balls of the standard $D$-dimensional integer lattice graph
`SimpleGraph.intLatticeGraph D` ($D \ge 2$) for `arXiv:2607.08405`, proved under standard Lean
axioms: exact $\ell_\infty$-ball cardinalities, upper and lower polynomial volume-growth bounds
$\asymp R^D$ for $\ell_1$-balls, volume doubling for $B^1_{2r}(0)$ relative to $B^1_r(0)$, a
relative edge-isoperimetric inequality inside $\ell_1$-balls via canonical two-phase
coordinate-by-coordinate paths, and distance-to-complement estimates yielding exact inner radius
$r + 1$ on $B^1_r(x_0)$.

## Main declarations

- `card_intLInfBall`: exact cardinality $(2r + 1)^D$ of the closed $\ell_\infty$ ball
  `intLInfBall x r`.
- `card_intL1Ball_le`: upper bound $(2r + 1)^D$ on `(intL1Ball x r).card`.
- `card_intL1Ball_ge`: lower polynomial volume-growth bound
  $(2D)^{-D} R^D \le \#B^1_{\lfloor R \rfloor}(x)$ for $D \ge 2$ and $R \ge 1$.
- `card_intL1Ball_le_mul_rpow`: upper polynomial volume-growth bound
  $\#B^1_{\lfloor R \rfloor}(x) \le (2D)^D R^D$ for $D \ge 2$ and $R \ge 1$.
- `card_intL1Ball_two_mul_le`: volume doubling estimate
  $\#B^1_{2r}(0) \le (5D)^D \#B^1_r(0)$ for $D \ge 1$ and $r \ge 1$.
- `intL1Ball_rel_isoperimetric`: relative edge-isoperimetric inequality in $\ell_1$-balls of
  $\mathbb{Z}^D$ ($D \ge 2$, $r \ge 1$).
- `intL1Ball_distToCompl`: outward axis escape bound at $\ell_1$ distance at most $r + 1$ and
  exterior lower bound $r + 1 \le \|x_0 - y\|_1$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- `\label{ex-lattice}` (volume-growth condition `(G2)`): `card_intLInfBall`, `card_intL1Ball_le`,
  `card_intL1Ball_ge`, `card_intL1Ball_le_mul_rpow`, `card_intL1Ball_two_mul_le`.
- `\label{ex-lattice}` (relative isoperimetric inequality `(G3)`): `intL1Ball_rel_isoperimetric`.
- `\label{r-Omega}` and `\label{prop-sharp-p>D}` (inner radius $r_{B(0, R)} = R + 1$):
  `intL1Ball_distToCompl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

open Combinatorics.Grid

/-- Exact cardinality of the closed $\ell_\infty$ ball $B^\infty_r(x) \subseteq \mathbb{Z}^D$:
$\#B^\infty_r(x) = (2r + 1)^D$. -/
@[simp, grind =]
theorem card_intLInfBall (D : ℕ) (x : Fin D → ℤ) (r : ℕ) :
    (intLInfBall x r).card = (2 * r + 1) ^ D := by
  rw [intLInfBall_def, Fintype.card_piFinset]
  calc
    ∏ i : Fin D, (Finset.Icc (x i - (r : ℤ)) (x i + (r : ℤ))).card
      = ∏ _i : Fin D, (2 * r + 1) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [Int.card_Icc]; omega
    _ = (2 * r + 1) ^ D := by simp

/-- Upper cardinality bound for the closed $\ell_1$ ball $B^1_r(x) \subseteq \mathbb{Z}^D$:
$\#B^1_r(x) \le (2r + 1)^D$. -/
theorem card_intL1Ball_le (D : ℕ) (x : Fin D → ℤ) (r : ℕ) :
    (intL1Ball x r).card ≤ (2 * r + 1) ^ D :=
  (Finset.card_le_card (intL1Ball_subset_intLInfBall x r)).trans (card_intLInfBall D x r).le

/-- Lower polynomial volume-growth bound on $\mathbb{Z}^D$ for $D \ge 2$ and $R \ge 1$:
$(2D)^{-D} R^D \le \#B^1_{\lfloor R \rfloor}(x)$. -/
theorem card_intL1Ball_ge (D : ℕ) (hD : 2 ≤ D) (x : Fin D → ℤ) {R : ℝ} (hR : 1 ≤ R) :
    (((2 * D : ℝ) ^ D)⁻¹) * R ^ D ≤ ((intL1Ball x (Nat.floor R)).card : ℝ) := by
  let r := Nat.floor R
  let m := r / D
  have hDpos : 0 < D := by omega
  have hsub : intLInfBall x m ⊆ intL1Ball x r :=
    (intLInfBall_subset_intL1Ball_mul x m).trans (intL1Ball_mono x (Nat.mul_div_le r D))
  have hcard : (2 * m + 1) ^ D ≤ (intL1Ball x r).card := by
    rw [← card_intLInfBall D x m]
    exact Finset.card_le_card hsub
  have hr_lt : r + 1 ≤ D * (2 * m + 1) := by
    have hrem : r % D < D := Nat.mod_lt r hDpos
    have hdiv : D * m + r % D = r := Nat.div_add_mod r D
    have hm : m + 1 ≤ 2 * m + 1 := by omega
    calc
      r + 1 = D * m + r % D + 1 := by rw [hdiv]
      _ ≤ D * m + D := by omega
      _ = D * (m + 1) := by ring
      _ ≤ D * (2 * m + 1) := Nat.mul_le_mul_left D hm
  have hR_le : R ≤ (2 * (D : ℝ)) * (2 * (m : ℝ) + 1) := by
    have hfloor : R < (r : ℝ) + 1 := Nat.lt_floor_add_one R
    have hr_real : ((r : ℝ) + 1) ≤ (D : ℝ) * (2 * (m : ℝ) + 1) := by exact_mod_cast hr_lt
    have hm0 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
    have hD2 : (D : ℝ) ≤ 2 * (D : ℝ) := by linarith
    calc
      R ≤ (r : ℝ) + 1 := hfloor.le
      _ ≤ (D : ℝ) * (2 * (m : ℝ) + 1) := hr_real
      _ ≤ (2 * (D : ℝ)) * (2 * (m : ℝ) + 1) := mul_le_mul_of_nonneg_right hD2 hm0
  have hdiv_le : R / (2 * (D : ℝ)) ≤ 2 * (m : ℝ) + 1 := by
    have hD0 : (0 : ℝ) < 2 * (D : ℝ) := by positivity
    exact (div_le_iff₀ hD0).mpr (by linarith)
  have hR0 : 0 ≤ R / (2 * (D : ℝ)) := by
    have hRnn : 0 ≤ R := by linarith
    positivity
  calc
    (((2 * D : ℝ) ^ D)⁻¹) * R ^ D
      = (R / (2 * (D : ℝ))) ^ D := by
          rw [div_pow, div_eq_inv_mul]
    _ ≤ (2 * (m : ℝ) + 1) ^ D := pow_le_pow_left₀ hR0 hdiv_le D
    _ = (((2 * m + 1) ^ D : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((intL1Ball x r).card : ℝ) := by exact_mod_cast hcard

/-- Upper polynomial volume-growth bound on $\mathbb{Z}^D$ for $D \ge 2$ and $R \ge 1$:
$\#B^1_{\lfloor R \rfloor}(x) \le (2D)^D R^D$. -/
theorem card_intL1Ball_le_mul_rpow (D : ℕ) (hD : 2 ≤ D) (x : Fin D → ℤ) {R : ℝ} (hR : 1 ≤ R) :
    ((intL1Ball x (Nat.floor R)).card : ℝ) ≤ (2 * D : ℝ) ^ D * R ^ D := by
  let r := Nat.floor R
  have hR0 : 0 ≤ R := by linarith
  have hr_le : (r : ℝ) ≤ R := Nat.floor_le hR0
  have hD2 : (3 : ℝ) ≤ 2 * (D : ℝ) := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hbase : 2 * (r : ℝ) + 1 ≤ (2 * (D : ℝ)) * R := by
    calc
      2 * (r : ℝ) + 1 ≤ 2 * R + 1 := by linarith
      _ ≤ 2 * R + R := by linarith
      _ = 3 * R := by ring
      _ ≤ (2 * (D : ℝ)) * R := mul_le_mul_of_nonneg_right hD2 hR0
  have hcard : ((intL1Ball x r).card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ D := by
    exact_mod_cast card_intL1Ball_le D x r
  calc
    ((intL1Ball x r).card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ D := hcard
    _ ≤ ((2 * (D : ℝ)) * R) ^ D := pow_le_pow_left₀ (by positivity) hbase D
    _ = (2 * D : ℝ) ^ D * R ^ D := by rw [mul_pow]

/-- Volume doubling bound comparing the origin-centered $\ell_1$-balls of radius $2r$ and $r$ in
$\mathbb{Z}^D$ for $D \ge 1$ and $r \ge 1$: $\#B^1_{2r}(0) \le (5D)^D \#B^1_r(0)$. -/
theorem card_intL1Ball_two_mul_le (D : ℕ) (hD : 1 ≤ D) (r : ℕ) (hr : 1 ≤ r) :
    ((intL1Ball (0 : Fin D → ℤ) (2 * r)).card : ℝ) ≤
      (5 * (D : ℝ)) ^ D * ((intL1Ball (0 : Fin D → ℤ) r).card : ℝ) := by
  let m := r / D
  have hDpos : 0 < D := by omega
  have hsub : intLInfBall (0 : Fin D → ℤ) m ⊆ intL1Ball (0 : Fin D → ℤ) r :=
    (intLInfBall_subset_intL1Ball_mul 0 m).trans (intL1Ball_mono 0 (Nat.mul_div_le r D))
  have hcard_m : (2 * m + 1) ^ D ≤ (intL1Ball (0 : Fin D → ℤ) r).card := by
    rw [← card_intLInfBall D 0 m]
    exact Finset.card_le_card hsub
  have hr_le : r ≤ D * (2 * m + 1) := by
    have hrem : r % D < D := Nat.mod_lt r hDpos
    have hdiv : D * m + r % D = r := Nat.div_add_mod r D
    have hm : m + 1 ≤ 2 * m + 1 := by omega
    calc
      r = D * m + r % D := hdiv.symm
      _ ≤ D * m + D := by omega
      _ = D * (m + 1) := by ring
      _ ≤ D * (2 * m + 1) := Nat.mul_le_mul_left D hm
  have hbase : 2 * (2 * r) + 1 ≤ (5 * D) * (2 * m + 1) := by
    calc
      2 * (2 * r) + 1 = 4 * r + 1 := by ring
      _ ≤ 5 * r := by omega
      _ ≤ 5 * (D * (2 * m + 1)) := Nat.mul_le_mul_left 5 hr_le
      _ = (5 * D) * (2 * m + 1) := by ring
  have hnat :
      (intL1Ball (0 : Fin D → ℤ) (2 * r)).card ≤
        (5 * D) ^ D * (intL1Ball (0 : Fin D → ℤ) r).card := by
    calc
      (intL1Ball (0 : Fin D → ℤ) (2 * r)).card
        ≤ (2 * (2 * r) + 1) ^ D := card_intL1Ball_le D 0 (2 * r)
      _ ≤ ((5 * D) * (2 * m + 1)) ^ D := Nat.pow_le_pow_left hbase D
      _ = (5 * D) ^ D * (2 * m + 1) ^ D := mul_pow _ _ D
      _ ≤ (5 * D) ^ D * (intL1Ball (0 : Fin D → ℤ) r).card :=
          Nat.mul_le_mul_left _ hcard_m
  exact_mod_cast hnat

private def stepInt (a b : ℤ) (t : ℕ) : ℤ :=
  if a ≤ b then a + (t : ℤ) else a - (t : ℤ)

private lemma stepInt_zero (a b : ℤ) : stepInt a b 0 = a := by
  simp [stepInt]

private lemma stepInt_end (a b : ℤ) : stepInt a b (a - b).natAbs = b := by
  simp only [stepInt]
  split_ifs <;> omega

private lemma abs_stepInt_sub_succ (a b : ℤ) (t : ℕ) :
    |stepInt a b t - stepInt a b (t + 1)| = 1 := by
  simp only [stepInt]
  split_ifs
  · rw [show a + (t : ℤ) - (a + ((t + 1 : ℕ) : ℤ)) = -1 by omega]; simp
  · rw [show a - (t : ℤ) - (a - ((t + 1 : ℕ) : ℤ)) = 1 by omega]; simp

private lemma natAbs_stepInt_le (a b : ℤ) {t : ℕ} (ht : t ≤ (a - b).natAbs) :
    (stepInt a b t).natAbs ≤ max a.natAbs b.natAbs := by
  let m := max a.natAbs b.natAbs
  have ha0 : (a.natAbs : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hb0 : (b.natAbs : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
  have ha1 : -(m : ℤ) ≤ a ∧ a ≤ (m : ℤ) := by
    rw [← abs_le, ← Int.natCast_natAbs]; exact ha0
  have hb1 : -(m : ℤ) ≤ b ∧ b ≤ (m : ℤ) := by
    rw [← abs_le, ← Int.natCast_natAbs]; exact hb0
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  have ht' : (t : ℤ) ≤ |a - b| := by
    rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr ht
  simp only [stepInt]
  split_ifs with hab
  · have hle : (t : ℤ) ≤ b - a := by rw [abs_of_nonpos (sub_nonpos.mpr hab)] at ht'; omega
    omega
  · have hle : (t : ℤ) ≤ a - b := by rw [abs_of_pos (by omega)] at ht'; omega
    omega

private lemma exists_step_mem_not_mem {n : ℕ} {P : ℕ → Prop} (h0 : P 0) (hn : ¬ P n) :
    ∃ t < n, P t ∧ ¬ P (t + 1) := by
  induction n with
  | zero => exact absurd h0 hn
  | succ m ih =>
    by_cases hm : P m
    · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩
    · obtain ⟨t, ht, hPt, hPnt⟩ := ih hm
      exact ⟨t, Nat.lt_succ_of_lt ht, hPt, hPnt⟩

private def stage1 {D : ℕ} (x y : Fin D → ℤ) (k : ℕ) : Fin D → ℤ :=
  fun j ↦ if (j : ℕ) < k ∧ ¬ (x j).natAbs < (y j).natAbs then y j else x j

private def stage2 {D : ℕ} (x y : Fin D → ℤ) (k : ℕ) : Fin D → ℤ :=
  fun j ↦ if (j : ℕ) < k ∨ ¬ (x j).natAbs < (y j).natAbs then y j else x j

private def isY {D : ℕ} (phase : Bool) (mask : Fin D → Bool) (k j : Fin D) : Bool :=
  if phase = true then decide ((j : ℕ) < (k : ℕ)) || !mask j
  else decide ((j : ℕ) < (k : ℕ)) && !mask j

private lemma stage1_zero {D : ℕ} (x y : Fin D → ℤ) : stage1 x y 0 = x := by
  ext j; simp [stage1]

private lemma stage1_end_eq_stage2_zero {D : ℕ} (x y : Fin D → ℤ) :
    stage1 x y D = stage2 x y 0 := by
  ext j; simp [stage1, stage2, j.isLt]

private lemma stage2_end {D : ℕ} (x y : Fin D → ℤ) : stage2 x y D = y := by
  ext j; simp [stage2, j.isLt]

private lemma mem_intL1Ball_zero_of_natAbs_le {D r : ℕ} {z x : Fin D → ℤ}
    (hx : x ∈ intL1Ball (0 : Fin D → ℤ) r)
    (hle : ∀ j : Fin D, (z j).natAbs ≤ (x j).natAbs) :
    z ∈ intL1Ball (0 : Fin D → ℤ) r := by
  rw [mem_intL1Ball, intL1Dist_zero_left] at hx ⊢
  rw [intL1Norm_def] at hx ⊢
  exact (Finset.sum_le_sum fun j _ ↦ hle j).trans hx

private lemma exists_cross_step {D r : ℕ} {A : Finset (Fin D → ℤ)} {x y : Fin D → ℤ}
    (hx : x ∈ intL1Ball (0 : Fin D → ℤ) r) (hy : y ∈ intL1Ball (0 : Fin D → ℤ) r)
    (hxA : x ∈ A) (hyA : y ∉ A) :
    ∃ (w w' : Fin D → ℤ) (phase : Bool) (k : Fin D),
      w ∈ A ∧ w' ∈ intL1Ball (0 : Fin D → ℤ) r \ A ∧
      (SimpleGraph.intLatticeGraph D).Adj w w' ∧
      (∀ j ≠ k, w j = w' j) ∧ w k ≠ w' k ∧
      (∀ j ≠ k, w j =
        if isY phase (fun i ↦ decide ((x i).natAbs < (y i).natAbs)) k j = true
        then y j else x j) := by
  let B := intL1Ball (0 : Fin D → ℤ) r
  by_cases hmid : stage1 x y D ∈ A
  · have hstart : stage2 x y 0 ∈ A := by rwa [← stage1_end_eq_stage2_zero]
    have hend : stage2 x y D ∉ A := by rwa [stage2_end]
    obtain ⟨k0, hk0, hkA, hkNA⟩ :=
      exists_step_mem_not_mem (P := fun k ↦ stage2 x y k ∈ A) hstart hend
    let k : Fin D := ⟨k0, hk0⟩
    have hlt : (x k).natAbs < (y k).natAbs := by
      by_contra hnot
      have heq : stage2 x y k0 = stage2 x y (k0 + 1) := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [stage2, k, hnot]
        · have hjne : (j : ℕ) ≠ k0 := fun h ↦ hj (Fin.ext h)
          simp [stage2, show (j : ℕ) < k0 + 1 ↔ (j : ℕ) < k0 by omega]
      exact hkNA (heq ▸ hkA)
    let n := (x k - y k).natAbs
    let v : ℕ → (Fin D → ℤ) := fun t ↦ Function.update (stage2 x y k0) k (stepInt (x k) (y k) t)
    have hv0 : v 0 = stage2 x y k0 := by
      ext j
      by_cases hj : j = k
      · subst hj; simp [v, stepInt_zero, stage2, k, hlt]
      · simp [v, hj]
    have hvn : v n = stage2 x y (k0 + 1) := by
      ext j
      by_cases hj : j = k
      · subst hj
        simp only [v, Function.update_self, stage2, k]
        split_ifs with hcond
        · exact stepInt_end (x ⟨k0, hk0⟩) (y ⟨k0, hk0⟩)
        · exfalso; apply hcond; left; omega
      · have hjne : (j : ℕ) ≠ k0 := fun h ↦ hj (Fin.ext h)
        simp [v, hj, stage2, show (j : ℕ) < k0 + 1 ↔ (j : ℕ) < k0 by omega]
    have hv_mem : ∀ t ≤ n, v t ∈ B := fun t ht ↦ by
      refine mem_intL1Ball_zero_of_natAbs_le hy fun j ↦ ?_
      by_cases hj : j = k
      · subst hj
        simp only [v, Function.update_self]
        exact (natAbs_stepInt_le (x k) (y k) ht).trans (max_le hlt.le le_rfl)
      · simp only [v, Function.update_of_ne hj, stage2]
        split_ifs
        · exact le_rfl
        · push Not at *
          rename_i hcond
          exact hcond.2.le
    obtain ⟨t, ht, hvtA, hvtNA⟩ :=
      exists_step_mem_not_mem (P := fun t ↦ v t ∈ A) (hv0.symm ▸ hkA) (hvn.symm ▸ hkNA)
    have hvt1B : v (t + 1) ∈ B := hv_mem (t + 1) ht
    have hadj : (SimpleGraph.intLatticeGraph D).Adj (v t) (v (t + 1)) := by
      rw [SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨k, fun j hj ↦ by simp [v, hj], ?_⟩
      simp only [v, Function.update_self]
      exact abs_stepInt_sub_succ (x k) (y k) t
    have hne : v t k ≠ v (t + 1) k := fun heq ↦ by
      have habs := abs_stepInt_sub_succ (x k) (y k) t
      simp only [v, Function.update_self] at heq
      rw [heq, sub_self, abs_zero] at habs
      exact one_ne_zero habs.symm
    refine ⟨v t, v (t + 1), true, k, hvtA, Finset.mem_sdiff.mpr ⟨hvt1B, hvtNA⟩, hadj,
      fun j hj ↦ by simp [v, hj], hne, fun j hj ↦ ?_⟩
    simp [v, hj, stage2, isY, k]
  · have hstart : stage1 x y 0 ∈ A := by rwa [stage1_zero]
    obtain ⟨k0, hk0, hkA, hkNA⟩ :=
      exists_step_mem_not_mem (P := fun k ↦ stage1 x y k ∈ A) hstart hmid
    let k : Fin D := ⟨k0, hk0⟩
    have hnlt : ¬ (x k).natAbs < (y k).natAbs := by
      intro hlt
      have heq : stage1 x y k0 = stage1 x y (k0 + 1) := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [stage1, k, hlt]
        · have hjne : (j : ℕ) ≠ k0 := fun h ↦ hj (Fin.ext h)
          simp [stage1, show (j : ℕ) < k0 + 1 ↔ (j : ℕ) < k0 by omega]
      exact hkNA (heq ▸ hkA)
    let n := (x k - y k).natAbs
    let v : ℕ → (Fin D → ℤ) := fun t ↦ Function.update (stage1 x y k0) k (stepInt (x k) (y k) t)
    have hv0 : v 0 = stage1 x y k0 := by
      ext j
      by_cases hj : j = k
      · subst hj; simp [v, stepInt_zero, stage1, k]
      · simp [v, hj]
    have hvn : v n = stage1 x y (k0 + 1) := by
      ext j
      by_cases hj : j = k
      · subst hj
        simp only [v, Function.update_self, stage1, k]
        split_ifs with hcond
        · exact stepInt_end (x ⟨k0, hk0⟩) (y ⟨k0, hk0⟩)
        · exfalso; apply hcond; exact ⟨by omega, hnlt⟩
      · have hjne : (j : ℕ) ≠ k0 := fun h ↦ hj (Fin.ext h)
        simp [v, hj, stage1, show (j : ℕ) < k0 + 1 ↔ (j : ℕ) < k0 by omega]
    have hv_mem : ∀ t ≤ n, v t ∈ B := fun t ht ↦ by
      refine mem_intL1Ball_zero_of_natAbs_le hx fun j ↦ ?_
      by_cases hj : j = k
      · subst hj
        simp only [v, Function.update_self]
        exact (natAbs_stepInt_le (x k) (y k) ht).trans (max_le le_rfl (not_lt.mp hnlt))
      · simp only [v, Function.update_of_ne hj, stage1]
        split_ifs with hcond
        · exact not_lt.mp hcond.2
        · exact le_rfl
    obtain ⟨t, ht, hvtA, hvtNA⟩ :=
      exists_step_mem_not_mem (P := fun t ↦ v t ∈ A) (hv0.symm ▸ hkA) (hvn.symm ▸ hkNA)
    have hvt1B : v (t + 1) ∈ B := hv_mem (t + 1) ht
    have hadj : (SimpleGraph.intLatticeGraph D).Adj (v t) (v (t + 1)) := by
      rw [SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨k, fun j hj ↦ by simp [v, hj], ?_⟩
      simp only [v, Function.update_self]
      exact abs_stepInt_sub_succ (x k) (y k) t
    have hne : v t k ≠ v (t + 1) k := fun heq ↦ by
      have habs := abs_stepInt_sub_succ (x k) (y k) t
      simp only [v, Function.update_self] at heq
      rw [heq, sub_self, abs_zero] at habs
      exact one_ne_zero habs.symm
    refine ⟨v t, v (t + 1), false, k, hvtA, Finset.mem_sdiff.mpr ⟨hvt1B, hvtNA⟩, hadj,
      fun j hj ↦ by simp [v, hj], hne, fun j hj ↦ ?_⟩
    simp [v, hj, stage1, isY, k]

private noncomputable def diffCoord {D : ℕ} (hD : 1 ≤ D) (w w' : Fin D → ℤ) : Fin D := by
  classical
  exact if h : ∃ k : Fin D, w k ≠ w' k then Classical.choose h else ⟨0, hD⟩

private lemma diffCoord_eq {D : ℕ} (hD : 1 ≤ D) {w w' : Fin D → ℤ} {k : Fin D}
    (heq : ∀ j ≠ k, w j = w' j) (hne : w k ≠ w' k) :
    diffCoord hD w w' = k := by
  classical
  have hex : ∃ i : Fin D, w i ≠ w' i := ⟨k, hne⟩
  simp only [diffCoord, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  by_contra hne'
  exact hspec (heq (Classical.choose hex) hne')

private noncomputable def crossWitness {D r : ℕ} (hD1 : 1 ≤ D) {A : Finset (Fin D → ℤ)}
    (hA : A ⊆ intL1Ball (0 : Fin D → ℤ) r) (x y : Fin D → ℤ) :
    (Fin D → ℤ) × (Fin D → ℤ) × Bool × Fin D := by
  classical
  exact if hxy : x ∈ A ∧ y ∈ intL1Ball (0 : Fin D → ℤ) r \ A then
    let hy := Finset.mem_sdiff.mp hxy.2
    let hex := exists_cross_step (hA hxy.1) hy.1 hxy.1 hy.2
    (hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
      hex.choose_spec.choose_spec.choose_spec.choose)
  else (0, 0, false, ⟨0, hD1⟩)

private lemma crossWitness_spec {D r : ℕ} (hD1 : 1 ≤ D) {A : Finset (Fin D → ℤ)}
    (hA : A ⊆ intL1Ball (0 : Fin D → ℤ) r) {x y : Fin D → ℤ}
    (hxA : x ∈ A) (hyBs : y ∈ intL1Ball (0 : Fin D → ℤ) r \ A) :
    let wit := crossWitness hD1 hA x y
    let w := wit.1
    let w' := wit.2.1
    let phase := wit.2.2.1
    let k := wit.2.2.2
    w ∈ A ∧ w' ∈ intL1Ball (0 : Fin D → ℤ) r \ A ∧
    (SimpleGraph.intLatticeGraph D).Adj w w' ∧
    (∀ j ≠ k, w j = w' j) ∧ w k ≠ w' k ∧
    (∀ j ≠ k, w j =
      if isY phase (fun i ↦ decide ((x i).natAbs < (y i).natAbs)) k j = true
      then y j else x j) := by
  classical
  have hxy : x ∈ A ∧ y ∈ intL1Ball (0 : Fin D → ℤ) r \ A := ⟨hxA, hyBs⟩
  simp only [crossWitness, hxy]
  exact (exists_cross_step (hA hxA) (Finset.mem_sdiff.mp hyBs).1 hxA
    (Finset.mem_sdiff.mp hyBs).2).choose_spec.choose_spec.choose_spec.choose_spec

private lemma intL1Ball_zero_rel_isoperimetric (D : ℕ) (hD : 2 ≤ D) (r : ℕ) (hr : 1 ≤ r)
    (A : Finset (Fin D → ℤ)) (hA : A ⊆ intL1Ball (0 : Fin D → ℤ) r) :
    (min A.card ((intL1Ball (0 : Fin D → ℤ) r \ A).card) : ℝ) ≤
      (12 * (2 : ℝ) ^ D * (5 * (D : ℝ)) ^ D) * (r : ℝ) *
        (∑ x ∈ A, ∑ _y ∈ ((intL1Ball (0 : Fin D → ℤ) r \ A).filter
          ((SimpleGraph.intLatticeGraph D).Adj x)), (1 : ℝ)) := by
  classical
  let B := intL1Ball (0 : Fin D → ℤ) r
  let S := A ×ˢ (B \ A)
  let E_edges := S.filter (fun e ↦ (SimpleGraph.intLatticeGraph D).Adj e.1 e.2)
  let Codes := (Finset.univ : Finset Bool) ×ˢ
    ((Finset.univ : Finset (Fin D → Bool)) ×ˢ
      (intL1Ball (0 : Fin D → ℤ) (2 * r) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)))
  have hD1 : 1 ≤ D := by omega
  let encode : (Fin D → ℤ) × (Fin D → ℤ) →
      ((Fin D → ℤ) × (Fin D → ℤ)) × (Bool × (Fin D → Bool) × (Fin D → ℤ) × ℤ) := fun p ↦
    let x := p.1
    let y := p.2
    let wit := crossWitness hD1 hA x y
    let w := wit.1
    let w' := wit.2.1
    let phase := wit.2.2.1
    let k := wit.2.2.2
    let mask : Fin D → Bool := fun i ↦ decide ((x i).natAbs < (y i).natAbs)
    let u : Fin D → ℤ := fun j ↦
      if j = k then y k else if isY phase mask k j = true then x j else y j
    ((w, w'), (phase, mask, u, x k))
  let decode : ((Fin D → ℤ) × (Fin D → ℤ)) × (Bool × (Fin D → Bool) × (Fin D → ℤ) × ℤ) →
      (Fin D → ℤ) × (Fin D → ℤ) := fun q ↦
    let w := q.1.1
    let w' := q.1.2
    let k := diffCoord hD1 w w'
    let phase := q.2.1
    let mask := q.2.2.1
    let u := q.2.2.2.1
    let xk := q.2.2.2.2
    (fun j ↦ if j = k then xk else if isY phase mask k j = true then u j else w j,
     fun j ↦ if j = k then u k else if isY phase mask k j = true then w j else u j)
  have hS_maps : ∀ p ∈ S, encode p ∈ E_edges ×ˢ Codes := by
    intro p hp
    have hxA : p.1 ∈ A := (Finset.mem_product.mp hp).1
    have hyBs : p.2 ∈ B \ A := (Finset.mem_product.mp hp).2
    have hxB : p.1 ∈ B := hA hxA
    have hyB : p.2 ∈ B := (Finset.mem_sdiff.mp hyBs).1
    obtain ⟨hwA, hw'Bs, hadj, _, _, _⟩ := crossWitness_spec hD1 hA hxA hyBs
    have he_mem : ((crossWitness hD1 hA p.1 p.2).1, (crossWitness hD1 hA p.1 p.2).2.1) ∈
        E_edges :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwA, hw'Bs⟩, hadj⟩
    have hu_mem : (encode p).2.2.2.1 ∈ intL1Ball (0 : Fin D → ℤ) (2 * r) := by
      rw [mem_intL1Ball, intL1Dist_zero_left, intL1Norm_def]
      rw [mem_intL1Ball, intL1Dist_zero_left, intL1Norm_def] at hxB hyB
      have hcoord : ∀ j : Fin D, ((encode p).2.2.2.1 j).natAbs ≤
          (p.1 j).natAbs + (p.2 j).natAbs := fun j ↦ by
        simp only [encode]
        split_ifs with hj
        · subst hj; omega
        · omega
        · omega
      calc
        ∑ j : Fin D, ((encode p).2.2.2.1 j).natAbs
          ≤ ∑ j : Fin D, ((p.1 j).natAbs + (p.2 j).natAbs) := Finset.sum_le_sum fun j _ ↦ hcoord j
        _ = (∑ j : Fin D, (p.1 j).natAbs) + ∑ j : Fin D, (p.2 j).natAbs := Finset.sum_add_distrib
        _ ≤ r + r := Nat.add_le_add hxB hyB
        _ = 2 * r := (two_mul r).symm
    have hxk_mem : (encode p).2.2.2.2 ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
      rw [mem_intL1Ball, intL1Dist_zero_left, intL1Norm_def] at hxB
      have hle : (p.1 (crossWitness hD1 hA p.1 p.2).2.2.2).natAbs ≤ r :=
        (Finset.single_le_sum (f := fun j : Fin D ↦ (p.1 j).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans hxB
      rw [Finset.mem_Icc]
      change -(r : ℤ) ≤ p.1 (crossWitness hD1 hA p.1 p.2).2.2.2 ∧
        p.1 (crossWitness hD1 hA p.1 p.2).2.2.2 ≤ (r : ℤ)
      omega
    exact Finset.mem_product.mpr ⟨he_mem, Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hu_mem, hxk_mem⟩⟩⟩⟩
  have hdecode : ∀ p ∈ S, decode (encode p) = p := by
    intro p hp
    have hxA : p.1 ∈ A := (Finset.mem_product.mp hp).1
    have hyBs : p.2 ∈ B \ A := (Finset.mem_product.mp hp).2
    obtain ⟨_, _, _, hweq, hwne, hval⟩ := crossWitness_spec hD1 hA hxA hyBs
    have hdiff : diffCoord hD1 (crossWitness hD1 hA p.1 p.2).1
        (crossWitness hD1 hA p.1 p.2).2.1 = (crossWitness hD1 hA p.1 p.2).2.2.2 :=
      diffCoord_eq hD1 hweq hwne
    ext j
    · simp only [decode, encode, hdiff]
      by_cases hj : j = (crossWitness hD1 hA p.1 p.2).2.2.2
      · simp [hj]
      · have hjw := hval j hj
        simp only [hj, ↓reduceIte, hjw]
        split_ifs <;> rfl
    · simp only [decode, encode, hdiff]
      by_cases hj : j = (crossWitness hD1 hA p.1 p.2).2.2.2
      · simp [hj]
      · have hjw := hval j hj
        simp only [hj, ↓reduceIte, hjw]
        split_ifs <;> rfl
  have hinj : Set.InjOn encode S := fun p₁ hp₁ p₂ hp₂ hEq ↦ by
    rw [← hdecode p₁ hp₁, ← hdecode p₂ hp₂, hEq]
  have hcard_le : S.card ≤ E_edges.card * Codes.card := by
    calc
      S.card ≤ (E_edges ×ˢ Codes).card := Finset.card_le_card_of_injOn encode hS_maps hinj
      _ = E_edges.card * Codes.card := Finset.card_product _ _
  have hCodes_card :
      (Codes.card : ℝ) ≤ 6 * (2 : ℝ) ^ D * (5 * (D : ℝ)) ^ D * (r : ℝ) * (B.card : ℝ) := by
    have hIcc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
      rw [Int.card_Icc]; omega
    have hcard_eq : Codes.card = 2 * (2 ^ D * ((intL1Ball (0 : Fin D → ℤ) (2 * r)).card *
        (2 * r + 1))) := by
      simp only [Codes, Finset.card_product, Finset.card_univ, Fintype.card_bool,
        Fintype.card_fun, Fintype.card_fin, hIcc]
    have hdoub := card_intL1Ball_two_mul_le D hD1 r hr
    have h2r1 : (2 * r + 1 : ℝ) ≤ 3 * (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    calc
      (Codes.card : ℝ)
        = 2 * ((2 : ℝ) ^ D * ((intL1Ball (0 : Fin D → ℤ) (2 * r)).card : ℝ) *
            (2 * (r : ℝ) + 1)) := by
            rw [hcard_eq]
            push_cast
            ring
      _ ≤ 2 * ((2 : ℝ) ^ D * ((5 * (D : ℝ)) ^ D * (B.card : ℝ)) * (3 * (r : ℝ))) := by
            gcongr
      _ = 6 * (2 : ℝ) ^ D * (5 * (D : ℝ)) ^ D * (r : ℝ) * (B.card : ℝ) := by ring
  have hsum : A.card + (B \ A).card = B.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hA]
  have hmin : min A.card (B \ A).card * B.card ≤ 2 * A.card * (B \ A).card := by
    rcases le_total A.card (B \ A).card with hle | hle
    · rw [min_eq_left hle]
      calc
        A.card * B.card = A.card * (A.card + (B \ A).card) := by rw [hsum]
        _ ≤ A.card * (2 * (B \ A).card) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * A.card * (B \ A).card := by ring
    · rw [min_eq_right hle]
      calc
        (B \ A).card * B.card = (B \ A).card * (A.card + (B \ A).card) := by rw [hsum]
        _ ≤ (B \ A).card * (2 * A.card) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * A.card * (B \ A).card := by ring
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
    have : 0 < B.card := Finset.card_pos.mpr ⟨0, self_mem_intL1Ball 0 r⟩
    exact_mod_cast this
  have hE_eq : (E_edges.card : ℝ) =
      ∑ x ∈ A, ∑ y ∈ (B \ A).filter ((SimpleGraph.intLatticeGraph D).Adj x), (1 : ℝ) := by
    have hE_nat : E_edges.card =
        ∑ x ∈ A, ((B \ A).filter ((SimpleGraph.intLatticeGraph D).Adj x)).card := by
      simp only [E_edges, S, Finset.card_filter, Finset.sum_product]
    rw [hE_nat]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  have hprod : ((min A.card (B \ A).card : ℝ)) * (B.card : ℝ) ≤
      (12 * (2 : ℝ) ^ D * (5 * (D : ℝ)) ^ D * (r : ℝ) * (E_edges.card : ℝ)) * (B.card : ℝ) := by
    have h1 : ((min A.card (B \ A).card : ℝ)) * (B.card : ℝ) ≤
        2 * ((S.card : ℝ)) := by
      have hS_eq : S.card = A.card * (B \ A).card := Finset.card_product _ _
      exact_mod_cast hmin.trans (by rw [hS_eq, mul_assoc])
    have h2 : (S.card : ℝ) ≤ (E_edges.card : ℝ) * (Codes.card : ℝ) := by exact_mod_cast hcard_le
    calc
      ((min A.card (B \ A).card : ℝ)) * (B.card : ℝ)
        ≤ 2 * (S.card : ℝ) := h1
      _ ≤ 2 * ((E_edges.card : ℝ) * (Codes.card : ℝ)) := by gcongr
      _ ≤ 2 * ((E_edges.card : ℝ) * (6 * (2 : ℝ) ^ D * (5 * (D : ℝ)) ^ D * (r : ℝ) *
            (B.card : ℝ))) := by gcongr
      _ = (12 * (2 : ℝ) ^ D * (5 * (D : ℝ)) ^ D * (r : ℝ) * (E_edges.card : ℝ)) * (B.card : ℝ) := by
            ring
  have hfinal := le_of_mul_le_mul_right hprod hB_pos
  rwa [← hE_eq]

/-- Relative edge-isoperimetric inequality inside $\ell_1$-balls of $\mathbb{Z}^D$ for $D \ge 2$
and $r \ge 1$: for every $A \subseteq B^1_r(x_0)$,
$\min(\#A, \#(B^1_r(x_0) \setminus A)) \le 12 \cdot 2^D (5D)^D r \, |\partial_{B^1_r(x_0)} A|$. -/
theorem intL1Ball_rel_isoperimetric (D : ℕ) (hD : 2 ≤ D) (x₀ : Fin D → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (A : Finset (Fin D → ℤ)) (hA : A ⊆ intL1Ball x₀ r) :
    (min A.card ((intL1Ball x₀ r \ A).card) : ℝ) ≤
      (12 * (2 : ℝ) ^ D * (5 * (D : ℝ)) ^ D) * (r : ℝ) *
        (∑ x ∈ A, ∑ _y ∈ ((intL1Ball x₀ r \ A).filter
          ((SimpleGraph.intLatticeGraph D).Adj x)), (1 : ℝ)) := by
  let e : (Fin D → ℤ) ≃ (Fin D → ℤ) := Equiv.subRight x₀
  let A' : Finset (Fin D → ℤ) := A.map e.toEmbedding
  have hB_map : (intL1Ball x₀ r).map e.toEmbedding = intL1Ball (0 : Fin D → ℤ) r := by
    ext z
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_intL1Ball, intL1Dist_zero_left]
      rw [mem_intL1Ball, intL1Dist_def] at hy
      have hsub : e.toEmbedding y = -(x₀ - y) := by
        simp only [e, Equiv.coe_toEmbedding, Equiv.subRight_apply]; abel
      rw [hsub, intL1Norm_neg]
      exact hy
    · intro hz
      refine ⟨z + x₀, ?_, by simp [e]⟩
      rw [mem_intL1Ball, intL1Dist_def]
      rw [mem_intL1Ball, intL1Dist_zero_left] at hz
      have hsub : x₀ - (z + x₀) = -z := by abel
      rw [hsub, intL1Norm_neg]
      exact hz
  have hA' : A' ⊆ intL1Ball (0 : Fin D → ℤ) r := by
    rw [← hB_map]
    exact Finset.map_subset_map.mpr hA
  have hsdiff_map :
      (intL1Ball x₀ r \ A).map e.toEmbedding = intL1Ball (0 : Fin D → ℤ) r \ A' := by
    ext z
    simp only [A', Finset.mem_map, Finset.mem_sdiff, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hB_map ▸ Finset.mem_map_of_mem _ hy.1, ?_⟩
      rintro ⟨y', hy', heq⟩
      exact hy.2 (e.injective heq ▸ hy')
    · rintro ⟨hzB, hzA'⟩
      rw [← hB_map, Finset.mem_map] at hzB
      obtain ⟨y, hy, rfl⟩ := hzB
      exact ⟨y, ⟨hy, fun hyA ↦ hzA' ⟨y, hyA, rfl⟩⟩, rfl⟩
  have hcard_A : A'.card = A.card := Finset.card_map _
  have hcard_sdiff : (intL1Ball (0 : Fin D → ℤ) r \ A').card = (intL1Ball x₀ r \ A).card := by
    rw [← hsdiff_map, Finset.card_map]
  have hadj_iff : ∀ x y : Fin D → ℤ,
      (SimpleGraph.intLatticeGraph D).Adj (e x) (e y) ↔
        (SimpleGraph.intLatticeGraph D).Adj x y := fun x y ↦ by
    simp only [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, e, Equiv.subRight_apply]
    simp [sub_eq_add_neg]
  have hsum_eq :
      (∑ x ∈ A', ∑ y ∈ ((intL1Ball (0 : Fin D → ℤ) r \ A').filter
          ((SimpleGraph.intLatticeGraph D).Adj x)), (1 : ℝ)) =
        ∑ x ∈ A, ∑ y ∈ ((intL1Ball x₀ r \ A).filter
          ((SimpleGraph.intLatticeGraph D).Adj x)), (1 : ℝ) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hsdiff_map]
    have hfilt : ((intL1Ball x₀ r \ A).map e.toEmbedding).filter
        ((SimpleGraph.intLatticeGraph D).Adj (e.toEmbedding x)) =
        ((intL1Ball x₀ r \ A).filter ((SimpleGraph.intLatticeGraph D).Adj x)).map
          e.toEmbedding := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hadj⟩
        exact ⟨y, ⟨hy, (hadj_iff x y).mp hadj⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hadj⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (hadj_iff x y).mpr hadj⟩
    rw [hfilt, Finset.sum_map]
  have h0 := intL1Ball_zero_rel_isoperimetric D hD r hr A' hA'
  rwa [hcard_A, hcard_sdiff, hsum_eq] at h0

/-- Distance-to-complement estimates for the closed $\ell_1$-ball $B^1_r(x_0) \subseteq
\mathbb{Z}^D$ ($D \ge 1$): every $x \in B^1_r(x_0)$ has an exterior point $y \notin B^1_r(x_0)$ at
$\ell_1$-distance at most $r + 1$, and every exterior point $y \notin B^1_r(x_0)$ satisfies
$r + 1 \le \|x_0 - y\|_1$. -/
theorem intL1Ball_distToCompl (D : ℕ) (hD : 1 ≤ D) (x₀ : Fin D → ℤ) (r : ℕ) :
    (∀ x ∈ intL1Ball x₀ r, ∃ y ∉ intL1Ball x₀ r, intL1Dist x y ≤ r + 1) ∧
      (∀ y ∉ intL1Ball x₀ r, r + 1 ≤ intL1Dist x₀ y) := by
  refine ⟨fun x _ ↦ ?_, fun y hy ↦ ?_⟩
  · let i₀ : Fin D := ⟨0, hD⟩
    let step : ℤ := if x₀ i₀ ≤ x i₀ then ((r + 1 : ℕ) : ℤ) else -((r + 1 : ℕ) : ℤ)
    let y : Fin D → ℤ := x + intAxisPoint D i₀ step
    refine ⟨y, ?_, ?_⟩
    · rw [mem_intL1Ball, not_le]
      have hcoord : r + 1 ≤ (x₀ i₀ - y i₀).natAbs := by
        have hyi : y i₀ = x i₀ + step := by simp [y]
        rw [hyi]
        simp only [step]
        split_ifs <;> omega
      have hle : (x₀ i₀ - y i₀).natAbs ≤ intL1Dist x₀ y := by
        rw [intL1Dist_def, intL1Norm_def]
        exact Finset.single_le_sum (f := fun j : Fin D ↦ (x₀ j - y j).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    · have hdist : intL1Dist x y = r + 1 := by
        rw [intL1Dist_def]
        have hsub : x - y = -intAxisPoint D i₀ step := by
          ext j; simp [y]
        rw [hsub, intL1Norm_neg, intL1Norm_intAxisPoint]
        simp only [step]
        split_ifs
        · exact Int.natAbs_natCast (r + 1)
        · rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact hdist.le
  · rw [mem_intL1Ball, not_le] at hy
    exact hy

end Papers.arxiv_2607_08405
