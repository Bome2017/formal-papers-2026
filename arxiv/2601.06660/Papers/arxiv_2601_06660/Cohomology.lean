module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "Relative Invariants from
   Moving Frames on an Extended Manifold", arXiv:2601.06660, https://arxiv.org/abs/2601.06660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06660.Defs
public import PaperLib.Geometry.Lie.MovingFrame.Basic
public import PaperLib.Geometry.Lie.MovingFrame.FelsOlver
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Bar Complex Cohomology, Vanishing, and Realizability of Multipliers

This file formalizes the multiplicative inhomogeneous bar complex `(C^•, d^•)`, the cocycle and
coboundary groups `Z^n`, `B^n`, the cohomology groups `H^n`, the contracting homotopy induced by a
right moving frame, Theorem 2, and the realizability equivalence for multipliers from Leonid
Bedratyuk, *Relative Invariants from Moving Frames on an Extended Manifold* (`arXiv:2601.06660`):

1. **Multiplicative inhomogeneous bar complex** (Section 1.1): `Cochain G M n`,
   `cochainZeroEquiv`, `cochainOneEquiv`, the low-degree coboundaries `d0` and `d1`, the general
   coboundary `dBar G M n : Cochain G M n →* Cochain G M (n + 1)` built from `faceMul`, and the
   coboundary square identity `dBar_comp_dBar : dBar (n + 1) (dBar n c) = 1`.
2. **Cocycles, coboundaries, and cohomology** (Section 1.1): `cocycleGroup`, `coboundaryGroup`,
   `coboundaryGroup_le_cocycleGroup`, `groupActionCohomology`, and the characterization
   `cocycle1_iff_isMultiplier` of `1`-cocycles as multipliers.
3. **Contracting homotopy and vanishing cohomology** (Section 1.1): `homotopy`, the chain
   homotopy identity `homotopy_dBar_mul_dBar_homotopy` for a global right moving frame `ρ`,
   `cocycleGroup_eq_coboundaryGroup`, and `subsingleton_groupActionCohomology` for all `n ≥ 1`.
4. **Theorem 2 and realizability** (Section 1.1 and Section 3): `d0_isMultiplier`,
   `theorem_two_i`, local and global versions of Theorem 2(ii) (`theorem_two_ii`,
   `theorem_two_ii_smooth`, `theorem_two_ii_of_movingFrameOn`, `theorem_two_ii_global`), and
   `IsRealizableMultiplier` together with `isRealizableMultiplier_iff_mem_coboundary1`.

## Main declarations

* `Papers.arxiv_2601_06660.Cochain`, `Papers.arxiv_2601_06660.cochainZeroEquiv`,
  `Papers.arxiv_2601_06660.cochainOneEquiv`
* `Papers.arxiv_2601_06660.d0`, `Papers.arxiv_2601_06660.d1`,
  `Papers.arxiv_2601_06660.faceMul`, `Papers.arxiv_2601_06660.dBar`,
  `Papers.arxiv_2601_06660.dBar_comp_dBar`
* `Papers.arxiv_2601_06660.cocycleGroup`, `Papers.arxiv_2601_06660.coboundaryGroup`,
  `Papers.arxiv_2601_06660.groupActionCohomology`,
  `Papers.arxiv_2601_06660.cocycle1_iff_isMultiplier`
* `Papers.arxiv_2601_06660.homotopy`,
  `Papers.arxiv_2601_06660.homotopy_dBar_mul_dBar_homotopy`,
  `Papers.arxiv_2601_06660.cocycleGroup_eq_coboundaryGroup`,
  `Papers.arxiv_2601_06660.subsingleton_groupActionCohomology`
* `Papers.arxiv_2601_06660.d0_isMultiplier`, `Papers.arxiv_2601_06660.theorem_two_i`,
  `Papers.arxiv_2601_06660.theorem_two_ii`, `Papers.arxiv_2601_06660.theorem_two_ii_smooth`,
  `Papers.arxiv_2601_06660.theorem_two_ii_global`,
  `Papers.arxiv_2601_06660.IsRealizableMultiplier`,
  `Papers.arxiv_2601_06660.isRealizableMultiplier_iff_mem_coboundary1`

## Source correspondence

* `arXiv:2601.06660`, Section 1.1: `Cochain`, `d0`, `d1`, `dBar`, `dBar_comp_dBar`,
  `cocycleGroup`, `coboundaryGroup`, `groupActionCohomology`, `cocycle1_iff_isMultiplier`,
  `homotopy`, `subsingleton_groupActionCohomology`.
* `arXiv:2601.06660`, Section 1.1 (Theorem 2): `theorem_two_i`, `theorem_two_ii`,
  `theorem_two_ii_smooth`, `theorem_two_ii_of_movingFrameOn`, `theorem_two_ii_global`.
* `arXiv:2601.06660`, Section 3 (realizability of 1-cocycles): `isRelativeInvariant_units_d0`,
  `IsRealizableMultiplier`, `isRealizableMultiplier_iff_exists_relativeInvariant`,
  `isRealizableMultiplier_iff_mem_coboundary1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_06660

open scoped Manifold ContDiff

/-! ### 1. Multiplicative Inhomogeneous Bar Complex -/

section BarComplex

/-- The group `C^n(G, F(M)^×)` of `n`-cochains `(Fin n → G) → M → ℝˣ`. -/
abbrev Cochain (G M : Type*) (n : ℕ) := (Fin n → G) → M → ℝˣ

/-- Identification of `0`-cochains with functions `M → ℝˣ`. -/
def cochainZeroEquiv (G M : Type*) : Cochain G M 0 ≃* (M → ℝˣ) where
  toFun c := c ![]
  invFun f := fun _ ↦ f
  left_inv c := by
    funext g
    rw [Subsingleton.elim g ![]]
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem cochainZeroEquiv_apply (G M : Type*) (c : Cochain G M 0) :
    cochainZeroEquiv G M c = c ![] := by
  rfl

@[simp]
theorem cochainZeroEquiv_symm_apply (G M : Type*) (f : M → ℝˣ) (g : Fin 0 → G) :
    (cochainZeroEquiv G M).symm f g = f := by
  rfl

/-- Identification of `1`-cochains with maps `G → M → ℝˣ`. -/
def cochainOneEquiv (G M : Type*) : Cochain G M 1 ≃* (G → M → ℝˣ) where
  toFun c g := c ![g]
  invFun μ g := μ (g 0)
  left_inv c := by
    funext g
    have hg : ![g 0] = g := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    change c ![g 0] = c g
    rw [hg]
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem cochainOneEquiv_apply (G M : Type*) (c : Cochain G M 1) (g : G) :
    cochainOneEquiv G M c g = c ![g] := by
  rfl

@[simp]
theorem cochainOneEquiv_symm_apply (G M : Type*) (μ : G → M → ℝˣ) (g : Fin 1 → G) :
    (cochainOneEquiv G M).symm μ g = μ (g 0) := by
  rfl

/-- Degree-`0` coboundary `(d^0 c)(g, x) = c(g • x) / c(x)`. -/
def d0 (G M : Type*) [Group G] [MulAction G M] : Cochain G M 0 →* Cochain G M 1 where
  toFun c g x := c ![] (g 0 • x) / c ![] x
  map_one' := by
    funext g x
    simp
  map_mul' c₁ c₂ := by
    funext g x
    simp only [Pi.mul_apply]
    rw [mul_div_mul_comm]

theorem d0_def (G M : Type*) [Group G] [MulAction G M] (c : Cochain G M 0) :
    d0 G M c = fun g x ↦ c ![] (g 0 • x) / c ![] x := by
  rfl

@[simp]
theorem d0_apply {G M : Type*} [Group G] [MulAction G M]
    (c : Cochain G M 0) (g : Fin 1 → G) (x : M) :
    d0 G M c g x = c ![] (g 0 • x) / c ![] x := by
  rfl

/-- Applying `d0` to a function `f : M → ℝˣ` via `cochainZeroEquiv.symm` and `cochainOneEquiv`
yields `(g, x) ↦ f (g • x) / f x`. -/
theorem d0_fun {G M : Type*} [Group G] [MulAction G M]
    (f : M → ℝˣ) (g : G) (x : M) :
    cochainOneEquiv G M (d0 G M ((cochainZeroEquiv G M).symm f)) g x = f (g • x) / f x := by
  rfl

/-- Degree-`1` coboundary `(d^1 c)(g₁, g₂, x) = c(g₁, g₂ • x) * c(g₂, x) / c(g₁ * g₂, x)`. -/
def d1 (G M : Type*) [Group G] [MulAction G M] : Cochain G M 1 →* Cochain G M 2 where
  toFun c g x := c ![g 0] (g 1 • x) * c ![g 1] x / c ![g 0 * g 1] x
  map_one' := by
    funext g x
    simp
  map_mul' c₁ c₂ := by
    funext g x
    simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv]
    ac_rfl

theorem d1_def (G M : Type*) [Group G] [MulAction G M] (c : Cochain G M 1) :
    d1 G M c = fun g x ↦ c ![g 0] (g 1 • x) * c ![g 1] x / c ![g 0 * g 1] x := by
  rfl

@[simp]
theorem d1_apply {G M : Type*} [Group G] [MulAction G M]
    (c : Cochain G M 1) (g : Fin 2 → G) (x : M) :
    d1 G M c g x = c ![g 0] (g 1 • x) * c ![g 1] x / c ![g 0 * g 1] x := by
  rfl

/-- Face multiplication map on `Fin (m + 2) → G` merging `(i.castSucc, i.succ)` into
`g i.castSucc * g i.succ`. -/
def faceMul {G : Type*} [Mul G] {m : ℕ} (i : Fin (m + 1)) (g : Fin (m + 2) → G) :
    Fin (m + 1) → G :=
  fun j ↦
    if j.val < i.val then g j.castSucc
    else if j.val = i.val then g i.castSucc * g i.succ
    else g j.succ

theorem faceMul_def {G : Type*} [Mul G] {m : ℕ} (i : Fin (m + 1)) (g : Fin (m + 2) → G) :
    faceMul i g = fun j ↦
      if j.val < i.val then g j.castSucc
      else if j.val = i.val then g i.castSucc * g i.succ
      else g j.succ := by
  rfl

theorem faceMul_apply {G : Type*} [Mul G] {m : ℕ}
    (i : Fin (m + 1)) (g : Fin (m + 2) → G) (j : Fin (m + 1)) :
    faceMul i g j =
      if j.val < i.val then g j.castSucc
      else if j.val = i.val then g i.castSucc * g i.succ
      else g j.succ := by
  rfl

private def dBarSucc (G M : Type*) [Group G] [MulAction G M] (m : ℕ) :
    Cochain G M (m + 1) →* Cochain G M (m + 2) where
  toFun c g x :=
    c (fun j ↦ g j.succ) x *
      (∏ i : Fin (m + 1), (c (faceMul i g) x) ^ ((-1 : ℤ) ^ (i.val + 1))) *
      (c (fun j ↦ g j.castSucc) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 2))
  map_one' := by
    funext g x
    simp
  map_mul' c₁ c₂ := by
    funext g x
    simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
    ac_rfl

/-- The coboundary operator `d^n : C^n(G, F(M)^×) →* C^{n+1}(G, F(M)^×)` of the multiplicative
inhomogeneous bar complex. -/
def dBar (G M : Type*) [Group G] [MulAction G M] :
    (n : ℕ) → Cochain G M n →* Cochain G M (n + 1)
  | 0 => d0 G M
  | m + 1 => dBarSucc G M m

@[simp]
theorem dBar_zero (G M : Type*) [Group G] [MulAction G M] :
    dBar G M 0 = d0 G M := by
  rfl

theorem dBar_succ_apply {G M : Type*} [Group G] [MulAction G M]
    (m : ℕ) (c : Cochain G M (m + 1)) (g : Fin (m + 2) → G) (x : M) :
    dBar G M (m + 1) c g x =
      c (fun j ↦ g j.succ) x *
        (∏ i : Fin (m + 1), (c (faceMul i g) x) ^ ((-1 : ℤ) ^ (i.val + 1))) *
        (c (fun j ↦ g j.castSucc) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 2)) := by
  rfl

/-- In degree `1`, `dBar G M 1` coincides with `d1 G M`. -/
@[simp]
theorem dBar_one (G M : Type*) [Group G] [MulAction G M] :
    dBar G M 1 = d1 G M := by
  ext c g x
  rw [dBar_succ_apply, d1_apply]
  have hsucc : (fun j : Fin 1 ↦ g j.succ) = ![g 1] := by
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  have hcast : (fun j : Fin 1 ↦ g j.castSucc) = ![g 0] := by
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  have hface : faceMul (0 : Fin 1) g = ![g 0 * g 1] := by
    funext j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    rfl
  have hlast : g (Fin.last 1) = g 1 := rfl
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, zero_add, pow_one,
    Finset.prod_singleton, zpow_neg, zpow_one, Nat.reduceAdd, hlast,
    show ((-1 : ℤ) ^ 2 : ℤ) = 1 from by norm_num, hsucc, hcast, hface]
  rw [div_eq_mul_inv]
  ac_rfl

private def faceBar {G M : Type*} [Mul G] [SMul G M] {m : ℕ}
    (i : Fin (m + 3)) (g : Fin (m + 2) → G) (x : M) : (Fin (m + 1) → G) × M :=
  (fun j ↦
    if j.val + 1 < i.val then g j.castSucc
    else if j.val + 1 = i.val then g j.castSucc * g j.succ
    else g j.succ,
   if i.val = m + 2 then g (Fin.last (m + 1)) • x else x)

private theorem faceBar_zero {G M : Type*} [Mul G] [SMul G M] {m : ℕ}
    (g : Fin (m + 2) → G) (x : M) :
    faceBar (0 : Fin (m + 3)) g x = (fun j ↦ g j.succ, x) := by
  ext j <;> simp [faceBar]

private theorem faceBar_last {G M : Type*} [Mul G] [SMul G M] {m : ℕ}
    (g : Fin (m + 2) → G) (x : M) :
    faceBar (Fin.last (m + 2)) g x = (fun j ↦ g j.castSucc, g (Fin.last (m + 1)) • x) := by
  ext j
  · simp only [faceBar, Fin.val_last]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
  · simp [faceBar]

private theorem faceBar_succ_castSucc {G M : Type*} [Mul G] [SMul G M] {m : ℕ}
    (k : Fin (m + 1)) (g : Fin (m + 2) → G) (x : M) :
    faceBar k.succ.castSucc g x = (faceMul k g, x) := by
  ext j
  · simp only [faceBar, faceMul, Fin.val_castSucc, Fin.val_succ, Nat.add_lt_add_iff_right,
      Nat.add_right_cancel_iff]
    split_ifs with hlt heq
    · rfl
    · have hjk : j = k := Fin.ext heq
      subst hjk
      rfl
    · rfl
  · simp only [faceBar, Fin.val_castSucc, Fin.val_succ]
    split_ifs with h
    · omega
    · rfl

private theorem dBar_succ_eq_prod {G M : Type*} [Group G] [MulAction G M]
    (m : ℕ) (c : Cochain G M (m + 1)) (g : Fin (m + 2) → G) (x : M) :
    dBar G M (m + 1) c g x =
      ∏ i : Fin (m + 3),
        (c (faceBar i g x).1 (faceBar i g x).2) ^ ((-1 : ℤ) ^ i.val) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ, dBar_succ_apply]
  simp only [Fin.val_castSucc, Fin.val_zero, pow_zero, zpow_one, Fin.val_succ, Fin.val_last,
    Fin.castSucc_zero, faceBar_zero, faceBar_last, faceBar_succ_castSucc]

private theorem faceBar_fst_lt {G M : Type*} [Mul G] [SMul G M] {m : ℕ}
    {i : Fin (m + 3)} (g : Fin (m + 2) → G) (x : M) {t : Fin (m + 1)}
    (h : t.val + 1 < i.val) :
    (faceBar i g x).1 t = g t.castSucc := by
  simp [faceBar, h]

private theorem faceBar_fst_eq {G M : Type*} [Mul G] [SMul G M] {m : ℕ}
    {i : Fin (m + 3)} (g : Fin (m + 2) → G) (x : M) {t : Fin (m + 1)}
    (h : t.val + 1 = i.val) :
    (faceBar i g x).1 t = g t.castSucc * g t.succ := by
  simp [faceBar, h]

private theorem faceBar_fst_gt {G M : Type*} [Mul G] [SMul G M] {m : ℕ}
    {i : Fin (m + 3)} (g : Fin (m + 2) → G) (x : M) {t : Fin (m + 1)}
    (h : i.val < t.val + 1) :
    (faceBar i g x).1 t = g t.succ := by
  have hlt : ¬ t.val + 1 < i.val := by omega
  have heq : t.val + 1 ≠ i.val := by omega
  simp [faceBar, hlt, heq]

private theorem faceBar_snd_last {G M : Type*} [Mul G] [SMul G M] {m : ℕ}
    {i : Fin (m + 3)} (g : Fin (m + 2) → G) (x : M) (h : i.val = m + 2) :
    (faceBar i g x).2 = g (Fin.last (m + 1)) • x := by
  simp [faceBar, h]

private theorem faceBar_snd_ne_last {G M : Type*} [Mul G] [SMul G M] {m : ℕ}
    {i : Fin (m + 3)} (g : Fin (m + 2) → G) (x : M) (h : i.val ≠ m + 2) :
    (faceBar i g x).2 = x := by
  simp [faceBar, h]

private theorem faceBar_faceBar {G M : Type*} [Group G] [MulAction G M] {m : ℕ}
    (g : Fin (m + 3) → G) (x : M)
    {i : Fin (m + 4)} {j : Fin (m + 3)} (hij : i.val ≤ j.val) :
    faceBar j (faceBar i g x).1 (faceBar i g x).2 =
      faceBar ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩
        (faceBar j.succ g x).1 (faceBar j.succ g x).2 := by
  ext t
  · by_cases hti : t.val + 1 < i.val
    · have htj : t.val + 1 < j.val := lt_of_lt_of_le hti hij
      rw [faceBar_fst_lt _ _ htj, faceBar_fst_lt _ _ hti, faceBar_fst_lt _ _ hti,
        faceBar_fst_lt _ _ (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)]
    · by_cases hti_eq : t.val + 1 = i.val
      · rcases lt_or_eq_of_le hij with hij_lt | hij_eq
        · have htj : t.val + 1 < j.val := by omega
          rw [faceBar_fst_lt _ _ htj, faceBar_fst_eq _ _ hti_eq, faceBar_fst_eq _ _ hti_eq,
            faceBar_fst_lt _ _ (by simp only [Fin.val_castSucc, Fin.val_succ]; omega),
            faceBar_fst_lt _ _ (by simp only [Fin.val_succ]; omega)]
          rfl
        · have htj : t.val + 1 = j.val := by omega
          rw [faceBar_fst_eq _ _ htj, faceBar_fst_eq _ _ hti_eq,
            faceBar_fst_gt _ _ (by simp only [Fin.val_succ]; omega),
            faceBar_fst_eq _ _ hti_eq,
            faceBar_fst_lt _ _ (by simp only [Fin.val_castSucc, Fin.val_succ]; omega),
            faceBar_fst_eq _ _ (by simp only [Fin.val_succ]; omega), mul_assoc]
          rfl
      · have hti_gt : i.val < t.val + 1 := by omega
        by_cases htj : t.val + 1 < j.val
        · rw [faceBar_fst_lt _ _ htj,
            faceBar_fst_gt _ _ (by simp only [Fin.val_castSucc]; omega),
            faceBar_fst_gt _ _ hti_gt,
            faceBar_fst_lt _ _ (by simp only [Fin.val_succ]; omega)]
          rfl
        · by_cases htj_eq : t.val + 1 = j.val
          · rw [faceBar_fst_eq _ _ htj_eq,
              faceBar_fst_gt _ _ (by simp only [Fin.val_castSucc]; omega),
              faceBar_fst_gt _ _ (by simp only [Fin.val_succ]; omega),
              faceBar_fst_gt _ _ hti_gt,
              faceBar_fst_eq _ _ (by simp only [Fin.val_succ]; omega)]
            rfl
          · have htj_gt : j.val < t.val + 1 := by omega
            rw [faceBar_fst_gt _ _ htj_gt,
              faceBar_fst_gt _ _ (by simp only [Fin.val_succ]; omega),
              faceBar_fst_gt _ _ hti_gt,
              faceBar_fst_gt _ _ (by simp only [Fin.val_succ]; omega)]
  · by_cases hj : j.val = m + 2
    · have hjs : j.succ.val = m + 3 := by simp [hj]
      rcases lt_or_eq_of_le (show i.val ≤ m + 2 by omega) with hi_lt | hi_eq
      · rw [faceBar_snd_last _ _ hj,
          faceBar_snd_ne_last _ _ (show i.val ≠ m + 3 by omega),
          faceBar_snd_ne_last _ _ (ne_of_lt hi_lt),
          faceBar_snd_last _ _ hjs,
          faceBar_fst_gt _ _ (by simp only [Fin.val_last]; omega),
          Fin.succ_last]
      · rw [faceBar_snd_last _ _ hj,
          faceBar_snd_ne_last _ _ (show i.val ≠ m + 3 by omega),
          faceBar_snd_last _ _ hi_eq,
          faceBar_snd_last _ _ hjs,
          faceBar_fst_eq _ _ (by simp only [Fin.val_last]; omega),
          faceBar_fst_lt _ _ (by simp only [Fin.val_last, hjs]; omega),
          mul_smul, Fin.succ_last]
    · rw [faceBar_snd_ne_last _ _ hj,
        faceBar_snd_ne_last _ _ (show i.val ≠ m + 3 by omega),
        faceBar_snd_ne_last _ _ (show i.val ≠ m + 2 by omega),
        faceBar_snd_ne_last _ _ (by simp [hj])]

private def swapPair {m : ℕ} (p : Fin (m + 4) × Fin (m + 3)) :
    Fin (m + 4) × Fin (m + 3) :=
  if h : p.1.val ≤ p.2.val then
    (p.2.succ, ⟨p.1.val, Nat.lt_of_le_of_lt h p.2.isLt⟩)
  else
    (⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (Nat.le_succ _)⟩,
      ⟨p.1.val - 1, by omega⟩)

private theorem swapPair_involutive {m : ℕ} (p : Fin (m + 4) × Fin (m + 3)) :
    swapPair (swapPair p) = p := by
  rcases p with ⟨i, j⟩
  by_cases h : i.val ≤ j.val
  · have h1 : swapPair (i, j) = (j.succ, ⟨i.val, by omega⟩) := by
      simp [swapPair, h]
    have h2 : ¬ j.succ.val ≤ i.val := by
      simp only [Fin.val_succ]
      omega
    rw [h1]
    simp only [swapPair, h2, ↓reduceDIte]
    ext <;> simp
  · have h1 : swapPair (i, j) = (⟨j.val, by omega⟩, ⟨i.val - 1, by omega⟩) := by
      simp [swapPair, h]
    have h2 : (⟨j.val, by omega⟩ : Fin (m + 4)).val ≤ i.val - 1 := by
      simp only
      omega
    rw [h1]
    simp only [swapPair, h2, ↓reduceDIte]
    ext
    · simp; omega
    · simp

/-- The bar complex coboundary satisfies `d^{n+1} ∘ d^n = 1` for every `n : ℕ`. -/
theorem dBar_comp_dBar {G M : Type*} [Group G] [MulAction G M]
    (n : ℕ) (c : Cochain G M n) :
    dBar G M (n + 1) (dBar G M n c) = 1 := by
  cases n with
  | zero =>
    funext g x
    change dBar G M 1 (dBar G M 0 c) g x = 1
    rw [dBar_zero, dBar_one, d1_apply, d0_apply, d0_apply, d0_apply]
    simp only [Matrix.cons_val_zero]
    rw [mul_smul, div_mul_div_cancel, div_self']
  | succ m =>
    funext g x
    simp only [dBar_succ_eq_prod, Pi.one_apply]
    have hprod :
        (∏ i : Fin (m + 4),
          (∏ j : Fin (m + 3),
            (c (faceBar j (faceBar i g x).1 (faceBar i g x).2).1
               (faceBar j (faceBar i g x).1 (faceBar i g x).2).2) ^
              ((-1 : ℤ) ^ j.val)) ^ ((-1 : ℤ) ^ i.val)) =
        ∏ p : Fin (m + 4) × Fin (m + 3),
          (c (faceBar p.2 (faceBar p.1 g x).1 (faceBar p.1 g x).2).1
             (faceBar p.2 (faceBar p.1 g x).1 (faceBar p.1 g x).2).2) ^
            ((-1 : ℤ) ^ (p.1.val + p.2.val)) := by
      simp_rw [← Finset.prod_zpow, ← zpow_mul, ← pow_add]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (fun j _ ↦ ?_))
      rw [add_comm j.val i.val]
    rw [hprod]
    let f : Fin (m + 4) × Fin (m + 3) → ℝˣ := fun p ↦
      (c (faceBar p.2 (faceBar p.1 g x).1 (faceBar p.1 g x).2).1
         (faceBar p.2 (faceBar p.1 g x).1 (faceBar p.1 g x).2).2) ^
        ((-1 : ℤ) ^ (p.1.val + p.2.val))
    change ∏ p, f p = 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p ↦ p.1.val ≤ p.2.val)]
    have hswap :
        (∏ p ∈ Finset.univ.filter (fun p ↦ ¬ p.1.val ≤ p.2.val), f p) =
          ∏ q ∈ Finset.univ.filter (fun p ↦ p.1.val ≤ p.2.val), (f q)⁻¹ := by
      symm
      refine Finset.prod_bij (fun q _ ↦ swapPair q) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        simp only [swapPair, hq, ↓reduceDIte, Fin.val_succ]
        omega
      · intro q₁ _ q₂ _ h
        have h' := congrArg swapPair h
        simpa only [swapPair_involutive] using h'
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨swapPair p, ?_, swapPair_involutive p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapPair, hp, ↓reduceDIte]
        omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hfb := faceBar_faceBar g x hq
        have hswap_val : swapPair q = (q.2.succ, ⟨q.1.val, Nat.lt_of_le_of_lt hq q.2.isLt⟩) := by
          simp [swapPair, hq]
        dsimp only [f]
        rw [hswap_val, ← hfb, Fin.val_succ]
        rw [show q.2.val + 1 + q.1.val = (q.1.val + q.2.val) + 1 by omega, pow_succ,
          mul_neg_one, zpow_neg]
    rw [hswap, Finset.prod_inv_distrib, mul_inv_cancel]

end BarComplex

/-! ### 2. Cocycles, Coboundaries, Cohomology Groups, and 1-Cocycles -/

section CohomologyGroups

/-- The subgroup `Z^n(G, F(M)^×) = ker d^n` of `n`-cocycles. -/
def cocycleGroup (G M : Type*) [Group G] [MulAction G M] (n : ℕ) : Subgroup (Cochain G M n) :=
  (dBar G M n).ker

theorem cocycleGroup_def (G M : Type*) [Group G] [MulAction G M] (n : ℕ) :
    cocycleGroup G M n = (dBar G M n).ker := by
  rfl

@[simp]
theorem mem_cocycleGroup {G M : Type*} [Group G] [MulAction G M] {n : ℕ}
    {c : Cochain G M n} :
    c ∈ cocycleGroup G M n ↔ dBar G M n c = 1 :=
  MonoidHom.mem_ker

/-- The subgroup `B^n(G, F(M)^×)` of `n`-coboundaries (`⊥` for `n = 0`, `Im d^{n-1}` for
`n ≥ 1`). -/
def coboundaryGroup (G M : Type*) [Group G] [MulAction G M] :
    (n : ℕ) → Subgroup (Cochain G M n)
  | 0 => ⊥
  | m + 1 => (dBar G M m).range

theorem coboundaryGroup_zero (G M : Type*) [Group G] [MulAction G M] :
    coboundaryGroup G M 0 = ⊥ := by
  rfl

theorem coboundaryGroup_succ (G M : Type*) [Group G] [MulAction G M] (m : ℕ) :
    coboundaryGroup G M (m + 1) = (dBar G M m).range := by
  rfl

@[simp]
theorem mem_coboundaryGroup_zero {G M : Type*} [Group G] [MulAction G M] {c : Cochain G M 0} :
    c ∈ coboundaryGroup G M 0 ↔ c = 1 :=
  Subgroup.mem_bot

@[simp]
theorem mem_coboundaryGroup_succ {G M : Type*} [Group G] [MulAction G M]
    {m : ℕ} {c : Cochain G M (m + 1)} :
    c ∈ coboundaryGroup G M (m + 1) ↔ ∃ b : Cochain G M m, dBar G M m b = c :=
  MonoidHom.mem_range

/-- Every `n`-coboundary is an `n`-cocycle (`B^n ≤ Z^n`). -/
theorem coboundaryGroup_le_cocycleGroup (G M : Type*) [Group G] [MulAction G M] (n : ℕ) :
    coboundaryGroup G M n ≤ cocycleGroup G M n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    intro c hc
    rcases mem_coboundaryGroup_succ.mp hc with ⟨b, rfl⟩
    exact mem_cocycleGroup.mpr (dBar_comp_dBar m b)

/-- The `n`-th cohomology group `H^n(G, F(M)^×) = Z^n / B^n`. -/
abbrev groupActionCohomology (G M : Type*) [Group G] [MulAction G M] (n : ℕ) :=
  cocycleGroup G M n ⧸ (coboundaryGroup G M n).subgroupOf (cocycleGroup G M n)

/-- A map `μ : G → M → ℝˣ` is a multiplier if and only if its corresponding `1`-cochain lies in
`ker d^1`. -/
theorem d1_symm_eq_one_iff_isMultiplier {G M : Type*} [Group G] [MulAction G M]
    (μ : G → M → ℝˣ) :
    d1 G M ((cochainOneEquiv G M).symm μ) = 1 ↔ IsMultiplier G M μ := by
  constructor
  · intro h
    refine isMultiplier_of_map_mul (fun g₁ g₂ x ↦ ?_)
    have hx := congrFun (congrFun h ![g₁, g₂]) x
    simp only [d1_apply, cochainOneEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.one_apply, div_eq_one] at hx
    exact hx.symm
  · intro hμ
    funext g x
    simp only [d1_apply, cochainOneEquiv_symm_apply, Pi.one_apply, div_eq_one]
    exact (hμ.map_mul (g 0) (g 1) x).symm

/-- A `1`-cochain `c` belongs to `Z^1` if and only if `cochainOneEquiv G M c` is a multiplier. -/
theorem cocycle1_iff_isMultiplier {G M : Type*} [Group G] [MulAction G M]
    (c : Cochain G M 1) :
    c ∈ cocycleGroup G M 1 ↔ IsMultiplier G M (cochainOneEquiv G M c) := by
  rw [mem_cocycleGroup, dBar_one]
  conv_lhs => rw [← (cochainOneEquiv G M).symm_apply_apply c]
  exact d1_symm_eq_one_iff_isMultiplier (cochainOneEquiv G M c)

/-- A map `μ : G → M → ℝˣ` is a multiplier if and only if `(cochainOneEquiv G M).symm μ ∈ Z^1`. -/
theorem symm_mem_cocycle1_iff_isMultiplier {G M : Type*} [Group G] [MulAction G M]
    (μ : G → M → ℝˣ) :
    (cochainOneEquiv G M).symm μ ∈ cocycleGroup G M 1 ↔ IsMultiplier G M μ := by
  rw [cocycle1_iff_isMultiplier, MulEquiv.apply_symm_apply]

end CohomologyGroups

/-! ### 3. Contracting Homotopy and Vanishing of Higher Cohomology -/

section ContractingHomotopy

private theorem list_prod_ofFn_faceMul {G : Type*} [Monoid G] :
    ∀ {m : ℕ} (i : Fin (m + 1)) (g : Fin (m + 2) → G),
      (List.ofFn (faceMul i g)).prod = (List.ofFn g).prod
  | 0, i, g => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    have hf : faceMul (0 : Fin 1) g = ![g 0 * g 1] := by
      funext j
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      rfl
    rw [hf, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp
  | m + 1, i, g => by
    refine Fin.cases ?_ ?_ i
    · have htail : (fun j : Fin (m + 1) ↦ faceMul (0 : Fin (m + 2)) g j.succ) =
          fun j : Fin (m + 1) ↦ g j.succ.succ := by
        funext j
        simp [faceMul]
      have hhead : faceMul (0 : Fin (m + 2)) g 0 = g 0 * g 1 := by
        simp [faceMul]
      rw [List.ofFn_succ, hhead, htail, List.ofFn_succ (f := g),
        List.ofFn_succ (f := fun j ↦ g j.succ)]
      simp [mul_assoc]
    · intro i'
      have hhead : faceMul i'.succ g 0 = g 0 := by
        simp [faceMul]
      have htail : (fun j : Fin (m + 1) ↦ faceMul i'.succ g j.succ) =
          faceMul i' (fun j : Fin (m + 2) ↦ g j.succ) := by
        funext j
        simp only [faceMul, Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
        split_ifs with hlt heq
        · rfl
        · have hj : j = i' := Fin.ext heq
          subst hj
          rfl
        · rfl
      rw [List.ofFn_succ, hhead, htail, List.prod_cons, list_prod_ofFn_faceMul i',
        ← List.prod_cons, ← List.ofFn_succ]

private theorem list_prod_ofFn_castSucc {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (g : Fin (n + 1) → G),
      (List.ofFn (fun j : Fin n ↦ g j.castSucc)).prod * g (Fin.last n) = (List.ofFn g).prod
  | 0, g => by
    rw [List.ofFn_zero, List.ofFn_succ, List.ofFn_zero, List.prod_nil, List.prod_cons,
      List.prod_nil, one_mul, mul_one]
    rfl
  | n + 1, g => by
    rw [List.ofFn_succ (f := fun j : Fin (n + 1) ↦ g j.castSucc),
      List.ofFn_succ (f := g), List.prod_cons, List.prod_cons, mul_assoc]
    congr 1
    exact list_prod_ofFn_castSucc (fun j ↦ g j.succ)

private theorem faceMul_succ_cons {G : Type*} [Mul G] {m : ℕ}
    (i : Fin (m + 1)) (r : G) (g : Fin (m + 2) → G) :
    faceMul i.succ (Fin.cons r g) = Fin.cons r (faceMul i g) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [faceMul]
  · intro t
    simp only [faceMul, Fin.cons_succ, Fin.val_succ, Nat.add_lt_add_iff_right,
      Nat.add_right_cancel_iff]
    split_ifs with hlt heq
    · rfl
    · have hti : t = i := Fin.ext heq
      subst hti
      rfl
    · rfl

private theorem faceBar_succ_cons_movingFrame {G M : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ_eq : ∀ g : G, ∀ x : M, ρ (g • x) = ρ x * g⁻¹)
    {m : ℕ} (g : Fin (m + 2) → G) (x : M) (k : Fin (m + 3)) :
    faceBar k.succ (Fin.cons (ρ ((List.ofFn g).prod • x)) g) x =
      (Fin.cons (ρ ((List.ofFn (faceBar k g x).1).prod • (faceBar k g x).2))
        (faceBar k g x).1, (faceBar k g x).2) := by
  let r : G := ρ ((List.ofFn g).prod • x)
  change faceBar k.succ (Fin.cons r g) x = _
  refine Fin.lastCases ?_ ?_ k
  · rw [Fin.succ_last, faceBar_last, faceBar_last]
    have hprod : (List.ofFn (fun j : Fin (m + 1) ↦ g j.castSucc)).prod •
        (g (Fin.last (m + 1)) • x) = (List.ofFn g).prod • x := by
      rw [← mul_smul, list_prod_ofFn_castSucc]
    rw [hprod]
    ext1
    · funext j
      refine Fin.cases ?_ ?_ j <;> simp [r]
    · rw [← Fin.succ_last, Fin.cons_succ]
  · intro k'
    refine Fin.cases ?_ ?_ k'
    · rw [Fin.castSucc_zero, faceBar_zero]
      have hprod : r * g 0 = ρ ((List.ofFn (fun j : Fin (m + 1) ↦ g j.succ)).prod • x) := by
        dsimp only [r]
        rw [List.ofFn_succ, List.prod_cons, mul_smul, hρ_eq (g 0), inv_mul_cancel_right]
      ext1
      · funext j
        refine Fin.cases ?_ ?_ j
        · simp [faceBar, hprod]
        · intro t
          simp [faceBar]
      · simp [faceBar]
    · intro i
      have hks : i.succ.castSucc.succ = i.succ.succ.castSucc := rfl
      rw [hks, faceBar_succ_castSucc, faceBar_succ_castSucc, faceMul_succ_cons,
        list_prod_ofFn_faceMul]

/-- The contracting homotopy `h_n : C^{n+1}(G, F(M)^×) →* C^n(G, F(M)^×)` induced by a map
`ρ : M → G`. -/
def homotopy (G M : Type*) [Group G] [MulAction G M] (ρ : M → G) :
    (n : ℕ) → Cochain G M (n + 1) →* Cochain G M n
  | 0 =>
    { toFun := fun c _ x ↦ (c ![ρ x] x)⁻¹
      map_one' := by funext _ x; simp
      map_mul' := by intro c₁ c₂; funext _ x; simp [mul_comm] }
  | m + 1 =>
    { toFun := fun c g x ↦ c (Fin.cons (ρ ((List.ofFn g).prod • x)) g) x
      map_one' := by funext _ _; rfl
      map_mul' := by intro c₁ c₂; funext _ _; rfl }

@[simp]
theorem homotopy_zero_apply {G M : Type*} [Group G] [MulAction G M]
    (ρ : M → G) (c : Cochain G M 1) (g : Fin 0 → G) (x : M) :
    homotopy G M ρ 0 c g x = (c ![ρ x] x)⁻¹ := by
  rfl

@[simp]
theorem homotopy_succ_apply {G M : Type*} [Group G] [MulAction G M]
    (ρ : M → G) (m : ℕ) (c : Cochain G M (m + 2)) (g : Fin (m + 1) → G) (x : M) :
    homotopy G M ρ (m + 1) c g x = c (Fin.cons (ρ ((List.ofFn g).prod • x)) g) x := by
  rfl

/-- Contracting homotopy identity for any global right moving frame `ρ`:
`h_{n+1} (d^{n+1} c) * d^n (h_n c) = c` for all `c ∈ C^{n+1}`. -/
theorem homotopy_dBar_mul_dBar_homotopy {G M : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : MovingFrame.IsRightMovingFrame G ρ) (n : ℕ) (c : Cochain G M (n + 1)) :
    homotopy G M ρ (n + 1) (dBar G M (n + 1) c) * dBar G M n (homotopy G M ρ n c) = c := by
  have hρ_eq := MovingFrame.isRightMovingFrame_iff.mp hρ
  cases n with
  | zero =>
    funext g x
    change (homotopy G M ρ 1 (dBar G M 1 c) * dBar G M 0 (homotopy G M ρ 0 c)) g x = c g x
    rw [Pi.mul_apply, Pi.mul_apply, homotopy_succ_apply, dBar_one, d1_apply, dBar_zero, d0_apply,
      homotopy_zero_apply, homotopy_zero_apply]
    have hprod : (List.ofFn g).prod = g 0 := by
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    have hg : ![g 0] = g := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rfl
    have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
    rw [hprod, Fin.cons_zero, h1, Fin.cons_succ, hρ_eq (g 0) x, inv_mul_cancel_right, hg]
    rw [div_mul_div_comm, mul_inv_cancel (c ![ρ x] x), div_one, mul_right_comm,
      mul_inv_cancel (c ![ρ x * (g 0)⁻¹] (g 0 • x)), one_mul]
  | succ m =>
    funext g x
    rw [Pi.mul_apply, Pi.mul_apply, homotopy_succ_apply, dBar_succ_eq_prod, Fin.prod_univ_succ]
    have hhead : (faceBar (0 : Fin (m + 4))
        (Fin.cons (ρ ((List.ofFn g).prod • x)) g) x) = (g, x) := by
      rw [faceBar_zero]
      ext1
      · funext j; simp
      · rfl
    rw [hhead, Fin.val_zero, pow_zero, zpow_one]
    rw [dBar_succ_eq_prod]
    have htail :
        (∏ k : Fin (m + 3),
          (c (faceBar k.succ (Fin.cons (ρ ((List.ofFn g).prod • x)) g) x).1
             (faceBar k.succ (Fin.cons (ρ ((List.ofFn g).prod • x)) g) x).2) ^
            ((-1 : ℤ) ^ (k.succ).val)) *
        (∏ k : Fin (m + 3),
          (homotopy G M ρ (m + 1) c (faceBar k g x).1 (faceBar k g x).2) ^
            ((-1 : ℤ) ^ k.val)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun k _ ↦ ?_)
      rw [homotopy_succ_apply, faceBar_succ_cons_movingFrame hρ_eq g x k, Fin.val_succ, pow_succ,
        mul_neg_one, zpow_neg, inv_mul_cancel]
    rw [mul_assoc, htail, mul_one]

/-- When a global right moving frame exists, every `n`-cocycle (`n ≥ 1`) is a coboundary:
`Z^n(G, F(M)^×) = B^n(G, F(M)^×)`. -/
theorem cocycleGroup_eq_coboundaryGroup {G M : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : MovingFrame.IsRightMovingFrame G ρ) (n : ℕ) (hn : 1 ≤ n) :
    cocycleGroup G M n = coboundaryGroup G M n := by
  refine le_antisymm ?_ (coboundaryGroup_le_cocycleGroup G M n)
  cases n with
  | zero => omega
  | succ m =>
    intro c hc
    have hc' : dBar G M (m + 1) c = 1 := mem_cocycleGroup.mp hc
    have hhom := homotopy_dBar_mul_dBar_homotopy hρ m c
    rw [hc', MonoidHom.map_one, one_mul] at hhom
    exact mem_coboundaryGroup_succ.mpr ⟨homotopy G M ρ m c, hhom⟩

/-- When a global right moving frame exists, all higher cohomology groups `H^n(G, F(M)^×)`
(`n ≥ 1`) are trivial. -/
theorem subsingleton_groupActionCohomology {G M : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : MovingFrame.IsRightMovingFrame G ρ) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (groupActionCohomology G M n) := by
  rw [groupActionCohomology, cocycleGroup_eq_coboundaryGroup hρ n hn, Subgroup.subgroupOf_self]
  exact QuotientGroup.subsingleton_iff.mpr rfl

end ContractingHomotopy

/-! ### 4. Theorem 2 and Realizability of Multipliers -/

section TheoremTwoAndRealizability

/-- Coboundary construction of multipliers: for any `f : M → ℝˣ`, the quotient
`μ g x := f (g • x) / f x` is a multiplier. -/
theorem d0_isMultiplier {G M : Type*} [Group G] [MulAction G M] (f : M → ℝˣ) :
    IsMultiplier G M (fun g x ↦ f (g • x) / f x) := by
  have hcob : dBar G M 0 ((cochainZeroEquiv G M).symm f) ∈ coboundaryGroup G M 1 :=
    mem_coboundaryGroup_succ.mpr ⟨(cochainZeroEquiv G M).symm f, rfl⟩
  have hcoc := coboundaryGroup_le_cocycleGroup G M 1 hcob
  have hmul := (cocycle1_iff_isMultiplier (dBar G M 0 ((cochainZeroEquiv G M).symm f))).mp hcoc
  simpa [dBar_zero, d0_fun] using hmul

/-- Complete coboundary characterization: for any `f : M → ℝˣ`, `μ g x := f (g • x) / f x`
is a multiplier and its `1`-cochain lies in `Z^1`. -/
theorem theorem_two_i {G M : Type*} [Group G] [MulAction G M] (f : M → ℝˣ) :
    IsMultiplier G M (fun g x ↦ f (g • x) / f x) ∧
      (cochainOneEquiv G M).symm (fun g x ↦ f (g • x) / f x) ∈ cocycleGroup G M 1 := by
  have hμ : IsMultiplier G M (fun g x ↦ f (g • x) / f x) := d0_isMultiplier f
  exact ⟨hμ, (symm_mem_cocycle1_iff_isMultiplier _).mpr hμ⟩

/-- Explicit local right-moving-frame witness: given any local right moving frame `ρ` on `U` and
multiplier `μ`, `f x := (μ (ρ x) x)⁻¹` satisfies `μ g x = f (g • x) / f x` whenever `x ∈ U` and
`g • x ∈ U`. -/
theorem theorem_two_ii_of_movingFrameOn {G M : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : MovingFrame.IsRightMovingFrameOn G U ρ)
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) :
    let f : M → ℝˣ := fun x ↦ (μ (ρ x) x)⁻¹
    ∀ g : G, ∀ x ∈ U, g • x ∈ U → μ g x = f (g • x) / f x := by
  intro f g x hx hgx
  have hρ_eq : ρ (g • x) = ρ x * g⁻¹ :=
    (MovingFrame.isRightMovingFrameOn_iff.mp hρ) g x hx hgx
  dsimp only [f]
  rw [hρ_eq, hμ.map_mul_inv (ρ x) g x, mul_inv, inv_inv, mul_comm, mul_div_cancel_right]

/-- Smooth counterpart of `theorem_two_ii_of_movingFrameOn`: when both the local right moving
frame `ρ` and the multiplier `μ` are `C^∞`, the witness `f x := (μ (ρ x) x)⁻¹` is `C^∞` on
`U`. -/
theorem theorem_two_ii_of_smoothMovingFrameOn
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : MovingFrame.IsSmoothRightMovingFrameOn I J U ρ)
    {μ : G → M → ℝˣ} (hμ : IsSmoothMultiplier I J G M μ) :
    let f : M → ℝˣ := fun x ↦ (μ (ρ x) x)⁻¹
    ContMDiffOn J 𝓘(ℝ, ℝ) ∞ f U ∧
      ∀ g : G, ∀ x ∈ U, g • x ∈ U → μ g x = f (g • x) / f x := by
  intro f
  have hcomp : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun x ↦ μ (ρ x) x) U :=
    hμ.contMDiff.comp_contMDiffOn (hρ.contMDiffOn.prodMk contMDiffOn_id)
  exact ⟨hcomp.inv, theorem_two_ii_of_movingFrameOn hρ.isRightMovingFrameOn hμ.isMultiplier⟩

/-- Local manifold coboundary theorem: if a Lie group `G` acts smoothly, freely near `x₀`, and
regularly at `x₀` on a smooth manifold `M`, then every multiplier `μ` is locally of the form
`μ g x = f (g • x) / f x` on an open neighborhood `U` of `x₀`. -/
theorem theorem_two_ii
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} (hfree : MovingFrame.IsFreeActionNear G x₀)
    (hreg : MovingFrame.IsRegularActionAt G x₀)
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ f : M → ℝˣ, ∀ g : G, ∀ x ∈ U, g • x ∈ U → μ g x = f (g • x) / f x := by
  obtain ⟨U, hU, hx₀, ρ, hρ⟩ := MovingFrame.existsSmoothMovingFrameNear_iff.mp
    (MovingFrame.existsSmoothMovingFrameNear_of_free_of_regularAt (I := I) (J := J) hfree hreg)
  exact ⟨U, hU, hx₀, fun x ↦ (μ (ρ x) x)⁻¹,
    theorem_two_ii_of_movingFrameOn hρ.isRightMovingFrameOn hμ⟩

/-- Smooth local manifold coboundary theorem: under the Fels–Olver hypotheses, every smooth
multiplier `μ` is locally realized as `μ g x = f (g • x) / f x` for a `C^∞` unit-valued
function `f` on an open neighborhood `U` of `x₀`. -/
theorem theorem_two_ii_smooth
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} (hfree : MovingFrame.IsFreeActionNear G x₀)
    (hreg : MovingFrame.IsRegularActionAt G x₀)
    {μ : G → M → ℝˣ} (hμ : IsSmoothMultiplier I J G M μ) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ f : M → ℝˣ, ContMDiffOn J 𝓘(ℝ, ℝ) ∞ f U ∧
        ∀ g : G, ∀ x ∈ U, g • x ∈ U → μ g x = f (g • x) / f x := by
  obtain ⟨U, hU, hx₀, ρ, hρ⟩ := MovingFrame.existsSmoothMovingFrameNear_iff.mp
    (MovingFrame.existsSmoothMovingFrameNear_of_free_of_regularAt (I := I) (J := J) hfree hreg)
  have hf := theorem_two_ii_of_smoothMovingFrameOn hρ hμ
  exact ⟨U, hU, hx₀, fun x ↦ (μ (ρ x) x)⁻¹, hf.1, hf.2⟩

/-- Global bar-complex coboundary theorem: given a global right moving frame `ρ`, every multiplier
`μ` has `1`-cochain equal to `d^0 c₀` for some `c₀ : Cochain G M 0`. -/
theorem theorem_two_ii_global {G M : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : MovingFrame.IsRightMovingFrame G ρ)
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) :
    ∃ c₀ : Cochain G M 0, (cochainOneEquiv G M).symm μ = dBar G M 0 c₀ := by
  have hcoc : (cochainOneEquiv G M).symm μ ∈ cocycleGroup G M 1 :=
    (symm_mem_cocycle1_iff_isMultiplier μ).mpr hμ
  rw [cocycleGroup_eq_coboundaryGroup hρ 1 le_rfl] at hcoc
  rcases mem_coboundaryGroup_succ.mp hcoc with ⟨c₀, hc₀⟩
  exact ⟨c₀, hc₀.symm⟩

/-- Every nowhere-vanishing function `f : M → ℝˣ` yields a real-valued relative invariant with
multiplier `d^0 f`. -/
theorem isRelativeInvariant_units_d0 {G M : Type*} [Group G] [MulAction G M] (f : M → ℝˣ) :
    IsRelativeInvariant G (fun g x ↦ f (g • x) / f x) (fun x ↦ (f x : ℝ)) := by
  refine isRelativeInvariant_iff.mpr fun g x ↦ ?_
  rw [← Units.val_mul, div_mul_cancel]

/-- A multiplier `μ : G → M → ℝˣ` is realizable if `μ = d^0 f` for some `f : M → ℝˣ`. -/
def IsRealizableMultiplier (G M : Type*) [Group G] [MulAction G M] (μ : G → M → ℝˣ) : Prop :=
  ∃ f : M → ℝˣ, ∀ g : G, ∀ x : M, μ g x = f (g • x) / f x

theorem isRealizableMultiplier_def (G M : Type*) [Group G] [MulAction G M] :
    IsRealizableMultiplier G M =
      fun μ ↦ ∃ f : M → ℝˣ, ∀ g : G, ∀ x : M, μ g x = f (g • x) / f x := by
  rfl

@[simp]
theorem isRealizableMultiplier_iff {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} :
    IsRealizableMultiplier G M μ ↔
      ∃ f : M → ℝˣ, ∀ g : G, ∀ x : M, μ g x = f (g • x) / f x := by
  rfl

/-- Realizability of a multiplier `μ` is equivalent to the existence of a nowhere-vanishing
real-valued relative invariant `F : M → ℝ` with multiplier `μ`. -/
theorem isRealizableMultiplier_iff_exists_relativeInvariant {G M : Type*}
    [Group G] [MulAction G M] (μ : G → M → ℝˣ) :
    IsRealizableMultiplier G M μ ↔
      ∃ F : M → ℝ, (∀ x : M, F x ≠ 0) ∧ IsRelativeInvariant G μ F := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x ↦ (f x : ℝ), fun x ↦ Units.ne_zero (f x), ?_⟩
    refine isRelativeInvariant_iff.mpr fun g x ↦ ?_
    rw [hf g x, Units.val_div_eq_div_val, div_mul_cancel₀ _ (Units.ne_zero (f x))]
  · rintro ⟨F, hF, hrel⟩
    refine ⟨fun x ↦ Units.mk0 (F x) (hF x), fun g x ↦ ?_⟩
    apply Units.ext
    rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0,
      isRelativeInvariant_iff.mp hrel g x, mul_div_cancel_right₀ _ (hF x)]

/-- Equivalent formulation of `isRealizableMultiplier_iff_exists_relativeInvariant` with the
nowhere-vanishing function packaged as `f : M → ℝˣ`. -/
theorem isRealizableMultiplier_iff_exists_units_relativeInvariant {G M : Type*}
    [Group G] [MulAction G M] (μ : G → M → ℝˣ) :
    IsRealizableMultiplier G M μ ↔
      ∃ f : M → ℝˣ, IsRelativeInvariant G μ (fun x ↦ (f x : ℝ)) := by
  rw [isRealizableMultiplier_iff_exists_relativeInvariant]
  constructor
  · rintro ⟨F, hF, hrel⟩
    exact ⟨fun x ↦ Units.mk0 (F x) (hF x), hrel⟩
  · rintro ⟨f, hrel⟩
    exact ⟨fun x ↦ (f x : ℝ), fun x ↦ Units.ne_zero (f x), hrel⟩

/-- A multiplier `μ` is realizable if and only if its corresponding `1`-cochain is a
`1`-coboundary (`B^1`). -/
theorem isRealizableMultiplier_iff_mem_coboundary1 {G M : Type*}
    [Group G] [MulAction G M] (μ : G → M → ℝˣ) :
    IsRealizableMultiplier G M μ ↔ (cochainOneEquiv G M).symm μ ∈ coboundaryGroup G M 1 := by
  rw [isRealizableMultiplier_iff, mem_coboundaryGroup_succ]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(cochainZeroEquiv G M).symm f, ?_⟩
    funext g x
    simp only [dBar_zero, cochainOneEquiv_symm_apply]
    exact (hf (g 0) x).symm
  · rintro ⟨c₀, hc₀⟩
    refine ⟨cochainZeroEquiv G M c₀, fun g x ↦ ?_⟩
    have hgx := congrFun (congrFun hc₀ ![g]) x
    simp only [dBar_zero, Matrix.cons_val_zero, cochainOneEquiv_symm_apply] at hgx
    exact hgx.symm

/-- Global realizability consequence: whenever a global right moving frame exists, every
multiplier is realizable (and hence realized by a nowhere-vanishing relative invariant). -/
theorem isRealizableMultiplier_of_isRightMovingFrame {G M : Type*}
    [Group G] [MulAction G M] {ρ : M → G} (hρ : MovingFrame.IsRightMovingFrame G ρ)
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) :
    IsRealizableMultiplier G M μ := by
  rw [isRealizableMultiplier_iff_mem_coboundary1, ← cocycleGroup_eq_coboundaryGroup hρ 1 le_rfl]
  exact (symm_mem_cocycle1_iff_isMultiplier μ).mpr hμ

/-- Global existence of a nowhere-vanishing relative invariant for any multiplier when a global
right moving frame exists. -/
theorem exists_relativeInvariant_of_isMultiplier_of_isRightMovingFrame {G M : Type*}
    [Group G] [MulAction G M] {ρ : M → G} (hρ : MovingFrame.IsRightMovingFrame G ρ)
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) :
    ∃ F : M → ℝ, (∀ x : M, F x ≠ 0) ∧ IsRelativeInvariant G μ F :=
  (isRealizableMultiplier_iff_exists_relativeInvariant μ).mp
    (isRealizableMultiplier_of_isRightMovingFrame hρ hμ)

/-- Local realizability consequence under the Fels–Olver hypotheses: every multiplier admits a
nowhere-vanishing local relative invariant on an open neighborhood `U` of `x₀`. -/
theorem exists_local_relativeInvariant_of_isMultiplier
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} (hfree : MovingFrame.IsFreeActionNear G x₀)
    (hreg : MovingFrame.IsRegularActionAt G x₀)
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ Φ : M → ℝ, (∀ x ∈ U, Φ x ≠ 0) ∧
        ∀ g : G, ∀ x ∈ U, g • x ∈ U → Φ (g • x) = (μ g x : ℝ) * Φ x := by
  obtain ⟨U, hU, hx₀, f, hf⟩ := theorem_two_ii (I := I) (J := J) hfree hreg hμ
  refine ⟨U, hU, hx₀, fun x ↦ (f x : ℝ), fun x _ ↦ Units.ne_zero (f x), fun g x hx hgx ↦ ?_⟩
  have hmul : (μ g x : ℝ) * (f x : ℝ) = (f (g • x) : ℝ) := by
    rw [hf g x hx hgx, Units.val_div_eq_div_val, div_mul_cancel₀ _ (Units.ne_zero (f x))]
  exact hmul.symm

/-- Smooth local realizability consequence under the Fels–Olver hypotheses: every smooth
multiplier admits a `C^∞` nowhere-vanishing local relative invariant on an open neighborhood
`U` of `x₀`. -/
theorem exists_local_relativeInvariant_of_isSmoothMultiplier
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} (hfree : MovingFrame.IsFreeActionNear G x₀)
    (hreg : MovingFrame.IsRegularActionAt G x₀)
    {μ : G → M → ℝˣ} (hμ : IsSmoothMultiplier I J G M μ) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ Φ : M → ℝ, ContMDiffOn J 𝓘(ℝ, ℝ) ∞ Φ U ∧ (∀ x ∈ U, Φ x ≠ 0) ∧
        ∀ g : G, ∀ x ∈ U, g • x ∈ U → Φ (g • x) = (μ g x : ℝ) * Φ x := by
  obtain ⟨U, hU, hx₀, f, hf_sm, hf⟩ := theorem_two_ii_smooth hfree hreg hμ
  refine ⟨U, hU, hx₀, fun x ↦ (f x : ℝ),
    (Units.contMDiff_val (𝕜 := ℝ) (R := ℝ)).comp_contMDiffOn hf_sm,
    fun x _ ↦ Units.ne_zero (f x), fun g x hx hgx ↦ ?_⟩
  have hmul : (μ g x : ℝ) * (f x : ℝ) = (f (g • x) : ℝ) := by
    rw [hf g x hx hgx, Units.val_div_eq_div_val, div_mul_cancel₀ _ (Units.ne_zero (f x))]
  exact hmul.symm

end TheoremTwoAndRealizability

end Papers.arxiv_2601_06660
