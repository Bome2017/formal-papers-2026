module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.ImplicitFunction2D
public import Papers.arxiv_2606_23351.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# Endpoint Deletion and First-Variation Balance for Staircase Patterns

Continuity, compactness, small-length expansions, zero-gap endpoint deletion, and constrained
first-variation balance for weak and strict closed staircase patterns in `arXiv:2606.23351`
(*Fixed-density profiles for the semi-induced 4-vertex star* by Jinghua Deng and Jianfeng Hou).
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_23351.psiDeriv`, `hasDerivAt_psi`, `deriv_psi`, `continuous_psi`:
  derivative $\psi'(t) = 2t - 3t^2$ and continuity of $\psi(t) = t^2(1 - t)$.
* `Papers.arxiv_2606_23351.continuous_staircaseBeta`, `continuous_staircaseF`,
  `isCompact_weakStaircaseSet`: continuity of $\beta_r$ and $F_r$ and compactness of the weak
  staircase polytope $\{x \in \mathbb{R}^{r+1} \mid \mathrm{IsWeakStaircase}\ r\ x\}$.
* `Papers.arxiv_2606_23351.staircaseBeta_one` .. `staircaseBeta_five`,
  `staircaseF_one` .. `staircaseF_five`: explicit expansions of $\beta_r$ and $F_r$ for
  $1 \le r \le 5$.
* `Papers.arxiv_2606_23351.deleteZeroGapLen`, `deleteZeroGapIdx`, `deleteZeroGap`,
  `zero_gap_endpoint_deletion`, `exists_shorter_weakStaircase_of_zero_gap`: zero-gap endpoint
  deletion rule preserving weak staircase order, $\beta_r$, and $F_r$ while strictly decreasing
  the pattern length.
* `Papers.arxiv_2606_23351.first_variation_interior`,
  `Papers.arxiv_2606_23351.first_variation_interior_of_weak`,
  `Papers.arxiv_2606_23351.first_variation_boundary`,
  `Papers.arxiv_2606_23351.first_variation_boundary_of_weak`: constrained first-variation
  Euler-Lagrange balance $A(x_{r-j}, x_{r+1-j}) + \psi'(x_j) = \Lambda$ for interior ($x_r < 1$)
  and boundary ($x_r = 1$) strict staircase local minimizers.

## Source correspondence

* `main.tex`, Section 4:
  * Staircase functionals (`main.tex` lines 2179--2195): `psiDeriv`, `hasDerivAt_psi`,
    `deriv_psi`, `continuous_staircaseBeta`, `continuous_staircaseF`,
    `isCompact_weakStaircaseSet`, `staircaseBeta_one` .. `staircaseBeta_five`,
    `staircaseF_one` .. `staircaseF_five`.
  * Lemma 4.6 (`\label{lem:zero-gap}`, `\eqref{eq:delete-rule}`): `deleteZeroGapLen`,
    `deleteZeroGapIdx`, `deleteZeroGap`, `zero_gap_endpoint_deletion`,
    `exists_shorter_weakStaircase_of_zero_gap`.
  * Lemma 4.7 (`\label{lem:first-variation}`, `\eqref{eq:first-var-balance}`,
    `\eqref{eq:Fr-partial}`, `\eqref{eq:betar-partial}`): `first_variation_interior`,
    `first_variation_interior_of_weak`, `first_variation_interior_deriv`,
    `first_variation_boundary`, `first_variation_boundary_of_weak`,
    `first_variation_boundary_deriv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

/-! ### 1. Calculus, Continuity, Compactness, and Small-Length Expansions -/

/-- Derivative polynomial $\psi'(t) = 2t - 3t^2$ of $\psi(t) = t^2(1 - t)$. -/
def psiDeriv (t : ℝ) : ℝ :=
  2 * t - 3 * t ^ 2

theorem psiDeriv_def : psiDeriv = fun t ↦ 2 * t - 3 * t ^ 2 := by rfl

@[simp, grind =]
theorem psiDeriv_apply (t : ℝ) : psiDeriv t = 2 * t - 3 * t ^ 2 := by rfl

/-- Pointwise derivative of $\psi(t) = t^2(1 - t)$ at $t$. -/
theorem hasDerivAt_psi (t : ℝ) : HasDerivAt psi (psiDeriv t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) t :=
    (hasDerivAt_const t 1).sub (hasDerivAt_id t)
  have hmul : HasDerivAt (fun x : ℝ ↦ x ^ 2 * (1 - x))
      (2 * t ^ 1 * (1 - t) + t ^ 2 * (0 - 1)) t := h1.mul h2
  have hfun : psi = fun x : ℝ ↦ x ^ 2 * (1 - x) := funext psi_apply
  rw [hfun, psiDeriv_apply]
  convert hmul using 1
  ring

/-- Derivative identity $\mathrm{deriv}\,\psi(t) = 2t - 3t^2$. -/
@[simp]
theorem deriv_psi (t : ℝ) : deriv psi t = psiDeriv t :=
  (hasDerivAt_psi t).deriv

/-- Continuity of the degree-level cubic $\psi$. -/
theorem continuous_psi : Continuous psi := by
  have hfun : psi = fun x : ℝ ↦ x ^ 2 * (1 - x) := funext psi_apply
  rw [hfun]
  fun_prop

private lemma contDiff_psi : ContDiff ℝ 1 psi := by
  have hfun : psi = fun x : ℝ ↦ x ^ 2 * (1 - x) := funext psi_apply
  rw [hfun]
  fun_prop

/-- Continuity of the staircase edge-density functional $\beta_r$. -/
theorem continuous_staircaseBeta (r : ℕ) : Continuous (staircaseBeta r) := by
  have hfun : staircaseBeta r = fun x : Fin (r + 1) → ℝ ↦
      ∑ i : Fin r, (x i.succ - x i.castSucc) * x ⟨r - i.1, by omega⟩ :=
    funext (staircaseBeta_def r)
  rw [hfun]
  fun_prop

/-- Continuity of the staircase $S_{2,1}$-density functional $F_r$. -/
theorem continuous_staircaseF (r : ℕ) : Continuous (staircaseF r) := by
  have hfun : staircaseF r = fun x : Fin (r + 1) → ℝ ↦
      ∑ i : Fin r, (x i.succ - x i.castSucc) * psi (x ⟨r - i.1, by omega⟩) :=
    funext (staircaseF_def r)
  have hpsi : Continuous psi := continuous_psi
  rw [hfun]
  fun_prop

/-- The set of weak closed staircase patterns of length $r$ is compact in $\mathbb{R}^{r+1}$. -/
theorem isCompact_weakStaircaseSet (r : ℕ) :
    IsCompact {x : Fin (r + 1) → ℝ | IsWeakStaircase r x} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin (r + 1) ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
    ?_ ?_
  · have heq : {x : Fin (r + 1) → ℝ | IsWeakStaircase r x} =
        {x | x 0 = 0} ∩
          (⋂ (i : Fin (r + 1)) (j : Fin (r + 1)) (_ : i ≤ j), {x | x i ≤ x j}) ∩
          {x | x (Fin.last r) ≤ 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, isWeakStaircase_iff, Set.mem_inter_iff, Set.mem_iInter,
        Monotone]
      tauto
    rw [heq]
    refine ((isClosed_eq (continuous_apply 0) continuous_const).inter ?_).inter
      (isClosed_le (continuous_apply (Fin.last r)) continuous_const)
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  · intro x hx
    rw [Set.mem_ofPred_eq, isWeakStaircase_iff] at hx
    obtain ⟨hx0, hmono, hxr⟩ := hx
    intro i _
    exact ⟨hx0 ▸ hmono (Fin.zero_le i), (hmono (Fin.le_last i)).trans hxr⟩

/-- Explicit expansion of $\beta_1$. -/
@[simp]
theorem staircaseBeta_one (x : Fin 2 → ℝ) :
    staircaseBeta 1 x = (x 1 - x 0) * x 1 := by
  rw [staircaseBeta_def, Fin.sum_univ_one]
  rfl

/-- Explicit expansion of $F_1$. -/
@[simp]
theorem staircaseF_one (x : Fin 2 → ℝ) :
    staircaseF 1 x = (x 1 - x 0) * psi (x 1) := by
  rw [staircaseF_def, Fin.sum_univ_one]
  rfl

/-- Explicit expansion of $\beta_2$. -/
@[simp]
theorem staircaseBeta_two (x : Fin 3 → ℝ) :
    staircaseBeta 2 x = (x 1 - x 0) * x 2 + (x 2 - x 1) * x 1 := by
  rw [staircaseBeta_def, Fin.sum_univ_two]
  rfl

/-- Explicit expansion of $F_2$. -/
@[simp]
theorem staircaseF_two (x : Fin 3 → ℝ) :
    staircaseF 2 x = (x 1 - x 0) * psi (x 2) + (x 2 - x 1) * psi (x 1) := by
  rw [staircaseF_def, Fin.sum_univ_two]
  rfl

/-- Explicit expansion of $\beta_3$. -/
@[simp]
theorem staircaseBeta_three (x : Fin 4 → ℝ) :
    staircaseBeta 3 x =
      (x 1 - x 0) * x 3 + (x 2 - x 1) * x 2 + (x 3 - x 2) * x 1 := by
  rw [staircaseBeta_def, Fin.sum_univ_three]
  rfl

/-- Explicit expansion of $F_3$. -/
@[simp]
theorem staircaseF_three (x : Fin 4 → ℝ) :
    staircaseF 3 x =
      (x 1 - x 0) * psi (x 3) + (x 2 - x 1) * psi (x 2) + (x 3 - x 2) * psi (x 1) := by
  rw [staircaseF_def, Fin.sum_univ_three]
  rfl

/-- Explicit expansion of $\beta_4$. -/
@[simp]
theorem staircaseBeta_four (x : Fin 5 → ℝ) :
    staircaseBeta 4 x =
      (x 1 - x 0) * x 4 + (x 2 - x 1) * x 3 +
        (x 3 - x 2) * x 2 + (x 4 - x 3) * x 1 := by
  rw [staircaseBeta_def, Fin.sum_univ_four]
  rfl

/-- Explicit expansion of $F_4$. -/
@[simp]
theorem staircaseF_four (x : Fin 5 → ℝ) :
    staircaseF 4 x =
      (x 1 - x 0) * psi (x 4) + (x 2 - x 1) * psi (x 3) +
        (x 3 - x 2) * psi (x 2) + (x 4 - x 3) * psi (x 1) := by
  rw [staircaseF_def, Fin.sum_univ_four]
  rfl

/-- Explicit expansion of $\beta_5$. -/
@[simp]
theorem staircaseBeta_five (x : Fin 6 → ℝ) :
    staircaseBeta 5 x =
      (x 1 - x 0) * x 5 + (x 2 - x 1) * x 4 + (x 3 - x 2) * x 3 +
        (x 4 - x 3) * x 2 + (x 5 - x 4) * x 1 := by
  rw [staircaseBeta_def, Fin.sum_univ_five]
  rfl

/-- Explicit expansion of $F_5$. -/
@[simp]
theorem staircaseF_five (x : Fin 6 → ℝ) :
    staircaseF 5 x =
      (x 1 - x 0) * psi (x 5) + (x 2 - x 1) * psi (x 4) + (x 3 - x 2) * psi (x 3) +
        (x 4 - x 3) * psi (x 2) + (x 5 - x 4) * psi (x 1) := by
  rw [staircaseF_def, Fin.sum_univ_five]
  rfl

/-! ### 2. Zero-Gap Endpoint Deletion -/

/-- Reduced staircase length after deleting the zero-gap endpoint set associated to gap $j$:
equals $r - 1$ in the central cases $r - j = j + 1$ or $r - j = j$, and $r - 2$ otherwise. -/
def deleteZeroGapLen (r : ℕ) (j : Fin r) : ℕ :=
  if r - j.1 = j.1 + 1 ∨ r - j.1 = j.1 then r - 1 else r - 2

theorem deleteZeroGapLen_def :
    deleteZeroGapLen =
      fun r (j : Fin r) ↦ if r - j.1 = j.1 + 1 ∨ r - j.1 = j.1 then r - 1 else r - 2 := by
  rfl

@[simp, grind =]
theorem deleteZeroGapLen_apply (r : ℕ) (j : Fin r) :
    deleteZeroGapLen r j =
      if r - j.1 = j.1 + 1 ∨ r - j.1 = j.1 then r - 1 else r - 2 := by
  rfl

/-- Strictly increasing index embedding for zero-gap endpoint deletion, mapping
`Fin (deleteZeroGapLen r j + 1)` onto `Fin (r + 1)` minus $\{j + 1\}$ in the central cases
$r - j \in \{j, j + 1\}$ and minus $\{j + 1, r - j\}$ otherwise. -/
def deleteZeroGapIdx (r : ℕ) (j : Fin r) (i : Fin (deleteZeroGapLen r j + 1)) : Fin (r + 1) :=
  ⟨if r - j.1 = j.1 + 1 ∨ r - j.1 = j.1 then
      if i.1 < j.1 + 1 then i.1 else i.1 + 1
    else if i.1 < min (j.1 + 1) (r - j.1) then i.1
    else if i.1 + 1 < max (j.1 + 1) (r - j.1) then i.1 + 1
    else i.1 + 2, by
    have hi : i.1 < (if r - j.1 = j.1 + 1 ∨ r - j.1 = j.1 then r - 1 else r - 2) + 1 := i.2
    have hj : j.1 < r := j.2
    split_ifs at hi ⊢ <;> omega⟩

theorem deleteZeroGapIdx_def :
    deleteZeroGapIdx = fun r (j : Fin r) (i : Fin (deleteZeroGapLen r j + 1)) ↦
      (⟨if r - j.1 = j.1 + 1 ∨ r - j.1 = j.1 then
          if i.1 < j.1 + 1 then i.1 else i.1 + 1
        else if i.1 < min (j.1 + 1) (r - j.1) then i.1
        else if i.1 + 1 < max (j.1 + 1) (r - j.1) then i.1 + 1
        else i.1 + 2, by
        have hi : i.1 < (if r - j.1 = j.1 + 1 ∨ r - j.1 = j.1 then r - 1 else r - 2) + 1 := i.2
        have hj : j.1 < r := j.2
        split_ifs at hi ⊢ <;> omega⟩ : Fin (r + 1)) := by
  rfl

@[simp, grind =]
theorem val_deleteZeroGapIdx (r : ℕ) (j : Fin r) (i : Fin (deleteZeroGapLen r j + 1)) :
    (deleteZeroGapIdx r j i).1 =
      if r - j.1 = j.1 + 1 ∨ r - j.1 = j.1 then
        if i.1 < j.1 + 1 then i.1 else i.1 + 1
      else if i.1 < min (j.1 + 1) (r - j.1) then i.1
      else if i.1 + 1 < max (j.1 + 1) (r - j.1) then i.1 + 1
      else i.1 + 2 := by
  rfl

/-- Remaining endpoint pattern obtained from $x$ by deleting $\{j + 1\}$ when
$r - j \in \{j, j + 1\}$, or deleting $\{j + 1, r - j\}$ otherwise. -/
def deleteZeroGap (r : ℕ) (x : Fin (r + 1) → ℝ) (j : Fin r) :
    Fin (deleteZeroGapLen r j + 1) → ℝ :=
  fun i ↦ x (deleteZeroGapIdx r j i)

theorem deleteZeroGap_def :
    deleteZeroGap = fun r (x : Fin (r + 1) → ℝ) (j : Fin r) i ↦ x (deleteZeroGapIdx r j i) := by
  rfl

@[simp, grind =]
theorem deleteZeroGap_apply (r : ℕ) (x : Fin (r + 1) → ℝ) (j : Fin r)
    (i : Fin (deleteZeroGapLen r j + 1)) :
    deleteZeroGap r x j i = x (deleteZeroGapIdx r j i) := by
  rfl

private lemma deleteZeroGapIdx_zero (r : ℕ) (j : Fin r) :
    deleteZeroGapIdx r j 0 = 0 := by
  ext
  have hj : j.1 < r := j.2
  have h1 : 0 < j.1 + 1 := Nat.zero_lt_succ _
  have h2 : 0 < min (j.1 + 1) (r - j.1) := by omega
  simp [val_deleteZeroGapIdx, h1, h2]

private lemma strictMono_deleteZeroGapIdx (r : ℕ) (j : Fin r) :
    StrictMono (deleteZeroGapIdx r j) := by
  intro i₁ i₂ hlt
  rw [Fin.lt_def] at hlt ⊢
  have hj : j.1 < r := j.2
  simp only [val_deleteZeroGapIdx]
  split_ifs <;> omega

private def staircaseGenSum (f : ℝ → ℝ) (r : ℕ) (x : Fin (r + 1) → ℝ) : ℝ :=
  ∑ i : Fin r, (x i.succ - x i.castSucc) * f (x ⟨r - i.1, by omega⟩)

private lemma sum_fin_eq_sum_Ico (n : ℕ) (g : ℕ → ℝ) :
    (∑ i : Fin n, g i.1) = ∑ m ∈ Finset.Ico 0 n, g m := by
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le i.1, i.2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro m hm
    exact ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

private lemma sum_Ico_split (g : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ m ∈ Finset.Ico a c, g m =
      (∑ m ∈ Finset.Ico a b, g m) + ∑ m ∈ Finset.Ico b c, g m := by
  have hunion : Finset.Ico a b ∪ Finset.Ico b c = Finset.Ico a c := by
    ext m
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_Ico] at hm1 hm2
    omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma sum_Ico_telescope (g : ℕ → ℝ) :
    ∀ {a b : ℕ}, a ≤ b → ∑ m ∈ Finset.Ico a b, (g (m + 1) - g m) = g b - g a := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [sum_Ico_split _ hak (Nat.le_succ k)]
    have hsingle : Finset.Ico k (k + 1) = {k} := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hsingle, Finset.sum_singleton, ih]
    ring

private lemma sum_Ico_piecewise (F : ℕ → ℝ) (u : ℕ → ℕ) (hu : Monotone u) :
    ∀ k : ℕ, ∑ i ∈ Finset.Ico 0 k, ∑ m ∈ Finset.Ico (u i) (u (i + 1)), F m =
      ∑ m ∈ Finset.Ico (u 0) (u k), F m := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Ico_split _ (Nat.zero_le k) (Nat.le_succ k)]
    have hsingle : Finset.Ico k (k + 1) = {k} := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hsingle, Finset.sum_singleton, ih,
      ← sum_Ico_split F (hu (Nat.zero_le k)) (hu (Nat.le_succ k))]

private lemma staircaseGenSum_deleteZeroGap {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {r : ℕ} {x : Fin (r + 1) → ℝ} (hx0 : x 0 = 0) {j : Fin r}
    (hgap : x j.succ - x j.castSucc = 0) :
    staircaseGenSum f (deleteZeroGapLen r j) (deleteZeroGap r x j) =
      staircaseGenSum f r x := by
  have hj : j.1 < r := j.2
  let xNat : ℕ → ℝ := fun k ↦ if hk : k < r + 1 then x ⟨k, hk⟩ else 0
  have hxNat_eq : ∀ (a : Fin (r + 1)), x a = xNat a.1 := fun a ↦ by
    dsimp [xNat]
    split_ifs with hk
    · rfl
    · exact absurd a.2 hk
  have hxNat0 : xNat 0 = 0 := by
    simpa [xNat] using hx0
  have hxNat_gap : xNat (j.1 + 1) = xNat j.1 := by
    have hxj : x j.succ = x j.castSucc := sub_eq_zero.mp hgap
    rw [hxNat_eq j.succ, hxNat_eq j.castSucc] at hxj
    exact hxj
  have hrhs : staircaseGenSum f r x =
      ∑ m ∈ Finset.Ico 0 r, (xNat (m + 1) - xNat m) * f (xNat (r - m)) := by
    unfold staircaseGenSum
    have hcongr : ∀ i : Fin r,
        (x i.succ - x i.castSucc) * f (x ⟨r - i.1, by omega⟩) =
          (xNat (i.1 + 1) - xNat i.1) * f (xNat (r - i.1)) := fun i ↦ by
      rw [hxNat_eq i.succ, hxNat_eq i.castSucc, hxNat_eq ⟨r - i.1, by omega⟩]
      rfl
    simp_rw [hcongr]
    exact sum_fin_eq_sum_Ico r (fun m ↦ (xNat (m + 1) - xNat m) * f (xNat (r - m)))
  set r' := deleteZeroGapLen r j
  let idx : ℕ → ℕ := fun k ↦
    if r - j.1 = j.1 + 1 ∨ r - j.1 = j.1 then
      if k < j.1 + 1 then k else k + 1
    else if k < min (j.1 + 1) (r - j.1) then k
    else if k + 1 < max (j.1 + 1) (r - j.1) then k + 1
    else k + 2
  have hidx_eq : ∀ i : Fin (r' + 1), (deleteZeroGapIdx r j i).1 = idx i.1 := fun _ ↦ rfl
  have hlhs : staircaseGenSum f r' (deleteZeroGap r x j) =
      ∑ i ∈ Finset.Ico 0 r',
        (xNat (idx (i + 1)) - xNat (idx i)) * f (xNat (idx (r' - i))) := by
    unfold staircaseGenSum
    have hcongr : ∀ i : Fin r',
        (deleteZeroGap r x j i.succ - deleteZeroGap r x j i.castSucc) *
            f (deleteZeroGap r x j ⟨r' - i.1, by omega⟩) =
          (xNat (idx (i.1 + 1)) - xNat (idx i.1)) * f (xNat (idx (r' - i.1))) := fun i ↦ by
      simp only [deleteZeroGap_apply]
      rw [hxNat_eq (deleteZeroGapIdx r j i.succ),
        hxNat_eq (deleteZeroGapIdx r j i.castSucc),
        hxNat_eq (deleteZeroGapIdx r j ⟨r' - i.1, by omega⟩),
        hidx_eq i.succ, hidx_eq i.castSucc, hidx_eq ⟨r' - i.1, by omega⟩]
      rfl
    simp_rw [hcongr]
    exact sum_fin_eq_sum_Ico r'
      (fun i ↦ (xNat (idx (i + 1)) - xNat (idx i)) * f (xNat (idx (r' - i))))
  rw [hlhs, hrhs]
  by_cases hcent : r - j.1 = j.1 + 1 ∨ r - j.1 = j.1
  · have hr' : r' = r - 1 := by
      dsimp [r', deleteZeroGapLen]
      exact ite_eq_left_iff.mpr fun h ↦ (h hcent).elim
    have hidx1 : ∀ k, idx k = if k < j.1 + 1 then k else k + 1 := fun k ↦ by
      dsimp [idx]
      exact ite_eq_left_iff.mpr fun h ↦ (h hcent).elim
    simp_rw [hidx1, hr']
    let G : ℕ → ℝ := fun m ↦ (xNat (m + 1) - xNat m) * f (xNat (r - m))
    have hj_mem : j.1 ∈ Finset.Ico 0 r := Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj⟩
    have hGj : G j.1 = 0 := by simp [G, hxNat_gap]
    rw [← Finset.add_sum_erase _ G hj_mem, hGj, zero_add]
    refine Finset.sum_bij (fun i _ ↦ if i < j.1 then i else i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_erase, Finset.mem_Ico]
      split_ifs <;> omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Ico] at hi₁ hi₂
      split_ifs at heq <;> omega
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_Ico] at hm
      refine ⟨if m < j.1 then m else m - 1, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        split_ifs <;> omega
      · split_ifs <;> omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      dsimp [G]
      have hgap_i :
          xNat (if i + 1 < j.1 + 1 then i + 1 else i + 1 + 1) -
            xNat (if i < j.1 + 1 then i else i + 1) =
          xNat ((if i < j.1 then i else i + 1) + 1) -
            xNat (if i < j.1 then i else i + 1) := by
        by_cases hij : i < j.1
        · have h1 : i + 1 < j.1 + 1 := by omega
          have h2 : i < j.1 + 1 := by omega
          simp [hij, h1, h2]
        · by_cases heq : i = j.1
          · subst heq
            simp [hxNat_gap]
          · have h1 : ¬ (i + 1 < j.1 + 1) := by omega
            have h2 : ¬ (i < j.1 + 1) := by omega
            simp [hij, h1, h2]
      have hdeg_i :
          xNat (if r - 1 - i < j.1 + 1 then r - 1 - i else r - 1 - i + 1) =
          xNat (r - if i < j.1 then i else i + 1) := by
        by_cases hij : i < j.1
        · by_cases hlt : r - 1 - i < j.1 + 1
          · have hsub1 : r - 1 - i = j.1 := by omega
            have hsub2 : r - i = j.1 + 1 := by omega
            rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hij).elim, hsub1, hsub2, hxNat_gap]
          · have hsub : r - 1 - i + 1 = r - i := by omega
            simp [hij, hlt, hsub]
        · have hlt : r - 1 - i < j.1 + 1 := by omega
          have hsub : r - (i + 1) = r - 1 - i := by omega
          simp [hij, hlt, hsub]
      rw [hgap_i, hdeg_i]
  · have hr2 : 2 ≤ r := by omega
    have hr' : r' = r - 2 := by
      dsimp [r', deleteZeroGapLen]
      exact ite_eq_right_iff.mpr fun h ↦ (hcent h).elim
    let a : ℕ := min (j.1 + 1) (r - j.1)
    let b : ℕ := max (j.1 + 1) (r - j.1)
    have hab_lt : a < b := by
      dsimp [a, b]
      omega
    have hab_sum : a + b = r + 1 := by
      dsimp [a, b]
      omega
    have ha_pos : 1 ≤ a := by
      dsimp [a]
      omega
    have hb_le : b ≤ r := by
      dsimp [b]
      omega
    let u : ℕ → ℕ := fun k ↦
      if k < a then k else if k + 1 < b then k + 1 else k + 2
    have hidx2 : ∀ k, idx k = u k := fun k ↦ by
      dsimp [idx, u, a, b]
      exact ite_eq_right_iff.mpr fun h ↦ (hcent h).elim
    simp_rw [hidx2, hr']
    have hu_mono : Monotone u := by
      intro k₁ k₂ hk
      dsimp [u]
      split_ifs <;> omega
    have hu0 : u 0 = 0 := by
      dsimp [u]
      split_ifs <;> omega
    have hu_top_le : u (r - 2) ≤ r := by
      dsimp [u]
      split_ifs <;> omega
    have hu_symm : ∀ i ∈ Finset.Ico 0 (r - 2), u (r - 2 - i) = r + 1 - u (i + 1) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      dsimp [u]
      split_ifs <;> omega
    have hblock : ∀ i ∈ Finset.Ico 0 (r - 2),
        (xNat (u (i + 1)) - xNat (u i)) * f (xNat (u (r - 2 - i))) =
          ∑ m ∈ Finset.Ico (u i) (u (i + 1)),
            (xNat (m + 1) - xNat m) * f (xNat (r - m)) := by
      intro i hi
      rw [hu_symm i hi, ← sum_Ico_telescope xNat (hu_mono (Nat.le_succ i)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_Ico] at hi
      by_cases hm_end : m + 1 = u (i + 1)
      · have hsub : r + 1 - u (i + 1) = r - m := by omega
        rw [hsub]
      · have hor : m = j.1 ∨ (m + 1 = r - j.1 ∧ u (i + 1) = r - j.1 + 1) := by
          dsimp [u, a, b] at hm hm_end ⊢
          split_ifs at hm hm_end ⊢ <;> omega
        rcases hor with rfl | ⟨hm1, hu1⟩
        · simp [hxNat_gap]
        · have hsub1 : r + 1 - u (i + 1) = j.1 := by omega
          have hsub2 : r - m = j.1 + 1 := by omega
          rw [hsub1, hsub2, hxNat_gap]
    rw [Finset.sum_congr rfl hblock, sum_Ico_piecewise _ u hu_mono, hu0,
      sum_Ico_split _ (Nat.zero_le (u (r - 2))) hu_top_le]
    suffices htail :
        ∑ m ∈ Finset.Ico (u (r - 2)) r, (xNat (m + 1) - xNat m) * f (xNat (r - m)) = 0 by
      rw [htail, add_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have htail_cases : m = j.1 ∨ (j.1 = 0 ∧ m = r - 1) := by
      dsimp [u, a, b] at hm
      split_ifs at hm <;> omega
    rcases htail_cases with rfl | ⟨hj0, hm_top⟩
    · simp [hxNat_gap]
    · have hsub : r - m = 1 := by omega
      have hx1 : xNat 1 = 0 := by
        have h10 : xNat 1 = xNat 0 := by simpa [hj0] using hxNat_gap
        rw [h10, hxNat0]
      rw [hsub, hx1, hf0, mul_zero]

/-- Zero-gap endpoint deletion: if $x$ is a weak closed staircase pattern of length $r$ and has a
zero gap $x_{j+1} - x_j = 0$, then deleting the endpoint set $D_j$ produces a strictly shorter
weak closed staircase pattern preserving both $\beta_r$ and $F_r$. -/
theorem zero_gap_endpoint_deletion {r : ℕ} {x : Fin (r + 1) → ℝ} {j : Fin r}
    (hx : IsWeakStaircase r x) (hgap : x j.succ - x j.castSucc = 0) :
    deleteZeroGapLen r j < r ∧
    IsWeakStaircase (deleteZeroGapLen r j) (deleteZeroGap r x j) ∧
    staircaseBeta (deleteZeroGapLen r j) (deleteZeroGap r x j) = staircaseBeta r x ∧
    staircaseF (deleteZeroGapLen r j) (deleteZeroGap r x j) = staircaseF r x := by
  rw [isWeakStaircase_iff] at hx
  obtain ⟨hx0, hmono, hxr⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hj : j.1 < r := j.2
    rw [deleteZeroGapLen_apply]
    split_ifs <;> omega
  · rw [isWeakStaircase_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [deleteZeroGap_apply, deleteZeroGapIdx_zero, hx0]
    · exact hmono.comp (strictMono_deleteZeroGapIdx r j).monotone
    · rw [deleteZeroGap_apply]
      exact (hmono (Fin.le_last _)).trans hxr
  · simpa only [staircaseBeta_def, staircaseGenSum, id_eq] using
      staircaseGenSum_deleteZeroGap (f := id) rfl hx0 hgap
  · have hpsi0 : psi 0 = 0 := by simp
    simpa only [staircaseF_def, staircaseGenSum] using
      staircaseGenSum_deleteZeroGap (f := psi) hpsi0 hx0 hgap

/-- Every weak closed staircase pattern that is not strictly increasing admits a strictly shorter
weak closed staircase pattern with identical values of $\beta$ and $F$. -/
theorem exists_shorter_weakStaircase_of_zero_gap {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsWeakStaircase r x) (hstrict : ¬ IsStrictStaircase r x) :
    ∃ (r' : ℕ) (y : Fin (r' + 1) → ℝ),
      r' < r ∧ IsWeakStaircase r' y ∧
      staircaseBeta r' y = staircaseBeta r x ∧
      staircaseF r' y = staircaseF r x := by
  have hx_weak := hx
  rw [isWeakStaircase_iff] at hx_weak
  obtain ⟨hx0, hmono, hxr⟩ := hx_weak
  have hex_gap : ∃ j : Fin r, x j.succ - x j.castSucc = 0 := by
    by_contra hno
    push Not at hno
    refine hstrict (isStrictStaircase_iff.mpr ⟨hx0, ?_, hxr⟩)
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    have hle : x j.castSucc ≤ x j.succ := hmono (Fin.castSucc_le_succ j)
    have hne : x j.castSucc ≠ x j.succ := fun heq ↦ hno j (sub_eq_zero.mpr heq.symm)
    exact lt_of_le_of_ne hle hne
  obtain ⟨j, hgap⟩ := hex_gap
  obtain ⟨hlt, hy, hβ, hF⟩ := zero_gap_endpoint_deletion hx hgap
  exact ⟨deleteZeroGapLen r j, deleteZeroGap r x j, hlt, hy, hβ, hF⟩

/-! ### 3. First-Variation Balance for Strict Staircase Local Minimizers -/

private def perturb1 {r : ℕ} (x : Fin (r + 1) → ℝ) (m : Fin (r + 1)) (s : ℝ) :
    Fin (r + 1) → ℝ :=
  fun i ↦ x i + if i = m then s else 0

private def perturb2 {r : ℕ} (x : Fin (r + 1) → ℝ) (m₁ m₂ : Fin (r + 1)) (p : ℝ × ℝ) :
    Fin (r + 1) → ℝ :=
  fun i ↦ x i + (if i = m₁ then p.1 else 0) + (if i = m₂ then p.2 else 0)

private lemma perturb2_zero {r : ℕ} (x : Fin (r + 1) → ℝ) (m₁ m₂ : Fin (r + 1)) :
    perturb2 x m₁ m₂ (0, 0) = x := by
  ext i
  simp [perturb2]

private lemma perturb2_fst {r : ℕ} (x : Fin (r + 1) → ℝ) (m₁ m₂ : Fin (r + 1)) (s : ℝ) :
    perturb2 x m₁ m₂ (s, 0) = perturb1 x m₁ s := by
  ext i
  simp [perturb2, perturb1]

private lemma perturb2_snd {r : ℕ} (x : Fin (r + 1) → ℝ) (m₁ m₂ : Fin (r + 1)) (y : ℝ) :
    perturb2 x m₁ m₂ (0, y) = perturb1 x m₂ y := by
  ext i
  simp [perturb2, perturb1]

private lemma continuous_perturb2 {r : ℕ} (x : Fin (r + 1) → ℝ) (m₁ m₂ : Fin (r + 1)) :
    Continuous (perturb2 x m₁ m₂) := by
  unfold perturb2
  refine continuous_pi fun i ↦ ?_
  split_ifs <;> fun_prop

private lemma contDiff_coord_perturb2 {r : ℕ} (x : Fin (r + 1) → ℝ) (m₁ m₂ i : Fin (r + 1)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ perturb2 x m₁ m₂ p i) := by
  unfold perturb2
  split_ifs <;> fun_prop

private lemma contDiff_staircaseBeta_perturb2 {r : ℕ} (x : Fin (r + 1) → ℝ)
    (m₁ m₂ : Fin (r + 1)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ staircaseBeta r (perturb2 x m₁ m₂ p) - staircaseBeta r x) := by
  have hfun : (fun p : ℝ × ℝ ↦ staircaseBeta r (perturb2 x m₁ m₂ p) - staircaseBeta r x) =
      fun p ↦ (∑ i : Fin r,
        (perturb2 x m₁ m₂ p i.succ - perturb2 x m₁ m₂ p i.castSucc) *
          perturb2 x m₁ m₂ p ⟨r - i.1, by omega⟩) - staircaseBeta r x := by
    ext p
    rw [staircaseBeta_def]
  rw [hfun]
  refine (ContDiff.sum fun i _ ↦ ?_).sub contDiff_const
  exact ((contDiff_coord_perturb2 x m₁ m₂ i.succ).sub
    (contDiff_coord_perturb2 x m₁ m₂ i.castSucc)).mul
    (contDiff_coord_perturb2 x m₁ m₂ ⟨r - i.1, by omega⟩)

private lemma contDiff_staircaseF_perturb2 {r : ℕ} (x : Fin (r + 1) → ℝ)
    (m₁ m₂ : Fin (r + 1)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ staircaseF r (perturb2 x m₁ m₂ p)) := by
  have hfun : (fun p : ℝ × ℝ ↦ staircaseF r (perturb2 x m₁ m₂ p)) =
      fun p ↦ ∑ i : Fin r,
        (perturb2 x m₁ m₂ p i.succ - perturb2 x m₁ m₂ p i.castSucc) *
          psi (perturb2 x m₁ m₂ p ⟨r - i.1, by omega⟩) := by
    ext p
    rw [staircaseF_def]
  rw [hfun]
  refine ContDiff.sum fun i _ ↦ ?_
  exact ((contDiff_coord_perturb2 x m₁ m₂ i.succ).sub
    (contDiff_coord_perturb2 x m₁ m₂ i.castSucc)).mul
    (contDiff_psi.comp (contDiff_coord_perturb2 x m₁ m₂ ⟨r - i.1, by omega⟩))

private lemma hasDerivAt_coord_perturb1 {r : ℕ} (x : Fin (r + 1) → ℝ) (m a : Fin (r + 1)) :
    HasDerivAt (fun s : ℝ ↦ perturb1 x m s a) (if a = m then 1 else 0) 0 := by
  unfold perturb1
  by_cases ha : a = m
  · simp only [ha, ↓reduceIte]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x m)
  · simp only [ha, ↓reduceIte, add_zero]
    exact hasDerivAt_const 0 (x a)

private lemma hasDerivAt_comp_coord_perturb1 {r : ℕ} {f : ℝ → ℝ} {d : ℝ}
    (x : Fin (r + 1) → ℝ) (m a : Fin (r + 1)) (hf : HasDerivAt f d (x m)) :
    HasDerivAt (fun s : ℝ ↦ f (perturb1 x m s a)) (if a = m then d else 0) 0 := by
  unfold perturb1
  by_cases ha : a = m
  · subst ha
    simp only [↓reduceIte]
    have hinner : HasDerivAt (fun s : ℝ ↦ x a + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x a)
    have hf0 : HasDerivAt f d (x a + 0) := by rwa [add_zero]
    convert hf0.comp (0 : ℝ) hinner using 1
    · rfl
    · ring
  · simp only [ha, ↓reduceIte, add_zero]
    exact hasDerivAt_const 0 (f (x a))

private lemma hasDerivAt_staircaseGenSum_perturb1 {r : ℕ} {f : ℝ → ℝ} {d : ℝ}
    {x : Fin (r + 1) → ℝ} (hx0 : x 0 = 0) (hf0 : f 0 = 0) (j : Fin r)
    (hf : HasDerivAt f d (x j.succ)) :
    HasDerivAt (fun s : ℝ ↦ staircaseGenSum f r (perturb1 x j.succ s))
      (f (x ⟨r - j.1, by omega⟩) - f (x ⟨r - 1 - j.1, by omega⟩) +
        (x ⟨r - j.1, by omega⟩ - x ⟨r - 1 - j.1, by omega⟩) * d) 0 := by
  unfold staircaseGenSum
  have hterm : ∀ i : Fin r,
      HasDerivAt
        (fun s : ℝ ↦
          (perturb1 x j.succ s i.succ - perturb1 x j.succ s i.castSucc) *
            f (perturb1 x j.succ s ⟨r - i.1, by omega⟩))
        (((if i.succ = j.succ then (1 : ℝ) else 0) -
            (if i.castSucc = j.succ then (1 : ℝ) else 0)) *
            f (x ⟨r - i.1, by omega⟩) +
          (x i.succ - x i.castSucc) *
            (if (⟨r - i.1, by omega⟩ : Fin (r + 1)) = j.succ then d else 0)) 0 := by
    intro i
    have hg := (hasDerivAt_coord_perturb1 x j.succ i.succ).fun_sub
      (hasDerivAt_coord_perturb1 x j.succ i.castSucc)
    have hh := hasDerivAt_comp_coord_perturb1 x j.succ ⟨r - i.1, by omega⟩ hf
    convert hg.fun_mul hh using 1
    simp [perturb1]
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  convert hsum using 1
  have hj : j.1 < r := j.2
  have hsplit :
      (∑ i : Fin r,
        (((if i.succ = j.succ then (1 : ℝ) else 0) -
            (if i.castSucc = j.succ then (1 : ℝ) else 0)) *
            f (x ⟨r - i.1, by omega⟩) +
          (x i.succ - x i.castSucc) *
            (if (⟨r - i.1, by omega⟩ : Fin (r + 1)) = j.succ then d else 0))) =
      (∑ i : Fin r, if i = j then f (x ⟨r - i.1, by omega⟩) else 0) -
      (∑ i : Fin r, if i.castSucc = j.succ then f (x ⟨r - i.1, by omega⟩) else 0) +
      (∑ i : Fin r,
        if i = (⟨r - 1 - j.1, by omega⟩ : Fin r) then (x i.succ - x i.castSucc) * d else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (if i.succ = j.succ then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      simp [Fin.succ_inj]
    have heq : ((⟨r - i.1, by omega⟩ : Fin (r + 1)) = j.succ) ↔
        (i = (⟨r - 1 - j.1, by omega⟩ : Fin r)) := by
      simp only [Fin.ext_iff, Fin.val_succ]
      omega
    rw [h1]
    simp only [heq]
    split_ifs <;> ring
  rw [hsplit]
  have hp1 : (∑ i : Fin r, if i = j then f (x ⟨r - i.1, by omega⟩) else 0) =
      f (x ⟨r - j.1, by omega⟩) := by
    simp
  have hp2 : (∑ i : Fin r, if i.castSucc = j.succ then f (x ⟨r - i.1, by omega⟩) else 0) =
      f (x ⟨r - 1 - j.1, by omega⟩) := by
    by_cases hj1 : j.1 + 1 < r
    · let j' : Fin r := ⟨j.1 + 1, hj1⟩
      have hiff : ∀ i : Fin r, (i.castSucc = j.succ) ↔ (i = j') := fun i ↦ by
        simp [j', Fin.ext_iff]
      simp_rw [hiff]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, j']
      congr 2
      ext
      dsimp
      omega
    · have hj_top : j.1 + 1 = r := by omega
      have hnone : ∀ i : Fin r, i.castSucc ≠ j.succ := fun i hi ↦ by
        have hval : i.1 = j.1 + 1 := by simpa [Fin.ext_iff] using hi
        omega
      have hzero_sum :
          (∑ i : Fin r, if i.castSucc = j.succ then f (x ⟨r - i.1, by omega⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hnone i]
      have hidx0 : (⟨r - 1 - j.1, by omega⟩ : Fin (r + 1)) = 0 := by
        ext
        dsimp
        omega
      rw [hzero_sum, hidx0, hx0, hf0]
  have hp3 :
      (∑ i : Fin r,
        if i = (⟨r - 1 - j.1, by omega⟩ : Fin r) then (x i.succ - x i.castSucc) * d else 0) =
      (x ⟨r - j.1, by omega⟩ - x ⟨r - 1 - j.1, by omega⟩) * d := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hs : (⟨r - 1 - j.1, by omega⟩ : Fin r).succ = (⟨r - j.1, by omega⟩ : Fin (r + 1)) := by
      ext
      dsimp
      omega
    have hc :
        (⟨r - 1 - j.1, by omega⟩ : Fin r).castSucc = (⟨r - 1 - j.1, by omega⟩ : Fin (r + 1)) := by
      rfl
    rw [hs, hc]
  rw [hp1, hp2, hp3]

private lemma deriv_staircaseBeta_perturb1 {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx0 : x 0 = 0) (j : Fin r) :
    deriv (fun s : ℝ ↦ staircaseBeta r (perturb1 x j.succ s) - staircaseBeta r x) 0 =
      2 * (x ⟨r - j.1, by omega⟩ - x ⟨r - 1 - j.1, by omega⟩) := by
  have hd := hasDerivAt_staircaseGenSum_perturb1 (f := id) hx0 rfl j (hasDerivAt_id (x j.succ))
  have hd_sub :
      HasDerivAt (fun s : ℝ ↦ staircaseBeta r (perturb1 x j.succ s) - staircaseBeta r x)
        (2 * (x ⟨r - j.1, by omega⟩ - x ⟨r - 1 - j.1, by omega⟩)) 0 := by
    have hfun : (fun s : ℝ ↦ staircaseBeta r (perturb1 x j.succ s) - staircaseBeta r x) =
        fun s ↦ staircaseGenSum id r (perturb1 x j.succ s) - staircaseBeta r x := by
      ext s
      simp [staircaseBeta_def, staircaseGenSum]
    rw [hfun]
    convert hd.sub_const (staircaseBeta r x) using 1
    simp only [id_eq]
    ring
  exact hd_sub.deriv

private lemma deriv_staircaseF_perturb1 {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx0 : x 0 = 0) (j : Fin r) :
    deriv (fun s : ℝ ↦ staircaseF r (perturb1 x j.succ s)) 0 =
      (x ⟨r - j.1, by omega⟩ - x ⟨r - 1 - j.1, by omega⟩) *
        (secantA (x ⟨r - 1 - j.1, by omega⟩) (x ⟨r - j.1, by omega⟩) + psiDeriv (x j.succ)) := by
  have hpsi0 : psi 0 = 0 := by simp
  have hd := hasDerivAt_staircaseGenSum_perturb1 hx0 hpsi0 j (hasDerivAt_psi (x j.succ))
  have hd_F :
      HasDerivAt (fun s : ℝ ↦ staircaseF r (perturb1 x j.succ s))
        ((x ⟨r - j.1, by omega⟩ - x ⟨r - 1 - j.1, by omega⟩) *
          (secantA (x ⟨r - 1 - j.1, by omega⟩) (x ⟨r - j.1, by omega⟩) +
            psiDeriv (x j.succ))) 0 := by
    have hfun : (fun s : ℝ ↦ staircaseF r (perturb1 x j.succ s)) =
        fun s ↦ staircaseGenSum psi r (perturb1 x j.succ s) := by
      ext s
      simp [staircaseF_def, staircaseGenSum]
    rw [hfun]
    convert hd using 1
    rw [psi_sub_psi]
    ring
  exact hd_F.deriv

private lemma first_variation_pair_eq {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) {j₁ j₂ : Fin r} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (h0 : (0, 0) ∈ U)
    (hmin : IsLocalMinOn (fun p ↦ staircaseF r (perturb2 x j₁.succ j₂.succ p))
      {p ∈ U | staircaseBeta r (perturb2 x j₁.succ j₂.succ p) - staircaseBeta r x = 0} (0, 0)) :
    secantA (x ⟨r - 1 - j₁.1, by omega⟩) (x ⟨r - j₁.1, by omega⟩) + psiDeriv (x j₁.succ) =
      secantA (x ⟨r - 1 - j₂.1, by omega⟩) (x ⟨r - j₂.1, by omega⟩) + psiDeriv (x j₂.succ) := by
  rw [isStrictStaircase_iff] at hx
  obtain ⟨hx0, hstrict, _⟩ := hx
  let Δ₁ : ℝ := x ⟨r - j₁.1, by omega⟩ - x ⟨r - 1 - j₁.1, by omega⟩
  let Δ₂ : ℝ := x ⟨r - j₂.1, by omega⟩ - x ⟨r - 1 - j₂.1, by omega⟩
  have hΔ₁_pos : 0 < Δ₁ := by
    dsimp [Δ₁]
    have hlt : (⟨r - 1 - j₁.1, by omega⟩ : Fin (r + 1)) < ⟨r - j₁.1, by omega⟩ := by
      rw [Fin.lt_def]
      dsimp
      omega
    exact sub_pos.mpr (hstrict hlt)
  have hΔ₂_pos : 0 < Δ₂ := by
    dsimp [Δ₂]
    have hlt : (⟨r - 1 - j₂.1, by omega⟩ : Fin (r + 1)) < ⟨r - j₂.1, by omega⟩ := by
      rw [Fin.lt_def]
      dsimp
      omega
    exact sub_pos.mpr (hstrict hlt)
  let obj : ℝ × ℝ → ℝ := fun p ↦ staircaseF r (perturb2 x j₁.succ j₂.succ p)
  let F : ℝ × ℝ → ℝ :=
    fun p ↦ staircaseBeta r (perturb2 x j₁.succ j₂.succ p) - staircaseBeta r x
  have hobj : ContDiffOn ℝ 1 obj U :=
    (contDiff_staircaseF_perturb2 x j₁.succ j₂.succ).contDiffOn
  have hF : ContDiffOn ℝ 1 F U :=
    (contDiff_staircaseBeta_perturb2 x j₁.succ j₂.succ).contDiffOn
  have hF0 : F (0, 0) = 0 := by
    simp [F, perturb2_zero]
  have hFy_eq : deriv (fun y ↦ F (0, y)) 0 = 2 * Δ₂ := by
    have hfun : (fun y ↦ F (0, y)) =
        fun y ↦ staircaseBeta r (perturb1 x j₂.succ y) - staircaseBeta r x := by
      ext y
      simp [F, perturb2_snd]
    rw [hfun, deriv_staircaseBeta_perturb1 hx0 j₂]
  have hFx_eq : deriv (fun t ↦ F (t, 0)) 0 = 2 * Δ₁ := by
    have hfun : (fun t ↦ F (t, 0)) =
        fun t ↦ staircaseBeta r (perturb1 x j₁.succ t) - staircaseBeta r x := by
      ext t
      simp [F, perturb2_fst]
    rw [hfun, deriv_staircaseBeta_perturb1 hx0 j₁]
  have hobj_x : deriv (fun t ↦ obj (t, 0)) 0 =
      Δ₁ * (secantA (x ⟨r - 1 - j₁.1, by omega⟩) (x ⟨r - j₁.1, by omega⟩) +
        psiDeriv (x j₁.succ)) := by
    have hfun : (fun t ↦ obj (t, 0)) = fun t ↦ staircaseF r (perturb1 x j₁.succ t) := by
      ext t
      simp [obj, perturb2_fst]
    rw [hfun, deriv_staircaseF_perturb1 hx0 j₁]
  have hobj_y : deriv (fun y ↦ obj (0, y)) 0 =
      Δ₂ * (secantA (x ⟨r - 1 - j₂.1, by omega⟩) (x ⟨r - j₂.1, by omega⟩) +
        psiDeriv (x j₂.succ)) := by
    have hfun : (fun y ↦ obj (0, y)) = fun y ↦ staircaseF r (perturb1 x j₂.succ y) := by
      ext y
      simp [obj, perturb2_snd]
    rw [hfun, deriv_staircaseF_perturb1 hx0 j₂]
  have hFy_ne : deriv (fun y ↦ F (0, y)) 0 ≠ 0 := by
    rw [hFy_eq]
    linarith
  have hdet := ContDiff.exists_local_multiplier_r2_of_min hU h0 hobj hF hF0 hFy_ne hmin
  rw [hobj_x, hFy_eq, hobj_y, hFx_eq] at hdet
  have hprod_pos : 0 < 2 * Δ₁ * Δ₂ := by positivity
  nlinarith

/-- Constrained first-variation balance in the interior regime $x_r < 1$:
if $x$ is a strict closed staircase pattern with $x_r < 1$ and locally minimizes $F_r$ among
strict staircase patterns with $y_r < 1$ and the same edge density $\beta_r$, then there exists
$\Lambda \in \mathbb{R}$ such that
$A(x_{r-1-j}, x_{r-j}) + \psi'(x_{j+1}) = \Lambda$ for all $j \in \mathrm{Fin}\,r$. -/
theorem first_variation_interior {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) < 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) < 1 ∧ staircaseBeta r y = staircaseBeta r x}
      x) :
    ∃ Λ : ℝ, ∀ j : Fin r,
      secantA (x ⟨r - 1 - j.1, by omega⟩) (x ⟨r - j.1, by omega⟩) + psiDeriv (x j.succ) = Λ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, fun j ↦ j.elim0⟩
  · let j₀ : Fin r := ⟨0, hr⟩
    refine ⟨secantA (x ⟨r - 1 - j₀.1, by omega⟩) (x ⟨r - j₀.1, by omega⟩) +
      psiDeriv (x j₀.succ), fun j ↦ ?_⟩
    by_cases hjj : j = j₀
    · subst hjj
      rfl
    · have hx_strict := hx
      rw [isStrictStaircase_iff] at hx_strict
      obtain ⟨hx0, hstrict, _⟩ := hx_strict
      let γ := perturb2 x j.succ j₀.succ
      let U : Set (ℝ × ℝ) :=
        (⋂ i : Fin r, {p : ℝ × ℝ | γ p i.castSucc < γ p i.succ}) ∩
          {p : ℝ × ℝ | γ p (Fin.last r) < 1}
      have hγ_cont : Continuous γ := continuous_perturb2 x j.succ j₀.succ
      have hU_open : IsOpen U := by
        refine (isOpen_iInter_of_finite fun i ↦ ?_).inter
          (isOpen_lt ((continuous_apply (Fin.last r)).comp hγ_cont) continuous_const)
        exact isOpen_lt ((continuous_apply i.castSucc).comp hγ_cont)
          ((continuous_apply i.succ).comp hγ_cont)
      have h0U : (0, 0) ∈ U := by
        refine ⟨Set.mem_iInter.mpr fun i ↦ ?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, γ, perturb2_zero]
          exact hstrict Fin.castSucc_lt_succ
        · simp only [Set.mem_ofPred_eq, γ, perturb2_zero]
          exact hxr
      let S : Set (Fin (r + 1) → ℝ) :=
        {y | IsStrictStaircase r y ∧ y (Fin.last r) < 1 ∧ staircaseBeta r y = staircaseBeta r x}
      let W : Set (ℝ × ℝ) := {p ∈ U | staircaseBeta r (γ p) - staircaseBeta r x = 0}
      have hsub : W ⊆ γ ⁻¹' S := by
        intro p ⟨⟨hp_ord, hp_last⟩, hp_beta⟩
        refine ⟨isStrictStaircase_iff.mpr ⟨?_, ?_, hp_last.le⟩, hp_last,
          sub_eq_zero.mp hp_beta⟩
        · have h01 : (0 : Fin (r + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
          have h02 : (0 : Fin (r + 1)) ≠ j₀.succ := (Fin.succ_ne_zero j₀).symm
          simp [γ, perturb2, hx0, h01, h02]
        · rw [Fin.strictMono_iff_lt_succ]
          intro i
          exact Set.mem_iInter.mp hp_ord i
      have h0W : (0, 0) ∈ W := ⟨h0U, by simp [γ, perturb2_zero]⟩
      have hmin_γ : IsLocalMinOn (fun p ↦ staircaseF r (γ p)) W (0, 0) := by
        refine IsLocalMinOn.comp_continuousOn (t := S) ?_ hsub hγ_cont.continuousOn h0W
        simpa only [γ, perturb2_zero] using hmin
      exact first_variation_pair_eq hx hU_open h0U hmin_γ

/-- Interior first-variation balance for a strict staircase local minimizer on the full weak
staircase constraint set
$\{y \mid \mathrm{IsWeakStaircase}\ r\ y \wedge \beta_r(y) = \beta_r(x)\}$. -/
theorem first_variation_interior_of_weak {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) < 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsWeakStaircase r y ∧ staircaseBeta r y = staircaseBeta r x} x) :
    ∃ Λ : ℝ, ∀ j : Fin r,
      secantA (x ⟨r - 1 - j.1, by omega⟩) (x ⟨r - j.1, by omega⟩) + psiDeriv (x j.succ) = Λ :=
  first_variation_interior hx hxr
    (hmin.mono fun _ hy ↦ ⟨hy.1.isWeakStaircase, hy.2.2⟩)

/-- Interior first-variation balance stated directly in terms of `deriv psi`. -/
theorem first_variation_interior_deriv {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) < 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) < 1 ∧ staircaseBeta r y = staircaseBeta r x}
      x) :
    ∃ Λ : ℝ, ∀ j : Fin r,
      secantA (x ⟨r - 1 - j.1, by omega⟩) (x ⟨r - j.1, by omega⟩) + deriv psi (x j.succ) = Λ := by
  simp_rw [deriv_psi]
  exact first_variation_interior hx hxr hmin

/-- Constrained first-variation balance in the boundary regime $x_r = 1$:
if $x$ is a strict closed staircase pattern with $x_r = 1$ and locally minimizes $F_r$ among
strict staircase patterns with $y_r = 1$ and the same edge density $\beta_r$, then there exists
$\Lambda \in \mathbb{R}$ such that
$A(x_{r-1-j}, x_{r-j}) + \psi'(x_{j+1}) = \Lambda$ for all $j \in \mathrm{Fin}\,(r - 1)$. -/
theorem first_variation_boundary {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) = 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) = 1 ∧ staircaseBeta r y = staircaseBeta r x}
      x) :
    ∃ Λ : ℝ, ∀ j : Fin (r - 1),
      secantA (x ⟨r - 1 - j.1, by omega⟩) (x ⟨r - j.1, by omega⟩) +
        psiDeriv (x ⟨j.1 + 1, by omega⟩) = Λ := by
  rcases Nat.eq_zero_or_pos (r - 1) with hr1 | hr1
  · exact ⟨0, fun j ↦ (hr1 ▸ j).elim0⟩
  · let j₀ : Fin r := ⟨0, by omega⟩
    refine ⟨secantA (x ⟨r - 1 - j₀.1, by omega⟩) (x ⟨r - j₀.1, by omega⟩) +
      psiDeriv (x j₀.succ), fun j ↦ ?_⟩
    let j' : Fin r := ⟨j.1, by omega⟩
    have hj_succ : (⟨j.1 + 1, by omega⟩ : Fin (r + 1)) = j'.succ := rfl
    rw [hj_succ]
    by_cases hjj : j' = j₀
    · have hj0 : j.1 = 0 := by simpa [Fin.ext_iff, j', j₀] using hjj
      have hjeq : j' = j₀ := hjj
      simp_rw [hjeq, hj0]
      rfl
    · have hx_strict := hx
      rw [isStrictStaircase_iff] at hx_strict
      obtain ⟨hx0, hstrict, _⟩ := hx_strict
      let γ := perturb2 x j'.succ j₀.succ
      let U : Set (ℝ × ℝ) := ⋂ i : Fin r, {p : ℝ × ℝ | γ p i.castSucc < γ p i.succ}
      have hγ_cont : Continuous γ := continuous_perturb2 x j'.succ j₀.succ
      have hU_open : IsOpen U :=
        isOpen_iInter_of_finite fun i ↦
          isOpen_lt ((continuous_apply i.castSucc).comp hγ_cont)
            ((continuous_apply i.succ).comp hγ_cont)
      have h0U : (0, 0) ∈ U :=
        Set.mem_iInter.mpr fun i ↦ by
          simp only [Set.mem_ofPred_eq, γ, perturb2_zero]
          exact hstrict Fin.castSucc_lt_succ
      have hlast_eq : ∀ p : ℝ × ℝ, γ p (Fin.last r) = 1 := by
        intro p
        have hne1 : Fin.last r ≠ j'.succ := by
          intro heq
          have hv : r = j.1 + 1 := by simpa [Fin.ext_iff, j'] using heq
          omega
        have hne2 : Fin.last r ≠ j₀.succ := by
          intro heq
          have hv : r = 1 := by simpa [Fin.ext_iff, j₀] using heq
          omega
        simp [γ, perturb2, hne1, hne2, hxr]
      let S : Set (Fin (r + 1) → ℝ) :=
        {y | IsStrictStaircase r y ∧ y (Fin.last r) = 1 ∧ staircaseBeta r y = staircaseBeta r x}
      let W : Set (ℝ × ℝ) := {p ∈ U | staircaseBeta r (γ p) - staircaseBeta r x = 0}
      have hsub : W ⊆ γ ⁻¹' S := by
        intro p ⟨hp_ord, hp_beta⟩
        refine ⟨isStrictStaircase_iff.mpr ⟨?_, ?_, (hlast_eq p).le⟩, hlast_eq p,
          sub_eq_zero.mp hp_beta⟩
        · have h01 : (0 : Fin (r + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          have h02 : (0 : Fin (r + 1)) ≠ j₀.succ := (Fin.succ_ne_zero j₀).symm
          simp [γ, perturb2, hx0, h01, h02]
        · rw [Fin.strictMono_iff_lt_succ]
          intro i
          exact Set.mem_iInter.mp hp_ord i
      have h0W : (0, 0) ∈ W := ⟨h0U, by simp [γ, perturb2_zero]⟩
      have hmin_γ : IsLocalMinOn (fun p ↦ staircaseF r (γ p)) W (0, 0) := by
        refine IsLocalMinOn.comp_continuousOn (t := S) ?_ hsub hγ_cont.continuousOn h0W
        simpa only [γ, perturb2_zero] using hmin
      exact first_variation_pair_eq hx hU_open h0U hmin_γ

/-- Boundary first-variation balance for a strict staircase local minimizer with $x_r = 1$ on the
full weak staircase constraint set
$\{y \mid \mathrm{IsWeakStaircase}\ r\ y \wedge \beta_r(y) = \beta_r(x)\}$. -/
theorem first_variation_boundary_of_weak {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) = 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsWeakStaircase r y ∧ staircaseBeta r y = staircaseBeta r x} x) :
    ∃ Λ : ℝ, ∀ j : Fin (r - 1),
      secantA (x ⟨r - 1 - j.1, by omega⟩) (x ⟨r - j.1, by omega⟩) +
        psiDeriv (x ⟨j.1 + 1, by omega⟩) = Λ :=
  first_variation_boundary hx hxr
    (hmin.mono fun _ hy ↦ ⟨hy.1.isWeakStaircase, hy.2.2⟩)

/-- Boundary first-variation balance stated directly in terms of `deriv psi`. -/
theorem first_variation_boundary_deriv {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) = 1)
    (hmin : IsLocalMinOn (staircaseF r)
      {y | IsStrictStaircase r y ∧ y (Fin.last r) = 1 ∧ staircaseBeta r y = staircaseBeta r x}
      x) :
    ∃ Λ : ℝ, ∀ j : Fin (r - 1),
      secantA (x ⟨r - 1 - j.1, by omega⟩) (x ⟨r - j.1, by omega⟩) +
        deriv psi (x ⟨j.1 + 1, by omega⟩) = Λ := by
  simp_rw [deriv_psi]
  exact first_variation_boundary hx hxr hmin

end Papers.arxiv_2606_23351

end
