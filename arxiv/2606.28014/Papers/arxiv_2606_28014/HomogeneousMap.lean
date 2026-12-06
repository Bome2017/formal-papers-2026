module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Algebra.Ring.Real

/-!
# The Homogeneous Triangle Map and Its Natural Extension

Formalization of Sections 4 and 5.1–5.2 of Joe Fox and Thomas Garrity,
*The Natural Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An
Internal Symmetry from Young Conjugation* (`arXiv:2606.28014v2`,
`Garrity-Fox_Tree_Structure.tex`, lines 300–517).

## Main declarations

- **Cones and homogeneous triangle map** (Section 4):
  `triCone`, `idx1`, `triConeZero`, `triConeOne`, `triConeDiag`, `triStepZero`, `triStepOne`,
  `triMap`, `triStepZero_mem_triCone`, `triStepOne_mem_triCone`, `triMap_mem_triCone`.
- **Matrices, determinants, cylinders, and shift property** (Section 4):
  `triMatZero`, `triMatOne`, `triMatZeroInv`, `triMatOneInv`, `triMatZero_mul_inv`,
  `triMatZeroInv_mul`, `triMatOne_mul_inv`, `triMatOneInv_mul`, `triMatZero_mulVec`,
  `triMatOne_mulVec`, `triMatZeroInv_nonneg`, `triMatOneInv_nonneg`, `det_triMatZero`,
  `det_triMatZeroInv`, `det_triMatOne`, `det_triMatOneInv`, `triDomain`,
  `triMap_mem_triDomain`, `slowTriSeq`, `triCylinder`, `image_triMap_triCylinder`,
  `image_triMap_triCylinder_zero`.
- **Homogeneous extended triangle map and branch bijections** (Sections 5.1–5.2):
  `partSpace`, `extTriZero`, `extTriOne`, `extTriDiag`, `extNablaZero`, `extNablaOne`,
  `extNablaDiag`, `extTriStepZero`, `extTriStepOne`, `extTriMap`, `extTriStepZeroInv`,
  `extTriStepOneInv`, `extTriMapInv`, `extTriFwdDomain`, `bijOn_extTriStepZero`,
  `bijOn_extTriStepOne`, `bijOn_extTriMap`.

## Source correspondence

Compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, Sections 4 and 5.1–5.2, lines
300–517):
- Section 4 (lines 300–406): cones $\triangle, \triangle_0, \triangle_1, \triangle_D$; maps
  $T_0, T_1, T$; matrices $T_0, T_1, T_0^{-1}, T_1^{-1}$; domain $\mathrm{Dom}(T)$; slow sequence;
  cylinders; and Proposition 4.3.
- Sections 5.1–5.2 (lines 414–517): partition space $\mathcal{P}_m(N)$; subdomains
  $\tilde{\triangle}_0, \tilde{\triangle}_1, \tilde{\nabla}_0, \tilde{\nabla}_1,
  \tilde{\nabla}_D$; maps $\tilde{T}_0, \tilde{T}_1, \tilde{T}, \tilde{T}_0^{-1}, \tilde{T}_1^{-1}$;
  block-matrix action; forward domain $\mathrm{Dom}(\tilde{T})$; and Proposition 5.2.

## Formalization notes

- `Garrity-Fox_Tree_Structure.tex`, line 382: $\mathrm{Dom}(T)$ writes
  $T^n(\overline{\lambda} \times \overline{k}) \notin \triangle_D$ before $\overline{k}$ is
  defined; formalized on $\triangle(m)$ via `triDomain` as
  $\forall n,\, T^n(\lambda) \notin \triangle_D(m)$.
-/

public section

namespace Papers.arxiv_2606_28014

open scoped BigOperators Matrix

section Cone

/-- The open positive decreasing cone $\triangle(m) \subset \mathbb{R}^{m+1}$ of vectors
$\lambda_0 > \lambda_1 > \dots > \lambda_m > 0$. -/
@[expose]
def triCone (m : ℕ) : Set (Fin (m + 1) → ℝ) := {lam | StrictAnti lam ∧ 0 < lam (Fin.last m)}
lemma triCone_def (m : ℕ) : triCone m = {lam | StrictAnti lam ∧ 0 < lam (Fin.last m)} := by rfl
@[simp, grind =] lemma mem_triCone_iff {m : ℕ} {lam : Fin (m + 1) → ℝ} :
    lam ∈ triCone m ↔ StrictAnti lam ∧ 0 < lam (Fin.last m) := by rfl

private lemma strictAnti_fin_iff_succ {m : ℕ} {lam : Fin (m + 1) → ℝ} :
    StrictAnti lam ↔ ∀ i : Fin m, lam i.succ < lam i.castSucc := by
  refine ⟨fun h i ↦ h Fin.castSucc_lt_succ, fun h a b hab ↦ ?_⟩
  induction b using Fin.induction with
  | zero => exact (Fin.not_lt_zero a hab).elim
  | succ j ih =>
      rcases eq_or_lt_of_le (Fin.le_castSucc_iff.mpr hab) with rfl | hlt
      · exact h j
      · exact (h j).trans (ih hlt)

/-- Membership in `triCone m` in terms of consecutive differences and last-entry positivity. -/
theorem mem_triCone_iff_succ {m : ℕ} {lam : Fin (m + 1) → ℝ} :
    lam ∈ triCone m ↔ (∀ i : Fin m, lam i.succ < lam i.castSucc) ∧ 0 < lam (Fin.last m) := by
  rw [mem_triCone_iff, strictAnti_fin_iff_succ]

/-- Every coordinate of a vector in `triCone m` is strictly positive. -/
theorem triCone_pos {m : ℕ} {lam : Fin (m + 1) → ℝ} (h : lam ∈ triCone m) (i : Fin (m + 1)) :
    0 < lam i := lt_of_lt_of_le h.2 (h.1.antitone (Fin.le_last i))

/-- Every coordinate of a vector in `triCone m` is nonzero. -/
theorem triCone_ne_zero {m : ℕ} {lam : Fin (m + 1) → ℝ} (h : lam ∈ triCone m) (i : Fin (m + 1)) :
    lam i ≠ 0 := (triCone_pos h i).ne'

/-- Positive scalar multiples preserve `triCone m`. -/
theorem smul_mem_triCone {m : ℕ} {c : ℝ} (hc : 0 < c) {lam : Fin (m + 1) → ℝ}
    (h : lam ∈ triCone m) : c • lam ∈ triCone m :=
  ⟨fun _ _ hab ↦ mul_lt_mul_of_pos_left (h.1 hab) hc, mul_pos hc h.2⟩

end Cone

section HomogeneousMap

/-- The index $1 \in \mathrm{Fin}\,(m + 1)$ for any $m \ge 1$ (`Fin.last 1` when $m = 1$). -/
@[expose]
def idx1 (m : ℕ) [NeZero m] : Fin (m + 1) := ⟨1, Nat.lt_succ_of_le NeZero.one_le⟩
lemma idx1_def (m : ℕ) [NeZero m] : idx1 m = ⟨1, Nat.lt_succ_of_le NeZero.one_le⟩ := by rfl
@[simp, grind =] lemma val_idx1 (m : ℕ) [NeZero m] : (idx1 m : ℕ) = 1 := by rfl
@[simp] lemma idx1_ne_zero (m : ℕ) [NeZero m] : idx1 m ≠ 0 := by simp [Fin.ext_iff]
lemma zero_lt_idx1 (m : ℕ) [NeZero m] : (0 : Fin (m + 1)) < idx1 m := Nat.zero_lt_one
lemma idx1_le_last (m : ℕ) [NeZero m] : idx1 m ≤ Fin.last m := Fin.le_last _
lemma idx1_eq_succ_zero (m : ℕ) [NeZero m] : idx1 m = (0 : Fin m).succ :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le NeZero.one_le)])
lemma idx1_one : idx1 1 = Fin.last 1 := by rfl

private lemma last_ne_zero (m : ℕ) [NeZero m] : Fin.last m ≠ 0 := by
  simp [Fin.ext_iff, NeZero.ne m]

/-- The zero-branch subcone $\triangle_0(m) = \{\lambda \in \triangle(m) : \lambda_0 <
\lambda_1 + \lambda_m\}$. -/
@[expose]
def triConeZero (m : ℕ) [NeZero m] : Set (Fin (m + 1) → ℝ) :=
  {lam ∈ triCone m | lam 0 < lam (idx1 m) + lam (Fin.last m)}
lemma triConeZero_def (m : ℕ) [NeZero m] :
    triConeZero m = {lam ∈ triCone m | lam 0 < lam (idx1 m) + lam (Fin.last m)} := by rfl
@[simp, grind =] lemma mem_triConeZero_iff {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ} :
    lam ∈ triConeZero m ↔ lam ∈ triCone m ∧ lam 0 < lam (idx1 m) + lam (Fin.last m) := by rfl

/-- The one-branch subcone $\triangle_1(m) = \{\lambda \in \triangle(m) : \lambda_1 + \lambda_m
< \lambda_0\}$. -/
@[expose]
def triConeOne (m : ℕ) [NeZero m] : Set (Fin (m + 1) → ℝ) :=
  {lam ∈ triCone m | lam (idx1 m) + lam (Fin.last m) < lam 0}
lemma triConeOne_def (m : ℕ) [NeZero m] :
    triConeOne m = {lam ∈ triCone m | lam (idx1 m) + lam (Fin.last m) < lam 0} := by rfl
@[simp, grind =] lemma mem_triConeOne_iff {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ} :
    lam ∈ triConeOne m ↔ lam ∈ triCone m ∧ lam (idx1 m) + lam (Fin.last m) < lam 0 := by rfl

/-- The diagonal boundary cone $\triangle_D(m) = \{\lambda \in \triangle(m) : \lambda_0 =
\lambda_1 + \lambda_m\}$. -/
@[expose]
def triConeDiag (m : ℕ) [NeZero m] : Set (Fin (m + 1) → ℝ) :=
  {lam ∈ triCone m | lam 0 = lam (idx1 m) + lam (Fin.last m)}
lemma triConeDiag_def (m : ℕ) [NeZero m] :
    triConeDiag m = {lam ∈ triCone m | lam 0 = lam (idx1 m) + lam (Fin.last m)} := by rfl
@[simp, grind =] lemma mem_triConeDiag_iff {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ} :
    lam ∈ triConeDiag m ↔ lam ∈ triCone m ∧ lam 0 = lam (idx1 m) + lam (Fin.last m) := by rfl

/-- The subcones `triConeZero m` and `triConeOne m` are disjoint. -/
theorem triConeZero_disjoint_triConeOne {m : ℕ} [NeZero m] :
    Disjoint (triConeZero m) (triConeOne m) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ lt_asymm h0.2 h1.2

/-- The subcones `triConeZero m` and `triConeDiag m` are disjoint. -/
theorem triConeZero_disjoint_triConeDiag {m : ℕ} [NeZero m] :
    Disjoint (triConeZero m) (triConeDiag m) :=
  Set.disjoint_left.mpr fun _ h0 hd ↦ h0.2.ne hd.2

/-- The subcones `triConeOne m` and `triConeDiag m` are disjoint. -/
theorem triConeOne_disjoint_triConeDiag {m : ℕ} [NeZero m] :
    Disjoint (triConeOne m) (triConeDiag m) :=
  Set.disjoint_left.mpr fun _ h1 hd ↦ h1.2.ne' hd.2

/-- The cones `triConeZero m`, `triConeOne m`, and `triConeDiag m` partition `triCone m`. -/
theorem triConeZero_union_triConeOne_union_triConeDiag {m : ℕ} [NeZero m] :
    triConeZero m ∪ triConeOne m ∪ triConeDiag m = triCone m := by
  ext lam
  simp only [Set.mem_union, mem_triConeZero_iff, mem_triConeOne_iff, mem_triConeDiag_iff]
  refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun h ↦ ?_⟩
  rcases lt_trichotomy (lam 0) (lam (idx1 m) + lam (Fin.last m)) with hlt | heq | hgt
  · exact Or.inl (Or.inl ⟨h, hlt⟩)
  · exact Or.inr ⟨h, heq⟩
  · exact Or.inl (Or.inr ⟨h, hgt⟩)

/-- The union `triConeZero m ∪ triConeOne m` is the complement `triCone m \ triConeDiag m`. -/
theorem triConeZero_union_triConeOne {m : ℕ} [NeZero m] :
    triConeZero m ∪ triConeOne m = triCone m \ triConeDiag m := by
  ext lam
  simp only [Set.mem_union, Set.mem_sdiff, mem_triConeZero_iff, mem_triConeOne_iff,
    mem_triConeDiag_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h, hd⟩ ↦ ?_⟩
  · rcases h with h | h
    · exact ⟨h.1, fun hd ↦ h.2.ne hd.2⟩
    · exact ⟨h.1, fun hd ↦ h.2.ne' hd.2⟩
  · rcases lt_trichotomy (lam 0) (lam (idx1 m) + lam (Fin.last m)) with hlt | heq | hgt
    · exact Or.inl ⟨h, hlt⟩
    · exact (hd ⟨h, heq⟩).elim
    · exact Or.inr ⟨h, hgt⟩

/-- The zero branch $T_0(\lambda) = (\lambda_1, \dots, \lambda_m, \lambda_0 - \lambda_1)$. -/
@[expose]
def triStepZero (m : ℕ) [NeZero m] (lam : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases (lam 0 - lam (idx1 m)) (fun j ↦ lam j.succ)
lemma triStepZero_def (m : ℕ) [NeZero m] (lam : Fin (m + 1) → ℝ) :
    triStepZero m lam = Fin.lastCases (lam 0 - lam (idx1 m)) (fun j ↦ lam j.succ) := by rfl
@[simp, grind =] lemma triStepZero_last {m : ℕ} [NeZero m] (lam : Fin (m + 1) → ℝ) :
    triStepZero m lam (Fin.last m) = lam 0 - lam (idx1 m) := by simp [triStepZero]
@[simp, grind =] lemma triStepZero_castSucc {m : ℕ} [NeZero m] (lam : Fin (m + 1) → ℝ)
    (j : Fin m) : triStepZero m lam j.castSucc = lam j.succ := by simp [triStepZero]
lemma triStepZero_zero {m : ℕ} [NeZero m] (lam : Fin (m + 1) → ℝ) :
    triStepZero m lam 0 = lam (idx1 m) := by
  rw [← Fin.castSucc_zero', triStepZero_castSucc, ← idx1_eq_succ_zero]

/-- The one branch $T_1(\lambda) = (\lambda_0 - \lambda_m, \lambda_1, \dots, \lambda_m)$. -/
@[expose]
def triStepOne (m : ℕ) (lam : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ if i = 0 then lam 0 - lam (Fin.last m) else lam i
lemma triStepOne_def (m : ℕ) (lam : Fin (m + 1) → ℝ) :
    triStepOne m lam = fun i ↦ if i = 0 then lam 0 - lam (Fin.last m) else lam i := by rfl
@[simp, grind =] lemma triStepOne_apply {m : ℕ} (lam : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    triStepOne m lam i = if i = 0 then lam 0 - lam (Fin.last m) else lam i := by rfl
lemma triStepOne_zero {m : ℕ} (lam : Fin (m + 1) → ℝ) :
    triStepOne m lam 0 = lam 0 - lam (Fin.last m) := by simp
lemma triStepOne_of_ne_zero {m : ℕ} {lam : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    (hi : i ≠ 0) : triStepOne m lam i = lam i := by simp [hi]

/-- The homogeneous triangle map $T$ on $\mathbb{R}^{m+1}$, branching between `triStepZero` and
`triStepOne`. -/
noncomputable def triMap (m : ℕ) [NeZero m] (lam : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  if lam 0 < lam (idx1 m) + lam (Fin.last m) then triStepZero m lam else triStepOne m lam
lemma triMap_def (m : ℕ) [NeZero m] (lam : Fin (m + 1) → ℝ) :
    triMap m lam =
      if lam 0 < lam (idx1 m) + lam (Fin.last m) then triStepZero m lam
      else triStepOne m lam := by rfl
lemma triMap_eq_triStepZero {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (h : lam 0 < lam (idx1 m) + lam (Fin.last m)) : triMap m lam = triStepZero m lam := by
  simp [triMap_def, h]
lemma triMap_eq_triStepZero_of_mem {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (h : lam ∈ triConeZero m) : triMap m lam = triStepZero m lam := triMap_eq_triStepZero h.2
lemma triMap_eq_triStepOne {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (h : lam (idx1 m) + lam (Fin.last m) ≤ lam 0) : triMap m lam = triStepOne m lam := by
  simp [triMap_def, not_lt.mpr h]
lemma triMap_eq_triStepOne_of_mem {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (h : lam ∈ triConeOne m) : triMap m lam = triStepOne m lam := triMap_eq_triStepOne h.2.le

/-- `triStepZero m` commutes with scalar multiplication. -/
theorem triStepZero_smul {m : ℕ} [NeZero m] (c : ℝ) (lam : Fin (m + 1) → ℝ) :
    triStepZero m (c • lam) = c • triStepZero m lam := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [mul_sub]

/-- `triStepOne m` commutes with scalar multiplication. -/
theorem triStepOne_smul {m : ℕ} (c : ℝ) (lam : Fin (m + 1) → ℝ) :
    triStepOne m (c • lam) = c • triStepOne m lam := by
  ext i; by_cases hi : i = 0 <;> simp [hi, mul_sub]

/-- `triMap m` is positive-homogeneous of degree $1$. -/
theorem triMap_smul {m : ℕ} [NeZero m] {c : ℝ} (hc : 0 < c) (lam : Fin (m + 1) → ℝ) :
    triMap m (c • lam) = c • triMap m lam := by
  classical
  have hcond : (c • lam) 0 < (c • lam) (idx1 m) + (c • lam) (Fin.last m) ↔
      lam 0 < lam (idx1 m) + lam (Fin.last m) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]; exact mul_lt_mul_iff_right₀ hc
  simp only [triMap_def, hcond]
  split_ifs
  · exact triStepZero_smul c lam
  · exact triStepOne_smul c lam

/-- `triStepZero m` maps `triConeZero m` into `triCone m`. -/
theorem triStepZero_mem_triCone {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (h : lam ∈ triConeZero m) : triStepZero m lam ∈ triCone m := by
  rw [mem_triCone_iff_succ]
  refine ⟨fun i ↦ ?_, by rw [triStepZero_last]; exact sub_pos.mpr (h.1.1 (zero_lt_idx1 m))⟩
  rw [triStepZero_castSucc]
  rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j, hj⟩ | hj
  · rw [hj, triStepZero_castSucc, ← hj]
    exact h.1.1 (lt_of_eq_of_lt hj Fin.castSucc_lt_succ)
  · rw [hj, triStepZero_last]
    have hlast : lam i.succ = lam (Fin.last m) := congrArg lam hj
    linarith [h.2]

/-- `triStepOne m` maps `triConeOne m` into `triCone m`. -/
theorem triStepOne_mem_triCone {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (h : lam ∈ triConeOne m) : triStepOne m lam ∈ triCone m := by
  rw [mem_triCone_iff_succ]
  refine ⟨fun i ↦ ?_, by rw [triStepOne_of_ne_zero (last_ne_zero m)]; exact h.1.2⟩
  rw [triStepOne_of_ne_zero (Fin.succ_ne_zero i)]
  by_cases hi : i = 0
  · subst hi; rw [Fin.castSucc_zero', triStepOne_zero, ← idx1_eq_succ_zero]; linarith [h.2]
  · have hci : i.castSucc ≠ 0 := fun heq ↦ hi (Fin.ext (by simpa using congrArg Fin.val heq))
    rw [triStepOne_of_ne_zero hci]; exact h.1.1 Fin.castSucc_lt_succ

/-- `triMap m` maps `triCone m \ triConeDiag m` into `triCone m`. -/
theorem triMap_mem_triCone {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ} (h0 : lam ∈ triCone m)
    (hd : lam ∉ triConeDiag m) : triMap m lam ∈ triCone m := by
  rcases triConeZero_union_triConeOne.symm.subset ⟨h0, hd⟩ with hz | ho
  · exact triMap_eq_triStepZero_of_mem hz ▸ triStepZero_mem_triCone hz
  · exact triMap_eq_triStepOne_of_mem ho ▸ triStepOne_mem_triCone ho

end HomogeneousMap

section Matrices

/-- The matrix $T_0 \in M_{m+1}(\mathbb{R})$ representing `triStepZero m`. -/
def triMatZero (m : ℕ) [NeZero m] : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (if j = 0 then 1 else if j = idx1 m then -1 else 0)
      (fun k ↦ if j = k.succ then 1 else 0) i

lemma triMatZero_def (m : ℕ) [NeZero m] :
    triMatZero m = Matrix.of fun i j ↦
      Fin.lastCases (if j = 0 then 1 else if j = idx1 m then -1 else 0)
        (fun k ↦ if j = k.succ then 1 else 0) i := by rfl

@[simp, grind =] lemma triMatZero_apply_last {m : ℕ} [NeZero m] (j : Fin (m + 1)) :
    triMatZero m (Fin.last m) j = if j = 0 then 1 else if j = idx1 m then -1 else 0 := by
  simp [triMatZero]

@[simp, grind =] lemma triMatZero_apply_castSucc {m : ℕ} [NeZero m] (k : Fin m)
    (j : Fin (m + 1)) : triMatZero m k.castSucc j = if j = k.succ then 1 else 0 := by
  simp [triMatZero]

/-- The inverse matrix $T_0^{-1} \in M_{m+1}(\mathbb{R})$. -/
def triMatZeroInv (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases ((if j = 0 then 1 else 0) + (if j = Fin.last m then 1 else 0))
      (fun k ↦ if j = k.castSucc then 1 else 0) i

lemma triMatZeroInv_def (m : ℕ) :
    triMatZeroInv m = Matrix.of fun i j ↦
      Fin.cases ((if j = 0 then 1 else 0) + (if j = Fin.last m then 1 else 0))
        (fun k ↦ if j = k.castSucc then 1 else 0) i := by rfl

@[simp, grind =] lemma triMatZeroInv_apply_zero {m : ℕ} (j : Fin (m + 1)) :
    triMatZeroInv m 0 j = (if j = 0 then 1 else 0) + (if j = Fin.last m then 1 else 0) := by
  simp [triMatZeroInv]

@[simp, grind =] lemma triMatZeroInv_apply_succ {m : ℕ} (k : Fin m)
    (j : Fin (m + 1)) : triMatZeroInv m k.succ j = if j = k.castSucc then 1 else 0 := by
  simp [triMatZeroInv]

/-- The matrix $T_1 \in M_{m+1}(\mathbb{R})$ representing `triStepOne m`. -/
def triMatOne (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - (if i = 0 ∧ j = Fin.last m then 1 else 0)

lemma triMatOne_def (m : ℕ) :
    triMatOne m = Matrix.of fun i j ↦
      (if i = j then 1 else 0) - (if i = 0 ∧ j = Fin.last m then 1 else 0) := by rfl

@[simp, grind =] lemma triMatOne_apply {m : ℕ} (i j : Fin (m + 1)) :
    triMatOne m i j = (if i = j then 1 else 0) - (if i = 0 ∧ j = Fin.last m then 1 else 0) := by rfl

/-- The inverse matrix $T_1^{-1} \in M_{m+1}(\mathbb{R})$. -/
def triMatOneInv (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i = 0 ∧ j = Fin.last m then 1 else 0)

lemma triMatOneInv_def (m : ℕ) :
    triMatOneInv m = Matrix.of fun i j ↦
      (if i = j then 1 else 0) + (if i = 0 ∧ j = Fin.last m then 1 else 0) := by rfl

@[simp, grind =] lemma triMatOneInv_apply {m : ℕ} (i j : Fin (m + 1)) :
    triMatOneInv m i j =
      (if i = j then 1 else 0) + (if i = 0 ∧ j = Fin.last m then 1 else 0) := by rfl

private lemma triMatOne_eq_transvection {m : ℕ} [NeZero m] :
    triMatOne m = Matrix.transvection 0 (Fin.last m) (-1 : ℝ) := by
  ext i j
  simp only [triMatOne_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j (Fin.last m) with rfl | hj
  · simp [(last_ne_zero m).symm]
  · simp [hj, hj.symm]
  · simp [hi0, hi0.symm]
  · simp [hi0, hi0.symm, hj, hj.symm]

private lemma triMatOneInv_eq_transvection {m : ℕ} [NeZero m] :
    triMatOneInv m = Matrix.transvection 0 (Fin.last m) (1 : ℝ) := by
  ext i j
  simp only [triMatOneInv_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j (Fin.last m) with rfl | hj
  · simp [(last_ne_zero m).symm]
  · simp [hj, hj.symm]
  · simp [hi0, hi0.symm]
  · simp [hi0, hi0.symm, hj, hj.symm]

private lemma triMatZero_last_eq_sub {m : ℕ} [NeZero m] (l : Fin (m + 1)) :
    triMatZero m (Fin.last m) l = (if l = 0 then 1 else 0) - (if l = idx1 m then 1 else 0) := by
  by_cases h0 : l = 0
  · subst h0; simp [(idx1_ne_zero m).symm]
  · rw [triMatZero_apply_last, ite_eq_right h0, ite_eq_right h0, zero_sub]
    by_cases h1 : l = idx1 m <;> simp [h1]

private lemma sum_ite_pair {m : ℕ} (f : Fin (m + 1) → ℝ) (i a b : Fin (m + 1)) :
    ∑ x : Fin (m + 1), (if i = a ∧ x = b then (1 : ℝ) else 0) * f x =
      if i = a then f b else 0 := by
  by_cases hi : i = a <;> simp [hi]

/-- Right-inverse identity $T_0 T_0^{-1} = I$. -/
theorem triMatZero_mul_inv {m : ℕ} [NeZero m] : triMatZero m * triMatZeroInv m = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [Fin.sum_univ_succ]
    have hs : ∀ r : Fin m, triMatZero m (Fin.last m) r.succ = if r = 0 then -1 else 0 := by
      intro r; rw [triMatZero_last_eq_sub, ite_eq_right (Fin.succ_ne_zero r), zero_sub,
        idx1_eq_succ_zero]
      simp only [Fin.succ_inj]; by_cases hr : r = 0 <;> simp [hr]
    have hsum : ∑ r : Fin m, triMatZero m (Fin.last m) r.succ * triMatZeroInv m r.succ j =
        -triMatZeroInv m (0 : Fin m).succ j := by
      rw [Finset.sum_eq_single (0 : Fin m) (fun r _ hr ↦ by simp [hs r, hr])
        (fun hk ↦ (hk (Finset.mem_univ _)).elim), hs 0, ite_eq_left rfl, neg_one_mul]
    have h0 : triMatZero m (Fin.last m) 0 = 1 := by simp
    rw [hsum, h0, one_mul, triMatZeroInv_apply_zero, triMatZeroInv_apply_succ, Fin.castSucc_zero']
    by_cases hj0 : j = 0 <;> by_cases hjm : j = Fin.last m <;> simp [hj0, hjm, eq_comm]
  · rw [Finset.sum_eq_single k.succ (fun b _ hb ↦ by simp [hb])
      (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
    simp [eq_comm]

/-- Left-inverse identity $T_0^{-1} T_0 = I$. -/
theorem triMatZeroInv_mul {m : ℕ} [NeZero m] : triMatZeroInv m * triMatZero m = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [Fin.sum_univ_castSucc]
    have h0 : ∀ r : Fin m, triMatZeroInv m 0 r.castSucc = if r = 0 then 1 else 0 := by
      intro r; rw [triMatZeroInv_apply_zero, ite_eq_right (Fin.castSucc_ne_last r), add_zero]
      by_cases hr : r = 0
      · subst hr; rw [Fin.castSucc_zero', ite_eq_left rfl, ite_eq_left rfl]
      · have hrc : r.castSucc ≠ 0 := fun h ↦ hr (Fin.ext (by simpa using congrArg Fin.val h))
        rw [ite_eq_right hrc, ite_eq_right hr]
    have hsum : ∑ r : Fin m, triMatZeroInv m 0 r.castSucc * triMatZero m r.castSucc j =
        triMatZero m 0 j := by
      rw [Finset.sum_eq_single (0 : Fin m) (fun r _ hr ↦ by simp [h0 r, hr])
        (fun hk ↦ (hk (Finset.mem_univ _)).elim), h0 0, ite_eq_left rfl, one_mul,
        Fin.castSucc_zero']
    have hl : triMatZeroInv m 0 (Fin.last m) = 1 := by
      rw [triMatZeroInv_apply_zero, ite_eq_right (last_ne_zero m), zero_add, ite_eq_left rfl]
    rw [hsum, hl, one_mul, ← Fin.castSucc_zero', triMatZero_apply_castSucc, ← idx1_eq_succ_zero,
      triMatZero_last_eq_sub]
    by_cases hj0 : j = 0 <;> by_cases hj1 : j = idx1 m <;> simp [hj0, hj1, eq_comm]
  · rw [Finset.sum_eq_single k.castSucc (fun b _ hb ↦ by simp [hb])
      (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
    simp [eq_comm]

/-- Right-inverse identity $T_1 T_1^{-1} = I$. -/
theorem triMatOne_mul_inv {m : ℕ} [NeZero m] : triMatOne m * triMatOneInv m = 1 := by
  rw [triMatOne_eq_transvection, triMatOneInv_eq_transvection,
    Matrix.transvection_mul_transvection_same 0 (Fin.last m) (last_ne_zero m).symm (-1) 1]
  simp

/-- Left-inverse identity $T_1^{-1} T_1 = I$. -/
theorem triMatOneInv_mul {m : ℕ} [NeZero m] : triMatOneInv m * triMatOne m = 1 := by
  rw [triMatOne_eq_transvection, triMatOneInv_eq_transvection,
    Matrix.transvection_mul_transvection_same 0 (Fin.last m) (last_ne_zero m).symm 1 (-1)]
  simp

/-- Action of $T_0$ on column vectors equals `triStepZero m`. -/
theorem triMatZero_mulVec {m : ℕ} [NeZero m] (lam : Fin (m + 1) → ℝ) :
    triMatZero m *ᵥ lam = triStepZero m lam := by
  ext i; rw [Matrix.mulVec_apply_eq_sum]
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp_rw [triMatZero_last_eq_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [triStepZero_last]
  · rw [Finset.sum_eq_single k.succ (fun b _ hb ↦ by simp [hb])
      (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
    simp

/-- Action of $T_1$ on column vectors equals `triStepOne m`. -/
theorem triMatOne_mulVec {m : ℕ} (lam : Fin (m + 1) → ℝ) :
    triMatOne m *ᵥ lam = triStepOne m lam := by
  ext i; rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [triMatOne_apply, sub_mul, Finset.sum_sub_distrib]
  rw [sum_ite_pair]
  have hs1 : ∑ x : Fin (m + 1), (if i = x then (1 : ℝ) else 0) * lam x = lam i := by simp
  rw [hs1, triStepOne_apply]
  by_cases hi : i = 0 <;> simp [hi]

/-- Action of $T_0^{-1}$ on `triCone m` lands in `triConeZero m`. -/
theorem triMatZeroInv_mulVec_mem_triConeZero {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (h : lam ∈ triCone m) : triMatZeroInv m *ᵥ lam ∈ triConeZero m := by
  have hc0 : (triMatZeroInv m *ᵥ lam) 0 = lam 0 + lam (Fin.last m) := by
    rw [Matrix.mulVec_apply_eq_sum]
    simp_rw [triMatZeroInv_apply_zero, add_mul, Finset.sum_add_distrib]; simp
  have hcS : ∀ k : Fin m, (triMatZeroInv m *ᵥ lam) k.succ = lam k.castSucc := fun k ↦ by
    rw [Matrix.mulVec_apply_eq_sum]; simp
  rw [mem_triConeZero_iff, mem_triCone_iff_succ]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · rw [hcS i]
    by_cases hi : i = 0
    · subst hi; rw [Fin.castSucc_zero', hc0]; exact lt_add_of_pos_right _ h.2
    · have hval : 0 < i.val := Nat.pos_of_ne_zero (fun hv ↦ hi (Fin.ext hv))
      let k : Fin m := ⟨i.val - 1, by omega⟩
      have hcast : i.castSucc = k.succ := Fin.ext (by simp [k]; omega)
      rw [hcast, hcS k]; exact h.1 (Fin.lt_def.mpr (by dsimp [k]; omega))
  · let p : Fin m := (Fin.last m).pred (last_ne_zero m)
    have hp : Fin.last m = p.succ := (Fin.succ_pred _ (last_ne_zero m)).symm
    rw [hp, hcS p]; exact triCone_pos h p.castSucc
  · let p : Fin m := (Fin.last m).pred (last_ne_zero m)
    have hp : Fin.last m = p.succ := (Fin.succ_pred _ (last_ne_zero m)).symm
    conv_lhs => rw [hc0]
    rw [idx1_eq_succ_zero, hcS 0, hp, hcS p, Fin.castSucc_zero']
    have hlt : lam p.succ < lam p.castSucc := hp ▸ h.1 (Fin.castSucc_lt_last p)
    linarith

/-- Action of $T_1^{-1}$ on `triCone m` lands in `triConeOne m`. -/
theorem triMatOneInv_mulVec_mem_triConeOne {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (h : lam ∈ triCone m) : triMatOneInv m *ᵥ lam ∈ triConeOne m := by
  have hcoord : ∀ i : Fin (m + 1), (triMatOneInv m *ᵥ lam) i =
      if i = 0 then lam 0 + lam (Fin.last m) else lam i := fun i ↦ by
    rw [Matrix.mulVec_apply_eq_sum]
    simp_rw [triMatOneInv_apply, add_mul, Finset.sum_add_distrib]
    rw [sum_ite_pair]
    have hs1 : ∑ x : Fin (m + 1), (if i = x then (1 : ℝ) else 0) * lam x = lam i := by simp
    rw [hs1]; by_cases hi : i = 0 <;> simp [hi]
  rw [mem_triConeOne_iff, mem_triCone_iff_succ]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · rw [hcoord i.succ, ite_eq_right (Fin.succ_ne_zero i), hcoord i.castSucc]
    by_cases hi : i = 0
    · subst hi; rw [Fin.castSucc_zero', ite_eq_left rfl]
      exact (h.1 Fin.castSucc_lt_succ).trans (lt_add_of_pos_right _ h.2)
    · have hci : i.castSucc ≠ 0 := fun heq ↦ hi (Fin.ext (by simpa using congrArg Fin.val heq))
      rw [ite_eq_right hci]; exact h.1 Fin.castSucc_lt_succ
  · rw [hcoord (Fin.last m), ite_eq_right (last_ne_zero m)]; exact h.2
  · rw [hcoord (idx1 m), ite_eq_right (idx1_ne_zero m), hcoord (Fin.last m),
      ite_eq_right (last_ne_zero m), hcoord 0, ite_eq_left rfl]
    linarith [h.1 (zero_lt_idx1 m)]

/-- Every entry of `triMatZeroInv m` is nonnegative. -/
theorem triMatZeroInv_nonneg {m : ℕ} (i j : Fin (m + 1)) :
    0 ≤ triMatZeroInv m i j := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [triMatZeroInv_apply_zero]; positivity
  · rw [triMatZeroInv_apply_succ]; split_ifs <;> norm_num

/-- Every entry of `triMatOneInv m` is nonnegative. -/
theorem triMatOneInv_nonneg {m : ℕ} (i j : Fin (m + 1)) :
    0 ≤ triMatOneInv m i j := by
  rw [triMatOneInv_apply]; positivity

/-- Determinant of $T_0$: $\det(T_0) = (-1)^m$. -/
theorem det_triMatZero {m : ℕ} [NeZero m] : (triMatZero m).det = (-1 : ℝ) ^ m := by
  let M := triMatZero m
  have hupd : M.updateRow (Fin.last m) (M (Fin.last m) + M 0) =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix (finRotate (m + 1)) id := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · rw [Matrix.updateRow_self, Pi.add_apply, finRotate_last, eq_comm]
      dsimp [M]; rw [← Fin.castSucc_zero', triMatZero_apply_castSucc, ← idx1_eq_succ_zero,
        triMatZero_last_eq_sub]
      by_cases hj0 : j = 0 <;> by_cases hj1 : j = idx1 m <;> simp [hj0, hj1, eq_comm]
    · rw [Matrix.updateRow_ne (Fin.castSucc_ne_last k)]
      have hrot : finRotate (m + 1) k.castSucc = k.succ := by simp
      rw [hrot]; dsimp [M]; rw [triMatZero_apply_castSucc]; simp [eq_comm]
  calc
    (triMatZero m).det
      = (M.updateRow (Fin.last m) (M (Fin.last m) + M 0)).det :=
        (Matrix.det_updateRow_add_self M (last_ne_zero m)).symm
    _ = ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix (finRotate (m + 1)) id).det :=
        congrArg Matrix.det hupd
    _ = (Equiv.Perm.sign (finRotate (m + 1)) : ℝ) *
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det :=
        Matrix.det_permute (finRotate (m + 1)) 1
    _ = (-1 : ℝ) ^ m := by simp [sign_finRotate]

/-- Determinant of $T_0^{-1}$: $\det(T_0^{-1}) = (-1)^m$. -/
theorem det_triMatZeroInv {m : ℕ} [NeZero m] : (triMatZeroInv m).det = (-1 : ℝ) ^ m := by
  have hmul : (triMatZero m).det * (triMatZeroInv m).det = 1 := by
    rw [← Matrix.det_mul, triMatZero_mul_inv, Matrix.det_one]
  rw [det_triMatZero] at hmul
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num)) (hmul.trans hsq.symm)

/-- Determinant of $T_1$: $\det(T_1) = 1$. -/
theorem det_triMatOne {m : ℕ} [NeZero m] : (triMatOne m).det = 1 := by
  rw [triMatOne_eq_transvection]
  exact Matrix.det_transvection_of_ne 0 (Fin.last m) (last_ne_zero m).symm (-1 : ℝ)

/-- Determinant of $T_1^{-1}$: $\det(T_1^{-1}) = 1$. -/
theorem det_triMatOneInv {m : ℕ} [NeZero m] : (triMatOneInv m).det = 1 := by
  rw [triMatOneInv_eq_transvection]
  exact Matrix.det_transvection_of_ne 0 (Fin.last m) (last_ne_zero m).symm (1 : ℝ)

end Matrices

section Cylinders

/-- The full-orbit domain $\mathrm{Dom}(T) = \{ \lambda \in \triangle(m) : \forall n \in
\mathbb{N},\; T^n(\lambda) \notin \triangle_D(m) \}$. -/
@[expose]
def triDomain (m : ℕ) [NeZero m] : Set (Fin (m + 1) → ℝ) :=
  {lam ∈ triCone m | ∀ n : ℕ, (triMap m)^[n] lam ∉ triConeDiag m}

lemma triDomain_def (m : ℕ) [NeZero m] :
    triDomain m = {lam ∈ triCone m | ∀ n : ℕ, (triMap m)^[n] lam ∉ triConeDiag m} := by rfl

@[simp, grind =] lemma mem_triDomain_iff {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ} :
    lam ∈ triDomain m ↔ lam ∈ triCone m ∧ ∀ n : ℕ, (triMap m)^[n] lam ∉ triConeDiag m := by rfl

/-- Points in `triDomain m` remain in `triDomain m` under `triMap m`. -/
theorem triMap_mem_triDomain {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ} (h : lam ∈ triDomain m) :
    triMap m lam ∈ triDomain m := by
  refine ⟨triMap_mem_triCone h.1 (h.2 0), fun n ↦ ?_⟩
  rw [← Function.iterate_succ_apply (triMap m) n lam]; exact h.2 (n + 1)

/-- All forward iterates under `triMap m` of a point in `triDomain m` remain in `triDomain m`. -/
theorem iterate_triMap_mem_triDomain {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (h : lam ∈ triDomain m) (n : ℕ) : (triMap m)^[n] lam ∈ triDomain m := by
  induction n with
  | zero => exact h
  | succ _ ih => rw [Function.iterate_succ_apply']; exact triMap_mem_triDomain ih

/-- The slow triangle sequence $(i_0, i_1, i_2, \ldots) \in \{0, 1\}^{\mathbb{N}}$. -/
noncomputable def slowTriSeq (m : ℕ) [NeZero m] (lam : Fin (m + 1) → ℝ) (n : ℕ) : Fin 2 :=
  if ((triMap m)^[n] lam) 0 < ((triMap m)^[n] lam) (idx1 m) + ((triMap m)^[n] lam) (Fin.last m)
  then 0 else 1

lemma slowTriSeq_def (m : ℕ) [NeZero m] (lam : Fin (m + 1) → ℝ) (n : ℕ) :
    slowTriSeq m lam n =
      if ((triMap m)^[n] lam) 0 <
          ((triMap m)^[n] lam) (idx1 m) + ((triMap m)^[n] lam) (Fin.last m)
      then 0 else 1 := by rfl

@[simp, grind =] lemma slowTriSeq_apply {m : ℕ} [NeZero m] (lam : Fin (m + 1) → ℝ) (n : ℕ) :
    slowTriSeq m lam n =
      if ((triMap m)^[n] lam) 0 <
          ((triMap m)^[n] lam) (idx1 m) + ((triMap m)^[n] lam) (Fin.last m)
      then 0 else 1 := by rfl

lemma slowTriSeq_eq_zero_iff {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ} (h : lam ∈ triDomain m)
    (n : ℕ) : slowTriSeq m lam n = 0 ↔ (triMap m)^[n] lam ∈ triConeZero m := by
  classical
  have hdom := iterate_triMap_mem_triDomain h n
  simp only [slowTriSeq_apply, mem_triConeZero_iff, hdom.1, true_and]
  split_ifs with hlt <;> simp [hlt]

lemma slowTriSeq_eq_one_iff {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ} (h : lam ∈ triDomain m)
    (n : ℕ) : slowTriSeq m lam n = 1 ↔ (triMap m)^[n] lam ∈ triConeOne m := by
  classical
  have hdom := iterate_triMap_mem_triDomain h n
  simp only [slowTriSeq_apply, mem_triConeOne_iff, hdom.1, true_and]
  split_ifs with hlt
  · simp only [zero_ne_one, false_iff, not_lt]; exact hlt.le
  · simp only [true_iff]
    exact lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ h.2 n ⟨hdom.1, heq.symm⟩

lemma slowTriSeq_triMap {m : ℕ} [NeZero m] (lam : Fin (m + 1) → ℝ) (n : ℕ) :
    slowTriSeq m (triMap m lam) n = slowTriSeq m lam (n + 1) := by
  simp only [slowTriSeq_apply, ← Function.iterate_succ_apply (triMap m) n lam, Nat.succ_eq_add_one]
  rfl

/-- The cylinder set $\triangle_{w_0, \ldots, w_n} = \{ \lambda \in \mathrm{Dom}(T) :
T^k(\lambda) \in \triangle_{w_k} \text{ for } 0 \le k \le n \}$. -/
@[expose]
def triCylinder (m : ℕ) [NeZero m] (n : ℕ) (w : Fin (n + 1) → Fin 2) : Set (Fin (m + 1) → ℝ) :=
  {lam ∈ triDomain m | ∀ k : Fin (n + 1),
    (triMap m)^[k.val] lam ∈ if w k = 0 then triConeZero m else triConeOne m}

lemma triCylinder_def (m : ℕ) [NeZero m] (n : ℕ) (w : Fin (n + 1) → Fin 2) :
    triCylinder m n w = {lam ∈ triDomain m | ∀ k : Fin (n + 1),
      (triMap m)^[k.val] lam ∈ if w k = 0 then triConeZero m else triConeOne m} := by rfl

@[simp, grind =]
lemma mem_triCylinder_iff {m : ℕ} [NeZero m] {n : ℕ} {w : Fin (n + 1) → Fin 2}
    {lam : Fin (m + 1) → ℝ} :
    lam ∈ triCylinder m n w ↔
      lam ∈ triDomain m ∧
        ∀ k : Fin (n + 1),
          (triMap m)^[k.val] lam ∈ if w k = 0 then triConeZero m else triConeOne m := by rfl

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  by_cases hb : b = 0
  · exact Or.inl hb
  · right; ext; have := b.isLt; omega

lemma mem_triCylinder_iff_slowTriSeq {m : ℕ} [NeZero m] {n : ℕ} {w : Fin (n + 1) → Fin 2}
    {lam : Fin (m + 1) → ℝ} :
    lam ∈ triCylinder m n w ↔
      lam ∈ triDomain m ∧ ∀ k : Fin (n + 1), slowTriSeq m lam k.val = w k := by
  refine ⟨fun ⟨hdom, hk⟩ ↦ ⟨hdom, fun k ↦ ?_⟩, fun ⟨hdom, hk⟩ ↦ ⟨hdom, fun k ↦ ?_⟩⟩
  · have hstep := hk k
    rcases fin_two_cases (w k) with hw | hw
    · rw [hw, ite_eq_left rfl] at hstep
      exact ((slowTriSeq_eq_zero_iff hdom k.val).mpr hstep).trans hw.symm
    · rw [hw, ite_eq_right one_ne_zero] at hstep
      exact ((slowTriSeq_eq_one_iff hdom k.val).mpr hstep).trans hw.symm
  · have hstep := hk k
    rcases fin_two_cases (w k) with hw | hw
    · rw [hw, ite_eq_left rfl]; exact (slowTriSeq_eq_zero_iff hdom k.val).mp (hstep.trans hw)
    · rw [hw, ite_eq_right one_ne_zero]
      exact (slowTriSeq_eq_one_iff hdom k.val).mp (hstep.trans hw)

private lemma exists_preimage_triMap_branch {m : ℕ} [NeZero m] {lam' : Fin (m + 1) → ℝ}
    (h' : lam' ∈ triDomain m) (b : Fin 2) :
    ∃ lam ∈ triDomain m,
      lam ∈ (if b = 0 then triConeZero m else triConeOne m) ∧ triMap m lam = lam' := by
  rcases fin_two_cases b with rfl | rfl
  · have hzero := triMatZeroInv_mulVec_mem_triConeZero h'.1
    have hmap : triMap m (triMatZeroInv m *ᵥ lam') = lam' := by
      rw [triMap_eq_triStepZero_of_mem hzero, ← triMatZero_mulVec, Matrix.mulVec_mulVec,
        triMatZero_mul_inv, Matrix.one_mulVec]
    refine ⟨triMatZeroInv m *ᵥ lam', ⟨hzero.1, fun k ↦ ?_⟩, by simpa using hzero, hmap⟩
    cases k with
    | zero => exact Set.disjoint_left.mp triConeZero_disjoint_triConeDiag hzero
    | succ k => rw [Function.iterate_succ_apply, hmap]; exact h'.2 k
  · have hone := triMatOneInv_mulVec_mem_triConeOne h'.1
    have hmap : triMap m (triMatOneInv m *ᵥ lam') = lam' := by
      rw [triMap_eq_triStepOne_of_mem hone, ← triMatOne_mulVec, Matrix.mulVec_mulVec,
        triMatOne_mul_inv, Matrix.one_mulVec]
    refine ⟨triMatOneInv m *ᵥ lam', ⟨hone.1, fun k ↦ ?_⟩, by simpa using hone, hmap⟩
    cases k with
    | zero => exact Set.disjoint_left.mp triConeOne_disjoint_triConeDiag hone
    | succ k => rw [Function.iterate_succ_apply, hmap]; exact h'.2 k

/-- Shift property of cylinders:
$T(\triangle_{i_0, i_1, \ldots, i_{n+1}}) = \triangle_{i_1, \ldots, i_{n+1}}$. -/
theorem image_triMap_triCylinder {m : ℕ} [NeZero m] (n : ℕ) (w : Fin (n + 2) → Fin 2) :
    triMap m '' triCylinder m (n + 1) w = triCylinder m n (fun k ↦ w k.succ) := by
  ext lam'
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, ⟨hdom, hk⟩, rfl⟩
    refine ⟨triMap_mem_triDomain hdom, fun k ↦ ?_⟩
    rw [← Function.iterate_succ_apply (triMap m) k.val lam]; exact hk k.succ
  · rintro ⟨hdom', hk'⟩
    obtain ⟨lam, hdom, h0, hmap⟩ := exists_preimage_triMap_branch hdom' (w 0)
    refine ⟨lam, ⟨hdom, fun k ↦ ?_⟩, hmap⟩
    induction k using Fin.induction with
    | zero => simpa using h0
    | succ k _ => rw [Fin.val_succ, Function.iterate_succ_apply, hmap]; exact hk' k

/-- Length-$1$ shift property of cylinders: $T(\triangle_{i_0}) = \mathrm{Dom}(T)$. -/
theorem image_triMap_triCylinder_zero {m : ℕ} [NeZero m] (w : Fin 1 → Fin 2) :
    triMap m '' triCylinder m 0 w = triDomain m := by
  ext lam'
  refine ⟨fun ⟨_, ⟨hdom, _⟩, h⟩ ↦ h ▸ triMap_mem_triDomain hdom, fun hdom' ↦ ?_⟩
  obtain ⟨lam, hdom, h0, hmap⟩ := exists_preimage_triMap_branch hdom' (w 0)
  exact ⟨lam, ⟨hdom, fun k ↦ by rw [Fin.eq_zero k]; simpa using h0⟩, hmap⟩

/-- Non-vacuity: `triDomain m` is nonempty for every $m \ge 1$. -/
theorem nonempty_triDomain {m : ℕ} [NeZero m] : (triDomain m).Nonempty := by
  let f : ℝ → ℝ := fun x ↦ x ^ (m + 1) - x ^ m - 1
  have hcont : ContinuousOn f (Set.Icc 1 2) := by fun_prop
  have hf1 : f 1 ≤ 0 := by simp [f]
  have hf2 : 0 ≤ f 2 := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (NeZero.one_le : 1 ≤ m)
    have h2 : (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m = (2 : ℝ) ^ m := by rw [pow_succ]; ring
    dsimp [f]; linarith
  obtain ⟨α, ⟨hα1, _⟩, hα0⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨hf1, hf2⟩
  have hα_ne1 : α ≠ 1 := fun heq ↦ by have : f 1 = 0 := heq ▸ hα0; simp [f] at this
  have hα_gt1 : 1 < α := lt_of_le_of_ne hα1 hα_ne1.symm
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  have hα_eq : α ^ (m + 1) - α ^ m = 1 := sub_eq_zero.mp hα0
  have hpow_mul : α * α ^ (m - 1) = α ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel (NeZero.one_le : 1 ≤ m), pow_succ']
  let lam : Fin (m + 1) → ℝ := fun i ↦ α ^ (m - i.val)
  have hcone : lam ∈ triConeZero m := by
    rw [mem_triConeZero_iff, mem_triCone_iff_succ]
    refine ⟨⟨fun i ↦ pow_lt_pow_right₀ hα_gt1 (by simp; omega), by simp [lam]⟩, ?_⟩
    dsimp [lam]; simp only [Nat.sub_self, pow_zero, val_idx1]
    have hpow_succ : α * α ^ m = α ^ (m + 1) := (pow_succ' α m).symm
    nlinarith
  have hstep : triStepZero m lam = α⁻¹ • lam := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [triStepZero_last, Pi.smul_apply, smul_eq_mul]
      dsimp [lam]; simp only [Nat.sub_self, pow_zero, mul_one]
      have hmul : α * (α ^ m - α ^ (m - 1)) = 1 := by
        rw [mul_sub, hpow_mul, ← pow_succ']; exact hα_eq
      exact eq_inv_of_mul_eq_one_right hmul
    · rw [triStepZero_castSucc, Pi.smul_apply, smul_eq_mul]
      have hsplit : m - j.val = m - (j.val + 1) + 1 := by omega
      dsimp [lam]
      conv_rhs => rw [hsplit, pow_succ', ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
  have horb : ∀ n : ℕ, (triMap m)^[n] lam = (α⁻¹ ^ n) • lam := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        have hposn : 0 < α⁻¹ ^ n := pow_pos (inv_pos.mpr hα_pos) n
        rw [Function.iterate_succ_apply', ih, triMap_smul hposn,
          triMap_eq_triStepZero_of_mem hcone, hstep, smul_smul, pow_succ]
  refine ⟨lam, hcone.1, fun n ↦ ?_⟩
  rw [horb n]
  have hposn : 0 < α⁻¹ ^ n := pow_pos (inv_pos.mpr hα_pos) n
  exact Set.disjoint_left.mp triConeZero_disjoint_triConeDiag ⟨smul_mem_triCone hposn hcone.1, by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]; exact mul_lt_mul_of_pos_left hcone.2 hposn⟩

/-- Non-vacuity: every finite cylinder `triCylinder m n w` is nonempty. -/
theorem nonempty_triCylinder {m : ℕ} [NeZero m] (n : ℕ) (w : Fin (n + 1) → Fin 2) :
    (triCylinder m n w).Nonempty := by
  induction n with
  | zero =>
      obtain ⟨y, hy⟩ := nonempty_triDomain (m := m)
      rw [← image_triMap_triCylinder_zero (m := m) w] at hy
      obtain ⟨x, hx, _⟩ := hy; exact ⟨x, hx⟩
  | succ n ih =>
      obtain ⟨y, hy⟩ := ih (fun k ↦ w k.succ)
      rw [← image_triMap_triCylinder (m := m) n w] at hy
      obtain ⟨x, hx, _⟩ := hy; exact ⟨x, hx⟩

end Cylinders

section PartitionSpace

/-- The real partition space $\mathcal{P}_m(N)$ of pairs $(\overline{\lambda}, \overline{k})$
with $\overline{\lambda} \in \triangle(m)$, $k_i > 0$, and $\sum_{i=0}^m \lambda_i k_i = N$. -/
@[expose]
def partSpace (m : ℕ) (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p | p.1 ∈ triCone m ∧ (∀ i, 0 < p.2 i) ∧ ∑ i, p.1 i * p.2 i = N}

lemma partSpace_def (m : ℕ) (N : ℝ) :
    partSpace m N = {p | p.1 ∈ triCone m ∧ (∀ i, 0 < p.2 i) ∧ ∑ i, p.1 i * p.2 i = N} := by rfl

@[simp, grind =] lemma mem_partSpace_iff {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ partSpace m N ↔ p.1 ∈ triCone m ∧ (∀ i, 0 < p.2 i) ∧ ∑ i, p.1 i * p.2 i = N := by rfl

/-- Any inhabited `partSpace m N` forces $0 < N$. -/
theorem pos_of_mem_partSpace {m : ℕ} {N : ℝ} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hp : p ∈ partSpace m N) : 0 < N := by
  rw [← hp.2.2]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (triCone_pos hp.1 i) (hp.2.1 i)) Finset.univ_nonempty

private lemma partSpace_witness_of_triCone {m : ℕ} {N : ℝ} (hN : 0 < N)
    {lam : Fin (m + 1) → ℝ} (hlam : lam ∈ triCone m) :
    ∃ k : Fin (m + 1) → ℝ, (lam, k) ∈ partSpace m N := by
  let S : ℝ := ∑ i, lam i
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ triCone_pos hlam i) Finset.univ_nonempty
  refine ⟨fun _ ↦ N / S, hlam, fun _ ↦ div_pos hN hS, ?_⟩
  simp_rw [← Finset.sum_mul]
  exact mul_div_cancel₀ N hS.ne'

/-- `partSpace m N` is nonempty whenever $0 < N$. -/
theorem nonempty_partSpace (m : ℕ) {N : ℝ} (hN : 0 < N) : (partSpace m N).Nonempty := by
  let lam : Fin (m + 1) → ℝ := fun i ↦ (m + 1 : ℝ) - i.val
  have hlam : lam ∈ triCone m := by
    rw [mem_triCone_iff_succ]
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp [lam]; simp only [Nat.cast_add, Nat.cast_one]; linarith
    · dsimp [lam]; linarith
  obtain ⟨k, hk⟩ := partSpace_witness_of_triCone hN hlam
  exact ⟨(lam, k), hk⟩

end PartitionSpace

section ExtendedMap

/-- The extended zero-branch domain $\tilde{\triangle}_0(N) \subset \mathcal{P}_m(N)$. -/
@[expose]
def extTriZero (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N | p.1 ∈ triConeZero m}
lemma extTriZero_def (m : ℕ) [NeZero m] (N : ℝ) :
    extTriZero m N = {p ∈ partSpace m N | p.1 ∈ triConeZero m} := by rfl
@[simp, grind =] lemma mem_extTriZero_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extTriZero m N ↔ p ∈ partSpace m N ∧ p.1 ∈ triConeZero m := by rfl

/-- The extended one-branch domain $\tilde{\triangle}_1(N) \subset \mathcal{P}_m(N)$. -/
@[expose]
def extTriOne (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N | p.1 ∈ triConeOne m}
lemma extTriOne_def (m : ℕ) [NeZero m] (N : ℝ) :
    extTriOne m N = {p ∈ partSpace m N | p.1 ∈ triConeOne m} := by rfl
@[simp, grind =] lemma mem_extTriOne_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extTriOne m N ↔ p ∈ partSpace m N ∧ p.1 ∈ triConeOne m := by rfl

/-- The extended diagonal boundary $\tilde{\triangle}_D(N) \subset \mathcal{P}_m(N)$. -/
@[expose]
def extTriDiag (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N | p.1 ∈ triConeDiag m}
lemma extTriDiag_def (m : ℕ) [NeZero m] (N : ℝ) :
    extTriDiag m N = {p ∈ partSpace m N | p.1 ∈ triConeDiag m} := by rfl
@[simp, grind =] lemma mem_extTriDiag_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extTriDiag m N ↔ p ∈ partSpace m N ∧ p.1 ∈ triConeDiag m := by rfl

/-- The extended zero-branch codomain $\tilde{\nabla}_0(N) = \{(\lambda, k) \in \mathcal{P}_m(N) :
k_m < k_0\}$. -/
@[expose]
def extNablaZero (m : ℕ) (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N | p.2 (Fin.last m) < p.2 0}
lemma extNablaZero_def (m : ℕ) (N : ℝ) :
    extNablaZero m N = {p ∈ partSpace m N | p.2 (Fin.last m) < p.2 0} := by rfl
@[simp, grind =] lemma mem_extNablaZero_iff {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extNablaZero m N ↔ p ∈ partSpace m N ∧ p.2 (Fin.last m) < p.2 0 := by rfl

/-- The extended one-branch codomain $\tilde{\nabla}_1(N) = \{(\lambda, k) \in \mathcal{P}_m(N) :
k_0 < k_m\}$. -/
@[expose]
def extNablaOne (m : ℕ) (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N | p.2 0 < p.2 (Fin.last m)}
lemma extNablaOne_def (m : ℕ) (N : ℝ) :
    extNablaOne m N = {p ∈ partSpace m N | p.2 0 < p.2 (Fin.last m)} := by rfl
@[simp, grind =] lemma mem_extNablaOne_iff {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extNablaOne m N ↔ p ∈ partSpace m N ∧ p.2 0 < p.2 (Fin.last m) := by rfl

/-- The extended codomain diagonal $\tilde{\nabla}_D(N) = \{(\lambda, k) \in \mathcal{P}_m(N) :
k_0 = k_m\}$. -/
@[expose]
def extNablaDiag (m : ℕ) (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N | p.2 0 = p.2 (Fin.last m)}
lemma extNablaDiag_def (m : ℕ) (N : ℝ) :
    extNablaDiag m N = {p ∈ partSpace m N | p.2 0 = p.2 (Fin.last m)} := by rfl
@[simp, grind =] lemma mem_extNablaDiag_iff {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extNablaDiag m N ↔ p ∈ partSpace m N ∧ p.2 0 = p.2 (Fin.last m) := by rfl

/-- The extended subdomains `extTriZero m N` and `extTriOne m N` are disjoint. -/
theorem extTriZero_disjoint_extTriOne {m : ℕ} [NeZero m] (N : ℝ) :
    Disjoint (extTriZero m N) (extTriOne m N) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ Set.disjoint_left.mp triConeZero_disjoint_triConeOne h0.2 h1.2

/-- The extended codomains `extNablaZero m N` and `extNablaOne m N` are disjoint. -/
theorem extNablaZero_disjoint_extNablaOne {m : ℕ} (N : ℝ) :
    Disjoint (extNablaZero m N) (extNablaOne m N) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ lt_asymm h0.2 h1.2

/-- The sets `extTriZero m N`, `extTriOne m N`, and `extTriDiag m N` partition `partSpace m N`. -/
theorem extTriZero_union_extTriOne_union_extTriDiag {m : ℕ} [NeZero m] (N : ℝ) :
    extTriZero m N ∪ extTriOne m N ∪ extTriDiag m N = partSpace m N := by
  ext p; simp only [Set.mem_union, mem_extTriZero_iff, mem_extTriOne_iff, mem_extTriDiag_iff]
  refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hp ↦ ?_⟩
  have h := hp.1; rw [← triConeZero_union_triConeOne_union_triConeDiag (m := m)] at h
  rcases h with (hz | ho) | hd
  · exact Or.inl (Or.inl ⟨hp, hz⟩)
  · exact Or.inl (Or.inr ⟨hp, ho⟩)
  · exact Or.inr ⟨hp, hd⟩

/-- The sets `extNablaZero m N`, `extNablaOne m N`, and `extNablaDiag m N` partition
`partSpace m N`. -/
theorem extNablaZero_union_extNablaOne_union_extNablaDiag {m : ℕ} (N : ℝ) :
    extNablaZero m N ∪ extNablaOne m N ∪ extNablaDiag m N = partSpace m N := by
  ext p; simp only [Set.mem_union, mem_extNablaZero_iff, mem_extNablaOne_iff, mem_extNablaDiag_iff]
  refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hp ↦ ?_⟩
  rcases lt_trichotomy (p.2 (Fin.last m)) (p.2 0) with h0 | hd | h1
  · exact Or.inl (Or.inl ⟨hp, h0⟩)
  · exact Or.inr ⟨hp, hd.symm⟩
  · exact Or.inl (Or.inr ⟨hp, h1⟩)

/-- The extended zero branch $\tilde{T}_0(\lambda, k) = (T_0(\lambda), (k_0 + k_1, k_2, \ldots,
k_m, k_0))$. -/
@[expose]
def extTriStepZero (m : ℕ) [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (triStepZero m p.1, Fin.lastCases (p.2 0) (fun j ↦ if j = 0 then p.2 0 + p.2 (idx1 m)
    else p.2 j.succ))
lemma extTriStepZero_def (m : ℕ) [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepZero m p =
      (triStepZero m p.1,
        Fin.lastCases (p.2 0) (fun j ↦ if j = 0 then p.2 0 + p.2 (idx1 m) else p.2 j.succ)) :=
  by rfl
@[simp, grind =] lemma extTriStepZero_fst {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (extTriStepZero m p).1 = triStepZero m p.1 := by rfl
@[simp, grind =] lemma extTriStepZero_snd_last {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (extTriStepZero m p).2 (Fin.last m) = p.2 0 := by simp [extTriStepZero]
@[simp, grind =] lemma extTriStepZero_snd_castSucc {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (j : Fin m) :
    (extTriStepZero m p).2 j.castSucc =
      if j = 0 then p.2 0 + p.2 (idx1 m) else p.2 j.succ := by simp [extTriStepZero]
lemma extTriStepZero_snd_zero {m : ℕ} [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (extTriStepZero m p).2 0 = p.2 0 + p.2 (idx1 m) := by
  rw [← Fin.castSucc_zero', extTriStepZero_snd_castSucc]; simp

/-- The extended one branch $\tilde{T}_1(\lambda, k) = (T_1(\lambda), (k_0, \ldots, k_{m-1},
k_0 + k_m))$. -/
@[expose]
def extTriStepOne (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (triStepOne m p.1, fun i ↦ if i = Fin.last m then p.2 0 + p.2 (Fin.last m) else p.2 i)
lemma extTriStepOne_def (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepOne m p =
      (triStepOne m p.1, fun i ↦ if i = Fin.last m then p.2 0 + p.2 (Fin.last m) else p.2 i) :=
  by rfl
@[simp, grind =] lemma extTriStepOne_fst {m : ℕ}
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (extTriStepOne m p).1 = triStepOne m p.1 := by rfl
@[simp, grind =] lemma extTriStepOne_snd_apply {m : ℕ}
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (i : Fin (m + 1)) :
    (extTriStepOne m p).2 i =
      if i = Fin.last m then p.2 0 + p.2 (Fin.last m) else p.2 i := by rfl

/-- The homogeneous extended triangle map $\tilde{T}$ on $\mathbb{R}^{m+1} \times
\mathbb{R}^{m+1}$, branching between `extTriStepZero` and `extTriStepOne`. -/
noncomputable def extTriMap (m : ℕ) [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  if p.1 0 < p.1 (idx1 m) + p.1 (Fin.last m) then extTriStepZero m p else extTriStepOne m p
lemma extTriMap_def (m : ℕ) [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriMap m p =
      if p.1 0 < p.1 (idx1 m) + p.1 (Fin.last m) then extTriStepZero m p
      else extTriStepOne m p := by rfl
lemma extTriMap_eq_extTriStepZero {m : ℕ} [NeZero m]
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (h : p.1 0 < p.1 (idx1 m) + p.1 (Fin.last m)) : extTriMap m p = extTriStepZero m p := by
  simp [extTriMap_def, h]
lemma extTriMap_eq_extTriStepZero_of_mem {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (h : p ∈ extTriZero m N) :
    extTriMap m p = extTriStepZero m p := extTriMap_eq_extTriStepZero h.2.2
lemma extTriMap_eq_extTriStepOne {m : ℕ} [NeZero m]
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (h : p.1 (idx1 m) + p.1 (Fin.last m) ≤ p.1 0) : extTriMap m p = extTriStepOne m p := by
  simp [extTriMap_def, not_lt.mpr h]
lemma extTriMap_eq_extTriStepOne_of_mem {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (h : p ∈ extTriOne m N) :
    extTriMap m p = extTriStepOne m p := extTriMap_eq_extTriStepOne h.2.2.le

/-- First-coordinate projection intertwines `extTriMap m` with `triMap m`. -/
@[simp, grind =] theorem fst_extTriMap {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (extTriMap m p).1 = triMap m p.1 := by
  classical
  simp only [extTriMap_def, triMap_def]; split_ifs <;> rfl

/-- First-coordinate projection intertwines iterates of `extTriMap m` with iterates of
`triMap m`. -/
@[simp, grind =] theorem fst_iterate_extTriMap {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (n : ℕ) :
    ((extTriMap m)^[n] p).1 = (triMap m)^[n] p.1 := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fst_extTriMap, ih]

/-- The inverse zero branch $\tilde{T}_0^{-1}(\lambda, k) = ((\lambda_0 + \lambda_m, \lambda_0,
\ldots, \lambda_{m-1}), (k_m, k_0 - k_m, k_1, \ldots, k_{m-1}))$. -/
def extTriStepZeroInv (m : ℕ) [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (Fin.cases (p.1 0 + p.1 (Fin.last m)) (fun j ↦ p.1 j.castSucc),
    Fin.cases (p.2 (Fin.last m)) (fun j ↦ if j = 0 then p.2 0 - p.2 (Fin.last m)
      else p.2 j.castSucc))
lemma extTriStepZeroInv_def (m : ℕ) [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepZeroInv m p =
      (Fin.cases (p.1 0 + p.1 (Fin.last m)) (fun j ↦ p.1 j.castSucc),
        Fin.cases (p.2 (Fin.last m))
          (fun j ↦ if j = 0 then p.2 0 - p.2 (Fin.last m) else p.2 j.castSucc)) := by rfl
@[simp, grind =] lemma extTriStepZeroInv_fst_zero {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (extTriStepZeroInv m p).1 0 = p.1 0 + p.1 (Fin.last m) := by simp [extTriStepZeroInv]
@[simp, grind =] lemma extTriStepZeroInv_fst_succ {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (j : Fin m) :
    (extTriStepZeroInv m p).1 j.succ = p.1 j.castSucc := by
  simp [extTriStepZeroInv]
@[simp, grind =] lemma extTriStepZeroInv_snd_zero {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (extTriStepZeroInv m p).2 0 = p.2 (Fin.last m) := by simp [extTriStepZeroInv]
@[simp, grind =] lemma extTriStepZeroInv_snd_succ {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (j : Fin m) :
    (extTriStepZeroInv m p).2 j.succ =
      if j = 0 then p.2 0 - p.2 (Fin.last m) else p.2 j.castSucc := by simp [extTriStepZeroInv]

/-- The inverse one branch $\tilde{T}_1^{-1}(\lambda, k) = ((\lambda_0 + \lambda_m, \lambda_1,
\ldots, \lambda_m), (k_0, \ldots, k_{m-1}, k_m - k_0))$. -/
def extTriStepOneInv (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (fun i ↦ if i = 0 then p.1 0 + p.1 (Fin.last m) else p.1 i,
    fun i ↦ if i = Fin.last m then p.2 (Fin.last m) - p.2 0 else p.2 i)
lemma extTriStepOneInv_def (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepOneInv m p =
      (fun i ↦ if i = 0 then p.1 0 + p.1 (Fin.last m) else p.1 i,
        fun i ↦ if i = Fin.last m then p.2 (Fin.last m) - p.2 0 else p.2 i) := by rfl
@[simp, grind =] lemma extTriStepOneInv_fst_apply {m : ℕ}
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (i : Fin (m + 1)) :
    (extTriStepOneInv m p).1 i = if i = 0 then p.1 0 + p.1 (Fin.last m) else p.1 i := by rfl
@[simp, grind =] lemma extTriStepOneInv_snd_apply {m : ℕ}
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (i : Fin (m + 1)) :
    (extTriStepOneInv m p).2 i =
      if i = Fin.last m then p.2 (Fin.last m) - p.2 0 else p.2 i := by rfl

/-- The global inverse extended map $\tilde{T}^{-1}$, branching between `extTriStepZeroInv` and
`extTriStepOneInv`. -/
noncomputable def extTriMapInv (m : ℕ) [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  if p.2 (Fin.last m) < p.2 0 then extTriStepZeroInv m p else extTriStepOneInv m p
lemma extTriMapInv_def (m : ℕ) [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriMapInv m p =
      if p.2 (Fin.last m) < p.2 0 then extTriStepZeroInv m p else extTriStepOneInv m p := by rfl
lemma extTriMapInv_eq_extTriStepZeroInv {m : ℕ} [NeZero m]
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (h : p.2 (Fin.last m) < p.2 0) :
    extTriMapInv m p = extTriStepZeroInv m p := by
  simp [extTriMapInv_def, h]
lemma extTriMapInv_eq_extTriStepZeroInv_of_mem {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (h : p ∈ extNablaZero m N) :
    extTriMapInv m p = extTriStepZeroInv m p := extTriMapInv_eq_extTriStepZeroInv h.2
lemma extTriMapInv_eq_extTriStepOneInv {m : ℕ} [NeZero m]
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (h : p.2 0 ≤ p.2 (Fin.last m)) :
    extTriMapInv m p = extTriStepOneInv m p := by
  simp [extTriMapInv_def, not_lt.mpr h]
lemma extTriMapInv_eq_extTriStepOneInv_of_mem {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (h : p ∈ extNablaOne m N) :
    extTriMapInv m p = extTriStepOneInv m p := extTriMapInv_eq_extTriStepOneInv h.2.le

/-- Block-matrix representation of $\tilde{T}_0$ using $T_0$ and $(T_0^{-1})^{\top}$. -/
theorem extTriStepZero_eq_mulVec {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepZero m p = (triMatZero m *ᵥ p.1, (triMatZeroInv m)ᵀ *ᵥ p.2) := by
  refine Prod.ext (triMatZero_mulVec p.1).symm ?_
  ext i; dsimp only; rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have h0 : (triMatZeroInv m)ᵀ (Fin.last m) 0 = 1 := by
      rw [Matrix.transpose_apply, triMatZeroInv_apply_zero, ite_eq_right (last_ne_zero m),
        zero_add, ite_eq_left rfl]
    have hs : ∀ r : Fin m, (triMatZeroInv m)ᵀ (Fin.last m) r.succ = 0 := fun r ↦ by
      rw [Matrix.transpose_apply, triMatZeroInv_apply_succ,
        ite_eq_right (Fin.castSucc_ne_last r).symm]
    rw [h0, one_mul, Finset.sum_congr rfl (fun r _ ↦ by rw [hs r, zero_mul]),
      Finset.sum_const_zero, add_zero, extTriStepZero_snd_last]
  · have h0 : (triMatZeroInv m)ᵀ j.castSucc 0 = if j = 0 then 1 else 0 := by
      rw [Matrix.transpose_apply, triMatZeroInv_apply_zero,
        ite_eq_right (Fin.castSucc_ne_last j), add_zero]
      by_cases hj : j = 0
      · subst hj; rw [Fin.castSucc_zero', ite_eq_left rfl, ite_eq_left rfl]
      · have hjc : j.castSucc ≠ 0 := fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
        rw [ite_eq_right hjc, ite_eq_right hj]
    have hs : ∀ r : Fin m, (triMatZeroInv m)ᵀ j.castSucc r.succ = if r = j then 1 else 0 := by
      intro r; rw [Matrix.transpose_apply, triMatZeroInv_apply_succ]
      simp only [Fin.castSucc_inj, eq_comm]
    have hsum : ∑ r : Fin m, (triMatZeroInv m)ᵀ j.castSucc r.succ * p.2 r.succ = p.2 j.succ := by
      rw [Finset.sum_eq_single j (fun r _ hr ↦ by rw [hs r, ite_eq_right hr, zero_mul])
        (fun hk ↦ (hk (Finset.mem_univ _)).elim), hs j, ite_eq_left rfl, one_mul]
    rw [extTriStepZero_snd_castSucc, hsum, h0]
    by_cases hj : j = 0 <;> simp [hj, idx1_eq_succ_zero]

/-- Block-matrix representation of $\tilde{T}_1$ using $T_1$ and $(T_1^{-1})^{\top}$. -/
theorem extTriStepOne_eq_mulVec {m : ℕ}
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepOne m p = (triMatOne m *ᵥ p.1, (triMatOneInv m)ᵀ *ᵥ p.2) := by
  refine Prod.ext (triMatOne_mulVec p.1).symm ?_
  ext i; dsimp only; rw [extTriStepOne_snd_apply, Matrix.mulVec_apply_eq_sum]
  simp_rw [Matrix.transpose_apply, triMatOneInv_apply, add_mul, Finset.sum_add_distrib]
  have hs1 : ∑ x : Fin (m + 1), (if x = i then (1 : ℝ) else 0) * p.2 x = p.2 i := by simp
  have hs2 : ∑ x : Fin (m + 1), (if x = 0 ∧ i = Fin.last m then (1 : ℝ) else 0) * p.2 x =
      if i = Fin.last m then p.2 0 else 0 := by by_cases hi : i = Fin.last m <;> simp [hi]
  rw [hs1, hs2]; by_cases hi : i = Fin.last m <;> simp [hi, add_comm]

/-- Block-matrix representation of $\tilde{T}_0^{-1}$ using $T_0^{-1}$ and $T_0^{\top}$. -/
theorem extTriStepZeroInv_eq_mulVec {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepZeroInv m p = (triMatZeroInv m *ᵥ p.1, (triMatZero m)ᵀ *ᵥ p.2) := by
  refine Prod.ext ?_ ?_
  · ext i; dsimp only; rw [Matrix.mulVec_apply_eq_sum]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [add_mul, Finset.sum_add_distrib]
    · simp
  · ext i; dsimp only; rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hc : ∀ r : Fin m, (triMatZero m)ᵀ 0 r.castSucc = 0 := fun r ↦ by
        rw [Matrix.transpose_apply, triMatZero_apply_castSucc,
          ite_eq_right (Fin.succ_ne_zero r).symm]
      have hl : (triMatZero m)ᵀ 0 (Fin.last m) = 1 := by
        rw [Matrix.transpose_apply, triMatZero_last_eq_sub, ite_eq_left rfl,
          ite_eq_right (idx1_ne_zero m).symm, sub_zero]
      rw [hl, one_mul, Finset.sum_congr rfl (fun r _ ↦ by rw [hc r, zero_mul]),
        Finset.sum_const_zero, zero_add, extTriStepZeroInv_snd_zero]
    · have hc : ∀ r : Fin m, (triMatZero m)ᵀ j.succ r.castSucc = if r = j then 1 else 0 := by
        intro r; rw [Matrix.transpose_apply, triMatZero_apply_castSucc]
        simp only [Fin.succ_inj, eq_comm]
      have hsum : ∑ r : Fin m, (triMatZero m)ᵀ j.succ r.castSucc * p.2 r.castSucc =
          p.2 j.castSucc := by
        rw [Finset.sum_eq_single j (fun r _ hr ↦ by rw [hc r, ite_eq_right hr, zero_mul])
          (fun hk ↦ (hk (Finset.mem_univ _)).elim), hc j, ite_eq_left rfl, one_mul]
      have hl : (triMatZero m)ᵀ j.succ (Fin.last m) = if j = 0 then -1 else 0 := by
        rw [Matrix.transpose_apply, triMatZero_last_eq_sub, ite_eq_right (Fin.succ_ne_zero j),
          zero_sub, idx1_eq_succ_zero]
        simp only [Fin.succ_inj]; by_cases hj : j = 0 <;> simp [hj]
      rw [extTriStepZeroInv_snd_succ, hsum, hl]
      by_cases hj : j = 0 <;> simp [hj, sub_eq_add_neg]

/-- Block-matrix representation of $\tilde{T}_1^{-1}$ using $T_1^{-1}$ and $T_1^{\top}$. -/
theorem extTriStepOneInv_eq_mulVec {m : ℕ}
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepOneInv m p = (triMatOneInv m *ᵥ p.1, (triMatOne m)ᵀ *ᵥ p.2) := by
  refine Prod.ext ?_ ?_
  · ext i; dsimp only; rw [extTriStepOneInv_fst_apply, Matrix.mulVec_apply_eq_sum]
    simp_rw [triMatOneInv_apply, add_mul, Finset.sum_add_distrib]; rw [sum_ite_pair]
    have hs1 : ∑ x : Fin (m + 1), (if i = x then (1 : ℝ) else 0) * p.1 x = p.1 i := by simp
    rw [hs1]; by_cases hi : i = 0 <;> simp [hi]
  · ext i; dsimp only; rw [extTriStepOneInv_snd_apply, Matrix.mulVec_apply_eq_sum]
    simp_rw [Matrix.transpose_apply, triMatOne_apply, sub_mul, Finset.sum_sub_distrib]
    have hs1 : ∑ x : Fin (m + 1), (if x = i then (1 : ℝ) else 0) * p.2 x = p.2 i := by simp
    have hs2 : ∑ x : Fin (m + 1), (if x = 0 ∧ i = Fin.last m then (1 : ℝ) else 0) * p.2 x =
        if i = Fin.last m then p.2 0 else 0 := by by_cases hi : i = Fin.last m <;> simp [hi]
    rw [hs1, hs2]; by_cases hi : i = Fin.last m <;> simp [hi]

private lemma sum_mul_block_inv {m : ℕ} {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hBA : B * A = 1) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ∑ i, (A *ᵥ p.1) i * (Bᵀ *ᵥ p.2) i = ∑ i, p.1 i * p.2 i := by
  change (A *ᵥ p.1) ⬝ᵥ (Bᵀ *ᵥ p.2) = p.1 ⬝ᵥ p.2
  rw [dotProduct_comm _ (Bᵀ *ᵥ p.2), ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, dotProduct_comm]

private lemma mulVec_pair_inv {m : ℕ} {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hBA : B * A = 1) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (B *ᵥ (A *ᵥ p.1), Aᵀ *ᵥ (Bᵀ *ᵥ p.2)) = p := by
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hBA, Matrix.transpose_one, Matrix.one_mulVec]

/-- Dot-product invariance under `extTriStepZero m`. -/
theorem sum_mul_extTriStepZero {m : ℕ} [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ∑ i, (extTriStepZero m p).1 i * (extTriStepZero m p).2 i = ∑ i, p.1 i * p.2 i := by
  rw [extTriStepZero_eq_mulVec]; exact sum_mul_block_inv triMatZeroInv_mul p

/-- Dot-product invariance under `extTriStepOne m`. -/
theorem sum_mul_extTriStepOne {m : ℕ} [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ∑ i, (extTriStepOne m p).1 i * (extTriStepOne m p).2 i = ∑ i, p.1 i * p.2 i := by
  rw [extTriStepOne_eq_mulVec]; exact sum_mul_block_inv triMatOneInv_mul p

/-- Dot-product invariance under `extTriMap m`. -/
theorem sum_mul_extTriMap {m : ℕ} [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ∑ i, (extTriMap m p).1 i * (extTriMap m p).2 i = ∑ i, p.1 i * p.2 i := by
  classical
  simp only [extTriMap_def]
  split_ifs <;> [exact sum_mul_extTriStepZero p; exact sum_mul_extTriStepOne p]

/-- Dot-product invariance under `extTriStepZeroInv m`. -/
theorem sum_mul_extTriStepZeroInv {m : ℕ} [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ∑ i, (extTriStepZeroInv m p).1 i * (extTriStepZeroInv m p).2 i = ∑ i, p.1 i * p.2 i := by
  rw [extTriStepZeroInv_eq_mulVec]; exact sum_mul_block_inv triMatZero_mul_inv p

/-- Dot-product invariance under `extTriStepOneInv m`. -/
theorem sum_mul_extTriStepOneInv {m : ℕ} [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ∑ i, (extTriStepOneInv m p).1 i * (extTriStepOneInv m p).2 i = ∑ i, p.1 i * p.2 i := by
  rw [extTriStepOneInv_eq_mulVec]; exact sum_mul_block_inv triMatOne_mul_inv p

/-- Dot-product invariance under `extTriMapInv m`. -/
theorem sum_mul_extTriMapInv {m : ℕ} [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ∑ i, (extTriMapInv m p).1 i * (extTriMapInv m p).2 i = ∑ i, p.1 i * p.2 i := by
  classical
  simp only [extTriMapInv_def]
  split_ifs <;> [exact sum_mul_extTriStepZeroInv p; exact sum_mul_extTriStepOneInv p]

/-- Left-inverse identity $\tilde{T}_0^{-1} \circ \tilde{T}_0 = \mathrm{id}$. -/
@[simp] theorem extTriStepZeroInv_extTriStepZero {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepZeroInv m (extTriStepZero m p) = p := by
  rw [extTriStepZero_eq_mulVec, extTriStepZeroInv_eq_mulVec]
  exact mulVec_pair_inv triMatZeroInv_mul p

/-- Right-inverse identity $\tilde{T}_0 \circ \tilde{T}_0^{-1} = \mathrm{id}$. -/
@[simp] theorem extTriStepZero_extTriStepZeroInv {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepZero m (extTriStepZeroInv m p) = p := by
  rw [extTriStepZeroInv_eq_mulVec, extTriStepZero_eq_mulVec]
  exact mulVec_pair_inv triMatZero_mul_inv p

/-- Left-inverse identity $\tilde{T}_1^{-1} \circ \tilde{T}_1 = \mathrm{id}$. -/
@[simp] theorem extTriStepOneInv_extTriStepOne {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepOneInv m (extTriStepOne m p) = p := by
  rw [extTriStepOne_eq_mulVec, extTriStepOneInv_eq_mulVec]
  exact mulVec_pair_inv triMatOneInv_mul p

/-- Right-inverse identity $\tilde{T}_1 \circ \tilde{T}_1^{-1} = \mathrm{id}$. -/
@[simp] theorem extTriStepOne_extTriStepOneInv {m : ℕ} [NeZero m]
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    extTriStepOne m (extTriStepOneInv m p) = p := by
  rw [extTriStepOneInv_eq_mulVec, extTriStepOne_eq_mulVec]
  exact mulVec_pair_inv triMatOne_mul_inv p

/-- `extTriStepZero m` maps `extTriZero m N` into `extNablaZero m N`. -/
theorem extTriStepZero_mem_extNablaZero {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extTriZero m N) :
    extTriStepZero m p ∈ extNablaZero m N := by
  refine ⟨⟨triStepZero_mem_triCone hp.2, fun i ↦ ?_, sum_mul_extTriStepZero p ▸ hp.1.2.2⟩, ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [extTriStepZero_snd_last]; exact hp.1.2.1 0
    · rw [extTriStepZero_snd_castSucc]
      split_ifs <;> [exact add_pos (hp.1.2.1 0) (hp.1.2.1 (idx1 m)); exact hp.1.2.1 j.succ]
  · rw [extTriStepZero_snd_last, extTriStepZero_snd_zero]
    exact lt_add_of_pos_right _ (hp.1.2.1 (idx1 m))

/-- `extTriStepZeroInv m` maps `extNablaZero m N` into `extTriZero m N`. -/
theorem extTriStepZeroInv_mem_extTriZero {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extNablaZero m N) :
    extTriStepZeroInv m p ∈ extTriZero m N := by
  have h1 : (extTriStepZeroInv m p).1 ∈ triConeZero m := by
    rw [extTriStepZeroInv_eq_mulVec]; exact triMatZeroInv_mulVec_mem_triConeZero hp.1.1
  refine ⟨⟨h1.1, fun i ↦ ?_, sum_mul_extTriStepZeroInv p ▸ hp.1.2.2⟩, h1⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [extTriStepZeroInv_snd_zero]; exact hp.1.2.1 (Fin.last m)
  · rw [extTriStepZeroInv_snd_succ]
    split_ifs <;> [exact sub_pos.mpr hp.2; exact hp.1.2.1 j.castSucc]

/-- `extTriStepOne m` maps `extTriOne m N` into `extNablaOne m N`. -/
theorem extTriStepOne_mem_extNablaOne {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extTriOne m N) :
    extTriStepOne m p ∈ extNablaOne m N := by
  refine ⟨⟨triStepOne_mem_triCone hp.2, fun i ↦ ?_, sum_mul_extTriStepOne p ▸ hp.1.2.2⟩, ?_⟩
  · rw [extTriStepOne_snd_apply]
    split_ifs <;> [exact add_pos (hp.1.2.1 0) (hp.1.2.1 (Fin.last m)); exact hp.1.2.1 i]
  · rw [extTriStepOne_snd_apply, ite_eq_right (last_ne_zero m).symm,
      extTriStepOne_snd_apply, ite_eq_left rfl]
    linarith [hp.1.2.1 0, hp.1.2.1 (Fin.last m)]

/-- `extTriStepOneInv m` maps `extNablaOne m N` into `extTriOne m N`. -/
theorem extTriStepOneInv_mem_extTriOne {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extNablaOne m N) :
    extTriStepOneInv m p ∈ extTriOne m N := by
  have h1 : (extTriStepOneInv m p).1 ∈ triConeOne m := by
    rw [extTriStepOneInv_eq_mulVec]; exact triMatOneInv_mulVec_mem_triConeOne hp.1.1
  refine ⟨⟨h1.1, fun i ↦ ?_, sum_mul_extTriStepOneInv p ▸ hp.1.2.2⟩, h1⟩
  rw [extTriStepOneInv_snd_apply]
  split_ifs <;> [exact sub_pos.mpr hp.2; exact hp.1.2.1 i]

private lemma bijOn_of_inv {α : Type*} {f g : α → α} {A B : Set α}
    (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ y ∈ B, g y ∈ A)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : Set.BijOn f A B :=
  ⟨hf, fun _ _ _ _ h ↦ by simpa [hgf] using congrArg g h, fun y hy ↦ ⟨g y, hg y hy, hfg y⟩⟩

private lemma bijOn_disjoint_union {α : Type*} {f : α → α} {A₀ A₁ B₀ B₁ : Set α}
    (h0 : Set.BijOn f A₀ B₀) (h1 : Set.BijOn f A₁ B₁) (hd : Disjoint B₀ B₁) :
    Set.BijOn f (A₀ ∪ A₁) (B₀ ∪ B₁) := by
  refine ⟨fun x hx ↦ hx.elim (fun h ↦ Or.inl (h0.mapsTo h)) (fun h ↦ Or.inr (h1.mapsTo h)),
    fun x hx y hy heq ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · exact h0.injOn hx0 hy0 heq
    · exact (Set.disjoint_left.mp hd (h0.mapsTo hx0) (heq ▸ h1.mapsTo hy1)).elim
    · exact (Set.disjoint_left.mp hd (heq.symm ▸ h0.mapsTo hy0) (h1.mapsTo hx1)).elim
    · exact h1.injOn hx1 hy1 heq
  · rcases hy with hy0 | hy1
    · obtain ⟨x, hx, rfl⟩ := h0.surjOn hy0; exact ⟨x, Or.inl hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := h1.surjOn hy1; exact ⟨x, Or.inr hx, rfl⟩

/-- The extended zero branch $\tilde{T}_0$ maps $\tilde{\triangle}_0(N)$ bijectively onto
$\tilde{\nabla}_0(N)$. -/
theorem bijOn_extTriStepZero {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (extTriStepZero m) (extTriZero m N) (extNablaZero m N) :=
  bijOn_of_inv (fun _ ↦ extTriStepZero_mem_extNablaZero)
    (fun _ ↦ extTriStepZeroInv_mem_extTriZero)
    (extTriStepZeroInv_extTriStepZero) (extTriStepZero_extTriStepZeroInv)

/-- The extended one branch $\tilde{T}_1$ maps $\tilde{\triangle}_1(N)$ bijectively onto
$\tilde{\nabla}_1(N)$. -/
theorem bijOn_extTriStepOne {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (extTriStepOne m) (extTriOne m N) (extNablaOne m N) :=
  bijOn_of_inv (fun _ ↦ extTriStepOne_mem_extNablaOne)
    (fun _ ↦ extTriStepOneInv_mem_extTriOne)
    (extTriStepOneInv_extTriStepOne) (extTriStepOne_extTriStepOneInv)

/-- The inverse zero branch $\tilde{T}_0^{-1}$ maps $\tilde{\nabla}_0(N)$ bijectively onto
$\tilde{\triangle}_0(N)$. -/
theorem bijOn_extTriStepZeroInv {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (extTriStepZeroInv m) (extNablaZero m N) (extTriZero m N) :=
  bijOn_of_inv (fun _ ↦ extTriStepZeroInv_mem_extTriZero)
    (fun _ ↦ extTriStepZero_mem_extNablaZero)
    (extTriStepZero_extTriStepZeroInv) (extTriStepZeroInv_extTriStepZero)

/-- The inverse one branch $\tilde{T}_1^{-1}$ maps $\tilde{\nabla}_1(N)$ bijectively onto
$\tilde{\triangle}_1(N)$. -/
theorem bijOn_extTriStepOneInv {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (extTriStepOneInv m) (extNablaOne m N) (extTriOne m N) :=
  bijOn_of_inv (fun _ ↦ extTriStepOneInv_mem_extTriOne)
    (fun _ ↦ extTriStepOne_mem_extNablaOne)
    (extTriStepOne_extTriStepOneInv) (extTriStepOneInv_extTriStepOne)

/-- Global bijection $\tilde{T} : \tilde{\triangle}_0(N) \cup \tilde{\triangle}_1(N) \to
\tilde{\nabla}_0(N) \cup \tilde{\nabla}_1(N)$. -/
theorem bijOn_extTriMap {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (extTriMap m) (extTriZero m N ∪ extTriOne m N)
      (extNablaZero m N ∪ extNablaOne m N) :=
  bijOn_disjoint_union
    ((bijOn_extTriStepZero N).congr fun _ hp ↦ (extTriMap_eq_extTriStepZero_of_mem hp).symm)
    ((bijOn_extTriStepOne N).congr fun _ hp ↦ (extTriMap_eq_extTriStepOne_of_mem hp).symm)
    (extNablaZero_disjoint_extNablaOne N)

/-- Global inverse bijection $\tilde{T}^{-1} : \tilde{\nabla}_0(N) \cup \tilde{\nabla}_1(N) \to
\tilde{\triangle}_0(N) \cup \tilde{\triangle}_1(N)$. -/
theorem bijOn_extTriMapInv {m : ℕ} [NeZero m] (N : ℝ) :
    Set.BijOn (extTriMapInv m) (extNablaZero m N ∪ extNablaOne m N)
      (extTriZero m N ∪ extTriOne m N) :=
  bijOn_disjoint_union
    ((bijOn_extTriStepZeroInv N).congr
      fun _ hp ↦ (extTriMapInv_eq_extTriStepZeroInv_of_mem hp).symm)
    ((bijOn_extTriStepOneInv N).congr
      fun _ hp ↦ (extTriMapInv_eq_extTriStepOneInv_of_mem hp).symm)
    (extTriZero_disjoint_extTriOne N)

/-- Left-inverse identity $\tilde{T}^{-1} \circ \tilde{T} = \mathrm{id}$ on
$\tilde{\triangle}_0(N) \cup \tilde{\triangle}_1(N)$. -/
theorem extTriMapInv_extTriMap {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extTriZero m N ∪ extTriOne m N) :
    extTriMapInv m (extTriMap m p) = p := by
  rcases hp with hp0 | hp1
  · rw [extTriMap_eq_extTriStepZero_of_mem hp0,
      extTriMapInv_eq_extTriStepZeroInv_of_mem (extTriStepZero_mem_extNablaZero hp0),
      extTriStepZeroInv_extTriStepZero]
  · rw [extTriMap_eq_extTriStepOne_of_mem hp1,
      extTriMapInv_eq_extTriStepOneInv_of_mem (extTriStepOne_mem_extNablaOne hp1),
      extTriStepOneInv_extTriStepOne]

/-- Right-inverse identity $\tilde{T} \circ \tilde{T}^{-1} = \mathrm{id}$ on
$\tilde{\nabla}_0(N) \cup \tilde{\nabla}_1(N)$. -/
theorem extTriMap_extTriMapInv {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extNablaZero m N ∪ extNablaOne m N) :
    extTriMap m (extTriMapInv m p) = p := by
  rcases hp with hp0 | hp1
  · rw [extTriMapInv_eq_extTriStepZeroInv_of_mem hp0,
      extTriMap_eq_extTriStepZero_of_mem (extTriStepZeroInv_mem_extTriZero hp0),
      extTriStepZero_extTriStepZeroInv]
  · rw [extTriMapInv_eq_extTriStepOneInv_of_mem hp1,
      extTriMap_eq_extTriStepOne_of_mem (extTriStepOneInv_mem_extTriOne hp1),
      extTriStepOne_extTriStepOneInv]

/-- The forward domain $\mathrm{Dom}(\tilde{T}) = \{ p \in \mathcal{P}_m(N) : \forall n \in
\mathbb{N},\; \tilde{T}^n(p) \notin \tilde{\triangle}_D(N) \}$. -/
@[expose]
def extTriFwdDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N | ∀ n : ℕ, (extTriMap m)^[n] p ∉ extTriDiag m N}

lemma extTriFwdDomain_def (m : ℕ) [NeZero m] (N : ℝ) :
    extTriFwdDomain m N =
      {p ∈ partSpace m N | ∀ n : ℕ, (extTriMap m)^[n] p ∉ extTriDiag m N} := by rfl

@[simp, grind =] lemma mem_extTriFwdDomain_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extTriFwdDomain m N ↔
      p ∈ partSpace m N ∧ ∀ n : ℕ, (extTriMap m)^[n] p ∉ extTriDiag m N := by rfl

/-- `extTriMap m` preserves `partSpace m N` away from `extTriDiag m N`. -/
theorem extTriMap_mem_partSpace {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N)
    (hd : p ∉ extTriDiag m N) : extTriMap m p ∈ partSpace m N := by
  rcases triConeZero_union_triConeOne.symm.subset ⟨hp.1, fun htd ↦ hd ⟨hp, htd⟩⟩ with hz | ho
  · rw [extTriMap_eq_extTriStepZero hz.2]; exact (extTriStepZero_mem_extNablaZero ⟨hp, hz⟩).1
  · rw [extTriMap_eq_extTriStepOne ho.2.le]; exact (extTriStepOne_mem_extNablaOne ⟨hp, ho⟩).1

/-- A point $p \in \mathcal{P}_m(N)$ lies in $\mathrm{Dom}(\tilde{T})$ iff $p.1 \in
\mathrm{Dom}(T)$. -/
theorem mem_extTriFwdDomain_iff_fst_mem_triDomain {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extTriFwdDomain m N ↔ p ∈ partSpace m N ∧ p.1 ∈ triDomain m := by
  refine ⟨fun ⟨hp, hn⟩ ↦ ⟨hp, hp.1, fun n hdiag ↦ ?_⟩, fun ⟨hp, hdom⟩ ↦ ⟨hp, fun n hdiag ↦ ?_⟩⟩
  · have hiter : ∀ k : ℕ, (extTriMap m)^[k] p ∈ partSpace m N := fun k ↦ by
      induction k with
      | zero => exact hp
      | succ k ih => rw [Function.iterate_succ_apply']; exact extTriMap_mem_partSpace ih (hn k)
    exact hn n ⟨hiter n, by simpa [fst_iterate_extTriMap] using hdiag⟩
  · have h1 := hdiag.2; rw [fst_iterate_extTriMap] at h1; exact hdom.2 n h1

/-- `extTriMap m` preserves `extTriFwdDomain m N`. -/
theorem extTriMap_mem_extTriFwdDomain {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extTriFwdDomain m N) :
    extTriMap m p ∈ extTriFwdDomain m N := by
  rw [mem_extTriFwdDomain_iff_fst_mem_triDomain] at hp ⊢
  exact ⟨extTriMap_mem_partSpace hp.1 fun hd ↦ hp.2.2 0 hd.2,
    fst_extTriMap p ▸ triMap_mem_triDomain hp.2⟩

/-- Non-vacuity: `extTriFwdDomain m N` is nonempty for every $N > 0$. -/
theorem nonempty_extTriFwdDomain {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) :
    (extTriFwdDomain m N).Nonempty := by
  obtain ⟨lam, hdom⟩ := nonempty_triDomain (m := m)
  obtain ⟨k, hk⟩ := partSpace_witness_of_triCone hN hdom.1
  exact ⟨(lam, k), mem_extTriFwdDomain_iff_fst_mem_triDomain.mpr ⟨hk, hdom⟩⟩

/-- Non-vacuity: `extTriZero m N` and `extTriOne m N` are both nonempty for every $N > 0$. -/
theorem nonempty_extTriZero_and_extTriOne {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) :
    (extTriZero m N).Nonempty ∧ (extTriOne m N).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_partSpace m hN
  obtain ⟨kZ, hkZ⟩ := partSpace_witness_of_triCone hN (triMatZeroInv_mulVec_mem_triConeZero hp.1).1
  obtain ⟨kO, hkO⟩ := partSpace_witness_of_triCone hN (triMatOneInv_mulVec_mem_triConeOne hp.1).1
  exact ⟨⟨(_, kZ), hkZ, triMatZeroInv_mulVec_mem_triConeZero hp.1⟩,
    ⟨(_, kO), hkO, triMatOneInv_mulVec_mem_triConeOne hp.1⟩⟩

/-- Non-vacuity: `extNablaZero m N` and `extNablaOne m N` are both nonempty for every $N > 0$. -/
theorem nonempty_extNablaZero_and_extNablaOne {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) :
    (extNablaZero m N).Nonempty ∧ (extNablaOne m N).Nonempty := by
  obtain ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩ := nonempty_extTriZero_and_extTriOne (m := m) hN
  exact ⟨⟨extTriStepZero m p0, extTriStepZero_mem_extNablaZero hp0⟩,
    ⟨extTriStepOne m p1, extTriStepOne_mem_extNablaOne hp1⟩⟩

end ExtendedMap

attribute [nolint defsWithUnderscore]
  idx1 triCone triConeZero triConeOne triConeDiag triStepZero triStepOne triMap triMatZero
  triMatOne triMatZeroInv triMatOneInv triDomain slowTriSeq triCylinder partSpace extTriZero
  extTriOne extTriDiag extNablaZero extNablaOne extNablaDiag extTriStepZero extTriStepOne
  extTriMap extTriStepZeroInv extTriStepOneInv extTriMapInv extTriFwdDomain

end Papers.arxiv_2606_28014
