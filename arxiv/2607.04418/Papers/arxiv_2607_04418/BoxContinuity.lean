/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trí Minh Lê, Khai-Hoan Nguyen-Dang,
   "Impossibility of a nontrivial Brunn--Minkowski inequality for higher Dirichlet eigenvalues",
   arXiv:2607.04418, https://arxiv.org/abs/2607.04418. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Eigenbasis

import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Rectangular Box Dirichlet Eigenvalues and Planar Continuity

Rectangular coordinate boxes `rectBox`, their explicit Dirichlet mode eigenvalues
`rectModeEigenvalue`, monotone enumeration and dilation homogeneity of Dirichlet eigenvalues on
rectangular boxes and convex bodies, and continuity of the `j`-th Dirichlet eigenvalue
`rect2Eigenvalue j` on planar rectangles `(0, ∞) × (0, ∞)`.

## Main declarations

* `Papers.arxiv_2607_04418.rectBox`, `Papers.arxiv_2607_04418.rectBox_def`,
  `Papers.arxiv_2607_04418.mem_rectBox_iff`,
  `Papers.arxiv_2607_04418.opensInterior_rectBox`,
  `Papers.arxiv_2607_04418.isConvexBody_rectBox`,
  `Papers.arxiv_2607_04418.rectBox_add_rectBox`, `Papers.arxiv_2607_04418.smul_rectBox`:
  closed coordinate boxes `[0, a₁] × ⋯ × [0, aₙ]` in `EuclideanSpace ℝ (Fin N)`, their
  interiors, convex-body structure, Minkowski sums, and nonnegative scalar dilations.
* `Papers.arxiv_2607_04418.rectModeEigenvalue`,
  `Papers.arxiv_2607_04418.rectModeEigenvalue_def`: exact Dirichlet mode eigenvalue
  `∑ i, ((m i + 1) π / a i)²` on `rectBox a`.
* `Papers.arxiv_2607_04418.fact_eigOnBox`,
  `Papers.arxiv_2607_04418.dirichletVariationalEigenvalue_rectBox_eq_of_monotone`: monotone
  enumeration of Dirichlet eigenvalues on `rectBox a` and identification with
  `TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a))`.
* `Papers.arxiv_2607_04418.fact_eigHo`: dilation homogeneity `λ_j(t • K) = t⁻² λ_j(K)` for
  convex bodies `K`, `j ≥ 1`, and `t > 0`.
* `Papers.arxiv_2607_04418.rect2Eigenvalue`, `Papers.arxiv_2607_04418.rect2Eigenvalue_def`,
  `Papers.arxiv_2607_04418.lem_continuity`: the `j`-th Dirichlet eigenvalue function on
  planar rectangles `(0, ∞) × (0, ∞)` and its continuity for every `j ≥ 1`.

## Source correspondence

Corresponds to `LN_2026_NoBM.tex` (`arXiv:2607.04418`):
* Section 1 (`Notations and basic facts`): `rectBox`, `rectModeEigenvalue`,
  `\label{fa.EiOnBox}` (`fact_eigOnBox`,
  `dirichletVariationalEigenvalue_rectBox_eq_of_monotone`), and `\label{fa.EiHo}` (`fact_eigHo`).
* Section 2 (`Main results`): `\label{lem.continuity}` (`rect2Eigenvalue`, `lem_continuity`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_04418

open Filter Set TopologicalSpace
open scoped Pointwise Real Topology

/-! ### Rectangular Boxes and Mode Eigenvalues -/

/-- The closed coordinate box `[0, a₁] × ⋯ × [0, aₙ]` in `EuclideanSpace ℝ (Fin N)`. -/
def rectBox {N : ℕ} (a : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  TauCeti.PDE.closedBox 0 a

/-- Definitional expansion of `rectBox`. -/
theorem rectBox_def {N : ℕ} (a : Fin N → ℝ) :
    rectBox a = TauCeti.PDE.closedBox 0 a := by rfl

/-- Membership characterization for `rectBox`. -/
@[simp, grind =]
theorem mem_rectBox_iff {N : ℕ} (a : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ rectBox a ↔ ∀ i, 0 ≤ x i ∧ x i ≤ a i :=
  TauCeti.PDE.mem_closedBox

/-- The topological interior of `rectBox a` as an `Opens` equals `TauCeti.PDE.openBox 0 a`. -/
theorem opensInterior_rectBox {N : ℕ} (a : Fin N → ℝ) :
    Opens.interior (rectBox a) = TauCeti.PDE.openBox 0 a :=
  Spectral.opensInterior_closedBox_eq 0 a

/-- When `0 < a i` for every coordinate `i`, `rectBox a` is a convex body. -/
theorem isConvexBody_rectBox {N : ℕ} {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) :
    Convex.IsConvexBody (rectBox a) :=
  Spectral.isConvexBody_closedBox ha

/-- Minkowski sum of two nonempty closed coordinate boxes `rectBox a` and `rectBox b`. -/
theorem rectBox_add_rectBox {N : ℕ} {a b : Fin N → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rectBox a + rectBox b = rectBox (a + b) := by
  rw [rectBox_def, rectBox_def, rectBox_def, Spectral.closedBox_add_closedBox ha hb, zero_add]

/-- Nonnegative scalar dilation of `rectBox a`. -/
theorem smul_rectBox {N : ℕ} {t : ℝ} (ht : 0 ≤ t) {a : Fin N → ℝ} (ha : 0 ≤ a) :
    t • rectBox a = rectBox (t • a) := by
  rw [rectBox_def, rectBox_def, Spectral.smul_closedBox_of_nonneg ht ha, smul_zero]

/-- The Dirichlet eigenvalue of mode `m : Fin N → ℕ` (with frequencies `m i + 1 ≥ 1`) on
`rectBox a`. -/
def rectModeEigenvalue {N : ℕ} (a : Fin N → ℝ) (m : Fin N → ℕ) : ℝ :=
  TauCeti.PDE.openBoxDirichletEigenvalue 0 a m

/-- Explicit formula for `rectModeEigenvalue`. -/
theorem rectModeEigenvalue_def {N : ℕ} (a : Fin N → ℝ) (m : Fin N → ℕ) :
    rectModeEigenvalue a m = ∑ i : Fin N, (((m i + 1 : ℕ) : ℝ) * π / a i) ^ 2 := by
  change TauCeti.PDE.openBoxDirichletEigenvalue 0 a m = _
  rw [TauCeti.PDE.openBoxDirichletEigenvalue_def]
  simp only [Pi.zero_apply, sub_zero]

/-! ### Eigenvalue Enumeration and Dilation Homogeneity -/

/-- Existence of a monotone enumeration of the Dirichlet eigenvalues on `rectBox a` agreeing with
`TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a))`. -/
theorem fact_eigOnBox {N : ℕ} (hN : 1 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ e : ℕ ≃ (Fin N → ℕ), Monotone (rectModeEigenvalue a ∘ e) ∧
      ∀ k : ℕ,
        TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) (k + 1) =
          rectModeEigenvalue a (e k) := by
  have hne : NeZero N := ⟨by omega⟩
  obtain ⟨e, hmono, -, heq⟩ := Spectral.exists_monotone_equiv_openBoxDirichletEigenvalue ha
  refine ⟨e, hmono, fun k ↦ ?_⟩
  rw [opensInterior_rectBox a]
  exact heq k

/-- Any nondecreasing enumeration `e : ℕ ≃ (Fin N → ℕ)` of `rectModeEigenvalue a` computes
`TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) (k + 1)`. -/
theorem dirichletVariationalEigenvalue_rectBox_eq_of_monotone
    {N : ℕ} (hN : 1 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, 0 < a i)
    (e : ℕ ≃ (Fin N → ℕ)) (hmono : Monotone (rectModeEigenvalue a ∘ e)) (k : ℕ) :
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox a)) (k + 1) =
      rectModeEigenvalue a (e k) := by
  have hne : NeZero N := ⟨by omega⟩
  rw [opensInterior_rectBox a]
  exact Spectral.dirichletVariationalEigenvalue_openBox_eq_of_monotone ha e hmono k

/-- Dilation homogeneity of variational Dirichlet eigenvalues on convex bodies: for any convex
body `K`, any `j ≥ 1`, and any `t > 0`, `λ_j(t • K) = t ^ (-2 : ℝ) * λ_j(K)`. -/
theorem fact_eigHo {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t) :
    TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (t • K)) j =
      t ^ (-2 : ℝ) * TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hnonneg : 0 ≤ TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) (k + 1) :=
    (TauCeti.PDE.dirichletVariationalEigenvalue_nonneg (Opens.interior K) 1).trans
      (TauCeti.PDE.dirichletVariationalEigenvalue_mono hK.nonempty_interior (by omega))
  exact le_antisymm
    ((Spectral.dirichletVariationalEigenvalue_interior_smul ht K (k + 1)).le.trans
      (mul_le_mul_of_nonneg_left le_rfl (Real.rpow_pos_of_pos ht (-2)).le))
    ((mul_le_mul_of_nonneg_right le_rfl hnonneg).trans
      (Spectral.dirichletVariationalEigenvalue_interior_smul ht K (k + 1)).ge)

/-! ### Continuity of Planar Rectangular Dirichlet Eigenvalues -/

/-- The `j`-th variational Dirichlet eigenvalue on the planar rectangle `[0, p.1] × [0, p.2]`. -/
def rect2Eigenvalue (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox ![p.1, p.2])) j

/-- Definitional expansion of `rect2Eigenvalue`. -/
theorem rect2Eigenvalue_def (j : ℕ) (p : ℝ × ℝ) :
    rect2Eigenvalue j p =
      TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior (rectBox ![p.1, p.2])) j := by
  rfl

private theorem pos_vec2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ i : Fin 2, (0 : ℝ) < ![x, y] i
  | 0 => hx
  | 1 => hy

private theorem rectModeEigenvalue_le_of_le {N : ℕ} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) (m : Fin N → ℕ) :
    rectModeEigenvalue b m ≤ rectModeEigenvalue a m := by
  rw [rectModeEigenvalue_def, rectModeEigenvalue_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnum : 0 ≤ ((m i + 1 : ℕ) : ℝ) * π :=
    mul_nonneg (Nat.cast_nonneg _) Real.pi_nonneg
  have hdiv : ((m i + 1 : ℕ) : ℝ) * π / b i ≤ ((m i + 1 : ℕ) : ℝ) * π / a i :=
    div_le_div_of_nonneg_left hnum (ha i) (hab i)
  have hdiv_nn : 0 ≤ ((m i + 1 : ℕ) : ℝ) * π / b i :=
    div_nonneg hnum ((ha i).trans_le (hab i)).le
  exact sq_le_sq' (by linarith) hdiv

private theorem continuousOn_rectModeEigenvalue_vec2 (m : Fin 2 → ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rectModeEigenvalue ![p.1, p.2] m)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  have hcon : (fun p : ℝ × ℝ ↦ rectModeEigenvalue ![p.1, p.2] m) =
      fun p : ℝ × ℝ ↦
        (((m 0 + 1 : ℕ) : ℝ) * π / p.1) ^ 2 + (((m 1 + 1 : ℕ) : ℝ) * π / p.2) ^ 2 := by
    ext p
    rw [rectModeEigenvalue_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hcon]
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.pow (ContinuousOn.div continuousOn_const continuous_fst.continuousOn
      fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hp.1) 2
  · refine ContinuousOn.pow (ContinuousOn.div continuousOn_const continuous_snd.continuousOn
      fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hp.2) 2

private theorem continuousOn_finset_sup' {α : Type*} {s : Set (ℝ × ℝ)}
    {A : Finset α} (hA : A.Nonempty) {f : α → ℝ × ℝ → ℝ}
    (hf : ∀ a ∈ A, ContinuousOn (f a) s) :
    ContinuousOn (fun p ↦ A.sup' hA (fun a ↦ f a p)) s := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a B ha hB ih =>
    have hcon :
        (fun p ↦ (Finset.cons a B ha).sup' (Finset.cons_nonempty ha) (fun x ↦ f x p)) =
          fun p ↦ f a p ⊔ B.sup' hB (fun x ↦ f x p) := by
      ext p
      rw [Finset.sup'_cons (H := hB)]
    rw [hcon]
    exact ContinuousOn.sup (hf a (Finset.mem_cons_self a B))
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private theorem continuousOn_finset_inf' {α : Type*} {s : Set (ℝ × ℝ)}
    {P : Finset α} (hP : P.Nonempty) {g : α → ℝ × ℝ → ℝ}
    (hg : ∀ A ∈ P, ContinuousOn (g A) s) :
    ContinuousOn (fun p ↦ P.inf' hP (fun A ↦ g A p)) s := by
  induction hP using Finset.Nonempty.cons_induction with
  | singleton A =>
    simpa only [Finset.inf'_singleton] using hg A (Finset.mem_singleton_self A)
  | cons A Q hA hQ ih =>
    have hcon :
        (fun p ↦ (Finset.cons A Q hA).inf' (Finset.cons_nonempty hA) (fun X ↦ g X p)) =
          fun p ↦ g A p ⊓ Q.inf' hQ (fun X ↦ g X p) := by
      ext p
      rw [Finset.inf'_cons (H := hQ)]
    rw [hcon]
    exact ContinuousOn.inf (hg A (Finset.mem_cons_self A Q))
      (ih fun B hB ↦ hg B (Finset.mem_cons_of_mem hB))

private theorem exists_nhds_eq_rect2Eigenvalue (k : ℕ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    ∃ μ : ℝ × ℝ → ℝ,
      ContinuousOn μ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∧
      (∀ᶠ p in 𝓝 (x₀, y₀), rect2Eigenvalue (k + 1) p = μ p) := by
  let b₀ : Fin 2 → ℝ := ![3 * x₀ / 2, 3 * y₀ / 2]
  have hb₀ : ∀ i, 0 < b₀ i := pos_vec2 (by linarith) (by linarith)
  let R : ℝ := rect2Eigenvalue (k + 1) (x₀, y₀) + 1
  let F : Finset (Fin 2 → ℕ) :=
    (TauCeti.PDE.finite_setOf_openBoxDirichletEigenvalue_le hb₀ R).toFinset
  have mem_F_iff (m : Fin 2 → ℕ) : m ∈ F ↔ rectModeEigenvalue b₀ m ≤ R :=
    (Set.Finite.mem_toFinset _).trans Iff.rfl
  let a₀ : Fin 2 → ℝ := ![x₀, y₀]
  have ha₀ : ∀ i, 0 < a₀ i := pos_vec2 hx₀ hy₀
  have ha₀b₀ : ∀ i, a₀ i ≤ b₀ i := Fin.forall_fin_two.2
    ⟨by change x₀ ≤ 3 * x₀ / 2; linarith, by change y₀ ≤ 3 * y₀ / 2; linarith⟩
  obtain ⟨e, hmono, heq⟩ := fact_eigOnBox (N := 2) (by norm_num) ha₀
  let A₀ : Finset (Fin 2 → ℕ) := (Finset.range (k + 1)).image e
  have hA₀_card : A₀.card = k + 1 := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_range]
  have hA₀_le : ∀ m ∈ A₀, rectModeEigenvalue a₀ m ≤ rect2Eigenvalue (k + 1) (x₀, y₀) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    calc rectModeEigenvalue a₀ (e i)
        ≤ rectModeEigenvalue a₀ (e k) := hmono hik
      _ = rect2Eigenvalue (k + 1) (x₀, y₀) := by rw [rect2Eigenvalue_def]; exact (heq k).symm
  have hA₀_sub : A₀ ⊆ F := fun m hm ↦ (mem_F_iff m).2 <|
    (rectModeEigenvalue_le_of_le ha₀ ha₀b₀ m).trans ((hA₀_le m hm).trans (by linarith))
  have hF_card : k + 1 ≤ F.card := hA₀_card ▸ Finset.card_le_card hA₀_sub
  have hP_ne : (F.powersetCard (k + 1)).Nonempty := Finset.powersetCard_nonempty.2 hF_card
  let subSup : {X : Finset (Fin 2 → ℕ) // X ∈ F.powersetCard (k + 1)} → ℝ × ℝ → ℝ :=
    fun X p ↦
      X.1.sup' (Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 X.2).2]; omega))
        (rectModeEigenvalue ![p.1, p.2])
  let μ : ℝ × ℝ → ℝ := fun p ↦ (F.powersetCard (k + 1)).attach.inf' hP_ne.attach (subSup · p)
  have hμ_cont : ContinuousOn μ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    continuousOn_finset_inf' hP_ne.attach fun X _ ↦
      continuousOn_finset_sup' _ fun m _ ↦ continuousOn_rectModeEigenvalue_vec2 m
  refine ⟨μ, hμ_cont, ?_⟩
  have hA₀_mem : A₀ ∈ F.powersetCard (k + 1) := Finset.mem_powersetCard.2 ⟨hA₀_sub, hA₀_card⟩
  have hμ₀_lt : μ (x₀, y₀) < R := by
    have hle_sup : μ (x₀, y₀) ≤ subSup ⟨A₀, hA₀_mem⟩ (x₀, y₀) :=
      Finset.inf'_le (fun X ↦ subSup X (x₀, y₀)) (Finset.mem_attach _ ⟨A₀, hA₀_mem⟩)
    have hsup_le : subSup ⟨A₀, hA₀_mem⟩ (x₀, y₀) ≤ rect2Eigenvalue (k + 1) (x₀, y₀) :=
      Finset.sup'_le _ _ fun m hm ↦ hA₀_le m hm
    linarith
  have heq_on : ∀ p : ℝ × ℝ,
      0 < p.1 → p.1 ≤ 3 * x₀ / 2 → 0 < p.2 → p.2 ≤ 3 * y₀ / 2 → μ p < R →
      rect2Eigenvalue (k + 1) p = μ p := by
    intro p hx1 hx2 hy1 hy2 hμR
    let a : Fin 2 → ℝ := ![p.1, p.2]
    have ha : ∀ i, 0 < a i := pos_vec2 hx1 hy1
    have hab₀ : ∀ i, a i ≤ b₀ i := Fin.forall_fin_two.2 ⟨hx2, hy2⟩
    have hval_eq : rect2Eigenvalue (k + 1) p =
        TauCeti.PDE.dirichletVariationalEigenvalue (TauCeti.PDE.openBox 0 a) (k + 1) := by
      rw [rect2Eigenvalue_def, opensInterior_rectBox a]
    have hne2 : NeZero 2 := ⟨by norm_num⟩
    have hle1 : rect2Eigenvalue (k + 1) p ≤ μ p := by
      rw [hval_eq]
      refine Finset.le_inf' hP_ne.attach _ fun ⟨A, hA⟩ _ ↦ ?_
      have hcard : k + 1 ≤ A.card := (Finset.mem_powersetCard.1 hA).2.ge
      exact Spectral.dirichletVariationalEigenvalue_openBox_le_sup' ha hcard
    have hle2 : μ p ≤ rect2Eigenvalue (k + 1) p := by
      rw [hval_eq]
      let S : Finset (Fin 2 → ℕ) := F.filter (fun m ↦ rectModeEigenvalue a m < μ p)
      have hS_card : S.card ≤ k := by
        by_contra hnot
        have hk1 : k + 1 ≤ S.card := by omega
        obtain ⟨B, hBS, hBcard⟩ := Finset.exists_subset_card_eq hk1
        have hBF : B ⊆ F := hBS.trans (Finset.filter_subset _ F)
        have hBmem : B ∈ F.powersetCard (k + 1) := Finset.mem_powersetCard.2 ⟨hBF, hBcard⟩
        have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
        have hμB : μ p ≤ B.sup' hBne (rectModeEigenvalue a) :=
          Finset.inf'_le (fun X ↦ subSup X p) (Finset.mem_attach _ ⟨B, hBmem⟩)
        obtain ⟨m₁, hm₁B, hm₁eq⟩ := Finset.exists_mem_eq_sup' hBne (rectModeEigenvalue a)
        have hm₁lt : rectModeEigenvalue a m₁ < μ p := (Finset.mem_filter.1 (hBS hm₁B)).2
        linarith
      refine Spectral.le_dirichletVariationalEigenvalue_openBox_of_finset ha hS_card
        fun m hmS ↦ ?_
      by_cases hmF : m ∈ F
      · exact le_of_not_gt fun hlt ↦ hmS (Finset.mem_filter.2 ⟨hmF, hlt⟩)
      · have hRlt : R < rectModeEigenvalue b₀ m := by
          by_contra hle
          exact hmF ((mem_F_iff m).2 (le_of_not_gt hle))
        have hba : rectModeEigenvalue b₀ m ≤ rectModeEigenvalue a m :=
          rectModeEigenvalue_le_of_le ha hab₀ m
        exact (by linarith : μ p ≤ rectModeEigenvalue a m)
    exact le_antisymm hle1 hle2
  have hμ_contAt : ContinuousAt μ (x₀, y₀) :=
    (isOpen_Ioi.prod isOpen_Ioi).continuousOn_iff.1 hμ_cont ⟨hx₀, hy₀⟩
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y₀), p.1 ∈ Set.Ioo 0 (3 * x₀ / 2) :=
    continuous_fst.continuousAt.eventually (Ioo_mem_nhds hx₀ (by linarith))
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y₀), p.2 ∈ Set.Ioo 0 (3 * y₀ / 2) :=
    continuous_snd.continuousAt.eventually (Ioo_mem_nhds hy₀ (by linarith))
  have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y₀), μ p < R :=
    hμ_contAt.eventually (isOpen_Iio.mem_nhds hμ₀_lt)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  exact heq_on p hp1.1 hp1.2.le hp2.1 hp2.2.le hp3

/-- Continuity of the `j`-th Dirichlet eigenvalue on planar rectangles `(0, ∞) × (0, ∞)`
for every `j ≥ 1`. -/
theorem lem_continuity {j : ℕ} (hj : 1 ≤ j) :
    ContinuousOn (rect2Eigenvalue j) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [(isOpen_Ioi.prod isOpen_Ioi).continuousOn_iff]
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  obtain ⟨μ, hμ_cont, hev⟩ := exists_nhds_eq_rect2Eigenvalue k hx₀ hy₀
  have hμ_at : ContinuousAt μ (x₀, y₀) :=
    (isOpen_Ioi.prod isOpen_Ioi).continuousOn_iff.1 hμ_cont ⟨hx₀, hy₀⟩
  exact hμ_at.congr_of_eventuallyEq hev

end Papers.arxiv_2607_04418

end
