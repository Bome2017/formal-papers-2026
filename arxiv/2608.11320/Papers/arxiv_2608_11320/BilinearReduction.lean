module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Anqi Li, Dor Minzer, "An FKN
   Theorem for the Binary Grassmann Scheme", arXiv:2608.11320 (v1),
   https://arxiv.org/abs/2608.11320v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.BilinearHypercontractivity
public import Papers.arxiv_2608_11320.GlobalMeasures

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Bilinear Lift, Fiber Uniformity, and Level-1 Hypercontractivity Reduction

This module lifts real-valued functions on the binary Grassmann scheme
$\mathcal{G}_\ell(\mathbb{F}_2^n)$ to the bilinear scheme $M_{n \times \ell}(\mathbb{F}_2)$
(`bilinLift`) for Yuval Filmus, Anqi Li, and Dor Minzer, *An FKN Theorem for the Binary Grassmann
Scheme*, `arXiv:2608.11320v1`. All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_11320.colSpan`: the column span of a matrix
  $M \in M_{n \times \ell}(\mathbb{F}_2)$.
- `Papers.arxiv_2608_11320.bilinLift`: the bilinear lift $f^\star(M)$ returning
  $f(\mathrm{colspan}(M))$ when $\mathrm{rank}(M) = \ell$ and $0$ otherwise.
- `Papers.arxiv_2608_11320.bilinRankDensity`: the full-rank matrix density
  $c(n, \ell) = \prod_{i=0}^{\ell-1} (1 - 2^{i - n})$, with `three_fourths_le_bilinRankDensity`
  for $\ell + 2 \le n$ and `bilinExpect_bilinLift`.
- `Papers.arxiv_2608_11320.bilinLift_isLevelOnePseudorandom_eta`,
  `Papers.arxiv_2608_11320.bilinLift_isLevelOnePseudorandom`: fiber-uniform transfer from
  $(1, \eta)$-globalness of $f$ to $(1, \eta)$- and $(1, \eta + 2^{\ell + 1 - n})$-pseudorandomness
  of $f^\star$.
- `Papers.arxiv_2608_11320.bilinear_level_one_ineq`: level-1 hypercontractive inequality on the
  bilinear scheme.

## Source correspondence

- `main.tex` (`arXiv:2608.11320v1`):
  - Appendix A (`main.tex:689-711`): `bilinLift`, `bilinLift_zero_or_one`,
    `bilinLift_isBasisInvariant`, `bilinRankDensity`, `bilinExpect_bilinLift`.
  - Appendix A (`main.tex:713-717`): `bilinLift_isLevelOnePseudorandom`.
  - Appendix A (`main.tex:720-725`): `bilinear_level_one_ineq`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_11320

open scoped BigOperators Finset
open GrassmannScheme BooleanFunction

section ColumnSpanAndLift

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [left; right] <;> rfl

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma eq_of_add_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {x y : G} (h : x + y = 0) : x = y := by
  simpa [add_assoc, add_self_zmod2] using congrArg (· + y) h

/-- Column span $\mathrm{span}_{\mathbb{F}_2}\{\mathrm{col}_1(M), \dots, \mathrm{col}_\ell(M)\}$
of a matrix $M \in M_{n \times \ell}(\mathbb{F}_2)$. -/
def colSpan {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun j i ↦ M i j)

/-- Definitional unfolding of `colSpan`. -/
theorem colSpan_def {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    colSpan M = Submodule.span (ZMod 2) (Set.range fun j i ↦ M i j) := by
  rfl

/-- Each column of `M` belongs to `colSpan M`. -/
theorem col_mem_colSpan {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) (j : Fin ℓ) :
    (fun i ↦ M i j) ∈ colSpan M := by
  rw [colSpan_def]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- `colSpan M` equals `LinearMap.range M.mulVecLin`. -/
theorem colSpan_eq_range_mulVecLin {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    colSpan M = LinearMap.range M.mulVecLin := by
  rw [colSpan_def]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  · rintro _ ⟨c, rfl⟩
    have hc : c = ∑ j : Fin ℓ, c j • Pi.single j (1 : ZMod 2) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The dimension of `colSpan M` equals `M.rank`. -/
theorem finrank_colSpan_eq_rank {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    Module.finrank (ZMod 2) (colSpan M) = M.rank := by
  rw [colSpan_eq_range_mulVecLin, Matrix.rank]

/-- Right multiplication by $B \in \mathrm{GL}_\ell(\mathbb{F}_2)$ preserves `colSpan`. -/
theorem colSpan_mul_gl {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) (ZMod 2))
    (B : Matrix.GeneralLinearGroup (Fin ℓ) (ZMod 2)) :
    colSpan (M * B.val) = colSpan M := by
  rw [colSpan_eq_range_mulVecLin, colSpan_eq_range_mulVecLin]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨B.val.mulVec v, by rw [Matrix.mulVecLin_mul]; rfl⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨(B⁻¹).val.mulVec v, ?_⟩
    change (M * B.val).mulVecLin ((B⁻¹).val.mulVecLin v) = M.mulVecLin v
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Matrix.mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- Bilinear lift $f^\star \colon M_{n \times \ell}(\mathbb{F}_2) \to \mathbb{R}$ of
$f \colon \sqbinom{\mathbb{F}_2^n}{\ell} \to \mathbb{R}$, given by
$f^\star(M) = f(\mathrm{colspan}(M))$ if $\mathrm{rank}(M) = \ell$ and $0$ otherwise. -/
def bilinLift {n ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ)
    (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ :=
  @dite ℝ (Module.finrank (ZMod 2) (colSpan M) = ℓ) (Classical.dec _)
    (fun h ↦ f ⟨colSpan M, Module.Finite.of_finite, h⟩) (fun _ ↦ 0)

/-- Definitional unfolding of `bilinLift`. -/
theorem bilinLift_def {n ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ)
    (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    bilinLift f M =
      @dite ℝ (Module.finrank (ZMod 2) (colSpan M) = ℓ) (Classical.dec _)
        (fun h ↦ f ⟨colSpan M, Module.Finite.of_finite, h⟩) (fun _ ↦ 0) := by
  rfl

/-- Evaluation of `bilinLift` when `M.rank = ℓ`. -/
theorem bilinLift_apply_of_rank {n ℓ : ℕ}
    (f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ)
    {M : Matrix (Fin n) (Fin ℓ) (ZMod 2)} (h : M.rank = ℓ) :
    bilinLift f M =
      f ⟨colSpan M, Module.Finite.of_finite, (finrank_colSpan_eq_rank M).trans h⟩ := by
  rw [bilinLift_def]
  exact dite_eq_left ((finrank_colSpan_eq_rank M).trans h)

/-- Evaluation of `bilinLift` when `M.rank ≠ ℓ`. -/
theorem bilinLift_apply_of_rank_ne {n ℓ : ℕ}
    (f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ)
    {M : Matrix (Fin n) (Fin ℓ) (ZMod 2)} (h : M.rank ≠ ℓ) :
    bilinLift f M = 0 := by
  rw [bilinLift_def]
  exact dite_eq_right (fun hf ↦ h ((finrank_colSpan_eq_rank M).symm.trans hf))

/-- Evaluation of `bilinLift` when `colSpan M = L.submodule`. -/
theorem bilinLift_apply_of_colSpan {n ℓ : ℕ}
    (f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ)
    {M : Matrix (Fin n) (Fin ℓ) (ZMod 2)} {L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2)}
    (h : colSpan M = L.submodule) :
    bilinLift f M = f L := by
  have hr : M.rank = ℓ := by
    rw [← finrank_colSpan_eq_rank, h, L.finrank_submodule]
  rw [bilinLift_apply_of_rank f hr]
  exact congrArg f (Grassmannian.ext h)

/-- If $f$ is $\{0, 1\}$-valued, then `bilinLift f` is `{0, 1}`-valued (`IsBooleanValued`). -/
theorem bilinLift_zero_or_one {n ℓ : ℕ}
    {f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ}
    (hf : ∀ L, f L = 0 ∨ f L = 1) :
    IsBooleanValued (bilinLift f) := by
  intro M
  by_cases h : M.rank = ℓ
  · rw [bilinLift_apply_of_rank f h]
    exact hf _
  · rw [bilinLift_apply_of_rank_ne f h]
    exact Or.inl rfl

/-- `bilinLift f` is basis-invariant under right multiplication by
$\mathrm{GL}_\ell(\mathbb{F}_2)$. -/
theorem bilinLift_isBasisInvariant {n ℓ : ℕ}
    (f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ) :
    IsBasisInvariant (bilinLift f) := by
  rw [isBasisInvariant_iff]
  intro M B
  have hcol : colSpan (M * B.val) = colSpan M := colSpan_mul_gl M B
  by_cases h : M.rank = ℓ
  · have hMB : (M * B.val).rank = ℓ := by
      rw [← finrank_colSpan_eq_rank, hcol, finrank_colSpan_eq_rank, h]
    rw [bilinLift_apply_of_rank f hMB, bilinLift_apply_of_rank f h]
    exact congrArg f (Grassmannian.ext hcol)
  · have hMB : (M * B.val).rank ≠ ℓ := by
      rw [← finrank_colSpan_eq_rank, hcol, finrank_colSpan_eq_rank]
      exact h
    rw [bilinLift_apply_of_rank_ne f hMB, bilinLift_apply_of_rank_ne f h]

end ColumnSpanAndLift

section FiberUniformity

private lemma rank_eq_iff_linearIndependent_cols {n ℓ : ℕ}
    (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    M.rank = ℓ ↔ LinearIndependent (ZMod 2) (fun j : Fin ℓ ↦ fun i : Fin n ↦ M i j) := by
  have hmul : ∀ c : Fin ℓ → ZMod 2,
      M.mulVecLin c = ∑ j : Fin ℓ, c j • (fun i : Fin n ↦ M i j) := fun c ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hker : LinearMap.ker M.mulVecLin = ⊥ ↔
      LinearIndependent (ZMod 2) (fun j : Fin ℓ ↦ fun i : Fin n ↦ M i j) := by
    rw [Fintype.linearIndependent_iff, Submodule.eq_bot_iff]
    constructor
    · intro h c hc
      have h0 : M.mulVecLin c = 0 := by rw [hmul]; exact hc
      have hc0 := h c (LinearMap.mem_ker.mpr h0)
      intro j; rw [hc0]; rfl
    · intro h c hc
      rw [LinearMap.mem_ker, hmul] at hc
      exact funext (h c hc)
  rw [← hker]
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← Matrix.rank, Module.finrank_fin_fun] at hrk
  have hle : M.rank ≤ ℓ := M.rank_le_width
  constructor
  · intro h
    rw [h] at hrk
    exact Submodule.finrank_eq_zero.mp (by omega)
  · intro h
    rw [h, finrank_bot, add_zero] at hrk
    exact hrk

private lemma card_linearIndependent_fin {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (ℓ : ℕ) :
    Nat.card {v : Fin ℓ → V // LinearIndependent (ZMod 2) v} =
      ∏ i ∈ Finset.range ℓ, (2 ^ Module.finrank (ZMod 2) V - 2 ^ i) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  induction ℓ with
  | zero =>
    have huniq : Unique {v : Fin 0 → V // LinearIndependent (ZMod 2) v} :=
      { default := ⟨(Fin.elim0 : Fin 0 → V), linearIndependent_empty_type⟩
        uniq := fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    rw [Finset.prod_range_zero, Nat.card_unique]
  | succ k ih =>
    let S := {u : Fin k → V // LinearIndependent (ZMod 2) u}
    let Fiber (u : S) := {w : V // w ∉ Submodule.span (ZMod 2) (Set.range u.1)}
    let eqv : {v : Fin (k + 1) → V // LinearIndependent (ZMod 2) v} ≃ Σ u : S, Fiber u :=
      { toFun := fun v ↦
          ⟨⟨v.1 ∘ Fin.castSucc, v.2.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
            ⟨v.1 (Fin.last k), by
              have hnot : Fin.last k ∉ Set.range (Fin.castSucc : Fin k → Fin (k + 1)) := by
                rintro ⟨j, hj⟩
                have hlt := j.isLt
                have hval := congrArg Fin.val hj
                simp only [Fin.val_castSucc, Fin.val_last] at hval
                omega
              have h := v.2.notMem_span_image hnot
              rwa [← Set.range_comp] at h⟩⟩
        invFun := fun p ↦ ⟨Fin.snoc p.1.1 p.2.1, by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
          have hlast : c (Fin.last k) = 0 := by
            by_contra hc1
            have h1 : c (Fin.last k) = 1 := (zmod2_eq_zero_or_one _).resolve_left hc1
            rw [h1, one_smul] at hc
            have hw : p.2.1 = ∑ j : Fin k, c j.castSucc • p.1.1 j := by
              rw [add_comm] at hc
              exact eq_of_add_eq_zero_zmod2 hc
            apply p.2.2
            rw [hw]
            exact Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          rw [hlast, zero_smul, add_zero] at hc
          have hc0 := (Fintype.linearIndependent_iff.mp p.1.2) (c ∘ Fin.castSucc) hc
          exact fun i ↦ Fin.lastCases hlast (fun j ↦ hc0 j) i⟩
        left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)
        right_inv := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ ↦ by
          have h1 : (Fin.snoc u w : Fin (k + 1) → V) ∘ Fin.castSucc = u := by
            ext j; simp
          refine Sigma.ext (Subtype.ext h1) ?_
          dsimp only [Fiber]
          rw [Subtype.heq_iff_coe_eq]
          · simp
          · intro x; simp [h1] }
    have hfib : ∀ u : S, Fintype.card (Fiber u) = 2 ^ Module.finrank (ZMod 2) V - 2 ^ k := by
      intro u
      have hsub := Fintype.card_subtype_compl
        (fun w : V ↦ w ∈ Submodule.span (ZMod 2) (Set.range u.1))
      have hsp : Fintype.card (Submodule.span (ZMod 2) (Set.range u.1)) = 2 ^ k := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2,
          finrank_span_eq_card u.2, Fintype.card_fin]
      have hV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
      dsimp only [Fiber]
      rw [hsub, hV, hsp]
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [ih, Finset.prod_range_succ]

/-- Number of $n \times \ell$ matrices over $\mathbb{F}_2$ of rank $\ell$. -/
theorem card_matrix_rank_eq {n ℓ : ℕ} :
    (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ M.rank = ℓ).card =
      ∏ i ∈ Finset.range ℓ, (2 ^ n - 2 ^ i) := by
  classical
  let eqv : {M : Matrix (Fin n) (Fin ℓ) (ZMod 2) // M.rank = ℓ} ≃
      {v : Fin ℓ → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) v} :=
    { toFun := fun M ↦ ⟨fun j i ↦ M.1 i j,
        (rank_eq_iff_linearIndependent_cols M.1).mp M.2⟩
      invFun := fun v ↦ ⟨Matrix.of fun i j ↦ v.1 j i,
        (rank_eq_iff_linearIndependent_cols (Matrix.of fun i j ↦ v.1 j i)).mpr v.2⟩
      left_inv := fun _ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, ← Nat.card_eq_fintype_card,
    card_linearIndependent_fin, Module.finrank_fin_fun]

/-- Number of full-rank $\ell \times \ell$ matrices over $\mathbb{F}_2$,
$|\mathrm{GL}_\ell(\mathbb{F}_2)| = \prod_{i=0}^{\ell-1} (2^\ell - 2^i)$. -/
def fullRankCount (ℓ : ℕ) : ℕ :=
  ∏ i ∈ Finset.range ℓ, (2 ^ ℓ - 2 ^ i)

/-- Definitional unfolding of `fullRankCount`. -/
theorem fullRankCount_def (ℓ : ℕ) :
    fullRankCount ℓ = ∏ i ∈ Finset.range ℓ, (2 ^ ℓ - 2 ^ i) := by
  rfl

/-- Positivity of `fullRankCount ℓ`. -/
theorem fullRankCount_pos (ℓ : ℕ) : 0 < fullRankCount ℓ := by
  rw [fullRankCount_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hilt : i < ℓ := Finset.mem_range.mp hi
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hilt)

/-- Number of $\ell \times \ell$ matrices over $\mathbb{F}_2$ of rank $\ell$ with a fixed
$j_0$-th column equal to $e_{j_0}$. -/
def fixedColCount (ℓ : ℕ) (j₀ : Fin ℓ) : ℕ :=
  (Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) ↦
    B.rank = ℓ ∧ ∀ r, B r j₀ = (Pi.single j₀ 1 : Fin ℓ → ZMod 2) r).card

/-- Definitional unfolding of `fixedColCount`. -/
theorem fixedColCount_def (ℓ : ℕ) (j₀ : Fin ℓ) :
    fixedColCount ℓ j₀ =
      (Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) ↦
        B.rank = ℓ ∧ ∀ r, B r j₀ = (Pi.single j₀ 1 : Fin ℓ → ZMod 2) r).card := by
  rfl

/-- Positivity of `fixedColCount ℓ j₀`, witnessed by the identity matrix. -/
theorem fixedColCount_pos (ℓ : ℕ) (j₀ : Fin ℓ) : 0 < fixedColCount ℓ j₀ := by
  rw [fixedColCount_def]
  refine Finset.card_pos.mpr ⟨(1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2)), ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [Matrix.rank_one, Fintype.card_fin]
  · intro r
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]

private lemma exists_linearEquiv_single_eq {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] {ℓ : ℕ} (hdim : Module.finrank (ZMod 2) U = ℓ)
    (j₀ : Fin ℓ) {x : U} (hx : x ≠ 0) :
    ∃ e : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] U, e (Pi.single j₀ 1) = x := by
  classical
  have hs : LinearIndepOn (ZMod 2) id ({x} : Set U) := LinearIndepOn.singleton hx
  let b := Module.Basis.extend hs
  let I := hs.extend (Set.subset_univ _)
  let _ : Fintype I := Fintype.ofFinite I
  let p₀ : I := ⟨x, hs.subset_extend _ rfl⟩
  have hcard : Fintype.card I = Fintype.card (Fin ℓ) := by
    rw [← Module.finrank_eq_card_basis b, hdim, Fintype.card_fin]
  let σ₀ := Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard] :
    Fintype.card {j : Fin ℓ // j ≠ j₀} = Fintype.card {p : I // p ≠ p₀})
  let σ : Fin ℓ ≃ I :=
    { toFun := fun j ↦ if hj : j = j₀ then p₀ else (σ₀ ⟨j, hj⟩).1
      invFun := fun p ↦ if hp : p = p₀ then j₀ else (σ₀.symm ⟨p, hp⟩).1
      left_inv := fun j ↦ by
        by_cases hj : j = j₀ <;> [simp [hj]; simp [hj, (σ₀ ⟨j, hj⟩).2]]
      right_inv := fun p ↦ by
        by_cases hp : p = p₀ <;> [simp [hp]; simp [hp, (σ₀.symm ⟨p, hp⟩).2]] }
  let b' : Module.Basis (Fin ℓ) (ZMod 2) U := b.reindex σ.symm
  refine ⟨b'.equivFun.symm, ?_⟩
  rw [Module.Basis.equivFun_symm_apply]
  have hsing : ∑ j : Fin ℓ, (Pi.single j₀ 1 : Fin ℓ → ZMod 2) j • b' j = b' j₀ := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp
  rw [hsing]
  change (b.reindex σ.symm) j₀ = x
  rw [Module.Basis.reindex_apply]
  simp only [Equiv.symm_symm]
  have hσj : σ j₀ = p₀ := by simp [σ]
  rw [hσj]
  exact Module.Basis.extend_apply_self hs p₀

private def colSpanEquiv {n ℓ : ℕ} (L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2))
    (e : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] L.submodule) :
    {M : Matrix (Fin n) (Fin ℓ) (ZMod 2) // colSpan M = L.submodule} ≃
      {B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) // B.rank = ℓ} :=
  have hmem : ∀ {M : Matrix (Fin n) (Fin ℓ) (ZMod 2)},
      colSpan M = L.submodule → ∀ j : Fin ℓ, (fun i ↦ M i j) ∈ L.submodule := fun {M} h j ↦
    h ▸ col_mem_colSpan M j
  { toFun := fun M ↦
      ⟨Matrix.of fun r j ↦ e.symm ⟨fun i ↦ M.1 i j, hmem M.2 j⟩ r, by
        rw [rank_eq_iff_linearIndependent_cols]
        have hli : LinearIndependent (ZMod 2) (fun j ↦ fun i ↦ M.1 i j) :=
          (rank_eq_iff_linearIndependent_cols M.1).mp
            (by rw [← finrank_colSpan_eq_rank, M.2, L.finrank_submodule])
        have hli_sub : LinearIndependent (ZMod 2)
            (fun j : Fin ℓ ↦ (⟨fun i ↦ M.1 i j, hmem M.2 j⟩ : L.submodule)) :=
          (LinearMap.linearIndependent_iff L.submodule.subtype L.submodule.ker_subtype).mp hli
        exact (LinearMap.linearIndependent_iff e.symm.toLinearMap
          (LinearEquiv.ker e.symm)).mpr hli_sub⟩
    invFun := fun B ↦
      ⟨Matrix.of fun i j ↦ (e (fun r ↦ B.1 r j)).1 i, by
        let M' : Matrix (Fin n) (Fin ℓ) (ZMod 2) :=
          Matrix.of fun i j ↦ (e (fun r ↦ B.1 r j)).1 i
        have hle : colSpan M' ≤ L.submodule := by
          rw [colSpan_def, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact (e (fun r ↦ B.1 r j)).2
        have hli_B : LinearIndependent (ZMod 2) (fun j ↦ fun r ↦ B.1 r j) :=
          (rank_eq_iff_linearIndependent_cols B.1).mp B.2
        have hli_sub : LinearIndependent (ZMod 2) (fun j ↦ e (fun r ↦ B.1 r j)) :=
          (LinearMap.linearIndependent_iff e.toLinearMap (LinearEquiv.ker e)).mpr hli_B
        have hli_M : LinearIndependent (ZMod 2) (fun j ↦ fun i ↦ M' i j) :=
          (LinearMap.linearIndependent_iff L.submodule.subtype L.submodule.ker_subtype).mpr
            hli_sub
        have hdim : Module.finrank (ZMod 2) (colSpan M') = Module.finrank (ZMod 2) L.submodule := by
          rw [finrank_colSpan_eq_rank, (rank_eq_iff_linearIndependent_cols M').mpr hli_M,
            L.finrank_submodule]
        exact Submodule.eq_of_le_of_finrank_eq hle hdim⟩
    left_inv := fun M ↦ Subtype.ext (Matrix.ext fun i j ↦ by
      change (e (fun r ↦ e.symm ⟨fun i' ↦ M.1 i' j, hmem M.2 j⟩ r)).1 i = M.1 i j
      exact congrFun (congrArg Subtype.val (e.apply_symm_apply _)) i)
    right_inv := fun B ↦ Subtype.ext (Matrix.ext fun r j ↦ by
      change e.symm ⟨fun i ↦ (e (fun r' ↦ B.1 r' j)).1 i, (e (fun r' ↦ B.1 r' j)).2⟩ r =
        B.1 r j
      exact congrFun (e.symm_apply_apply _) r) }

/-- Fiber cardinality: for any $L \in \sqbinom{\mathbb{F}_2^n}{\ell}$, the number of matrices
$M \in M_{n \times \ell}(\mathbb{F}_2)$ with $\mathrm{colspan}(M) = L$ equals
`fullRankCount ℓ`. -/
theorem card_colSpan_eq {n ℓ : ℕ} (L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2))
    [DecidablePred fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ colSpan M = L.submodule] :
    (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
      colSpan M = L.submodule).card = fullRankCount ℓ := by
  classical
  rw [Finset.filter_congr_decidable]
  let e : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] L.submodule :=
    LinearEquiv.ofFinrankEq (Fin ℓ → ZMod 2) L.submodule
      (by rw [Module.finrank_fin_fun, L.finrank_submodule])
  rw [← Fintype.card_subtype, Fintype.card_congr (colSpanEquiv L e), Fintype.card_subtype,
    card_matrix_rank_eq, fullRankCount_def]

/-- Fiber cardinality with a fixed nonzero column $j_0$: for any
$L \in \sqbinom{\mathbb{F}_2^n}{\ell}$ and $x \in L \setminus \{0\}$, the number of matrices
$M \in M_{n \times \ell}(\mathbb{F}_2)$ with $\mathrm{col}_{j_0}(M) = x$ and
$\mathrm{colspan}(M) = L$ equals `fixedColCount ℓ j₀`. -/
theorem card_col_eq_and_colSpan_eq {n ℓ : ℕ}
    (L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2)) (j₀ : Fin ℓ)
    {x : Fin n → ZMod 2} (hx0 : x ≠ 0) (hxL : x ∈ L.submodule)
    [DecidablePred fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
      (∀ i, M i j₀ = x i) ∧ colSpan M = L.submodule] :
    (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
      (∀ i, M i j₀ = x i) ∧ colSpan M = L.submodule).card = fixedColCount ℓ j₀ := by
  classical
  rw [Finset.filter_congr_decidable, fixedColCount_def]
  have hxL_ne : (⟨x, hxL⟩ : L.submodule) ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  obtain ⟨e, he⟩ := exists_linearEquiv_single_eq L.finrank_submodule j₀ hxL_ne
  let eqvBase := colSpanEquiv L e
  have hcol_iff : ∀ M : {M : Matrix (Fin n) (Fin ℓ) (ZMod 2) // colSpan M = L.submodule},
      (∀ i, M.1 i j₀ = x i) ↔
        ∀ r, (eqvBase M).1 r j₀ = (Pi.single j₀ 1 : Fin ℓ → ZMod 2) r := fun M ↦ by
    constructor
    · intro h r
      have hmem : (fun i ↦ M.1 i j₀) ∈ L.submodule :=
        (SetLike.ext_iff.mp M.2 _).mp (col_mem_colSpan M.1 j₀)
      have hsub : (⟨fun i ↦ M.1 i j₀, hmem⟩ : L.submodule) = ⟨x, hxL⟩ :=
        Subtype.ext (funext h)
      change e.symm ⟨fun i ↦ M.1 i j₀, hmem⟩ r = (Pi.single j₀ 1 : Fin ℓ → ZMod 2) r
      rw [hsub, ← he, e.symm_apply_apply]
    · intro h i
      have hM : eqvBase.symm (eqvBase M) = M := eqvBase.left_inv M
      have hBj : (fun r ↦ (eqvBase M).1 r j₀) = (Pi.single j₀ 1 : Fin ℓ → ZMod 2) := funext h
      have hval := congrFun (congrArg Subtype.val hM)
      have hcol := congrFun (hval i) j₀
      change (e (fun r ↦ (eqvBase M).1 r j₀)).1 i = M.1 i j₀ at hcol
      rw [hBj, he] at hcol
      exact hcol.symm
  let eqv :
      {M : Matrix (Fin n) (Fin ℓ) (ZMod 2) // (∀ i, M i j₀ = x i) ∧ colSpan M = L.submodule} ≃
        {B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) //
          B.rank = ℓ ∧ ∀ r, B r j₀ = (Pi.single j₀ 1 : Fin ℓ → ZMod 2) r} :=
    { toFun := fun M ↦ ⟨(eqvBase ⟨M.1, M.2.2⟩).1, (eqvBase ⟨M.1, M.2.2⟩).2,
        (hcol_iff ⟨M.1, M.2.2⟩).mp M.2.1⟩
      invFun := fun B ↦ ⟨(eqvBase.symm ⟨B.1, B.2.1⟩).1,
        (hcol_iff (eqvBase.symm ⟨B.1, B.2.1⟩)).mpr (by simpa using B.2.2),
        (eqvBase.symm ⟨B.1, B.2.1⟩).2⟩
      left_inv := fun M ↦ Subtype.ext (by simp)
      right_inv := fun B ↦ Subtype.ext (by simp) }
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_subtype]

/-- Relation between `fullRankCount ℓ` and `fixedColCount ℓ j₀`:
`fullRankCount ℓ = (2 ^ ℓ - 1) * fixedColCount ℓ j₀`. -/
theorem fullRankCount_eq_mul_fixedColCount (ℓ : ℕ) (j₀ : Fin ℓ) :
    fullRankCount ℓ = (2 ^ ℓ - 1) * fixedColCount ℓ j₀ := by
  classical
  let Ltop : Grassmannian (ZMod 2) ℓ (Fin ℓ → ZMod 2) :=
    Grassmannian.ofFinrankEq (Module.finrank_fin_fun (ZMod 2))
  have hLtop_sub : Ltop.submodule = ⊤ := Grassmannian.ofFinrankEq_submodule _
  have hcol_top : ∀ B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2),
      colSpan B = Ltop.submodule ↔ B.rank = ℓ := fun B ↦ by
    rw [hLtop_sub]
    refine ⟨fun h ↦ by rw [← finrank_colSpan_eq_rank, h, finrank_top, Module.finrank_fin_fun],
      fun h ↦ Submodule.eq_top_of_finrank_eq ?_⟩
    rw [finrank_colSpan_eq_rank, h, Module.finrank_fin_fun]
  let nz : Finset (Fin ℓ → ZMod 2) := Finset.univ.erase 0
  have hnz_card : nz.card = 2 ^ ℓ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      ZMod.card 2, Fintype.card_fin]
  have hsub : ∀ B ∈ Finset.univ.filter (fun B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) ↦ B.rank = ℓ),
      (fun r ↦ B r j₀) ∈ nz := fun B hB ↦ by
    rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
    intro h0
    have hli := (rank_eq_iff_linearIndependent_cols B).mp (Finset.mem_filter.mp hB).2
    exact hli.ne_zero j₀ h0
  have hpart : (Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) ↦ B.rank = ℓ).card =
      ∑ y ∈ nz, (Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) ↦
        (∀ r, B r j₀ = y r) ∧ B.rank = ℓ).card := by
    have hsum := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) ↦ B.rank = ℓ)
      nz (fun B r ↦ B r j₀)
    rw [Finset.filter_true_of_mem hsub] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    ext B
    simp [Finset.mem_filter, and_comm, funext_iff]
  have heach : ∀ y ∈ nz,
      (Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) ↦
        (∀ r, B r j₀ = y r) ∧ B.rank = ℓ).card = fixedColCount ℓ j₀ := fun y hy ↦ by
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    have hcard := card_col_eq_and_colSpan_eq Ltop j₀ hy0 (by rw [hLtop_sub]; trivial)
    simpa only [hcol_top] using hcard
  rw [← card_colSpan_eq Ltop]
  have hfilt_eq :
      (Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) ↦ colSpan B = Ltop.submodule) =
        Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) ↦ B.rank = ℓ := by
    ext B; simp [hcol_top]
  rw [hfilt_eq, hpart, Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hnz_card]

end FiberUniformity

section RankDensityAndExpect

/-- Full-rank matrix density $c(n, \ell) = \prod_{i=0}^{\ell-1} (1 - 2^{i - n})$. -/
def bilinRankDensity (n ℓ : ℕ) : ℝ :=
  ∏ i ∈ Finset.range ℓ, (1 - (2 : ℝ) ^ ((i : ℤ) - n))

/-- Definitional unfolding of `bilinRankDensity`. -/
theorem bilinRankDensity_def (n ℓ : ℕ) :
    bilinRankDensity n ℓ = ∏ i ∈ Finset.range ℓ, (1 - (2 : ℝ) ^ ((i : ℤ) - n)) := by
  rfl

/-- Nonnegativity of `bilinRankDensity`. -/
theorem bilinRankDensity_nonneg (n ℓ : ℕ) : 0 ≤ bilinRankDensity n ℓ := by
  rw [bilinRankDensity_def]
  by_cases h : ℓ ≤ n
  · refine Finset.prod_nonneg fun i hi ↦ ?_
    have hilt : i < ℓ := Finset.mem_range.mp hi
    have hpow : (2 : ℝ) ^ ((i : ℤ) - n) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (i : ℤ) - n ≤ 0)
    linarith
  · have hn : n ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
    rw [Finset.prod_eq_zero hn (by simp)]

/-- Positivity of `bilinRankDensity` when $\ell \le n$. -/
theorem bilinRankDensity_pos {n ℓ : ℕ} (hℓn : ℓ ≤ n) : 0 < bilinRankDensity n ℓ := by
  rw [bilinRankDensity_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hilt : i < ℓ := Finset.mem_range.mp hi
  have hpow : (2 : ℝ) ^ ((i : ℤ) - n) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (i : ℤ) - n ≤ -1)
  norm_num at hpow
  linarith

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    ∏ i ∈ s, a i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs1 : ∏ i ∈ s, a i ≤ 1 :=
      ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, a i :=
      Finset.prod_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Upper bound `bilinRankDensity n ℓ ≤ 1`. -/
theorem bilinRankDensity_le_one (n ℓ : ℕ) : bilinRankDensity n ℓ ≤ 1 := by
  rw [bilinRankDensity_def]
  by_cases h : ℓ ≤ n
  · refine prod_le_one_of_nonneg (Finset.range ℓ) _ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
    · have hilt : i < ℓ := Finset.mem_range.mp hi
      have hpow : (2 : ℝ) ^ ((i : ℤ) - n) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (i : ℤ) - n ≤ 0)
      linarith
    · have hpow : 0 ≤ (2 : ℝ) ^ ((i : ℤ) - n) := zpow_nonneg (by norm_num) _
      linarith
  · have hn : n ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
    rw [Finset.prod_eq_zero hn (by simp)]
    norm_num

private lemma weierstrass_prod_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith [mul_nonneg hx0 hs0]

/-- Lower bound `3 / 4 ≤ bilinRankDensity n ℓ` whenever $\ell + 2 \le n$. -/
theorem three_fourths_le_bilinRankDensity {n ℓ : ℕ} (h : ℓ + 2 ≤ n) :
    (3 : ℝ) / 4 ≤ bilinRankDensity n ℓ := by
  rw [bilinRankDensity_def]
  have hweier := weierstrass_prod_ge (Finset.range ℓ) (fun i ↦ (2 : ℝ) ^ ((i : ℤ) - n))
    (fun _ _ ↦ zpow_nonneg (by norm_num) _)
    (fun i hi ↦ by
      have hilt : i < ℓ := Finset.mem_range.mp hi
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (i : ℤ) - n ≤ 0))
  have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range k, (2 : ℝ) ^ i = (2 : ℝ) ^ k - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hsum_eq : ∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ ((i : ℤ) - n) =
      ((2 : ℝ) ^ ℓ - 1) * (2 : ℝ) ^ (-(n : ℤ)) := by
    calc ∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ ((i : ℤ) - n)
        = ∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ i * (2 : ℝ) ^ (-(n : ℤ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_eq_add_neg (i : ℤ) n, zpow_add₀ (by norm_num), zpow_natCast]
      _ = (∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ i) * (2 : ℝ) ^ (-(n : ℤ)) := by
          rw [Finset.sum_mul]
      _ = ((2 : ℝ) ^ ℓ - 1) * (2 : ℝ) ^ (-(n : ℤ)) := by rw [hgeom ℓ]
  have hsum_le : ∑ i ∈ Finset.range ℓ, (2 : ℝ) ^ ((i : ℤ) - n) ≤ 1 / 4 := by
    rw [hsum_eq]
    have h1 : ((2 : ℝ) ^ ℓ - 1) * (2 : ℝ) ^ (-(n : ℤ)) ≤
        (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(n : ℤ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg (by norm_num) _)
    have h2 : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ ((ℓ : ℤ) - n) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← sub_eq_add_neg (ℓ : ℤ) n]
    have h3 : (2 : ℝ) ^ ((ℓ : ℤ) - n) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    norm_num at h3
    linarith
  linarith

private lemma bilinRankDensity_eq_card_div {n ℓ : ℕ} (hℓn : ℓ ≤ n) :
    bilinRankDensity n ℓ =
      ((Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ M.rank = ℓ).card : ℝ) /
        (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ) := by
  rw [bilinRankDensity_def, card_matrix_rank_eq]
  have hcardM : (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ) = (2 : ℝ) ^ (n * ℓ) := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
    push_cast
    rfl
  rw [hcardM, show (2 : ℝ) ^ (n * ℓ) = ∏ _i ∈ Finset.range ℓ, (2 : ℝ) ^ n by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hilt : i < ℓ := Finset.mem_range.mp hi
  have hle : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.cast_sub hle]
  push_cast
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [sub_div, div_self h2n, sub_eq_add_neg (i : ℤ) n, zpow_add₀ (by norm_num), zpow_natCast,
    zpow_neg, zpow_natCast, div_eq_mul_inv]

private def mkGrass {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) (h : M.rank = ℓ) :
    Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) :=
  ⟨colSpan M, ⟨Module.Finite.of_finite, (finrank_colSpan_eq_rank M).trans h⟩⟩

private def toGrassmannian {n ℓ : ℕ} (L₀ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2))
    (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) :=
  @dite _ (M.rank = ℓ) (Classical.dec _) (fun h ↦ mkGrass M h) (fun _ ↦ L₀)

private lemma toGrassmannian_of_rank {n ℓ : ℕ} (L₀ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2))
    {M : Matrix (Fin n) (Fin ℓ) (ZMod 2)} (h : M.rank = ℓ) :
    toGrassmannian L₀ M = mkGrass M h := by
  rw [toGrassmannian]
  exact dite_eq_left h

/-- Fiberwise cardinality identity: counting full-rank matrices satisfying `p M` by summing
uniform fibers over subspaces `L` satisfying `q L`. -/
private lemma card_filter_rank_eq_fiberwise {n ℓ : ℕ}
    (p : Matrix (Fin n) (Fin ℓ) (ZMod 2) → Prop) [DecidablePred p]
    (q : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → Prop) [DecidablePred q]
    (k : ℕ) (L₀ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2))
    (hp_imp : ∀ (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) (h : M.rank = ℓ), p M → q (mkGrass M h))
    (hfiber : ∀ L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2), q L →
      (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
        p M ∧ colSpan M = L.submodule).card = k) :
    (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ p M ∧ M.rank = ℓ).card =
      k * (Finset.univ.filter q).card := by
  classical
  let s := Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ p M ∧ M.rank = ℓ
  let t := Finset.univ.filter q
  let toL := toGrassmannian L₀
  have hmaps : ∀ M ∈ s, toL M ∈ t := fun M hM ↦ by
    have hM' := (Finset.mem_filter.mp hM).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [show toL M = mkGrass M hM'.2 from toGrassmannian_of_rank L₀ hM'.2]
    exact hp_imp M hM'.2 hM'.1
  have hsum := Finset.sum_card_fiberwise_eq_card_filter s t toL
  rw [Finset.filter_true_of_mem hmaps] at hsum
  rw [← hsum]
  have heach : ∀ L ∈ t, (s.filter fun M ↦ toL M = L).card = k := fun L hL ↦ by
    have hqL : q L := (Finset.mem_filter.mp hL).2
    have hflt : s.filter (fun M ↦ toL M = L) =
        Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          p M ∧ colSpan M = L.submodule) := by
      ext M
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hpM, hM⟩, hto⟩
        rw [show toL M = mkGrass M hM from toGrassmannian_of_rank L₀ hM] at hto
        exact ⟨hpM, congrArg Grassmannian.submodule hto⟩
      · rintro ⟨hpM, hspan⟩
        have hr : M.rank = ℓ := by rw [← finrank_colSpan_eq_rank, hspan, L.finrank_submodule]
        refine ⟨⟨hpM, hr⟩, ?_⟩
        rw [show toL M = mkGrass M hr from toGrassmannian_of_rank L₀ hr]
        exact Grassmannian.ext hspan
    rw [hflt, Finset.filter_congr_decidable, hfiber L hqL]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_matrix_rank_eq_mul_card_grassmannian {n ℓ : ℕ} (hℓn : ℓ ≤ n) :
    (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ M.rank = ℓ).card =
      fullRankCount ℓ * Fintype.card (Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2)) := by
  classical
  obtain ⟨W₀, -, hW₀⟩ := Submodule.exists_le_and_finrank_eq
    (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) (by simpa [Module.finrank_fin_fun] using hℓn)
  let L₀ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) := ⟨W₀, Module.Finite.of_finite, hW₀⟩
  have hfib := card_filter_rank_eq_fiberwise (n := n) (ℓ := ℓ)
    (fun _ ↦ True) (fun _ ↦ True) (fullRankCount ℓ) L₀
    (fun _ _ _ ↦ trivial)
    (fun L _ ↦ by simpa using card_colSpan_eq L)
  simpa using hfib

/-- Relation between `bilinRankDensity n ℓ`, `fullRankCount ℓ`, and the Grassmannian and matrix
space cardinalities when $\ell \le n$. -/
theorem bilinRankDensity_eq_fullRankCount_mul_card_div {n ℓ : ℕ} (hℓn : ℓ ≤ n) :
    bilinRankDensity n ℓ =
      ((fullRankCount ℓ : ℝ) *
        (Fintype.card (Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2)) : ℝ)) /
        (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ) := by
  rw [bilinRankDensity_eq_card_div hℓn, card_matrix_rank_eq_mul_card_grassmannian hℓn, Nat.cast_mul]

/-- Expectation of the bilinear lift $f^\star$:
$\mathbb{E}_{M \in M_{n \times \ell}(\mathbb{F}_2)}[f^\star(M)] = c(n, \ell) \mathbb{E}[f]$. -/
theorem bilinExpect_bilinLift {n ℓ : ℕ}
    (f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ) :
    bilinExpect (bilinLift f) = bilinRankDensity n ℓ * expect f := by
  classical
  by_cases hℓn : ℓ ≤ n
  · obtain ⟨W₀, -, hW₀⟩ := Submodule.exists_le_and_finrank_eq
      (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) (by simpa [Module.finrank_fin_fun] using hℓn)
    let L₀ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) := ⟨W₀, Module.Finite.of_finite, hW₀⟩
    have hsplit : ∑ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), bilinLift f M =
        ∑ M ∈ Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ M.rank = ℓ),
          bilinLift f M := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases h : M.rank = ℓ
      · simp [h]
      · simp [h, bilinLift_apply_of_rank_ne f h]
    let toL := toGrassmannian L₀
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ M.rank = ℓ)
      (t := (Finset.univ : Finset (Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2))))
      (g := toL) (fun _ _ ↦ Finset.mem_univ _) (bilinLift f)
    have heachL : ∀ L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2),
        ∑ M ∈ (Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ M.rank = ℓ)).filter
          (fun M ↦ toL M = L), bilinLift f M = (fullRankCount ℓ : ℝ) * f L := fun L ↦ by
      have hflt :
          (Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ M.rank = ℓ)).filter
            (fun M ↦ toL M = L) =
          Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
            colSpan M = L.submodule) := by
        ext M
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hM, hto⟩
          rw [show toL M = mkGrass M hM from toGrassmannian_of_rank L₀ hM] at hto
          exact congrArg Grassmannian.submodule hto
        · intro hcol
          have hr : M.rank = ℓ := by rw [← finrank_colSpan_eq_rank, hcol, L.finrank_submodule]
          refine ⟨hr, ?_⟩
          rw [show toL M = mkGrass M hr from toGrassmannian_of_rank L₀ hr]
          exact Grassmannian.ext hcol
      rw [hflt]
      have hconst : ∀ M ∈ Finset.univ.filter
          (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ colSpan M = L.submodule),
          bilinLift f M = f L := fun M hM ↦
        bilinLift_apply_of_colSpan f (Finset.mem_filter.mp hM).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_colSpan_eq L, nsmul_eq_mul]
    have hsum_M : ∑ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), bilinLift f M =
        (fullRankCount ℓ : ℝ) * ∑ L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2), f L := by
      rw [hsplit, ← hfib]
      simp_rw [heachL, ← Finset.mul_sum]
    have hcardG_pos : (0 : ℝ) < (Fintype.card (Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2)) : ℝ) := by
      apply card_grassmannian_pos_real
      simpa [Module.finrank_fin_fun] using hℓn
    rw [bilinExpect_def, expect_def, hsum_M, bilinRankDensity_eq_fullRankCount_mul_card_div hℓn]
    field_simp [hcardG_pos.ne']
  · have hnℓ : n < ℓ := by omega
    have hzero_M : ∀ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), bilinLift f M = 0 := fun M ↦
      bilinLift_apply_of_rank_ne f (fun h ↦ by have := M.rank_le_height; omega)
    have hdens0 : bilinRankDensity n ℓ = 0 := by
      rw [bilinRankDensity_def]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hnℓ) (by simp)
    rw [bilinExpect_def, hdens0, zero_mul]
    simp [hzero_M]

end RankDensityAndExpect

section PseudorandomnessAndHypercontractivity

private lemma ratio_le_of_fiberwise {n ℓ : ℕ}
    (p : Matrix (Fin n) (Fin ℓ) (ZMod 2) → Prop) [DecidablePred p]
    (q : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → Prop) [DecidablePred q]
    (f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ)
    (k : ℕ) (hk : 0 < k) (L₀ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2))
    (hf_bool : ∀ L, f L = 0 ∨ f L = 1)
    (hQ_pos : 0 < (Finset.univ.filter q).card)
    (hp_imp : ∀ (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) (h : M.rank = ℓ), p M → q (mkGrass M h))
    (hfiber : ∀ L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2), q L →
      (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
        p M ∧ colSpan M = L.submodule).card = k)
    (hrank : ∀ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), bilinLift f M = 1 → M.rank = ℓ)
    [DecidablePred fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ p M ∧ bilinLift f M = 1] :
    ((Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
        p M ∧ bilinLift f M = 1).card : ℝ) /
      ((Finset.univ.filter p).card : ℝ) ≤
      ((Finset.univ.filter q).card : ℝ)⁻¹ * ∑ L ∈ Finset.univ.filter q, f L := by
  classical
  let denom := Finset.univ.filter p
  let denomFull := Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ p M ∧ M.rank = ℓ
  let numer := Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
    p M ∧ bilinLift f M = 1
  have hdenom_sub : denomFull ⊆ denom := fun M hM ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2.1⟩
  have hdenom_card : denomFull.card = k * (Finset.univ.filter q).card :=
    card_filter_rank_eq_fiberwise p q k L₀ hp_imp hfiber
  have hnumer_flt : numer = Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
      (p M ∧ bilinLift f M = 1) ∧ M.rank = ℓ := by
    ext M
    simp only [numer, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h, hrank M h.2⟩, fun h ↦ h.1⟩
  have hnumer_card : numer.card = k * (Finset.univ.filter fun L ↦ q L ∧ f L = 1).card := by
    rw [hnumer_flt]
    refine card_filter_rank_eq_fiberwise _ _ k L₀ (fun M hM ⟨hpM, h1⟩ ↦ ?_)
      (fun L ⟨hqL, hf1⟩ ↦ ?_)
    · rw [bilinLift_apply_of_rank f hM] at h1
      exact ⟨hp_imp M hM hpM, by simpa [mkGrass] using h1⟩
    · have hflt : (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          (p M ∧ bilinLift f M = 1) ∧ colSpan M = L.submodule) =
          Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
            p M ∧ colSpan M = L.submodule := by
        ext M
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
          fun ⟨hpM, hs⟩ ↦ ⟨⟨hpM, by rw [bilinLift_apply_of_colSpan f hs, hf1]⟩, hs⟩⟩
      rw [hflt, hfiber L hqL]
  have hdenomFull_pos : (0 : ℝ) < (denomFull.card : ℝ) := by
    rw [hdenom_card]
    exact_mod_cast Nat.mul_pos hk hQ_pos
  have hsum_f : ((Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) ↦
        q L ∧ f L = 1).card : ℝ) = ∑ L ∈ Finset.univ.filter q, f L := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    by_cases hqL : q L <;> rcases hf_bool L with h | h <;> simp [hqL, h]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  calc (numer.card : ℝ) / (denom.card : ℝ)
      ≤ (numer.card : ℝ) / (denomFull.card : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdenomFull_pos
          (Nat.cast_le.mpr (Finset.card_le_card hdenom_sub))
    _ = ((k : ℝ) * ∑ L ∈ Finset.univ.filter q, f L) /
        ((k : ℝ) * ((Finset.univ.filter q).card : ℝ)) := by
        rw [hnumer_card, hdenom_card, Nat.cast_mul, Nat.cast_mul, hsum_f]
    _ = ((Finset.univ.filter q).card : ℝ)⁻¹ * ∑ L ∈ Finset.univ.filter q, f L := by
        field_simp [hk_pos.ne']

/-- Fiber-uniformity transfer (`\label{fact:global}`, sharp $\eta$ version):
if $1 \le \ell \le n$ and $f \colon \sqbinom{\mathbb{F}_2^n}{\ell} \to \{0, 1\}$ is
$(1, \eta)$-global, then $f^\star = \mathrm{bilinLift}\,f$ is $(1, \eta)$-pseudorandom on
$M_{n \times \ell}(\mathbb{F}_2)$. -/
theorem bilinLift_isLevelOnePseudorandom_eta {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) {η : ℝ}
    {f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ}
    (hf_bool : ∀ L, f L = 0 ∨ f L = 1) (hf_global : IsOneGlobal η f) :
    IsLevelOnePseudorandom η (bilinLift f) := by
  classical
  have hf_nn : ∀ L, 0 ≤ f L := fun L ↦ by rcases hf_bool L with h | h <;> linarith
  have hx₀ : (Pi.single ⟨0, by omega⟩ (1 : ZMod 2) : Fin n → ZMod 2) ≠ 0 := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩
    simp at this
  have hη : 0 ≤ η := (muPoint_nonneg hf_nn _).trans ((isOneGlobal_iff.mp hf_global).1 _ hx₀)
  obtain ⟨W₀, -, hW₀⟩ := Submodule.exists_le_and_finrank_eq
    (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) (by simpa [Module.finrank_fin_fun] using hℓn)
  let L₀ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) := ⟨W₀, Module.Finite.of_finite, hW₀⟩
  have hrank_of_lift : ∀ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), bilinLift f M = 1 → M.rank = ℓ :=
    fun M h1 ↦ by
      by_contra hne
      rw [bilinLift_apply_of_rank_ne f hne] at h1
      norm_num at h1
  rw [isLevelOnePseudorandom_iff]
  constructor
  · intro j₀ x
    by_cases hx : x = 0
    · have hnum0 : (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          (∀ i, M i j₀ = x i) ∧ bilinLift f M = 1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro M _ ⟨hcol, h1⟩
        have hli_not : ¬ LinearIndependent (ZMod 2) (fun j : Fin ℓ ↦ fun i ↦ M i j) := fun hli ↦
          hli.ne_zero j₀ (funext fun i ↦ (hcol i).trans (congrFun hx i))
        exact hli_not ((rank_eq_iff_linearIndependent_cols M).mp (hrank_of_lift M h1))
      rw [hnum0, Nat.cast_zero, zero_div]
      exact hη
    · have hG_pos : 0 < (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) ↦
          x ∈ L.submodule).card := by
        rw [card_grassmannian_mem hℓ hx, Module.finrank_fin_fun]
        exact Nat.qBinom_pos 2 (by omega)
      have hrat := ratio_le_of_fiberwise (fun M ↦ ∀ i, M i j₀ = x i)
        (fun L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) ↦ x ∈ L.submodule)
        f (fixedColCount ℓ j₀) (fixedColCount_pos ℓ j₀) L₀ hf_bool hG_pos
        (fun M _ hcol ↦ by
          have hxcol : x = fun i ↦ M i j₀ := funext fun i ↦ (hcol i).symm
          change x ∈ colSpan M
          exact hxcol ▸ col_mem_colSpan M j₀)
        (fun L hxL ↦ card_col_eq_and_colSpan_eq L j₀ hx hxL) hrank_of_lift
      have hmu : muPoint f x ≤ η := (isOneGlobal_iff.mp hf_global).1 x hx
      rw [muPoint_def] at hmu
      exact hrat.trans hmu
  · intro W hW
    by_cases hℓ_eq : ℓ = n
    · have hnum0 : (@Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
          (fun M ↦ (∀ j, (fun i ↦ M i j) ∈ W) ∧ bilinLift f M = 1)
          (Classical.decPred _) Finset.univ).card = 0 := by
        rw [Finset.filter_congr_decidable, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro M _ hM
        have hr := hrank_of_lift M hM.2
        have hle : colSpan M ≤ W := by
          rw [colSpan_def, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact hM.1 j
        have hdim := Submodule.finrank_mono hle
        rw [finrank_colSpan_eq_rank, hr, hℓ_eq] at hdim
        omega
      rw [hnum0, Nat.cast_zero, zero_div]
      exact hη
    · have hℓ_lt : ℓ < n := lt_of_le_of_ne hℓn hℓ_eq
      have hW' : Module.finrank (ZMod 2) W + 1 =
          Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
        rwa [Module.finrank_fin_fun]
      have hG_pos : 0 < (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) ↦
          L.submodule ≤ W).card := by
        rw [card_grassmannian_le_hyperplane hW', Module.finrank_fin_fun]
        exact Nat.qBinom_pos 2 (by omega)
      have hrat := ratio_le_of_fiberwise
        (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ ∀ j, (fun i ↦ M i j) ∈ W)
        (fun L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) ↦ L.submodule ≤ W)
        f (fullRankCount ℓ) (fullRankCount_pos ℓ) L₀ hf_bool hG_pos
        (fun M _ hMW ↦ by
          change colSpan M ≤ W
          rw [colSpan_def, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact hMW j)
        (fun L hLW ↦ by
          have hflt : (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
              (∀ j, (fun i ↦ M i j) ∈ W) ∧ colSpan M = L.submodule) =
              Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
                colSpan M = L.submodule := by
            ext M
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ hLW (h ▸ col_mem_colSpan M j), h⟩⟩
          rw [hflt, card_colSpan_eq L])
        hrank_of_lift
      have hmu : muHyperplane f W ≤ η := (isOneGlobal_iff.mp hf_global).2 W hW'
      rw [muHyperplane_def] at hmu
      convert hrat.trans hmu

/-- Fiber-uniformity transfer (`\label{fact:global}`, `main.tex:713-717`):
if $1 \le \ell < n$ and $f \colon \sqbinom{\mathbb{F}_2^n}{\ell} \to \{0, 1\}$ is
$(1, \eta)$-global, then $f^\star = \mathrm{bilinLift}\,f$ is
$(1, \eta + 2^{\ell + 1 - n})$-pseudorandom. -/
theorem bilinLift_isLevelOnePseudorandom {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) {η : ℝ}
    {f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ}
    (hf_bool : ∀ L, f L = 0 ∨ f L = 1) (hf_global : IsOneGlobal η f) :
    IsLevelOnePseudorandom (η + (2 : ℝ) ^ ((ℓ : ℤ) + 1 - n)) (bilinLift f) := by
  have hpr := bilinLift_isLevelOnePseudorandom_eta hℓ hℓn.le hf_bool hf_global
  have herr : (0 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℤ) + 1 - n) := zpow_nonneg (by norm_num) _
  rw [isLevelOnePseudorandom_iff] at hpr ⊢
  exact ⟨fun j₀ x ↦ (hpr.1 j₀ x).trans (by linarith),
    fun W hW ↦ (hpr.2 W hW).trans (by linarith)⟩

/-- Bilinear level-1 hypercontractive inequality (`\label{lem:lvl_1_bilinear}`,
`main.tex:720-725`): for $1 \le \ell$, any basis-invariant $(1, \eta)$-pseudorandom Boolean
function $f^\star \colon M_{n \times \ell}(\mathbb{F}_2) \to \{0, 1\}$ satisfies
$\mathbb{E}[(P_{=1} f^\star)^2] \le 2^{10} \eta^{1/4} \mathbb{E}[f^\star]$. -/
theorem bilinear_level_one_ineq {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {η : ℝ}
    {fstar : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ}
    (hf_bool : IsBooleanValued fstar) (hf_inv : IsBasisInvariant fstar)
    (hf_pr : IsLevelOnePseudorandom η fstar) :
    bilinExpect (fun M ↦ (bilinearLevelOneProj fstar M) ^ 2) ≤
      (2 : ℝ) ^ 10 * η ^ ((1 : ℝ) / 4) * bilinExpect fstar := by
  have hη : 0 ≤ η := by
    have h0 := (isLevelOnePseudorandom_iff.mp hf_pr).1 ⟨0, hℓ⟩ 0
    exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h0
  exact bilinear_level_one_l2_sq_le hη hf_bool hf_inv hf_pr

end PseudorandomnessAndHypercontractivity

end Papers.arxiv_2608_11320
