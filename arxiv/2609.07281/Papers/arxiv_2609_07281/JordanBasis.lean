module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Optimization.Control.Controllability.Hautus
public import Papers.arxiv_2609_07281.Defs

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.LinearAlgebra.End.JordanChain.Shift

/-!
# Complex Hurwitz–Imaginary Jordan Reduction, Small-Parameter Scaling, and Complex Lyapunov Theory

This module constructs the complex primary-Hurwitz plus imaginary-axis Jordan canonical form
reduction, the small-$\gamma$ diagonal scaling operators $\mathcal{L}(\gamma)$ and
$\mathscr{L}(\gamma)$, and the complex continuous-time Sylvester and Hurwitz Lyapunov solvability
and positivity infrastructure for the nested parametric Lyapunov equations.

## Main declarations

- `ImagBlockIdx`, `JordanTotalIdx`, `jordanNilpotentBlock`,
  `imagJordanBlock`, `closedLHPJordanMatrix`, `imagJordanScale`,
  `jordanScaleCal`, `jordanScaleScr`, `imagJordanScaleZero`,
  `Papers.«arxiv-2609.07281».jordanScaleScrZero`, `Papers.«arxiv-2609.07281».jordanHurwitzProj`.
- `Papers.«arxiv-2609.07281».jordanScaleCal_mul_closedLHPJordanMatrix_mul_inv`,
  `tendsto_jordanScaleScr_nhdsGT_zero`, `jordanScaleScrZero_ne_zero`,
  `Papers.«arxiv-2609.07281».tendsto_sqrt_smul_jordanScaleCal_mul_inv_jordanScaleScr_nhdsGT_zero`,
  `Papers.«arxiv-2609.07281».isControllable_hurwitzBlock_of_closedLHPJordanMatrix`,
  `Papers.«arxiv-2609.07281».isControllable_jordanNilpotentBlock_of_closedLHPJordanMatrix`.
- `ClosedLHPJordanReduction`, `IsControllableClosedLHP.jordanReduction`,
  `Papers.«arxiv-2609.07281».ClosedLHPJordanReduction.p₀_pos_iff_minEigenvalueRe_lt_zero`.
- `complexSylvesterCLM`, `complexSylvesterCLEOfDisjointSpectrum`,
  `Papers.«arxiv-2609.07281».tendsto_of_tendsto_complexSylvester`,
  `Papers.«arxiv-2609.07281».posSemidef_of_mul_add_mul_conjTranspose_eq`,
  `Papers.«arxiv-2609.07281».posDef_of_mul_add_mul_conjTranspose_eq_neg_mul_conjTranspose`,
  `Papers.«arxiv-2609.07281».isControllable_of_posDef_of_mul_add_mul_conjTranspose_eq`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Appendix B (lines 1060–1231): complex Jordan reduction, scaling operators $\mathcal{L}(\gamma)$
  and $\mathscr{L}(\gamma)$, PBH block controllability, Hurwitz Lyapunov positivity, and
  small-$\gamma$ scaling-ratio asymptotics.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2609_07281

private lemma mem_spectrum_of_eval_charpoly_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} {z : ℂ} (hz : M.charpoly.eval z = 0) : z ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [Matrix.eval_charpoly] at hz; convert hz using 2
private lemma charpoly_eq_prod_roots {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    M.charpoly = ∏ a ∈ M.charpoly.roots.toFinset, (X - C a) ^ M.charpoly.roots.count a :=
  ((IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic M)).trans
    (Finset.prod_multiset_map_count M.charpoly.roots (fun a : ℂ ↦ X - C a))

/-! ### 1. Complex Block-Diagonal Jordan Matrices and Small-Parameter Scaling Operators -/

section ComplexJordanBlocks

/-- Index type `Σ j : Fin (q i), Fin (p i j)` for the `i`-th imaginary-axis Jordan cluster. -/
abbrev ImagBlockIdx {s : ℕ} (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ) (i : Fin s) : Type :=
  Σ j : Fin (q i), Fin (p i j)
/-- Total complex Jordan coordinate index `Fin p₀ ⊕ Σ i : Fin s, ImagBlockIdx q p i`. -/
abbrev JordanTotalIdx (p₀ : ℕ) {s : ℕ} (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ) : Type :=
  Fin p₀ ⊕ Σ i : Fin s, ImagBlockIdx q p i
/-- Superdiagonal nilpotent matrix $N_i = \bigoplus_{j=1}^{q_i} N_{p_{ij}}$. -/
def jordanNilpotentBlock {s : ℕ} (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ) (i : Fin s) :
    Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ :=
  Matrix.of fun a b ↦ if a.1 = b.1 ∧ (a.2 : ℕ) + 1 = (b.2 : ℕ) then 1 else 0
/-- Imaginary-axis Jordan cluster matrix $J_i = \lambda_i I_{p_i} + N_i$. -/
def imagJordanBlock {s : ℕ} (lam : Fin s → ℂ) (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ)
    (i : Fin s) : Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ :=
  lam i • 1 + jordanNilpotentBlock q p i
/-- Full block-diagonal Jordan matrix $J = J_0 \oplus J_1 \oplus \cdots \oplus J_s$. -/
def closedLHPJordanMatrix {p₀ s : ℕ} (J₀ : Matrix (Fin p₀) (Fin p₀) ℂ) (lam : Fin s → ℂ)
    (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ) :
    Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ :=
  Matrix.fromBlocks J₀ 0 0 (Matrix.blockDiagonal' (imagJordanBlock lam q p))
/-- Diagonal scaling matrix $\mathcal{L}_i(\gamma)$ with entries $\gamma^{p_{ij} - 1 - k}$. -/
def imagJordanScale {s : ℕ} (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ) (i : Fin s) (γ : ℝ) :
    Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ :=
  Matrix.diagonal fun a ↦ (γ : ℂ) ^ (p i a.1 - 1 - (a.2 : ℕ))
/-- Calligraphic scaling matrix $\mathcal{L}(\gamma) = \gamma^{-1/2} I_{p_0} \oplus
\bigoplus_{i=1}^s \mathcal{L}_i(\gamma)$. -/
noncomputable def jordanScaleCal (p₀ : ℕ) {s : ℕ} (q : Fin s → ℕ)
    (p : ∀ i : Fin s, Fin (q i) → ℕ) (γ : ℝ) :
    Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ :=
  Matrix.fromBlocks ((((Real.sqrt γ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin p₀) (Fin p₀) ℂ)) 0 0
    (Matrix.blockDiagonal' fun i ↦ imagJordanScale q p i γ)
/-- Script scaling matrix $\mathscr{L}(\gamma) = I_{p_0} \oplus \bigoplus_{i=1}^s
\mathcal{L}_i(\gamma)$. -/
def jordanScaleScr (p₀ : ℕ) {s : ℕ} (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ) (γ : ℝ) :
    Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0
    (Matrix.blockDiagonal' fun i ↦ imagJordanScale q p i γ)
/-- Limiting diagonal projector $\mathcal{L}_i(0) = \lim_{\gamma \downarrow 0}
\mathcal{L}_i(\gamma)$. -/
def imagJordanScaleZero {s : ℕ} (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ) (i : Fin s) :
    Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ :=
  Matrix.diagonal fun a ↦ if (a.2 : ℕ) = p i a.1 - 1 then 1 else 0
/-- Limiting script scaling matrix $\mathscr{L}(0) = I_{p_0} \oplus \bigoplus_{i=1}^s
\mathcal{L}_i(0)$. -/
def jordanScaleScrZero (p₀ : ℕ) {s : ℕ} (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ) :
    Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0
    (Matrix.blockDiagonal' (imagJordanScaleZero q p))
/-- Block projection $I_{p_0} \oplus 0$ onto the Hurwitz coordinates `Fin p₀`. -/
def jordanHurwitzProj (p₀ : ℕ) {s : ℕ} (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ) :
    Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0 0

section BlockAPI

variable {p₀ s : ℕ} (q : Fin s → ℕ) (p : ∀ i : Fin s, Fin (q i) → ℕ)
theorem jordanNilpotentBlock_def (i : Fin s) : jordanNilpotentBlock q p i =
    Matrix.of fun a b ↦ if a.1 = b.1 ∧ (a.2 : ℕ) + 1 = (b.2 : ℕ) then 1 else 0 := by rfl
@[simp, grind =] theorem jordanNilpotentBlock_apply (i : Fin s) (a b : ImagBlockIdx q p i) :
    jordanNilpotentBlock q p i a b =
      if a.1 = b.1 ∧ (a.2 : ℕ) + 1 = (b.2 : ℕ) then 1 else 0 := by rfl
/-- Entrywise formula for powers `(jordanNilpotentBlock q p i) ^ k`. -/
theorem jordanNilpotentBlock_pow_apply (i : Fin s) (k : ℕ) (a b : ImagBlockIdx q p i) :
    ((jordanNilpotentBlock q p i) ^ k) a b =
      if a.1 = b.1 ∧ (a.2 : ℕ) + k = (b.2 : ℕ) then 1 else 0 := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; by_cases hab : a = b
    · subst hab; simp
    · have hne : ¬ (a.1 = b.1 ∧ (a.2 : ℕ) = (b.2 : ℕ)) := by
        rintro ⟨h1, h2⟩; rcases a with ⟨ja, ra⟩; rcases b with ⟨jb, rb⟩; subst h1
        exact hab (congrArg (Sigma.mk ja) (Fin.ext h2))
      simp [hab, hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp only [ih, jordanNilpotentBlock_apply]
    by_cases h : a.1 = b.1 ∧ (a.2 : ℕ) + (k + 1) = (b.2 : ℕ)
    · rcases a with ⟨ja, ra⟩; rcases b with ⟨jb, rb⟩
      rcases h with ⟨hj, hr⟩; dsimp only at hj hr; subst hj
      have hlt : (ra : ℕ) + k < p i ja := by have := rb.isLt; omega
      let c : ImagBlockIdx q p i := ⟨ja, ⟨(ra : ℕ) + k, hlt⟩⟩
      simp only [hr, and_self, ↓reduceIte]; rw [Finset.sum_eq_single c]
      · have hc1 : (c.2 : ℕ) + 1 = (rb : ℕ) := by dsimp [c]; omega
        simp [c, hc1]
      · intro x _ hxc; by_cases hx : ja = x.1 ∧ (ra : ℕ) + k = (x.2 : ℕ)
        · rcases x with ⟨jx, rx⟩; rcases hx with ⟨hjx, hrx⟩; subst hjx
          exact (hxc (congrArg (Sigma.mk ja) (Fin.ext hrx.symm))).elim
        · simp only [hx, ↓reduceIte, zero_mul]
      · exact fun hc ↦ (hc (Finset.mem_univ c)).elim
    · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx1 : a.1 = x.1 ∧ (a.2 : ℕ) + k = (x.2 : ℕ)
      · have hx2 : ¬ (x.1 = b.1 ∧ (x.2 : ℕ) + 1 = (b.2 : ℕ)) :=
          fun ⟨hxb, hrx⟩ ↦ h ⟨hx1.1.trans hxb, by omega⟩
        simp [hx1, hx2]
      · simp [hx1]
/-- `jordanNilpotentBlock q p i` raised to the block dimension vanishes. -/
theorem jordanNilpotentBlock_pow_card_eq_zero (i : Fin s) :
    (jordanNilpotentBlock q p i) ^ Fintype.card (ImagBlockIdx q p i) = 0 := by
  ext a b; rw [jordanNilpotentBlock_pow_apply, Matrix.zero_apply, ite_eq_right_iff]; rintro ⟨_, hr⟩
  have hle : p i b.1 ≤ Fintype.card (ImagBlockIdx q p i) := by
    rw [Fintype.card_sigma]; simpa [Fintype.card_fin] using
      Finset.single_le_sum (f := fun j : Fin (q i) ↦ p i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ b.1)
  have hb := b.2.isLt; omega
/-- `jordanNilpotentBlock q p i` is nilpotent. -/
theorem isNilpotent_jordanNilpotentBlock (i : Fin s) : IsNilpotent (jordanNilpotentBlock q p i) :=
  ⟨Fintype.card (ImagBlockIdx q p i), jordanNilpotentBlock_pow_card_eq_zero q p i⟩
private lemma eq_zero_of_isNilpotent_of_mem_spectrum {α : Type*} [Fintype α] [DecidableEq α]
    {N : Matrix α α ℂ} (hN : IsNilpotent N) {z : ℂ} (hz : z ∈ spectrum ℂ N) : z = 0 := by
  obtain ⟨k, hk⟩ := hN
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hz; obtain ⟨v, hv0, hv⟩ := hz
  have hNv : N *ᵥ v = z • v := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hv; exact hv.symm
  have hpow : ∀ m : ℕ, (N ^ m) *ᵥ v = (z ^ m) • v := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hNv, smul_smul, mul_comm,
        pow_succ']
  have hzk : (z ^ k) • v = 0 := by rw [← hpow k, hk, Matrix.zero_mulVec]
  exact (pow_eq_zero_iff'.mp ((smul_eq_zero.mp hzk).resolve_right hv0)).1
/-- Every spectral value of `jordanNilpotentBlock q p i` is `0`. -/
theorem eq_zero_of_mem_spectrum_jordanNilpotentBlock (i : Fin s) {z : ℂ}
    (hz : z ∈ spectrum ℂ (jordanNilpotentBlock q p i)) : z = 0 :=
  eq_zero_of_isNilpotent_of_mem_spectrum (isNilpotent_jordanNilpotentBlock q p i) hz
/-- For `c > 0`, `jordanNilpotentBlock q p i - c • 1` is Hurwitz (`z.re < 0`). -/
theorem re_lt_zero_of_mem_spectrum_jordanNilpotentBlock_sub (i : Fin s) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : z ∈ spectrum ℂ (jordanNilpotentBlock q p i - (c : ℂ) • 1)) : z.re < 0 := by
  have hshift : z + (c : ℂ) ∈ spectrum ℂ (jordanNilpotentBlock q p i) := by
    rw [spectrum.mem_iff] at hz ⊢; convert hz using 2
    ext a b; by_cases hab : a = b <;> simp [Algebra.algebraMap_eq_smul_one, hab]
  simpa [eq_neg_of_add_eq_zero_left
    (eq_zero_of_mem_spectrum_jordanNilpotentBlock q p i hshift)] using hc
theorem imagJordanBlock_def (lam : Fin s → ℂ) (i : Fin s) :
    imagJordanBlock lam q p i = lam i • 1 + jordanNilpotentBlock q p i := by rfl
@[simp, grind =] theorem imagJordanBlock_apply (lam : Fin s → ℂ) (i : Fin s)
    (a b : ImagBlockIdx q p i) : imagJordanBlock lam q p i a b = (if a = b then lam i else 0) +
      if a.1 = b.1 ∧ (a.2 : ℕ) + 1 = (b.2 : ℕ) then 1 else 0 := by
  simp [imagJordanBlock, Matrix.one_apply]
/-- Every spectral value of `imagJordanBlock lam q p i` equals `lam i`. -/
theorem eq_lam_of_mem_spectrum_imagJordanBlock (lam : Fin s → ℂ) (i : Fin s) {z : ℂ}
    (hz : z ∈ spectrum ℂ (imagJordanBlock lam q p i)) : z = lam i := by
  have hshift : z - lam i ∈ spectrum ℂ (jordanNilpotentBlock q p i) := by
    rw [spectrum.mem_iff] at hz ⊢; convert hz using 2
    ext a b; by_cases hab : a = b <;> simp [imagJordanBlock, Algebra.algebraMap_eq_smul_one, hab]
  exact sub_eq_zero.mp (eq_zero_of_mem_spectrum_jordanNilpotentBlock q p i hshift)
theorem closedLHPJordanMatrix_def (J₀ : Matrix (Fin p₀) (Fin p₀) ℂ) (lam : Fin s → ℂ) :
    closedLHPJordanMatrix J₀ lam q p =
      Matrix.fromBlocks J₀ 0 0 (Matrix.blockDiagonal' (imagJordanBlock lam q p)) := by rfl
@[simp, grind =] theorem closedLHPJordanMatrix_inl_inl (J₀ : Matrix (Fin p₀) (Fin p₀) ℂ)
    (lam : Fin s → ℂ) (a b : Fin p₀) :
    closedLHPJordanMatrix J₀ lam q p (Sum.inl a) (Sum.inl b) = J₀ a b := by rfl
@[simp, grind =] theorem closedLHPJordanMatrix_inr_inr_same (J₀ : Matrix (Fin p₀) (Fin p₀) ℂ)
    (lam : Fin s → ℂ) (i : Fin s) (a b : ImagBlockIdx q p i) :
    closedLHPJordanMatrix J₀ lam q p (Sum.inr ⟨i, a⟩) (Sum.inr ⟨i, b⟩) =
      imagJordanBlock lam q p i a b := by simp [closedLHPJordanMatrix]
theorem closedLHPJordanMatrix_inr_inr_of_ne (J₀ : Matrix (Fin p₀) (Fin p₀) ℂ) (lam : Fin s → ℂ)
    {i i' : Fin s} (h : i ≠ i') (a : ImagBlockIdx q p i) (b : ImagBlockIdx q p i') :
    closedLHPJordanMatrix J₀ lam q p (Sum.inr ⟨i, a⟩) (Sum.inr ⟨i', b⟩) = 0 := by
  simp [closedLHPJordanMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ h]
private lemma blockDiagonal'_mulVec {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] (F : ∀ i, Matrix (κ i) (κ i) ℂ) (w : (Σ i, κ i) → ℂ) (i : ι) (a : κ i) :
    (Matrix.blockDiagonal' F *ᵥ w) ⟨i, a⟩ = (F i *ᵥ fun b ↦ w ⟨i, b⟩) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
private lemma isUnit_blockDiagonal'_iff {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (F : ∀ i, Matrix (κ i) (κ i) ℂ) :
    IsUnit (Matrix.blockDiagonal' F) ↔ ∀ i, IsUnit (F i) := by
  refine ⟨fun hU i ↦ ?_, fun hF ↦
    ⟨⟨Matrix.blockDiagonal' F, Matrix.blockDiagonal' (fun i ↦ (F i)⁻¹), ?_, ?_⟩, rfl⟩⟩
  · rw [← Matrix.mulVec_injective_iff_isUnit] at hU ⊢; intro v₁ v₂ hv
    have hext : (fun x : Σ k, κ k ↦ if h : x.1 = i then v₁ (h ▸ x.2) else 0) =
        (fun x : Σ k, κ k ↦ if h : x.1 = i then v₂ (h ▸ x.2) else 0) := by
      apply hU; ext ⟨k, a⟩; rw [blockDiagonal'_mulVec, blockDiagonal'_mulVec]; by_cases hki : k = i
      · subst hki; simpa using congrFun hv a
      · simp [hki]
    ext a; simpa using congrFun hext ⟨i, a⟩
  · rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun i ↦ F i * (F i)⁻¹) = 1 :=
      funext fun i ↦ Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hF i))
    rw [h1, Matrix.blockDiagonal'_one]
  · rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun i ↦ (F i)⁻¹ * F i) = 1 :=
      funext fun i ↦ Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hF i))
    rw [h1, Matrix.blockDiagonal'_one]
/-- Block-diagonal spectrum decomposition of `closedLHPJordanMatrix`. -/
theorem spectrum_closedLHPJordanMatrix (J₀ : Matrix (Fin p₀) (Fin p₀) ℂ) (lam : Fin s → ℂ) :
    spectrum ℂ (closedLHPJordanMatrix J₀ lam q p) =
      spectrum ℂ J₀ ∪ ⋃ i : Fin s, spectrum ℂ (imagJordanBlock lam q p i) := by
  ext z; simp only [spectrum.mem_iff, Set.mem_union, Set.mem_iUnion]
  have hblk : algebraMap ℂ (Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ) z -
        closedLHPJordanMatrix J₀ lam q p = Matrix.fromBlocks (algebraMap ℂ _ z - J₀) 0 0
        (Matrix.blockDiagonal' fun i ↦ algebraMap ℂ _ z - imagJordanBlock lam q p i) := by
    ext (a | ⟨i, a⟩) (b | ⟨j, b⟩)
    · by_cases hab : a = b <;> simp [Algebra.algebraMap_eq_smul_one, hab]
    · simp [closedLHPJordanMatrix, Algebra.algebraMap_eq_smul_one]
    · simp [closedLHPJordanMatrix, Algebra.algebraMap_eq_smul_one]
    · by_cases hij : i = j
      · subst hij; by_cases hab : a = b <;>
          simp [closedLHPJordanMatrix, Algebra.algebraMap_eq_smul_one, hab]
      · have hne : (⟨i, a⟩ : Σ k, ImagBlockIdx q p k) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
        simp [closedLHPJordanMatrix, Algebra.algebraMap_eq_smul_one, hne,
          Matrix.blockDiagonal'_apply_ne _ _ _ hij]
  have hisUnit : ∀ (M : Matrix (Fin p₀) (Fin p₀) ℂ)
      (D : Matrix (Σ i, ImagBlockIdx q p i) (Σ i, ImagBlockIdx q p i) ℂ),
      IsUnit (Matrix.fromBlocks M 0 0 D) ↔ IsUnit M ∧ IsUnit D := fun M D ↦ by
    simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₁₂, isUnit_iff_ne_zero,
      ne_eq, mul_eq_zero, not_or]
  rw [hblk, hisUnit, isUnit_blockDiagonal'_iff, not_and_or, not_forall]
theorem imagJordanScale_def (i : Fin s) (γ : ℝ) :
    imagJordanScale q p i γ = Matrix.diagonal fun a ↦ (γ : ℂ) ^ (p i a.1 - 1 - (a.2 : ℕ)) := by rfl
@[simp, grind =] theorem imagJordanScale_apply (i : Fin s) (γ : ℝ) (a b : ImagBlockIdx q p i) :
    imagJordanScale q p i γ a b = if a = b then (γ : ℂ) ^ (p i a.1 - 1 - (a.2 : ℕ)) else 0 := by
  rw [imagJordanScale, Matrix.diagonal_apply]
@[simp] theorem conjTranspose_imagJordanScale (i : Fin s) (γ : ℝ) :
    (imagJordanScale q p i γ)ᴴ = imagJordanScale q p i γ := by
  ext a b; by_cases hab : a = b <;> simp [hab, Ne.symm]
theorem posDef_imagJordanScale (i : Fin s) {γ : ℝ} (hγ : 0 < γ) :
    (imagJordanScale q p i γ).PosDef := by
  rw [imagJordanScale, Matrix.posDef_diagonal_iff]; intro a
  rw [← Complex.ofReal_pow, Complex.zero_lt_real]; exact pow_pos hγ _
theorem imagJordanScale_mul_inv (i : Fin s) {γ : ℝ} (hγ : 0 < γ) :
    imagJordanScale q p i γ * (imagJordanScale q p i γ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_imagJordanScale q p i hγ).isUnit)
theorem inv_imagJordanScale (i : Fin s) {γ : ℝ} (hγ : 0 < γ) : (imagJordanScale q p i γ)⁻¹ =
    Matrix.diagonal fun a ↦ ((γ : ℂ) ^ (p i a.1 - 1 - (a.2 : ℕ)))⁻¹ := by
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  refine Matrix.inv_eq_right_inv ?_; rw [imagJordanScale_def, Matrix.diagonal_mul_diagonal]
  ext a b; by_cases hab : a = b
  · subst hab; simp [mul_inv_cancel₀ (pow_ne_zero _ hγ0)]
  · simp [hab]
/-- Superdiagonal scaling $\mathcal{L}_i(\gamma) N_i \mathcal{L}_i(\gamma)^{-1} = \gamma N_i$. -/
theorem imagJordanScale_mul_jordanNilpotentBlock_mul_inv (i : Fin s) {γ : ℝ} (hγ : 0 < γ) :
    imagJordanScale q p i γ * jordanNilpotentBlock q p i * (imagJordanScale q p i γ)⁻¹ =
      (γ : ℂ) • jordanNilpotentBlock q p i := by
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  rw [inv_imagJordanScale q p i hγ, imagJordanScale_def]; ext ⟨ja, ra⟩ ⟨jb, rb⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, jordanNilpotentBlock_apply, Matrix.smul_apply,
    jordanNilpotentBlock_apply, smul_eq_mul]
  by_cases h : ja = jb ∧ (ra : ℕ) + 1 = (rb : ℕ)
  · rcases h with ⟨rfl, hr⟩; simp only [hr, and_self, ↓reduceIte]
    have hb := rb.isLt; have hexp : p i ja - 1 - (ra : ℕ) = (p i ja - 1 - (rb : ℕ)) + 1 := by omega
    rw [hexp, pow_succ', mul_one, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hγ0)]
  · simp [h]
/-- Cluster scaling $\mathcal{L}_i(\gamma) J_i \mathcal{L}_i(\gamma)^{-1} =
\lambda_i I + \gamma N_i$. -/
theorem imagJordanScale_mul_imagJordanBlock_mul_inv (lam : Fin s → ℂ) (i : Fin s) {γ : ℝ}
    (hγ : 0 < γ) :
    imagJordanScale q p i γ * imagJordanBlock lam q p i * (imagJordanScale q p i γ)⁻¹ =
      lam i • 1 + (γ : ℂ) • jordanNilpotentBlock q p i := by
  rw [imagJordanBlock_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, imagJordanScale_mul_inv q p i hγ,
    imagJordanScale_mul_jordanNilpotentBlock_mul_inv q p i hγ]
private lemma fromBlocks_smul_eq_diagonal (c : ℂ) (d : ∀ i : Fin s, ImagBlockIdx q p i → ℂ) :
    Matrix.fromBlocks (c • (1 : Matrix (Fin p₀) (Fin p₀) ℂ)) 0 0
      (Matrix.blockDiagonal' fun i ↦ Matrix.diagonal (d i)) =
      Matrix.diagonal
        (Sum.elim (fun _ : Fin p₀ ↦ c) (fun a : Σ i, ImagBlockIdx q p i ↦ d a.1 a.2)) := by
  ext (a | ⟨i, a⟩) (b | ⟨j, b⟩)
  · by_cases hab : a = b <;> simp [hab]
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij; by_cases hab : a = b <;> simp [hab]
    · have hne : (⟨i, a⟩ : Σ k, ImagBlockIdx q p k) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      simp [hne]
private lemma inv_fromBlocks_smul_imagJordanScale {c : ℂ} (hc : c ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    (Matrix.fromBlocks (c • (1 : Matrix (Fin p₀) (Fin p₀) ℂ)) 0 0
      (Matrix.blockDiagonal' fun i ↦ imagJordanScale q p i γ))⁻¹ =
      Matrix.fromBlocks (c⁻¹ • (1 : Matrix (Fin p₀) (Fin p₀) ℂ)) 0 0
        (Matrix.blockDiagonal' fun i ↦ (imagJordanScale q p i γ)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h0 : c • (1 : Matrix (Fin p₀) (Fin p₀) ℂ) * (c⁻¹ • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h1 : (Matrix.blockDiagonal' fun i ↦ imagJordanScale q p i γ) *
      (Matrix.blockDiagonal' fun i ↦ (imagJordanScale q p i γ)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    have hdiag : (fun i : Fin s ↦ imagJordanScale q p i γ * (imagJordanScale q p i γ)⁻¹) = 1 :=
      funext fun i ↦ imagJordanScale_mul_inv q p i hγ
    rw [hdiag, Matrix.blockDiagonal'_one]
  rw [h0, h1, Matrix.fromBlocks_one]
theorem jordanScaleCal_def (γ : ℝ) : jordanScaleCal p₀ q p γ =
    Matrix.fromBlocks ((((Real.sqrt γ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin p₀) (Fin p₀) ℂ)) 0 0
      (Matrix.blockDiagonal' fun i ↦ imagJordanScale q p i γ) := by rfl
@[simp] theorem conjTranspose_jordanScaleCal (γ : ℝ) :
    (jordanScaleCal p₀ q p γ)ᴴ = jordanScaleCal p₀ q p γ := by
  simp [jordanScaleCal, Matrix.fromBlocks_conjTranspose, Matrix.blockDiagonal'_conjTranspose]
theorem posDef_jordanScaleCal {γ : ℝ} (hγ : 0 < γ) : (jordanScaleCal p₀ q p γ).PosDef := by
  rw [jordanScaleCal_def]; dsimp only [imagJordanScale]
  rw [fromBlocks_smul_eq_diagonal, Matrix.posDef_diagonal_iff]; rintro (a | ⟨i, a⟩)
  · simp only [Sum.elim_inl, Complex.zero_lt_real]; exact inv_pos.mpr (Real.sqrt_pos.mpr hγ)
  · simp only [Sum.elim_inr, ← Complex.ofReal_pow, Complex.zero_lt_real]; exact pow_pos hγ _
theorem jordanScaleCal_mul_inv {γ : ℝ} (hγ : 0 < γ) :
    jordanScaleCal p₀ q p γ * (jordanScaleCal p₀ q p γ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_jordanScaleCal q p hγ).isUnit)
theorem inv_jordanScaleCal_eq_fromBlocks {γ : ℝ} (hγ : 0 < γ) : (jordanScaleCal p₀ q p γ)⁻¹ =
    Matrix.fromBlocks ((Real.sqrt γ : ℂ) • (1 : Matrix (Fin p₀) (Fin p₀) ℂ)) 0 0
      (Matrix.blockDiagonal' fun i ↦ (imagJordanScale q p i γ)⁻¹) := by
  have hc : (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hγ).ne')
  rw [jordanScaleCal_def, inv_fromBlocks_smul_imagJordanScale q p hc hγ,
    Complex.ofReal_inv, inv_inv]
/-- Similarity scaling $\mathcal{L}(\gamma) J \mathcal{L}(\gamma)^{-1} = J_0 \oplus
\bigoplus_{i=1}^s (\lambda_i I_{p_i} + \gamma N_i)$ for `γ > 0`. -/
theorem jordanScaleCal_mul_closedLHPJordanMatrix_mul_inv (J₀ : Matrix (Fin p₀) (Fin p₀) ℂ)
    (lam : Fin s → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    jordanScaleCal p₀ q p γ * closedLHPJordanMatrix J₀ lam q p * (jordanScaleCal p₀ q p γ)⁻¹ =
      Matrix.fromBlocks J₀ 0 0
        (Matrix.blockDiagonal' fun i ↦ lam i • 1 + (γ : ℂ) • jordanNilpotentBlock q p i) := by
  have hsqrt : (Real.sqrt γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hγ).ne'
  rw [inv_jordanScaleCal_eq_fromBlocks q p hγ, jordanScaleCal_def, closedLHPJordanMatrix_def]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      Complex.ofReal_inv, mul_inv_cancel₀ hsqrt, one_smul]
  · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    exact congrArg Matrix.blockDiagonal'
      (funext fun i ↦ imagJordanScale_mul_imagJordanBlock_mul_inv q p lam i hγ)
theorem jordanScaleScr_def (γ : ℝ) : jordanScaleScr p₀ q p γ =
    Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0
      (Matrix.blockDiagonal' fun i ↦ imagJordanScale q p i γ) := by rfl
@[simp, grind =] theorem jordanScaleScr_inr_inr_same (γ : ℝ) (i : Fin s)
    (a b : ImagBlockIdx q p i) :
    jordanScaleScr p₀ q p γ (Sum.inr ⟨i, a⟩) (Sum.inr ⟨i, b⟩) = imagJordanScale q p i γ a b := by
  simp [jordanScaleScr]
@[simp] theorem conjTranspose_jordanScaleScr (γ : ℝ) :
    (jordanScaleScr p₀ q p γ)ᴴ = jordanScaleScr p₀ q p γ := by
  simp [jordanScaleScr, Matrix.fromBlocks_conjTranspose, Matrix.blockDiagonal'_conjTranspose]
theorem posDef_jordanScaleScr {γ : ℝ} (hγ : 0 < γ) : (jordanScaleScr p₀ q p γ).PosDef := by
  rw [jordanScaleScr_def, ← one_smul ℂ (1 : Matrix (Fin p₀) (Fin p₀) ℂ)]
  dsimp only [imagJordanScale]; rw [fromBlocks_smul_eq_diagonal, Matrix.posDef_diagonal_iff]
  rintro (a | ⟨i, a⟩)
  · simp
  · simp only [Sum.elim_inr, ← Complex.ofReal_pow, Complex.zero_lt_real]; exact pow_pos hγ _
theorem jordanScaleScr_mul_inv {γ : ℝ} (hγ : 0 < γ) :
    jordanScaleScr p₀ q p γ * (jordanScaleScr p₀ q p γ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_jordanScaleScr q p hγ).isUnit)
theorem inv_jordanScaleScr_eq_fromBlocks {γ : ℝ} (hγ : 0 < γ) : (jordanScaleScr p₀ q p γ)⁻¹ =
    Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0
      (Matrix.blockDiagonal' fun i ↦ (imagJordanScale q p i γ)⁻¹) := by
  rw [jordanScaleScr_def, ← one_smul ℂ (1 : Matrix (Fin p₀) (Fin p₀) ℂ),
    inv_fromBlocks_smul_imagJordanScale q p one_ne_zero hγ, inv_one, one_smul]
theorem imagJordanScaleZero_def (i : Fin s) : imagJordanScaleZero q p i =
    Matrix.diagonal fun a ↦ if (a.2 : ℕ) = p i a.1 - 1 then 1 else 0 := by rfl
@[simp, grind =] theorem imagJordanScaleZero_apply (i : Fin s) (a b : ImagBlockIdx q p i) :
    imagJordanScaleZero q p i a b =
      if a = b then (if (a.2 : ℕ) = p i a.1 - 1 then 1 else 0) else 0 := by
  rw [imagJordanScaleZero, Matrix.diagonal_apply]
@[simp] theorem conjTranspose_imagJordanScaleZero (i : Fin s) :
    (imagJordanScaleZero q p i)ᴴ = imagJordanScaleZero q p i := by
  ext a b; by_cases hab : a = b <;> simp [hab, Ne.symm]
@[simp] theorem transpose_imagJordanScaleZero (i : Fin s) :
    (imagJordanScaleZero q p i)ᵀ = imagJordanScaleZero q p i := by
  ext a b; by_cases hab : a = b <;> simp [hab, Ne.symm]
/-- Right-hand limit $\lim_{\gamma \downarrow 0} \mathcal{L}_i(\gamma) = \mathcal{L}_i(0)$. -/
theorem tendsto_imagJordanScale_nhdsGT_zero (i : Fin s) :
    Tendsto (imagJordanScale q p i) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (imagJordanScaleZero q p i)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  by_cases hab : a = b
  · subst hab; simp only [imagJordanScale_apply, imagJordanScaleZero_apply, ↓reduceIte]
    by_cases hk : (a.2 : ℕ) = p i a.1 - 1
    · have hexp : p i a.1 - 1 - (a.2 : ℕ) = 0 := by omega
      rw [hexp]; simp [hk]
    · have ha := a.2.isLt; have hexp : p i a.1 - 1 - (a.2 : ℕ) ≠ 0 := by omega
      simp only [hk, ↓reduceIte]
      have hcont : Continuous fun γ : ℝ ↦ (γ : ℂ) ^ (p i a.1 - 1 - (a.2 : ℕ)) :=
        Complex.continuous_ofReal.pow _
      simpa [zero_pow hexp] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · simp [hab]
theorem jordanScaleScrZero_def : jordanScaleScrZero p₀ q p =
    Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0
      (Matrix.blockDiagonal' (imagJordanScaleZero q p)) := by rfl
@[simp, grind =] theorem jordanScaleScrZero_inr_inr_same (i : Fin s) (a b : ImagBlockIdx q p i) :
    jordanScaleScrZero p₀ q p (Sum.inr ⟨i, a⟩) (Sum.inr ⟨i, b⟩) =
      imagJordanScaleZero q p i a b := by simp [jordanScaleScrZero]
@[simp] theorem conjTranspose_jordanScaleScrZero :
    (jordanScaleScrZero p₀ q p)ᴴ = jordanScaleScrZero p₀ q p := by
  simp [jordanScaleScrZero, Matrix.fromBlocks_conjTranspose, Matrix.blockDiagonal'_conjTranspose]
/-- Right-hand limit $\lim_{\gamma \downarrow 0} \mathscr{L}(\gamma) = \mathscr{L}(0)$. -/
theorem tendsto_jordanScaleScr_nhdsGT_zero :
    Tendsto (jordanScaleScr p₀ q p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (jordanScaleScrZero p₀ q p)) := by
  have hblk : Continuous fun F : ∀ i : Fin s, Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ ↦
      Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0 (Matrix.blockDiagonal' F) :=
    continuous_const.matrix_fromBlocks continuous_const continuous_const
      continuous_id.matrix_blockDiagonal'
  exact (hblk.tendsto _).comp (tendsto_pi_nhds.mpr (tendsto_imagJordanScale_nhdsGT_zero q p))
/-- Whenever `JordanTotalIdx p₀ q p` is nonempty, `jordanScaleScrZero p₀ q p ≠ 0`. -/
theorem jordanScaleScrZero_ne_zero [hne : Nonempty (JordanTotalIdx p₀ q p)] :
    jordanScaleScrZero p₀ q p ≠ 0 := by
  obtain ⟨x⟩ := hne; intro h0; rcases x with a | ⟨i, ⟨j, r⟩⟩
  · have h1 : jordanScaleScrZero p₀ q p (Sum.inl a) (Sum.inl a) = 0 := by rw [h0]; rfl
    simp [jordanScaleScrZero] at h1
  · let rLast : Fin (p i j) := ⟨p i j - 1, Nat.sub_lt r.pos zero_lt_one⟩
    have h1 :
        jordanScaleScrZero p₀ q p (Sum.inr ⟨i, ⟨j, rLast⟩⟩) (Sum.inr ⟨i, ⟨j, rLast⟩⟩) = 0 := by
      rw [h0]; rfl
    simp [rLast] at h1
theorem jordanHurwitzProj_def :
    jordanHurwitzProj p₀ q p = Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0 0 := by rfl
/-- Exact algebraic form of $\gamma^{1/2} \mathcal{L}(\gamma) \mathscr{L}(\gamma)^{-1}$. -/
theorem sqrt_smul_jordanScaleCal_mul_inv_jordanScaleScr {γ : ℝ} (hγ : 0 < γ) :
    (Real.sqrt γ : ℂ) • (jordanScaleCal p₀ q p γ * (jordanScaleScr p₀ q p γ)⁻¹) =
      Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0 ((Real.sqrt γ : ℂ) • 1) := by
  have hsqrt : (Real.sqrt γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hγ).ne'
  rw [jordanScaleCal_def, inv_jordanScaleScr_eq_fromBlocks q p hγ]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.fromBlocks_smul, smul_zero]; congr 1
  · rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hsqrt, one_smul]
  · congr 1; rw [← Matrix.blockDiagonal'_mul]
    have hdiag : (fun i : Fin s ↦ imagJordanScale q p i γ * (imagJordanScale q p i γ)⁻¹) = 1 :=
      funext fun i ↦ imagJordanScale_mul_inv q p i hγ
    rw [hdiag, Matrix.blockDiagonal'_one]
/-- Small-$\gamma$ scaling-ratio limit:
$\lim_{\gamma \downarrow 0} \gamma^{1/2} \mathcal{L}(\gamma) \mathscr{L}(\gamma)^{-1} =
I_{p_0} \oplus 0$. -/
theorem tendsto_sqrt_smul_jordanScaleCal_mul_inv_jordanScaleScr_nhdsGT_zero : Tendsto (fun γ : ℝ ↦
        (Real.sqrt γ : ℂ) • (jordanScaleCal p₀ q p γ * (jordanScaleScr p₀ q p γ)⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (jordanHurwitzProj p₀ q p)) := by
  have hev : (fun γ : ℝ ↦
        (Real.sqrt γ : ℂ) • (jordanScaleCal p₀ q p γ * (jordanScaleScr p₀ q p γ)⁻¹)) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun γ : ℝ ↦
        Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0 ((Real.sqrt γ : ℂ) • 1) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact sqrt_smul_jordanScaleCal_mul_inv_jordanScaleScr q p hγ
  have hcont : Continuous fun γ : ℝ ↦ Matrix.fromBlocks (1 : Matrix (Fin p₀) (Fin p₀) ℂ) 0 0
      ((Real.sqrt γ : ℂ) • (1 : Matrix (Σ i, ImagBlockIdx q p i) (Σ i, ImagBlockIdx q p i) ℂ)) :=
    continuous_const.matrix_fromBlocks continuous_const continuous_const
      ((Complex.continuous_ofReal.comp Real.continuous_sqrt).smul continuous_const)
  refine Tendsto.congr' hev.symm ?_
  simpa [jordanHurwitzProj] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
/-- Right-hand limit $\lim_{\gamma \downarrow 0} \mathcal{L}_i(\gamma) B_i =
\mathcal{L}_i(0) B_i$. -/
theorem tendsto_imagJordanScale_mul_nhdsGT_zero {m : Type*} (i : Fin s)
    (B_i : Matrix (ImagBlockIdx q p i) m ℂ) :
    Tendsto (fun γ : ℝ ↦ imagJordanScale q p i γ * B_i) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (imagJordanScaleZero q p i * B_i)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto _).comp
    ((tendsto_imagJordanScale_nhdsGT_zero q p i).prodMk_nhds tendsto_const_nhds)

end BlockAPI
/-- **PBH controllability of the Hurwitz block**. -/
theorem isControllable_hurwitzBlock_of_closedLHPJordanMatrix {p₀ s : ℕ} {m : Type*} [Fintype m]
    {J₀ : Matrix (Fin p₀) (Fin p₀) ℂ} {lam : Fin s → ℂ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} {B : Matrix (JordanTotalIdx p₀ q p) m ℂ}
    (hctrl : Matrix.IsControllable (closedLHPJordanMatrix J₀ lam q p) B) :
    Matrix.IsControllable J₀ (B.submatrix Sum.inl id) := by
  rw [Matrix.isControllable_iff_pbh] at hctrl ⊢; intro μ v hv hJv
  let vExt : JordanTotalIdx p₀ q p → ℂ := Sum.elim v 0
  have hvExt_ne : vExt ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv; exact Function.ne_iff.mpr ⟨Sum.inl a, ha⟩
  have hJExt : (closedLHPJordanMatrix J₀ lam q p)ᵀ *ᵥ vExt = μ • vExt := by
    ext (a | a)
    · simpa [closedLHPJordanMatrix, vExt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        congrFun hJv a
    · simp [closedLHPJordanMatrix, vExt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hBExt : Bᵀ *ᵥ vExt = (B.submatrix Sum.inl id)ᵀ *ᵥ v := by
    ext u; simp [vExt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [← hBExt]; exact hctrl μ vExt hvExt_ne hJExt
/-- **PBH controllability of each limiting nilpotent Jordan block**. -/
theorem isControllable_jordanNilpotentBlock_of_closedLHPJordanMatrix {p₀ s : ℕ} {m : Type*}
    [Fintype m] {J₀ : Matrix (Fin p₀) (Fin p₀) ℂ} {lam : Fin s → ℂ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} {B : Matrix (JordanTotalIdx p₀ q p) m ℂ}
    (hctrl : Matrix.IsControllable (closedLHPJordanMatrix J₀ lam q p) B) (i : Fin s) :
    Matrix.IsControllable (jordanNilpotentBlock q p i)
      (imagJordanScaleZero q p i * B.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) id) := by
  rw [Matrix.isControllable_iff_pbh] at hctrl ⊢; intro μ v hv hNv
  have hpow : ∀ m : ℕ, ((jordanNilpotentBlock q p i)ᵀ ^ m) *ᵥ v = (μ ^ m) • v := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hNv, smul_smul, mul_comm,
        pow_succ']
  have hμ0 : μ = 0 := by
    let k := Fintype.card (ImagBlockIdx q p i)
    have hzk : (μ ^ k) • v = 0 := by
      rw [← hpow k, ← Matrix.transpose_pow, jordanNilpotentBlock_pow_card_eq_zero,
        Matrix.transpose_zero, Matrix.zero_mulVec]
    exact (pow_eq_zero_iff'.mp ((smul_eq_zero.mp hzk).resolve_right hv)).1
  subst hμ0; rw [zero_smul] at hNv
  have hv_support : ∀ a : ImagBlockIdx q p i, (a.2 : ℕ) ≠ p i a.1 - 1 → v a = 0 := by
    rintro ⟨j, r⟩ hr_ne; dsimp only at hr_ne
    have hr_lt : (r : ℕ) + 1 < p i j := by have := r.isLt; omega
    let b : ImagBlockIdx q p i := ⟨j, ⟨(r : ℕ) + 1, hr_lt⟩⟩; have hb := congrFun hNv b
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨j, r⟩] at hb
    · simpa [b] using hb
    · rintro ⟨jx, rx⟩ _ hxr
      have hcond : ¬ (jx = j ∧ (rx : ℕ) + 1 = (r : ℕ) + 1) := by
        rintro ⟨rfl, hxk⟩; exact hxr (congrArg (Sigma.mk jx) (Fin.ext (Nat.add_right_cancel hxk)))
      simp only [Matrix.transpose_apply, jordanNilpotentBlock_apply, b, hcond, ↓reduceIte, zero_mul]
    · exact fun hc ↦ (hc (Finset.mem_univ _)).elim
  have hL0_v : (imagJordanScaleZero q p i)ᵀ *ᵥ v = v := by
    rw [transpose_imagJordanScaleZero, imagJordanScaleZero_def]; ext a; rw [Matrix.mulVec_diagonal]
    by_cases ha : (a.2 : ℕ) = p i a.1 - 1 <;> simp [ha, hv_support a]
  have hJi_v : (imagJordanBlock lam q p i)ᵀ *ᵥ v = lam i • v := by
    rw [imagJordanBlock_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_mulVec, hNv, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
  let vBlk : (Σ k : Fin s, ImagBlockIdx q p k) → ℂ :=
    fun ⟨k, a⟩ ↦ if h : k = i then v (h ▸ a) else 0
  let vExt : JordanTotalIdx p₀ q p → ℂ := Sum.elim 0 vBlk
  have hvExt_ne : vExt ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨Sum.inr ⟨i, a⟩, by simpa [vExt, vBlk] using ha⟩
  have hJExt : (closedLHPJordanMatrix J₀ lam q p)ᵀ *ᵥ vExt = lam i • vExt := by
    ext (a | ⟨k, a⟩)
    · simp [closedLHPJordanMatrix, vExt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · have hlhs : ((closedLHPJordanMatrix J₀ lam q p)ᵀ *ᵥ vExt) (Sum.inr ⟨k, a⟩) =
          (Matrix.blockDiagonal' (fun k' ↦ (imagJordanBlock lam q p k')ᵀ) *ᵥ vBlk) ⟨k, a⟩ := by
        simp only [closedLHPJordanMatrix, vExt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
        exact congrFun (congrFun (Matrix.blockDiagonal'_transpose (imagJordanBlock lam q p))
          ⟨k, a⟩) x
      rw [hlhs, blockDiagonal'_mulVec]; by_cases hki : k = i
      · subst hki; have hv_eq : (fun b : ImagBlockIdx q p k ↦ vBlk ⟨k, b⟩) = v := by
          ext b; simp [vBlk]
        rw [hv_eq]; simpa [vExt, vBlk] using congrFun hJi_v a
      · have hzero : (fun b : ImagBlockIdx q p k ↦ vBlk ⟨k, b⟩) = 0 := by ext b; simp [vBlk, hki]
        rw [hzero, Matrix.mulVec_zero]; simp [vExt, vBlk, hki]
  have hBExt : Bᵀ *ᵥ vExt =
      (imagJordanScaleZero q p i * B.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) id)ᵀ *ᵥ v := by
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hL0_v]; ext u
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h_inl : ∑ a₁ : Fin p₀, Bᵀ u (Sum.inl a₁) * vExt (Sum.inl a₁) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [vExt]
    have h_sig : (∑ x : Σ k : Fin s, ImagBlockIdx q p k, Bᵀ u (Sum.inr x) * vExt (Sum.inr x)) =
        ∑ k : Fin s, ∑ a : ImagBlockIdx q p k, Bᵀ u (Sum.inr ⟨k, a⟩) * vBlk ⟨k, a⟩ := by
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma]; rfl
    rw [h_inl, zero_add, h_sig, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun a _ ↦ by simp [vBlk]
    · intro k _ hki; exact Finset.sum_eq_zero fun a _ ↦ by simp [vBlk, hki]
    · exact fun hc ↦ (hc (Finset.mem_univ i)).elim
  rw [← hBExt]; exact hctrl (lam i) vExt hvExt_ne hJExt
end ComplexJordanBlocks

/-! ### 2. Complex Hurwitz and Imaginary-Axis Jordan Basis Reduction -/
section JordanBasisReduction
/-- Complex primary-Hurwitz plus imaginary-axis Jordan canonical form reduction of `(A, B)`. -/
@[ext]
structure ClosedLHPJordanReduction {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) where
  /-- Dimension $p_0$ of the complex Hurwitz invariant block. -/
  p₀ : ℕ
  /-- Number $s$ of distinct imaginary-axis eigenvalues of `A`. -/
  s : ℕ
  /-- Number $q_i$ of Jordan blocks for the $i$-th imaginary-axis eigenvalue. -/
  q : Fin s → ℕ
  /-- Sizes $p_{ij} \ge 1$ of the Jordan sub-blocks for the $i$-th imaginary-axis eigenvalue. -/
  p : ∀ i : Fin s, Fin (q i) → ℕ
  /-- Every Jordan sub-block has positive size $p_{ij} \ge 1$. -/
  p_pos : ∀ (i : Fin s) (j : Fin (q i)), 1 ≤ p i j
  /-- Every listed imaginary-axis eigenvalue has at least one Jordan block ($q_i > 0$). -/
  q_pos : ∀ i : Fin s, 0 < q i
  /-- Distinct imaginary-axis eigenvalues $\lambda_1, \dots, \lambda_s \in i\mathbb{R}$. -/
  lam : Fin s → ℂ
  /-- Pairwise distinctness of `lam`. -/
  lam_injective : Function.Injective lam
  /-- Every `lam i` lies on the imaginary axis. -/
  lam_re : ∀ i : Fin s, (lam i).re = 0
  /-- Complex Hurwitz block $J_0 \in \mathbb{C}^{p_0 \times p_0}$. -/
  J₀ : Matrix (Fin p₀) (Fin p₀) ℂ
  /-- Every eigenvalue of `J₀` has strictly negative real part. -/
  spectrum_J₀ : ∀ z ∈ spectrum ℂ J₀, z.re < 0
  /-- Forward complex basis-transition matrix $T$. -/
  Tfwd : Matrix n (JordanTotalIdx p₀ q p) ℂ
  /-- Inverse complex basis-transition matrix $T^{-1}$. -/
  Tinv : Matrix (JordanTotalIdx p₀ q p) n ℂ
  /-- Left-inverse relation $T^{-1} T = I$. -/
  Tinv_mul_Tfwd : Tinv * Tfwd = 1
  /-- Right-inverse relation $T T^{-1} = I$. -/
  Tfwd_mul_Tinv : Tfwd * Tinv = 1
  /-- Similarity reduction $T^{-1} A_{\mathbb{C}} T = J_0 \oplus J_1 \oplus \cdots \oplus J_s$. -/
  conj_A : Tinv * A.map (algebraMap ℝ ℂ) * Tfwd = closedLHPJordanMatrix J₀ lam q p
  /-- Controllability of $(J, T^{-1} B_{\mathbb{C}})$ over `ℂ`. -/
  isControllable :
    Matrix.IsControllable (closedLHPJordanMatrix J₀ lam q p) (Tinv * B.map (algebraMap ℝ ℂ))

namespace ClosedLHPJordanReduction

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ}
theorem map_A_eq_mul_jordanMatrix_mul (R : ClosedLHPJordanReduction A B) :
    A.map (algebraMap ℝ ℂ) = R.Tfwd * closedLHPJordanMatrix R.J₀ R.lam R.q R.p * R.Tinv := by
  rw [← R.conj_A]
  calc A.map (algebraMap ℝ ℂ)
      = (R.Tfwd * R.Tinv) * A.map (algebraMap ℝ ℂ) * (R.Tfwd * R.Tinv) := by
        rw [R.Tfwd_mul_Tinv, Matrix.one_mul, Matrix.mul_one]
    _ = R.Tfwd * (R.Tinv * A.map (algebraMap ℝ ℂ) * R.Tfwd) * R.Tinv := by
        simp only [Matrix.mul_assoc]
theorem card_jordanTotalIdx (R : ClosedLHPJordanReduction A B) :
    Fintype.card (JordanTotalIdx R.p₀ R.q R.p) = Fintype.card n := by
  let e : (JordanTotalIdx R.p₀ R.q R.p → ℂ) ≃ₗ[ℂ] (n → ℂ) :=
    { toFun := R.Tfwd.mulVecLin, invFun := R.Tinv.mulVecLin
      map_add' := map_add R.Tfwd.mulVecLin, map_smul' := map_smul R.Tfwd.mulVecLin
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, R.Tinv_mul_Tfwd]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, R.Tfwd_mul_Tinv] }
  simpa [Module.finrank_pi] using LinearEquiv.finrank_eq e
theorem nonempty_jordanTotalIdx [Nonempty n] (R : ClosedLHPJordanReduction A B) :
    Nonempty (JordanTotalIdx R.p₀ R.q R.p) := by
  rw [← Fintype.card_pos_iff, R.card_jordanTotalIdx]; exact Fintype.card_pos
theorem spectrum_eq (R : ClosedLHPJordanReduction A B) : spectrum ℂ (A.map (algebraMap ℝ ℂ)) =
      spectrum ℂ (closedLHPJordanMatrix R.J₀ R.lam R.q R.p) := by
  let φ : Matrix n n ℂ ≃ₐ[ℂ]
      Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    { toFun := fun M ↦ R.Tinv * M * R.Tfwd, invFun := fun N ↦ R.Tfwd * N * R.Tinv
      left_inv := fun M ↦ by
        simp only [← Matrix.mul_assoc]; simp [Matrix.mul_assoc, R.Tfwd_mul_Tinv]
      right_inv := fun N ↦ by
        simp only [← Matrix.mul_assoc]; simp [Matrix.mul_assoc, R.Tinv_mul_Tfwd]
      map_mul' := fun M₁ M₂ ↦ by
        calc R.Tinv * (M₁ * M₂) * R.Tfwd
            = R.Tinv * M₁ * (R.Tfwd * R.Tinv) * M₂ * R.Tfwd := by
              rw [R.Tfwd_mul_Tinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (R.Tinv * M₁ * R.Tfwd) * (R.Tinv * M₂ * R.Tfwd) := by simp only [Matrix.mul_assoc]
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one, R.Tinv_mul_Tfwd] }
  rw [← R.conj_A]; exact (AlgEquiv.spectrum_eq φ (A.map (algebraMap ℝ ℂ))).symm
/-- On a nonempty state space `n`, `0 < R.p₀ ↔ minEigenvalueRe A < 0`. -/
theorem p₀_pos_iff_minEigenvalueRe_lt_zero [Nonempty n] (R : ClosedLHPJordanReduction A B) :
    0 < R.p₀ ↔ minEigenvalueRe A < 0 := by
  constructor
  · intro hp₀; have : Nonempty (Fin R.p₀) := Fin.pos_iff_nonempty.mp hp₀
    have hdeg : R.J₀.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim]; exact ne_of_gt (WithBot.coe_pos.mpr Fintype.card_pos)
    obtain ⟨z, hz_root⟩ := IsAlgClosed.exists_root R.J₀.charpoly hdeg
    have hz_spec : z ∈ spectrum ℂ R.J₀ := mem_spectrum_of_eval_charpoly_eq_zero hz_root
    have hz_A : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
      rw [R.spectrum_eq, spectrum_closedLHPJordanMatrix]; exact Or.inl hz_spec
    exact ((isLeast_minEigenvalueRe A).2 ⟨z, hz_A, rfl⟩).trans_lt (R.spectrum_J₀ z hz_spec)
  · intro hlt; obtain ⟨z, hz_A, hre⟩ := (isLeast_minEigenvalueRe A).1
    rw [R.spectrum_eq, spectrum_closedLHPJordanMatrix] at hz_A
    rcases hz_A with hz0 | ⟨_, ⟨i, rfl⟩, hzi⟩
    · by_contra hp₀; have hp₀_eq : R.p₀ = 0 := Nat.eq_zero_of_not_pos hp₀
      have : IsEmpty (Fin R.p₀) := ⟨fun k ↦ absurd (hp₀_eq ▸ k.pos) (lt_irrefl 0)⟩
      exact (spectrum.of_subsingleton R.J₀).subset hz0
    · rw [eq_lam_of_mem_spectrum_imagJordanBlock R.q R.p R.lam i hzi, R.lam_re i] at hre; linarith

end ClosedLHPJordanReduction
private lemma charpoly_dvd_prod_X_sub_C_pow_card {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : (A.map (algebraMap ℝ ℂ)).charpoly ∣
      ∏ μ ∈ (eigenvalueMultiset A).toFinset, (X - C μ) ^ Fintype.card n := by
  rw [charpoly_eq_prod_roots (A.map (algebraMap ℝ ℂ)), ← eigenvalueMultiset_def]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun μ _ ↦
    pow_dvd_pow _ ((Multiset.count_le_card μ _).trans_eq (card_eigenvalueMultiset A))
private lemma aeval_mulVecLin_eq_zero_of_dvd_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {P : ℂ[X]} (hdvd : M.charpoly ∣ P) : aeval M.mulVecLin P = 0 := by
  obtain ⟨Q, rfl⟩ := hdvd
  let φ : Matrix n n ℂ →ₐ[ℂ] Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv'.toAlgHom
  have hφ : φ M = M.mulVecLin := rfl
  rw [← hφ, Polynomial.aeval_algHom_apply, map_mul, Matrix.aeval_self_charpoly, zero_mul, map_zero]
private lemma aeval_end_apply_of_apply_eq_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) {z : ℂ} {v : V} (hv : f v = z • v) (P : ℂ[X]) :
    (aeval f P) v = P.eval z • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial k c =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul,
      LinearMap.smul_apply]
    have hpow : ∀ m : ℕ, (f ^ m) v = (z ^ m) • v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, mul_comm, pow_succ']
    rw [hpow k, smul_smul]
private lemma isControllable_conj_of_mul_eq_one {n κ m : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] [Fintype m] {M : Matrix n n ℂ} {B : Matrix n m ℂ}
    {T_fwd : Matrix n κ ℂ} {T_inv : Matrix κ n ℂ}
    (h1 : T_inv * T_fwd = 1) (h2 : T_fwd * T_inv = 1) (hctrl : Matrix.IsControllable M B) :
    Matrix.IsControllable (T_inv * M * T_fwd) (T_inv * B) := by
  rw [Matrix.isControllable_iff_pbh] at hctrl ⊢; intro μ v hv hJv; let w : n → ℂ := T_invᵀ *ᵥ v
  have hTw : T_fwdᵀ *ᵥ w = v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv (by rw [← hTw, hw0, Matrix.mulVec_zero])
  have hMw : Mᵀ *ᵥ w = μ • w := by
    have hstep := congrArg (T_invᵀ *ᵥ ·) hJv
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_smul] at hstep
    have hlhs : T_invᵀ *ᵥ ((T_fwdᵀ * (Mᵀ * T_invᵀ)) *ᵥ v) = Mᵀ *ᵥ w := by
      calc T_invᵀ *ᵥ ((T_fwdᵀ * (Mᵀ * T_invᵀ)) *ᵥ v)
          = ((T_invᵀ * T_fwdᵀ) * Mᵀ * T_invᵀ) *ᵥ v := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Mᵀ *ᵥ w := by
            rw [← Matrix.transpose_mul, h2, Matrix.transpose_one, Matrix.one_mul,
              ← Matrix.mulVec_mulVec]
    rwa [hlhs] at hstep
  have hBw : (T_inv * B)ᵀ *ᵥ v = Bᵀ *ᵥ w := by rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
  rw [hBw]; exact hctrl μ w hw_ne hMw
private lemma exists_hurwitz_subspace_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V} {U₀ : Submodule ℂ V}
    (hU₀_inv : ∀ x ∈ U₀, f x ∈ U₀) {P_H : ℂ[X]} (hU₀_ker : U₀ ≤ LinearMap.ker (aeval f P_H))
    (hroots : ∀ z : ℂ, P_H.eval z = 0 → z.re < 0) :
    ∃ (p₀ : ℕ) (b₀ : Module.Basis (Fin p₀) ℂ U₀) (J₀ : Matrix (Fin p₀) (Fin p₀) ℂ),
      (∀ z ∈ spectrum ℂ J₀, z.re < 0) ∧
      ∀ k : Fin p₀, f (b₀ k) = ∑ i : Fin p₀, J₀ i k • (b₀ i : V) := by
  classical
  let p₀ : ℕ := Module.finrank ℂ U₀; let b₀ : Module.Basis (Fin p₀) ℂ U₀ := Module.finBasis ℂ U₀
  let f₀ : Module.End ℂ U₀ := f.restrict hU₀_inv; let J₀ := LinearMap.toMatrix b₀ b₀ f₀
  refine ⟨p₀, b₀, J₀, ?_, fun k ↦ ?_⟩
  · intro z hz
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff] at hz; obtain ⟨c, hc0, hc⟩ := hz
    have hJc : J₀ *ᵥ c = z • c := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hc; exact hc.symm
    let u : U₀ := b₀.equivFun.symm c
    have hu_ne : (u : V) ≠ 0 :=
      fun hu0 ↦ hc0 (b₀.equivFun.symm.injective ((Subtype.ext hu0).trans (map_zero _).symm))
    have hfu : f₀ u = z • u := b₀.equivFun.injective <| by
      have hrepr : b₀.equivFun u = c := b₀.equivFun.apply_symm_apply c
      have hmat : b₀.equivFun (f₀ u) = J₀ *ᵥ b₀.equivFun u :=
        (LinearMap.toMatrix_mulVec_repr b₀ b₀ f₀ u).symm
      rw [hmat, hrepr, hJc, map_smul, hrepr]
    have hann_u : (aeval f P_H) (u : V) = 0 := LinearMap.mem_ker.mp (hU₀_ker u.2)
    have hfu_val : f (u : V) = z • (u : V) := congrArg Subtype.val hfu
    rw [aeval_end_apply_of_apply_eq_smul f hfu_val P_H] at hann_u
    exact hroots z ((smul_eq_zero.mp hann_u).resolve_right hu_ne)
  · have hrepr : f₀ (b₀ k) = ∑ i : Fin p₀, J₀ i k • b₀ i := by
      dsimp only [J₀]; simp_rw [LinearMap.toMatrix_apply]; exact (b₀.sum_repr (f₀ (b₀ k))).symm
    simpa [map_sum, f₀] using congrArg (U₀.subtype : U₀ →ₗ[ℂ] V) hrepr
private lemma exists_nilpotent_jordanBlock_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] {g : Module.End ℂ V} (hg : IsNilpotent g) :
    ∃ (q_i : ℕ) (p_i : Fin q_i → ℕ) (b : Module.Basis (Σ j : Fin q_i, Fin (p_i j)) ℂ V),
      0 < q_i ∧ (∀ j, 1 ≤ p_i j) ∧ ∀ a : Σ j : Fin q_i, Fin (p_i j),
        g (b a) = ∑ a' : Σ j : Fin q_i, Fin (p_i j),
          (if a'.1 = a.1 ∧ (a'.2 : ℕ) + 1 = (a.2 : ℕ) then (1 : ℂ) else 0) • b a' := by
  classical
  obtain ⟨ι, hfin, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hg; let _ : Fintype ι := hfin
  let q_i : ℕ := Fintype.card ι; let e_q : Fin q_i ≃ ι := (Fintype.equivFin ι).symm
  let p_i : Fin q_i → ℕ := fun j ↦ c.len (e_q j)
  have hq_pos : 0 < q_i := by
    have hfr : 0 < Module.finrank ℂ V := Module.finrank_pos
    rw [c.finrank_eq_sum_len] at hfr; by_contra hq0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hq0); simp at hfr
  have hp_pos : ∀ j : Fin q_i, 1 ≤ p_i j := fun j ↦ c.len_pos (e_q j)
  let τ : (Σ j : Fin q_i, Fin (p_i j)) ≃ Σ x : ι, Fin (c.len x) :=
    Equiv.sigmaCongr e_q fun _ ↦ Fin.revPerm
  let b : Module.Basis (Σ j : Fin q_i, Fin (p_i j)) ℂ V := c.basis.reindex τ.symm
  have hb : ∀ (j : Fin q_i) (r : Fin (p_i j)), b ⟨j, r⟩ = c.basis ⟨e_q j, Fin.rev r⟩ :=
    fun j r ↦ by simp [b, τ, Equiv.sigmaCongr]
  refine ⟨q_i, p_i, b, hq_pos, hp_pos, ?_⟩; rintro ⟨j, r⟩
  have hp_eq : p_i j = c.len (e_q j) := rfl; have hr_lt : (r : ℕ) < p_i j := r.isLt
  rw [hb, c.apply_basis]; by_cases hr0 : (r : ℕ) = 0
  · have hnot : ¬ (Fin.rev r : ℕ) + 1 < c.len (e_q j) := by rw [Fin.val_rev, hr0, ← hp_eq]; omega
    simp only [hnot, ↓reduceDIte]; exact (Finset.sum_eq_zero fun a' _ ↦ by simp [hr0]).symm
  · let rPrev : Fin (p_i j) := ⟨(r : ℕ) - 1, by omega⟩
    have hlt : (Fin.rev r : ℕ) + 1 < c.len (e_q j) := by rw [Fin.val_rev, ← hp_eq]; omega
    have hrev_eq : (⟨(Fin.rev r : ℕ) + 1, hlt⟩ : Fin (c.len (e_q j))) = Fin.rev rPrev := by
      ext; simp only [Fin.val_rev, rPrev]; omega
    simp only [hlt, ↓reduceDIte]; rw [hrev_eq, ← hb, Finset.sum_eq_single ⟨j, rPrev⟩]
    · have hcond : (⟨j, rPrev⟩ : Σ j', Fin (p_i j')).1 = j ∧
          ((⟨j, rPrev⟩ : Σ j', Fin (p_i j')).2 : ℕ) + 1 = (r : ℕ) :=
        ⟨rfl, by dsimp only [rPrev]; omega⟩
      simp [hcond]
    · rintro ⟨ja, ra⟩ _ ha'
      have hcond : ¬ (ja = j ∧ (ra : ℕ) + 1 = (r : ℕ)) := by
        rintro ⟨rfl, _⟩; exact ha' (congrArg (Sigma.mk ja) (Fin.ext (by dsimp only [rPrev]; omega)))
      simp [hcond]
    · exact fun hc ↦ (hc (Finset.mem_univ _)).elim
/-- Every real controllable closed-left-half-plane pair `(A, B)` admits a complex
`ClosedLHPJordanReduction A B`. -/
theorem IsControllableClosedLHP.nonempty_jordanReduction {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B) :
    Nonempty (ClosedLHPJordanReduction A B) := by
  classical
  obtain ⟨hctrl, hlhp⟩ := isControllableClosedLHP_iff.mp hAB
  set A_ℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ); set B_ℂ : Matrix n m ℂ := B.map (algebraMap ℝ ℂ)
  set f : Module.End ℂ (n → ℂ) := A_ℂ.mulVecLin; set d : ℕ := Fintype.card n
  set S : Finset ℂ := (eigenvalueMultiset A).toFinset
  have hs : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → IsUnit (μ - ν) :=
    fun _ _ _ _ hne ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hf_ann : aeval f (∏ ν ∈ S, (X - C ν) ^ d) = 0 :=
    aeval_mulVecLin_eq_zero_of_dvd_charpoly A_ℂ (charpoly_dvd_prod_X_sub_C_pow_card A)
  set W : ℂ → Submodule ℂ (n → ℂ) := fun μ ↦ f.genEigenspace μ d
  have hW_top : (⨆ μ ∈ S, W μ) = ⊤ := by
    dsimp only [W]
    rw [← Module.End.ker_aeval_prod_X_sub_C_pow_eq_biSup f S hs (fun _ ↦ d), hf_ann,
      LinearMap.ker_zero]
  set S_hurwitz : Finset ℂ := S.filter fun μ ↦ μ.re < 0
  set S_imag : Finset ℂ := S.filter fun μ ↦ μ.re = 0
  have hS_union : S_hurwitz ∪ S_imag = S := by
    ext μ; simp only [S_hurwitz, S_imag, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hμ ↦ ?_⟩
    exact (lt_or_eq_of_le (hlhp μ (Multiset.mem_toFinset.mp hμ))).imp (⟨hμ, ·⟩) (⟨hμ, ·⟩)
  set U₀ : Submodule ℂ (n → ℂ) := ⨆ μ ∈ S_hurwitz, W μ
  have hU₀_inv : ∀ x ∈ U₀, f x ∈ U₀ := by
    have hle : U₀ ≤ U₀.comap f := iSup₂_le fun μ hμ _ hx ↦
      Submodule.mem_comap.mpr (le_biSup W hμ (Module.End.genEigenspace_mem_invtSubmodule f μ d hx))
    exact fun _ hx ↦ hle hx
  let P_H : ℂ[X] := ∏ μ ∈ S_hurwitz, (X - C μ) ^ d
  have hU₀_ker : U₀ ≤ LinearMap.ker (aeval f P_H) := iSup₂_le fun μ hμ x hx ↦ by
    obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun ν ↦ (X - C ν) ^ d) hμ
    rw [LinearMap.mem_ker]; dsimp only [P_H]; rw [hQ, mul_comm, map_mul, mul_apply_eq_comp]
    have hx0 : ((f - μ • (1 : Module.End ℂ (n → ℂ))) ^ d) x = 0 := by
      simpa [W, Module.End.mem_genEigenspace_nat] using hx
    have haeval_pow : aeval f ((X - C μ) ^ d) = (f - μ • (1 : Module.End ℂ (n → ℂ))) ^ d := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [haeval_pow, hx0, map_zero]
  have hP_H_roots : ∀ z : ℂ, P_H.eval z = 0 → z.re < 0 := fun z hz ↦ by
    rw [eval_prod, Finset.prod_eq_zero_iff] at hz; obtain ⟨μ, hμ, hpow0⟩ := hz
    simp only [eval_pow, eval_sub, eval_X, eval_C] at hpow0
    rw [sub_eq_zero.mp (pow_eq_zero_iff'.mp hpow0).1]; exact (Finset.mem_filter.mp hμ).2
  obtain ⟨p₀, b₀, J₀, hJ₀_spec, hf_b₀⟩ := exists_hurwitz_subspace_basis hU₀_inv hU₀_ker hP_H_roots
  set s : ℕ := S_imag.card; let e_imag : Fin s ≃ S_imag := S_imag.equivFin.symm
  let lam : Fin s → ℂ := fun i ↦ (e_imag i).1
  have h_lam_inj : Function.Injective lam := Subtype.val_injective.comp e_imag.injective
  have h_lam_re : ∀ i : Fin s, (lam i).re = 0 := fun i ↦ (Finset.mem_filter.mp (e_imag i).2).2
  have h_lam_mem_S : ∀ i : Fin s, lam i ∈ S := fun i ↦ (Finset.mem_filter.mp (e_imag i).2).1
  let U_imag : Fin s → Submodule ℂ (n → ℂ) := fun i ↦ W (lam i)
  have h_sub_inv : ∀ i : Fin s, ∀ x ∈ U_imag i,
      (f - lam i • (1 : Module.End ℂ (n → ℂ))) x ∈ U_imag i := fun i x hx ↦ by
    dsimp only [U_imag, W] at hx ⊢; rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx ⊢
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hx, map_zero]
  let g_i : ∀ i : Fin s, Module.End ℂ (U_imag i) :=
    fun i ↦ (f - lam i • (1 : Module.End ℂ (n → ℂ))).restrict (h_sub_inv i)
  have hg_nil : ∀ i : Fin s, IsNilpotent (g_i i) := fun i ↦ by
    have hg_coe : ∀ v : U_imag i,
        (g_i i v : n → ℂ) = (f - lam i • (1 : Module.End ℂ (n → ℂ))) (v : n → ℂ) := fun _ ↦ rfl
    have hpow_coe : ∀ (k : ℕ) (u : U_imag i), (((g_i i) ^ k) u : n → ℂ) =
        ((f - lam i • (1 : Module.End ℂ (n → ℂ))) ^ k) (u : n → ℂ) := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro u
        have hstep : (((g_i i) ^ (k + 1)) u : n → ℂ) = (g_i i (((g_i i) ^ k) u) : n → ℂ) := by
          rw [pow_succ', mul_apply_eq_comp]
        rw [hstep, hg_coe, ih u, ← mul_apply_eq_comp, ← pow_succ']
    refine ⟨d, LinearMap.ext fun u ↦ Subtype.ext ?_⟩
    have hu2 : (u : n → ℂ) ∈ f.genEigenspace (lam i) d := u.2
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hu2; exact (hpow_coe d u).trans hu2
  have hU_nontriv : ∀ i : Fin s, Nontrivial (U_imag i) := fun i ↦ by
    have hspec : lam i ∈ spectrum ℂ A_ℂ :=
      mem_eigenvalueMultiset_iff_mem_spectrum.mp (Multiset.mem_toFinset.mp (h_lam_mem_S i))
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff] at hspec; obtain ⟨v, hv0, hv⟩ := hspec
    have hfv : (f - lam i • (1 : Module.End ℂ (n → ℂ))) v = 0 := by
      change A_ℂ *ᵥ v - lam i • v = 0
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hv; rw [← hv, sub_self]
    have hd_pos : 0 < d := by
      obtain ⟨r, _⟩ := Function.ne_iff.mp hv0; have : Nonempty n := ⟨r⟩; exact Fintype.card_pos
    have hv_mem : v ∈ U_imag i := by
      dsimp only [U_imag, W]; rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
      rw [hm, pow_succ, mul_apply_eq_comp, hfv, map_zero]
    exact ⟨⟨0, ⟨v, hv_mem⟩, fun h ↦ hv0 (congrArg Subtype.val h).symm⟩⟩
  have hex_i := fun i : Fin s ↦
    @exists_nilpotent_jordanBlock_basis (U_imag i) _ _ _ (hU_nontriv i) (g_i i) (hg_nil i)
  choose q p b_i h_q_pos h_p_pos hg_app using hex_i
  let v_tot : JordanTotalIdx p₀ q p → (n → ℂ) :=
    Sum.elim (fun k ↦ (b₀ k : n → ℂ)) (fun ⟨i, a⟩ ↦ (b_i i a : n → ℂ))
  have hspan : Submodule.span ℂ (Set.range v_tot) = ⊤ := by
    rw [eq_top_iff, ← hW_top, ← hS_union]; refine iSup_le fun μ ↦ iSup_le fun hμ x hx ↦ ?_
    rcases Finset.mem_union.mp hμ with hH | hI
    · have hxU : x ∈ U₀ := le_biSup W hH hx
      have hsum := congrArg (U₀.subtype : U₀ →ₗ[ℂ] (n → ℂ)) (b₀.sum_repr ⟨x, hxU⟩)
      simp only [map_sum, map_smul, Submodule.coe_subtype] at hsum; rw [← hsum]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl k, rfl⟩)
    · let i : Fin s := e_imag.symm ⟨μ, hI⟩
      have hxU : x ∈ U_imag i := by dsimp only [U_imag, lam, i]; rwa [Equiv.apply_symm_apply]
      have hsum := congrArg ((U_imag i).subtype : U_imag i →ₗ[ℂ] (n → ℂ))
        ((b_i i).sum_repr ⟨x, hxU⟩)
      simp only [map_sum, map_smul, Submodule.coe_subtype] at hsum; rw [← hsum]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr ⟨i, a⟩, rfl⟩)
  have hli : LinearIndependent ℂ v_tot := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fintype.sum_sum_type] at hc
    have h_sig : (∑ x : Σ i : Fin s, ImagBlockIdx q p i, c (Sum.inr x) • v_tot (Sum.inr x)) =
        ∑ i : Fin s, ∑ a : ImagBlockIdx q p i, c (Sum.inr ⟨i, a⟩) • (b_i i a : n → ℂ) := by
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma]; rfl
    have h_inl : (∑ k : Fin p₀, c (Sum.inl k) • v_tot (Sum.inl k)) =
        ∑ k : Fin p₀, c (Sum.inl k) • (b₀ k : n → ℂ) := rfl
    rw [h_inl, h_sig] at hc; set u₀ : n → ℂ := ∑ k : Fin p₀, c (Sum.inl k) • (b₀ k : n → ℂ)
    set u_i : Fin s → (n → ℂ) :=
      fun i ↦ ∑ a : ImagBlockIdx q p i, c (Sum.inr ⟨i, a⟩) • (b_i i a : n → ℂ)
    have hu₀_mem : u₀ ∈ U₀ := Submodule.sum_mem U₀ fun k _ ↦ Submodule.smul_mem U₀ _ (b₀ k).2
    have hu_i_mem : ∀ i : Fin s, u_i i ∈ W (lam i) :=
      fun i ↦ Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (b_i i a).2
    have hu_i_zero : ∀ i : Fin s, u_i i = 0 := fun i ↦ by
      let π := Module.End.primarySpectralProj f S hs (fun _ ↦ d) (lam i)
      have hπ_all : π (u₀ + ∑ k : Fin s, u_i k) = 0 := by rw [hc, map_zero]
      have hπ_u₀ : π u₀ = 0 := by
        have hker : U₀ ≤ LinearMap.ker π := iSup₂_le fun μ hμ x hx ↦ LinearMap.mem_ker.mpr <| by
          have hμS : μ ∈ S := (Finset.mem_filter.mp hμ).1
          have hne : lam i ≠ μ := fun heq ↦ by
            have hre1 := h_lam_re i; have hre2 := (Finset.mem_filter.mp hμ).2
            rw [heq] at hre1; linarith
          exact Module.End.primarySpectralProj_apply_eq_zero_of_mem_genEigenspace_of_ne hs hf_ann
            hμS hne hx
        exact LinearMap.mem_ker.mp (hker hu₀_mem)
      rw [map_add, hπ_u₀, zero_add, map_sum, Finset.sum_eq_single i] at hπ_all
      · rwa [Module.End.primarySpectralProj_apply_of_mem_genEigenspace hs hf_ann (h_lam_mem_S i)
          (hu_i_mem i)] at hπ_all
      · intro k _ hki
        exact Module.End.primarySpectralProj_apply_eq_zero_of_mem_genEigenspace_of_ne hs hf_ann
          (h_lam_mem_S k) (h_lam_inj.ne hki.symm) (hu_i_mem k)
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    have hu₀_zero : u₀ = 0 := by simpa [hu_i_zero] using hc
    rintro (k | ⟨i, a⟩)
    · exact Fintype.linearIndependent_iff.mp b₀.linearIndependent _
        (Subtype.ext (by simpa [u₀] using hu₀_zero)) k
    · exact Fintype.linearIndependent_iff.mp (b_i i).linearIndependent _
        (Subtype.ext (by simpa [u_i] using hu_i_zero i)) a
  let B_tot : Module.Basis (JordanTotalIdx p₀ q p) ℂ (n → ℂ) := Module.Basis.mk hli hspan.ge
  have hB_tot_apply : ∀ x, B_tot x = v_tot x := Module.Basis.mk_apply hli hspan.ge
  let stdBasis : Module.Basis n ℂ (n → ℂ) := Pi.basisFun ℂ n
  let T_fwd : Matrix n (JordanTotalIdx p₀ q p) ℂ := stdBasis.toMatrix B_tot
  let T_inv : Matrix (JordanTotalIdx p₀ q p) n ℂ := B_tot.toMatrix stdBasis
  have hT_inv_mul : T_inv * T_fwd = 1 := Module.Basis.toMatrix_mul_toMatrix_flip B_tot stdBasis
  have hT_fwd_mul : T_fwd * T_inv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip stdBasis B_tot
  have hT_fwd_entry : ∀ (r : n) (x : JordanTotalIdx p₀ q p), T_fwd r x = B_tot x r :=
    fun r x ↦ by simp [T_fwd, stdBasis, Module.Basis.toMatrix_apply]
  have hf_B_tot : ∀ y : JordanTotalIdx p₀ q p, f (B_tot y) =
      ∑ x : JordanTotalIdx p₀ q p, closedLHPJordanMatrix J₀ lam q p x y • B_tot x := by
    rintro (k | ⟨i, a⟩)
    · rw [Fintype.sum_sum_type]
      have h_inr0 : ∑ x : Σ i', ImagBlockIdx q p i',
          closedLHPJordanMatrix J₀ lam q p (Sum.inr x) (Sum.inl k) • B_tot (Sum.inr x) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by
          rw [closedLHPJordanMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_smul]
      rw [h_inr0, add_zero, hB_tot_apply]; dsimp only [v_tot, Sum.elim_inl]
      rw [hf_b₀ k]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [closedLHPJordanMatrix_inl_inl, hB_tot_apply]; rfl
    · rw [Fintype.sum_sum_type]
      have h_inl0 : ∑ k : Fin p₀, closedLHPJordanMatrix J₀ lam q p (Sum.inl k) (Sum.inr ⟨i, a⟩) •
          B_tot (Sum.inl k) = 0 := Finset.sum_eq_zero fun _ _ ↦ by
        rw [closedLHPJordanMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul]
      have h_sig : (∑ x : Σ i', ImagBlockIdx q p i',
          closedLHPJordanMatrix J₀ lam q p (Sum.inr x) (Sum.inr ⟨i, a⟩) • B_tot (Sum.inr x)) =
          ∑ i' : Fin s, ∑ a' : ImagBlockIdx q p i',
            closedLHPJordanMatrix J₀ lam q p (Sum.inr ⟨i', a'⟩) (Sum.inr ⟨i, a⟩) •
              B_tot (Sum.inr ⟨i', a'⟩) := by rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
      rw [h_inl0, zero_add, h_sig, Finset.sum_eq_single i]
      · simp only [closedLHPJordanMatrix_inr_inr_same, hB_tot_apply, v_tot, Sum.elim_inr]
        have hf_eq : f (b_i i a : n → ℂ) =
            lam i • (b_i i a : n → ℂ) + (g_i i (b_i i a) : n → ℂ) := by
          change f (b_i i a : n → ℂ) = lam i • (b_i i a : n → ℂ) +
            (f (b_i i a : n → ℂ) - lam i • (b_i i a : n → ℂ)); abel
        have hg_coe : (g_i i (b_i i a) : n → ℂ) = ∑ a' : ImagBlockIdx q p i,
            jordanNilpotentBlock q p i a' a • (b_i i a' : n → ℂ) := by
          have h := congrArg ((U_imag i).subtype : U_imag i →ₗ[ℂ] (n → ℂ)) (hg_app i a)
          rw [map_sum] at h; refine h.trans (Finset.sum_congr rfl fun a' _ ↦ ?_)
          rw [jordanNilpotentBlock_apply]; rfl
        have hlam_sum : lam i • (b_i i a : n → ℂ) = ∑ a' : ImagBlockIdx q p i,
            (if a' = a then lam i else 0) • (b_i i a' : n → ℂ) := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ ha'; simp [ha']
          · exact fun hc ↦ (hc (Finset.mem_univ _)).elim
        rw [hf_eq, hg_coe, hlam_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a' _ ↦ by
          rw [← add_smul, imagJordanBlock_apply, jordanNilpotentBlock_apply]
      · intro i' _ hi'; exact Finset.sum_eq_zero fun a' _ ↦ by
          simp [closedLHPJordanMatrix_inr_inr_of_ne _ _ _ _ hi']
      · exact fun hc ↦ (hc (Finset.mem_univ i)).elim
  have hAT : A_ℂ * T_fwd = T_fwd * closedLHPJordanMatrix J₀ lam q p := by
    ext r y; have h1 : (A_ℂ * T_fwd) r y = (f (B_tot y)) r := by
      simp only [f, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        hT_fwd_entry]
    have h2 : (T_fwd * closedLHPJordanMatrix J₀ lam q p) r y =
        (∑ x, closedLHPJordanMatrix J₀ lam q p x y • B_tot x) r := by
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hT_fwd_entry,
        mul_comm]
    rw [h1, h2, hf_B_tot y]
  have hconj_A : T_inv * A_ℂ * T_fwd = closedLHPJordanMatrix J₀ lam q p := by
    rw [Matrix.mul_assoc, hAT, ← Matrix.mul_assoc, hT_inv_mul, Matrix.one_mul]
  have hctrl_J : Matrix.IsControllable (closedLHPJordanMatrix J₀ lam q p) (T_inv * B_ℂ) := by
    rw [← hconj_A]
    exact isControllable_conj_of_mul_eq_one hT_inv_mul hT_fwd_mul
      ((Matrix.isControllable_map_iff (algebraMap ℝ ℂ) A B).mpr hctrl)
  exact ⟨⟨p₀, s, q, p, h_p_pos, h_q_pos, lam, h_lam_inj, h_lam_re, J₀, hJ₀_spec, T_fwd, T_inv,
    hT_inv_mul, hT_fwd_mul, hconj_A, hctrl_J⟩⟩
/-- Construct a `ClosedLHPJordanReduction A B` for any real controllable closed-LHP pair. -/
noncomputable def IsControllableClosedLHP.jordanReduction {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B) :
    ClosedLHPJordanReduction A B := (IsControllableClosedLHP.nonempty_jordanReduction hAB).some
end JordanBasisReduction

/-! ### 3. Complex Continuous Sylvester and Hurwitz Lyapunov Operators -/
section ComplexSylvesterLyapunov
section SylvesterOperator
variable {α β : Type*} [Fintype α] [Fintype β]
private lemma mem_spectrum_neg_iff [DecidableEq α] {M : Matrix α α ℂ} {z : ℂ} :
    z ∈ spectrum ℂ (-M) ↔ -z ∈ spectrum ℂ M := by
  simp only [spectrum.mem_iff]; let X : Matrix α α ℂ := algebraMap ℂ (Matrix α α ℂ) (-z) - M
  have heq : algebraMap ℂ (Matrix α α ℂ) z - -M = -X := by
    simp [X, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm]
  rw [heq]; exact not_congr ⟨fun h ↦ by have h' := h.neg; rwa [neg_neg] at h', IsUnit.neg⟩
private lemma mem_spectrum_conjTranspose_iff [DecidableEq α] {M : Matrix α α ℂ} {z : ℂ} :
    z ∈ spectrum ℂ Mᴴ ↔ star z ∈ spectrum ℂ M := by
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have heq : (algebraMap ℂ (Matrix α α ℂ) z - Mᴴ)ᴴ = algebraMap ℂ (Matrix α α ℂ) (star z) - M := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [← star_eq_zero, ← Matrix.det_conjTranspose, heq]
private lemma re_lt_zero_of_mem_spectrum_conjTranspose [DecidableEq α] {M : Matrix α α ℂ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) {z : ℂ} (hz : z ∈ spectrum ℂ Mᴴ) : z.re < 0 := by
  simpa using hM (star z) (mem_spectrum_conjTranspose_iff.mp hz)
/-- Continuous `ℂ`-linear additive Sylvester operator `X ↦ M * X + X * N` on `Matrix α β ℂ`. -/
noncomputable def complexSylvesterCLM (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
    Matrix α β ℂ →L[ℂ] Matrix α β ℂ :=
  (Matrix.mulLeftLinearMap ℂ β M + Matrix.mulRightLinearMap ℂ α N).toContinuousLinearMap
theorem complexSylvesterCLM_def (M : Matrix α α ℂ) (N : Matrix β β ℂ) : complexSylvesterCLM M N =
    (Matrix.mulLeftLinearMap ℂ β M + Matrix.mulRightLinearMap ℂ α N).toContinuousLinearMap := by rfl
@[simp, grind =] theorem complexSylvesterCLM_apply (M : Matrix α α ℂ) (N : Matrix β β ℂ)
    (X : Matrix α β ℂ) : complexSylvesterCLM M N X = M * X + X * N := by simp [complexSylvesterCLM]
theorem toLinearMap_complexSylvesterCLM (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
    (complexSylvesterCLM M N).toLinearMap = Matrix.sylvesterMap M (-N) := by
  ext X i j; simp [complexSylvesterCLM]
variable [DecidableEq α] [DecidableEq β]
private lemma isCoprime_charpoly_neg_of_disjoint_spectrum {M : Matrix α α ℂ} {N : Matrix β β ℂ}
    (hdisj : Disjoint (spectrum ℂ M) (spectrum ℂ (-N))) : IsCoprime M.charpoly (-N).charpoly := by
  rw [charpoly_eq_prod_roots M, charpoly_eq_prod_roots (-N)]
  refine IsCoprime.prod_left fun a ha ↦ IsCoprime.prod_right fun b hb ↦ ?_
  have ha_spec : a ∈ spectrum ℂ M := mem_spectrum_of_eval_charpoly_eq_zero
    ((mem_roots (Matrix.charpoly_monic M).ne_zero).mp (Multiset.mem_toFinset.mp ha))
  have hb_spec : b ∈ spectrum ℂ (-N) := mem_spectrum_of_eval_charpoly_eq_zero
    ((mem_roots (Matrix.charpoly_monic (-N)).ne_zero).mp (Multiset.mem_toFinset.mp hb))
  have hab : a ≠ b := fun heq ↦ Set.disjoint_left.mp hdisj ha_spec (heq ▸ hb_spec)
  exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
/-- **Complex Sylvester–Rosenblum bijectivity**. -/
theorem bijective_complexSylvesterCLM_of_disjoint_spectrum {M : Matrix α α ℂ} {N : Matrix β β ℂ}
    (hdisj : Disjoint (spectrum ℂ M) (spectrum ℂ (-N))) :
    Function.Bijective (complexSylvesterCLM M N) := by
  change Function.Bijective (complexSylvesterCLM M N).toLinearMap
  rw [toLinearMap_complexSylvesterCLM]
  exact Matrix.bijective_sylvesterMap_of_isCoprime_charpoly M (-N)
    (isCoprime_charpoly_neg_of_disjoint_spectrum hdisj)
/-- Continuous linear isomorphism `Matrix α β ℂ ≃L[ℂ] Matrix α β ℂ` induced by
`X ↦ M * X + X * N` when `Disjoint (spectrum ℂ M) (spectrum ℂ (-N))`. -/
noncomputable def complexSylvesterCLEOfDisjointSpectrum {M : Matrix α α ℂ} {N : Matrix β β ℂ}
    (hdisj : Disjoint (spectrum ℂ M) (spectrum ℂ (-N))) : Matrix α β ℂ ≃L[ℂ] Matrix α β ℂ :=
  (LinearEquiv.ofBijective (complexSylvesterCLM M N).toLinearMap
    (bijective_complexSylvesterCLM_of_disjoint_spectrum hdisj)).toContinuousLinearEquiv
@[simp, grind =] theorem complexSylvesterCLEOfDisjointSpectrum_apply {M : Matrix α α ℂ}
    {N : Matrix β β ℂ} (hdisj : Disjoint (spectrum ℂ M) (spectrum ℂ (-N))) (X : Matrix α β ℂ) :
    complexSylvesterCLEOfDisjointSpectrum hdisj X = M * X + X * N := by
  simp [complexSylvesterCLEOfDisjointSpectrum, complexSylvesterCLM]
theorem eq_zero_of_mul_add_mul_eq_zero_of_disjoint_spectrum {M : Matrix α α ℂ} {N : Matrix β β ℂ}
    {X : Matrix α β ℂ} (hdisj : Disjoint (spectrum ℂ M) (spectrum ℂ (-N)))
    (hX : M * X + X * N = 0) : X = 0 :=
  (bijective_complexSylvesterCLM_of_disjoint_spectrum hdisj).1 (by simpa using hX)
theorem disjoint_spectrum_neg_of_re_lt_zero_of_re_nonpos {M : Matrix α α ℂ} {N : Matrix β β ℂ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (hN : ∀ w ∈ spectrum ℂ N, w.re ≤ 0) :
    Disjoint (spectrum ℂ M) (spectrum ℂ (-N)) := by
  refine Set.disjoint_left.mpr fun z hzM hzN ↦ ?_
  have h1 := hM z hzM; have h2 := hN (-z) (mem_spectrum_neg_iff.mp hzN)
  simp only [Complex.neg_re] at h2; linarith
theorem bijective_complexSylvesterCLM_of_re_lt_zero_of_re_nonpos {M : Matrix α α ℂ}
    {N : Matrix β β ℂ} (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (hN : ∀ w ∈ spectrum ℂ N, w.re ≤ 0) :
    Function.Bijective (complexSylvesterCLM M N) :=
  bijective_complexSylvesterCLM_of_disjoint_spectrum
    (disjoint_spectrum_neg_of_re_lt_zero_of_re_nonpos hM hN)
/-- Bijectivity of `Matrix.sylvesterMap M N` (`X ↦ M * X - X * N`) when `Re σ(M) < 0` and
`0 ≤ Re σ(N)`. -/
theorem bijective_sylvesterMap_of_re_lt_zero_of_re_nonneg {M : Matrix α α ℂ}
    {N : Matrix β β ℂ} (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (hN : ∀ w ∈ spectrum ℂ N, 0 ≤ w.re) :
    Function.Bijective (Matrix.sylvesterMap M N) := by
  have hneg : ∀ w ∈ spectrum ℂ (-N), w.re ≤ 0 := fun w hw ↦ by
    have := hN (-w) (mem_spectrum_neg_iff.mp hw); simp only [Complex.neg_re] at this; linarith
  have heq : Matrix.sylvesterMap M N = (complexSylvesterCLM M (-N)).toLinearMap := by
    rw [toLinearMap_complexSylvesterCLM, neg_neg]
  rw [heq]; exact bijective_complexSylvesterCLM_of_re_lt_zero_of_re_nonpos hM hneg
/-- **Parametric Sylvester limit theorem**. -/
theorem tendsto_of_tendsto_complexSylvester {ι : Type*} {l : Filter ι}
    {M : ι → Matrix α α ℂ} {N : ι → Matrix β β ℂ} {X : ι → Matrix α β ℂ}
    {M₀ : Matrix α α ℂ} {N₀ : Matrix β β ℂ} {C₀ : Matrix α β ℂ}
    (hdisj : Disjoint (spectrum ℂ M₀) (spectrum ℂ (-N₀)))
    (hM : Tendsto M l (𝓝 M₀)) (hN : Tendsto N l (𝓝 N₀))
    (hC : Tendsto (fun γ ↦ M γ * X γ + X γ * N γ) l (𝓝 C₀)) :
    Tendsto X l (𝓝 ((complexSylvesterCLEOfDisjointSpectrum hdisj).symm C₀)) := by
  let K : ι → Matrix (β × α) (β × α) ℂ := fun γ ↦ Matrix.kroneckerSum (N γ)ᵀ (M γ)
  let K₀ : Matrix (β × α) (β × α) ℂ := Matrix.kroneckerSum N₀ᵀ M₀
  have hK : Tendsto K l (𝓝 K₀) := tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ by
    simp only [K, K₀, Matrix.kroneckerSum_apply, Matrix.transpose_apply]; refine Tendsto.add ?_ ?_
    · by_cases h1 : p.2 = q.2
      · simpa [h1] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN q.1)) p.1
      · simp only [h1, ↓reduceIte]; exact tendsto_const_nhds
    · by_cases h2 : p.1 = q.1
      · simpa [h2] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM p.2)) q.2
      · simp only [h2, ↓reduceIte]; exact tendsto_const_nhds
  have hvec_eq : ∀ (P : Matrix α α ℂ) (Q : Matrix β β ℂ) (Y : Matrix α β ℂ),
      Matrix.kroneckerSum Qᵀ P *ᵥ Y.vec = (P * Y + Y * Q).vec := fun P Q Y ↦ by
    have h := (Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec P Qᵀ Y).symm
    rw [Matrix.transpose_transpose] at h; exact h
  have hK₀_inj : Function.Injective K₀.mulVec := by
    intro v₁ v₂ hv; let Y₁ : Matrix α β ℂ := Matrix.of fun i j ↦ v₁ (j, i)
    let Y₂ : Matrix α β ℂ := Matrix.of fun i j ↦ v₂ (j, i)
    have hY₁ : Y₁.vec = v₁ := rfl; have hY₂ : Y₂.vec = v₂ := rfl
    have hsylv : complexSylvesterCLM M₀ N₀ Y₁ = complexSylvesterCLM M₀ N₀ Y₂ := by
      apply Matrix.vec_inj.mp
      rw [complexSylvesterCLM_apply, complexSylvesterCLM_apply, ← hvec_eq, ← hvec_eq, hY₁, hY₂]
      exact hv
    rw [← hY₁, ← hY₂, (bijective_complexSylvesterCLM_of_disjoint_spectrum hdisj).1 hsylv]
  have hK₀_det : K₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det K₀).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hK₀_inj))
  have hdet_tendsto : Tendsto (fun γ ↦ (K γ).det) l (𝓝 K₀.det) :=
    (continuous_id.matrix_det.tendsto K₀).comp hK
  have hinv_tendsto : Tendsto (fun γ ↦ (K γ)⁻¹) l (𝓝 K₀⁻¹) := by
    have hinv_eq : ∀ P : Matrix (β × α) (β × α) ℂ, P⁻¹ = P.det⁻¹ • P.adjugate :=
      fun P ↦ by ext p q; simp [Matrix.inv_def]
    simp_rw [hinv_eq]
    exact (hdet_tendsto.inv₀ hK₀_det).smul ((continuous_id.matrix_adjugate.tendsto K₀).comp hK)
  let X₀ := (complexSylvesterCLEOfDisjointSpectrum hdisj).symm C₀
  have hK₀_X₀ : K₀⁻¹ *ᵥ C₀.vec = X₀.vec := by
    have hX₀ := (complexSylvesterCLEOfDisjointSpectrum hdisj).apply_symm_apply C₀
    rw [complexSylvesterCLEOfDisjointSpectrum_apply] at hX₀
    rw [← hX₀, ← hvec_eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul K₀ (isUnit_iff_ne_zero.mpr hK₀_det), Matrix.one_mulVec]
  have hev_vec : (fun γ ↦ (X γ).vec) =ᶠ[l]
      fun γ ↦ (K γ)⁻¹ *ᵥ (M γ * X γ + X γ * N γ).vec := by
    filter_upwards [hdet_tendsto.eventually (isOpen_compl_singleton.mem_nhds hK₀_det)] with γ hdet
    rw [← hvec_eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (K γ) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hC_vec : Tendsto (fun γ ↦ (M γ * X γ + X γ * N γ).vec) l (𝓝 C₀.vec) :=
    tendsto_pi_nhds.mpr fun pq ↦ (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC pq.2)) pq.1
  have hmulVec_tendsto :
      Tendsto (fun γ ↦ (K γ)⁻¹ *ᵥ (M γ * X γ + X γ * N γ).vec) l (𝓝 (K₀⁻¹ *ᵥ C₀.vec)) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto (K₀⁻¹, C₀.vec)).comp
      (hinv_tendsto.prodMk_nhds hC_vec)
  rw [hK₀_X₀] at hmulVec_tendsto
  have hX_vec := Tendsto.congr' hev_vec.symm hmulVec_tendsto
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mp hX_vec (j, i)
end SylvesterOperator
section HurwitzLyapunov
variable {α β : Type*} [Fintype α]
private noncomputable def mulVecComplexCLM (A : Matrix α α ℂ) : (α → ℂ) →L[ℂ] (α → ℂ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin
private lemma continuous_exp_mulVecComplexCLM (A : Matrix α α ℂ) (v : α → ℂ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • mulVecComplexCLM A) v := by
  let +nondep : NormedAlgebra ℚ ((α → ℂ) →L[ℂ] (α → ℂ)) := .restrictScalars ℚ ℂ _
  exact (ContinuousLinearMap.apply ℂ (α → ℂ) v).continuous.comp
    (NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const))
private lemma exp_mulVecComplexCLM_zero (A : Matrix α α ℂ) (v : α → ℂ) :
    NormedSpace.exp (((0 : ℝ) : ℂ) • mulVecComplexCLM A) v = v := by
  have h0 : ((0 : ℝ) : ℂ) • mulVecComplexCLM A = 0 := by
    rw [Complex.ofReal_zero]; exact zero_smul ℂ _
  let +nondep : NormedAlgebra ℚ ((α → ℂ) →L[ℂ] (α → ℂ)) := .restrictScalars ℚ ℂ _
  rw [h0, NormedSpace.exp_zero]; rfl
private lemma hasDerivAt_exp_mulVecComplexCLM (A : Matrix α α ℂ) (v : α → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • mulVecComplexCLM A) v)
      (A *ᵥ (NormedSpace.exp ((t : ℂ) • mulVecComplexCLM A) v)) t := by
  let L := mulVecComplexCLM A
  have hR : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • L))
      (L * NormedSpace.exp ((t : ℂ) • L)) t :=
    ((hasDerivAt_exp_smul_const' L (t : ℂ)).scomp t Complex.ofRealCLM.hasDerivAt).congr_deriv
      (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul])
  exact (((ContinuousLinearMap.apply ℂ (α → ℂ) v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t hR).congr_deriv rfl
private lemma hasDerivAt_lyapunovQuadForm_re {M W Q : Matrix α α ℂ}
    (hW : M * W + W * Mᴴ = -Q) (v : α → ℂ) (t : ℝ) : HasDerivAt
      (fun s : ℝ ↦ (star (NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v) ⬝ᵥ
        (W *ᵥ (NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v))).re)
      (-(star (NormedSpace.exp ((t : ℂ) • mulVecComplexCLM Mᴴ) v) ⬝ᵥ
        (Q *ᵥ (NormedSpace.exp ((t : ℂ) • mulVecComplexCLM Mᴴ) v))).re) t := by
  let x := fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v
  have hx : HasDerivAt x (Mᴴ *ᵥ x t) t := hasDerivAt_exp_mulVecComplexCLM Mᴴ v t
  have hWx : HasDerivAt (fun s : ℝ ↦ W *ᵥ x s) (W *ᵥ (Mᴴ *ᵥ x t)) t :=
    ((mulVecComplexCLM W).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hx
  have hterm : ∀ i : α, HasDerivAt (fun s : ℝ ↦ star (x s i) * (W *ᵥ x s) i)
      (star ((Mᴴ *ᵥ x t) i) * (W *ᵥ x t) i + star (x t i) * (W *ᵥ (Mᴴ *ᵥ x t)) i) t := fun i ↦ by
    let p_i : (α → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) i
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
      (p_i.hasFDerivAt.comp_hasDerivAt t hx)).mul (p_i.hasFDerivAt.comp_hasDerivAt t hWx)
  have hdot : HasDerivAt (fun s : ℝ ↦ star (x s) ⬝ᵥ (W *ᵥ x s))
      (star (Mᴴ *ᵥ x t) ⬝ᵥ (W *ᵥ x t) + star (x t) ⬝ᵥ (W *ᵥ (Mᴴ *ᵥ x t))) t := by
    simp only [dotProduct, Pi.star_apply]
    exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).congr_deriv
      Finset.sum_add_distrib
  have halg : star (Mᴴ *ᵥ x t) ⬝ᵥ (W *ᵥ x t) + star (x t) ⬝ᵥ (W *ᵥ (Mᴴ *ᵥ x t)) =
      -(star (x t) ⬝ᵥ (Q *ᵥ x t)) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec,
      hW, Matrix.neg_mulVec, dotProduct_neg]
  rw [halg] at hdot
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdot).congr_deriv (map_neg Complex.reCLM _)
private lemma lyapunovQuadForm_re_sub_eq_integral {M W Q : Matrix α α ℂ}
    (hW : M * W + W * Mᴴ = -Q) (v : α → ℂ) (T : ℝ) :
    (star v ⬝ᵥ (W *ᵥ v)).re - (star (NormedSpace.exp ((T : ℂ) • mulVecComplexCLM Mᴴ) v) ⬝ᵥ
        (W *ᵥ (NormedSpace.exp ((T : ℂ) • mulVecComplexCLM Mᴴ) v))).re =
      ∫ s in (0 : ℝ)..T, (star (NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v) ⬝ᵥ
        (Q *ᵥ (NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v))).re := by
  have hx := continuous_exp_mulVecComplexCLM Mᴴ v
  have hq : Continuous fun s : ℝ ↦ (star (NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v) ⬝ᵥ
      (Q *ᵥ (NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v))).re :=
    Complex.reCLM.continuous.comp ((continuous_star.comp hx).dotProduct
      ((mulVecComplexCLM Q).continuous.comp hx))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_lyapunovQuadForm_re hW v s) (hq.neg.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_neg, exp_mulVecComplexCLM_zero] at hftc; linarith
variable [DecidableEq α]
private lemma forall_pow_conjTranspose_exp_eq_zero {M : Matrix α α ℂ} {B : Matrix α β ℂ}
    {v : α → ℂ} (hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Bᴴ *ᵥ (NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v) = 0) : ∀ k : ℕ,
      (Bᴴ * Mᴴ ^ k) *ᵥ (NormedSpace.exp (((1 / 2 : ℝ) : ℂ) • mulVecComplexCLM Mᴴ) v) = 0 := by
  let x := fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v
  have hIoo : ∀ k : ℕ, ∀ s ∈ Set.Ioo (0 : ℝ) 1, (Bᴴ * Mᴴ ^ k) *ᵥ x s = 0 := fun k ↦ by
    induction k with
    | zero => intro s hs; rw [pow_zero, Matrix.mul_one]; exact hzero s ⟨hs.1.le, hs.2.le⟩
    | succ k ih =>
      intro s hs; ext u; let F : (α → ℂ) →L[ℝ] ℂ :=
        ({ toFun := fun w : α → ℂ ↦ ((Bᴴ * Mᴴ ^ k) *ᵥ w) u
           map_add' := fun w₁ w₂ ↦ by rw [Matrix.mulVec_add, Pi.add_apply]
           map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul, Complex.real_smul] } :
          (α → ℂ) →ₗ[ℝ] ℂ).toContinuousLinearMap
      have hderiv : HasDerivAt (fun r : ℝ ↦ F (x r)) (((Bᴴ * Mᴴ ^ (k + 1)) *ᵥ x s) u) s := by
        refine (F.hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_exp_mulVecComplexCLM Mᴴ v s)).congr_deriv ?_
        dsimp [F, x]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
      have hev : (fun r : ℝ ↦ F (x r)) =ᶠ[𝓝 s] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr; exact congrFun (ih r hr) u
      exact hderiv.unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev)
  exact fun k ↦ hIoo k (1 / 2) ⟨by norm_num, by norm_num⟩
/-- Existence and uniqueness of the solution `W` to `M * W + W * Mᴴ = -Q` for Hurwitz `M`. -/
theorem existsUnique_mul_add_mul_conjTranspose_eq {M : Matrix α α ℂ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (Q : Matrix α α ℂ) :
    ∃! W : Matrix α α ℂ, M * W + W * Mᴴ = -Q := by
  have hbij := bijective_complexSylvesterCLM_of_re_lt_zero_of_re_nonpos hM
    (fun w hw ↦ (re_lt_zero_of_mem_spectrum_conjTranspose hM hw).le)
  simpa only [complexSylvesterCLM_apply] using hbij.existsUnique (-Q)
theorem isHermitian_of_mul_add_mul_conjTranspose_eq {M W Q : Matrix α α ℂ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (hQ : Q.IsHermitian)
    (hW : M * W + W * Mᴴ = -Q) : W.IsHermitian := by
  have hbij := bijective_complexSylvesterCLM_of_re_lt_zero_of_re_nonpos hM
    (fun w hw ↦ (re_lt_zero_of_mem_spectrum_conjTranspose hM hw).le)
  apply hbij.1; rw [complexSylvesterCLM_apply, complexSylvesterCLM_apply]
  have hconj : (M * W + W * Mᴴ)ᴴ = (-Q)ᴴ := congrArg Matrix.conjTranspose hW
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_neg, hQ.eq, add_comm (Wᴴ * Mᴴ)] at hconj
  exact hconj.trans hW.symm
private lemma aeval_mulVecComplexCLM_charpoly (A : Matrix α α ℂ) :
    aeval (mulVecComplexCLM A) A.charpoly = 0 := by
  let φ : Matrix α α ℂ →ₐ[ℂ] ((α → ℂ) →L[ℂ] (α → ℂ)) :=
    (Module.End.toContinuousLinearMap (α → ℂ)).toAlgHom.comp Matrix.toLinAlgEquiv'.toAlgHom
  have hφ : ∀ N : Matrix α α ℂ, φ N = mulVecComplexCLM N := fun _ ↦ rfl
  rw [← hφ A, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
private lemma tendsto_exp_mulVecComplexCLM_atTop {A : Matrix α α ℂ}
    (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) (v : α → ℂ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • mulVecComplexCLM A) v) atTop (𝓝 0) := by
  obtain ⟨K, c, _, hc, hdecay⟩ :=
    (mulVecComplexCLM A).exists_norm_exp_smul_le_of_aeval_eq_zero'
      (aeval_mulVecComplexCLM_charpoly A) fun z hz ↦ hA z (mem_spectrum_of_eval_charpoly_eq_zero hz)
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ (K * Real.exp (-c * t)) * ‖v‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg v))
  · simpa [mul_zero, zero_mul] using
      ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul K).mul_const ‖v‖
/-- **Complex Hurwitz Lyapunov positive semidefiniteness**. -/
theorem posSemidef_of_mul_add_mul_conjTranspose_eq {M W Q : Matrix α α ℂ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (hQ : Q.PosSemidef)
    (hW : M * W + W * Mᴴ = -Q) : W.PosSemidef := by
  have hWherm := isHermitian_of_mul_add_mul_conjTranspose_eq hM hQ.isHermitian hW
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hWherm, fun v ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · let x := fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v
    have hM_ct : ∀ z ∈ spectrum ℂ Mᴴ, z.re < 0 :=
      fun _ hz ↦ re_lt_zero_of_mem_spectrum_conjTranspose hM hz
    have hx_lim : Tendsto x atTop (𝓝 0) := tendsto_exp_mulVecComplexCLM_atTop hM_ct v
    have hcont : Continuous fun u : α → ℂ ↦ (star u ⬝ᵥ (W *ᵥ u)).re :=
      Complex.reCLM.continuous.comp (continuous_star.dotProduct (mulVecComplexCLM W).continuous)
    have hE_lim : Tendsto (fun T : ℝ ↦ (star (x T) ⬝ᵥ (W *ᵥ x T)).re) atTop (𝓝 0) := by
      simpa only [Function.comp_def, star_zero, zero_dotProduct, Complex.zero_re] using
        (hcont.tendsto 0).comp hx_lim
    have hdiff_lim :
        Tendsto (fun T : ℝ ↦ (star v ⬝ᵥ (W *ᵥ v)).re - (star (x T) ⬝ᵥ (W *ᵥ x T)).re)
          atTop (𝓝 ((star v ⬝ᵥ (W *ᵥ v)).re)) := by simpa using tendsto_const_nhds.sub hE_lim
    refine ge_of_tendsto hdiff_lim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    dsimp only [x]; rw [lyapunovQuadForm_re_sub_eq_integral hW v T]
    exact intervalIntegral.integral_nonneg hT fun s _ ↦
      (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg _)).1
  · have hconj : star (star v ⬝ᵥ (W *ᵥ v)) = star v ⬝ᵥ (W *ᵥ v) := by
      have h1 := (Matrix.star_dotProduct (W *ᵥ v) v).symm
      rw [Matrix.star_mulVec, hWherm.eq, ← Matrix.dotProduct_mulVec] at h1; exact h1
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him; linarith
/-- **Complex Hurwitz Lyapunov positive definiteness (`Q.PosDef`)**. -/
theorem posDef_of_mul_add_mul_conjTranspose_eq_of_posDef {M W Q : Matrix α α ℂ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (hQ : Q.PosDef) (hW : M * W + W * Mᴴ = -Q) : W.PosDef := by
  have hpsd := posSemidef_of_mul_add_mul_conjTranspose_eq hM hQ.posSemidef hW
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun v hv ↦ Complex.pos_iff.mpr
    ⟨?_, (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).2⟩⟩
  let x := fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v
  have hE1_nn : 0 ≤ (star (x 1) ⬝ᵥ (W *ᵥ x 1)).re :=
    (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (x 1))).1
  have hsub := lyapunovQuadForm_re_sub_eq_integral hW v 1
  have hx_cont : Continuous x := continuous_exp_mulVecComplexCLM Mᴴ v
  have hq_cont : Continuous fun s : ℝ ↦ (star (x s) ⬝ᵥ (Q *ᵥ x s)).re :=
    Complex.reCLM.continuous.comp
      ((continuous_star.comp hx_cont).dotProduct ((mulVecComplexCLM Q).continuous.comp hx_cont))
  have hq0 : 0 < (star (x 0) ⬝ᵥ (Q *ᵥ x 0)).re := by
    dsimp only [x]; rw [exp_mulVecComplexCLM_zero]
    exact (Complex.pos_iff.mp (hQ.dotProduct_mulVec_pos hv)).1
  have hint_pos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one continuousOn_const hq_cont.continuousOn
    (fun s _ ↦ (Complex.nonneg_iff.mp (hQ.posSemidef.dotProduct_mulVec_nonneg (x s))).1)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hq0⟩
  simp only [intervalIntegral.integral_zero] at hint_pos
  dsimp only [x] at hE1_nn hint_pos; linarith
/-- **Complex Kalman–Lyapunov positive definiteness**. -/
theorem posDef_of_mul_add_mul_conjTranspose_eq_neg_mul_conjTranspose [Fintype β]
    {M W : Matrix α α ℂ} {B : Matrix α β ℂ} (hM : ∀ z ∈ spectrum ℂ M, z.re < 0)
    (hctrl : Matrix.IsControllable M B) (hW : M * W + W * Mᴴ = -(B * Bᴴ)) : W.PosDef := by
  have hBB_psd : (B * Bᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Bᴴ
  have hpsd := posSemidef_of_mul_add_mul_conjTranspose_eq hM hBB_psd hW
  refine hpsd.posDef_iff_mulVec_injective.mpr fun v₁ v₂ hv₁₂ ↦ ?_
  rw [← sub_eq_zero]; set v : α → ℂ := v₁ - v₂
  have hWv : W *ᵥ v = 0 := by dsimp [v]; rw [Matrix.mulVec_sub, hv₁₂, sub_self]
  let x := fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • mulVecComplexCLM Mᴴ) v
  have hsub := lyapunovQuadForm_re_sub_eq_integral hW v 1
  have hE0 : (star v ⬝ᵥ (W *ᵥ v)).re = 0 := by rw [hWv, dotProduct_zero, Complex.zero_re]
  have hE1_nn : 0 ≤ (star (x 1) ⬝ᵥ (W *ᵥ x 1)).re :=
    (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (x 1))).1
  have hint_le : ∫ s in (0 : ℝ)..1, (star (x s) ⬝ᵥ ((B * Bᴴ) *ᵥ x s)).re ≤ 0 := by
    dsimp only [x] at hE1_nn ⊢; linarith
  have hx_cont : Continuous x := continuous_exp_mulVecComplexCLM Mᴴ v
  have hq_cont : Continuous fun s : ℝ ↦ (star (x s) ⬝ᵥ ((B * Bᴴ) *ᵥ x s)).re :=
    Complex.reCLM.continuous.comp ((continuous_star.comp hx_cont).dotProduct
        ((mulVecComplexCLM (B * Bᴴ)).continuous.comp hx_cont))
  have hB_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, Bᴴ *ᵥ x s = 0 := by
    intro s hs; by_contra hne
    have hqs_eq : star (x s) ⬝ᵥ ((B * Bᴴ) *ᵥ x s) = star (Bᴴ *ᵥ x s) ⬝ᵥ (Bᴴ *ᵥ x s) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    have hpos_s : 0 < (star (x s) ⬝ᵥ ((B * Bᴴ) *ᵥ x s)).re := by
      rw [hqs_eq]
      exact (Complex.pos_iff.mp (lt_of_le_of_ne (dotProduct_star_self_nonneg _)
        (Ne.symm (dotProduct_star_self_eq_zero.not.mpr hne)))).1
    have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hq_cont.continuousOn
      (fun r _ ↦ (Complex.nonneg_iff.mp (hBB_psd.dotProduct_mulVec_nonneg (x r))).1)
      ⟨s, hs, hpos_s⟩
    simp only [intervalIntegral.integral_zero] at hlt_int; linarith
  have hpow := forall_pow_conjTranspose_exp_eq_zero hB_zero; set u : α → ℂ := x (1 / 2)
  have hstar_pow : ∀ k : ℕ, (Bᵀ * Mᵀ ^ k) *ᵥ star u = 0 := fun k ↦ by
    have hk := congrArg star (hpow k)
    have hst : star ((Bᴴ * Mᴴ ^ k) *ᵥ u) = (Bᵀ * Mᵀ ^ k) *ᵥ star u := by
      ext j; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, ← Matrix.conjTranspose_pow,
        ← Matrix.transpose_pow]
    rwa [hst, star_zero] at hk
  have hobs := Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl
  have hu0 : u = 0 := star_eq_zero.mp (Matrix.isObservable_iff_forall_eq_zero.mp hobs _ hstar_pow)
  have hexp0 : (((1 / 2 : ℝ) : ℂ) • mulVecComplexCLM Mᴴ).expEquiv v = 0 := by
    rw [ContinuousLinearMap.expEquiv_apply]; exact hu0
  exact (ContinuousLinearEquiv.map_eq_zero_iff _).mp hexp0
theorem isControllable_complex_add_smul_one_iff [Fintype β] (M : Matrix α α ℂ) (B : Matrix α β ℂ)
    (c : ℂ) : Matrix.IsControllable (M + c • 1) B ↔ Matrix.IsControllable M B := by
  simp only [Matrix.isControllable_iff_pbh]
  refine ⟨fun h μ v hv hMv ↦ h (μ + c) v hv ?_, fun h μ v hv hMv ↦ h (μ - c) v hv ?_⟩
  · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mulVec,
      hMv, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]
  · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hMv
    rw [sub_smul, ← hMv, add_sub_cancel_right]
/-- **Converse complex Lyapunov controllability**. -/
theorem isControllable_of_posDef_of_mul_add_mul_conjTranspose_eq [Fintype β]
    {M W : Matrix α α ℂ} {B : Matrix α β ℂ} (hM : ∀ z ∈ spectrum ℂ M, z.re < 0)
    (hW_pd : W.PosDef) (hW : M * W + W * Mᴴ = -(B * Bᴴ)) : Matrix.IsControllable M B := by
  rw [Matrix.isControllable_iff_pbh]; intro μ v hv hMv hBv
  let u : α → ℂ := star v; have hu_ne : u ≠ 0 := star_ne_zero.mpr hv
  have hMu : Mᴴ *ᵥ u = star μ • u := by
    ext i; simpa [u, Matrix.mulVec, dotProduct, mul_comm] using congrArg star (congrFun hMv i)
  have hBu : Bᴴ *ᵥ u = 0 := by
    ext j; simpa [u, Matrix.mulVec, dotProduct, mul_comm] using congrArg star (congrFun hBv j)
  have hμ_spec : μ ∈ spectrum ℂ M := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.det_transpose, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.transpose_sub, Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv,
      sub_self]
  have hμ_re : μ.re < 0 := hM μ hμ_spec
  have hlhs : star u ⬝ᵥ ((M * W + W * Mᴴ) *ᵥ u) = (μ + star μ) * (star u ⬝ᵥ (W *ᵥ u)) := by
    have h1 : star u ⬝ᵥ ((M * W) *ᵥ u) = μ * (star u ⬝ᵥ (W *ᵥ u)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose M,
        ← Matrix.star_mulVec, hMu, star_smul, star_star, smul_dotProduct, smul_eq_mul]
    have h2 : star u ⬝ᵥ ((W * Mᴴ) *ᵥ u) = star μ * (star u ⬝ᵥ (W *ᵥ u)) := by
      rw [← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2, add_mul]
  have hrhs : star u ⬝ᵥ (-(B * Bᴴ) *ᵥ u) = 0 := by
    rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, hBu, Matrix.mulVec_zero,
      dotProduct_zero, neg_zero]
  rw [hW, hrhs] at hlhs
  have hsum_ne : μ + star μ ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this; linarith
  exact (ne_of_gt (hW_pd.dotProduct_mulVec_pos hu_ne))
    ((mul_eq_zero.mp hlhs.symm).resolve_left hsum_ne)
theorem existsUnique_conjTranspose_mul_add_mul_eq {M : Matrix α α ℂ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (Q : Matrix α α ℂ) :
    ∃! W : Matrix α α ℂ, Mᴴ * W + W * M = -Q := by
  simpa only [Matrix.conjTranspose_conjTranspose] using existsUnique_mul_add_mul_conjTranspose_eq
    (fun _ hz ↦ re_lt_zero_of_mem_spectrum_conjTranspose hM hz) Q
theorem posSemidef_of_conjTranspose_mul_add_mul_eq {M W Q : Matrix α α ℂ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (hQ : Q.PosSemidef) (hW : Mᴴ * W + W * M = -Q) :
    W.PosSemidef := posSemidef_of_mul_add_mul_conjTranspose_eq
  (fun _ hz ↦ re_lt_zero_of_mem_spectrum_conjTranspose hM hz) hQ
  (by simpa [Matrix.conjTranspose_conjTranspose] using hW)
theorem posDef_of_conjTranspose_mul_add_mul_eq_of_posDef {M W Q : Matrix α α ℂ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) (hQ : Q.PosDef) (hW : Mᴴ * W + W * M = -Q) : W.PosDef :=
  posDef_of_mul_add_mul_conjTranspose_eq_of_posDef
    (fun _ hz ↦ re_lt_zero_of_mem_spectrum_conjTranspose hM hz) hQ
    (by simpa [Matrix.conjTranspose_conjTranspose] using hW)
end HurwitzLyapunov
end ComplexSylvesterLyapunov
end Papers.arxiv_2609_07281
