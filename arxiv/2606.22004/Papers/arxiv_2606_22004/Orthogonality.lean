module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004 (v2),
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Contour.Cycle.Residue
public import Papers.arxiv_2606_22004.ExplicitF

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy

/-!
# Asymmetric Five-Vertex Model: Contour Orthogonality of `F` and `FT`

Formalizes Subsection 2.3 ("Orthogonality", Theorem 2.5) of `arXiv:2606.22004v2`: normalized
contour integrals (`normIntegral`, `multiNormIntegral`), integrand factorization `(2.36)`
(`orthogonality_integrand`), contour-integral matrix `orthogMatrixB` and folding `(2.37)`
(`multiNormIntegral_orthog_eq_det_B`), and block upper-triangular evaluation (`orthogBlockId`,
`orthogMatrixB_blockTriangular`, `orthogonality_F_FT`, `orthogonality_FFinite_FTFinite`,
`orthogonality_F_FT_outOfBox`).

## Source correspondence

* `main.tex` (lines 564-658): Subsection 2.3 ("Orthogonality"),
  Theorem 2.5 (`thm:orthogonality`, `main.tex:568-579`), block upper-triangular lemma
  (`main.tex:614-626`), diagonal block proposition (`main.tex:628-654`), and gap integral
  (`main.tex:641`).
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators
open TauCeti.Contour

section NormalizedContourIntegrals

/-- Normalized single-variable contour integral `(2πi)⁻¹ ∮_C f(z) dz`. -/
noncomputable def normIntegral (C : Cycle) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral f C
theorem normIntegral_def (C : Cycle) :
    normIntegral C = fun f ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral f C := by rfl
@[simp] theorem normIntegral_apply (C : Cycle) (f : ℂ → ℂ) :
    normIntegral C f = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral f C := by rfl
theorem normIntegral_congr {C : Cycle} {f g : ℂ → ℂ} (h : Set.EqOn f g (Cycle.trace C)) :
    normIntegral C f = normIntegral C g := by
  simp only [normIntegral_apply, Cycle.integral_congr h]
theorem normIntegral_const_mul (C : Cycle) (c : ℂ) (f : ℂ → ℂ) :
    normIntegral C (fun z ↦ c * f z) = c * normIntegral C f := by
  rw [normIntegral_apply, normIntegral_apply, show (fun z ↦ c * f z) = fun z ↦ c • f z from rfl,
    Cycle.integral_smul]; ring
theorem normIntegral_add {C : Cycle} {f g : ℂ → ℂ} (hf : ContinuousOn f (Cycle.trace C))
    (hg : ContinuousOn g (Cycle.trace C)) :
    normIntegral C (fun z ↦ f z + g z) = normIntegral C f + normIntegral C g := by
  simp only [normIntegral_apply, Cycle.integral_add hf hg]; ring
theorem normIntegral_sum {ι : Type*} (S : Finset ι) {C : Cycle} {f : ι → ℂ → ℂ}
    (hf : ∀ s ∈ S, ContinuousOn (f s) (Cycle.trace C)) :
    normIntegral C (fun z ↦ ∑ s ∈ S, f s z) = ∑ s ∈ S, normIntegral C (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (normIntegral_const_mul C 0 (fun _ ↦ 0)).trans (zero_mul _)
  | insert a s ha ih =>
      have hs := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb); simp_rw [Finset.sum_insert ha]
      rw [normIntegral_add (hf a (by simp)) (continuousOn_finsetSum s hs), ih hs]

/-- Iterated normalized contour integral `(2πi)⁻ᵏ ∮_C ... ∮_C f(z) dz`. -/
noncomputable def multiNormIntegral (C : Cycle) : (k : ℕ) → ((Fin k → ℂ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | k + 1, f => normIntegral C (fun z₀ ↦ multiNormIntegral C k (fun z ↦ f (Fin.cons z₀ z)))
@[simp] theorem multiNormIntegral_zero (C : Cycle) (f : (Fin 0 → ℂ) → ℂ) :
    multiNormIntegral C 0 f = f Fin.elim0 := by rfl
@[simp] theorem multiNormIntegral_succ (C : Cycle) (k : ℕ) (f : (Fin (k + 1) → ℂ) → ℂ) :
    multiNormIntegral C (k + 1) f =
      normIntegral C (fun z₀ ↦ multiNormIntegral C k (fun z ↦ f (Fin.cons z₀ z))) := by rfl
theorem multiNormIntegral_congr (C : Cycle) {k : ℕ} {f g : (Fin k → ℂ) → ℂ}
    (h : ∀ z : Fin k → ℂ, (∀ j, z j ∈ Cycle.trace C) → f z = g z) :
    multiNormIntegral C k f = multiNormIntegral C k g := by
  induction k with
  | zero => exact h Fin.elim0 fun j ↦ j.elim0
  | succ _ ih => exact normIntegral_congr fun _ h₀ ↦ ih fun _ hz ↦ h _ (Fin.cases h₀ hz)
theorem multiNormIntegral_const_mul (C : Cycle) (k : ℕ) (c : ℂ) (f : (Fin k → ℂ) → ℂ) :
    multiNormIntegral C k (fun z ↦ c * f z) = c * multiNormIntegral C k f := by
  induction k with
  | zero => simp
  | succ k ih => simp only [multiNormIntegral_succ, ih, normIntegral_const_mul]

/-- Iterated contour integration factors finite sums of separated variable products. -/
theorem multiNormIntegral_sum_prod {ι : Type*} (C : Cycle) (k : ℕ) (S : Finset ι)
    (c : ι → ℂ) (a : ι → Fin k → ℂ → ℂ)
    (ha : ∀ s ∈ S, ∀ i, ContinuousOn (a s i) (Cycle.trace C)) :
    multiNormIntegral C k (fun z ↦ ∑ s ∈ S, c s * ∏ i : Fin k, a s i (z i)) =
      ∑ s ∈ S, c s * ∏ i : Fin k, normIntegral C (a s i) := by
  induction k generalizing c with | zero => simp | succ k ih =>
      simp only [multiNormIntegral_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp_rw [← mul_assoc, fun z₀ ↦ ih (fun s ↦ c s * a s 0 z₀) (fun s i ↦ a s i.succ)
        fun s hs i ↦ ha s hs i.succ, mul_assoc (c _), mul_comm (a _ 0 _), ← mul_assoc]
      rw [normIntegral_sum S (f := fun s z₀ ↦ _ * a s 0 z₀)
        fun s hs ↦ continuousOn_const.mul (ha s hs 0)]
      simp_rw [normIntegral_const_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Normalized integral of `z ^ m * P.eval z` vanishes when `0 ∉ trace C` and
`windingNumber 0 C = 0`. -/
theorem normIntegral_zpow_mul_poly_eq_zero (P : Polynomial ℂ) (m : ℤ) {C : Cycle}
    (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0) :
    normIntegral C (fun z ↦ z ^ m * P.eval z) = 0 := by
  rw [normIntegral_apply, Cycle.classicalResidueTheorem_nullHomologous isOpen_univ
    (fun _ hz ↦ ((differentiableAt_id.zpow (Or.inl fun h ↦ hz.2 (by simpa using h))).fun_mul
      P.differentiableAt).differentiableWithinAt :
      DifferentiableOn ℂ (fun z : ℂ ↦ z ^ m * P.eval z) (Set.univ \ ({(0 : ℂ)} : Finset ℂ)))
    (fun _ hs _ ↦ Finset.mem_singleton.mp hs ▸
      ((MeromorphicAt.id 0).zpow m).mul (P.differentiable.analyticAt 0).meromorphicAt)
    (Cycle.isIn_iff.mpr (Set.subset_univ _)) (by simpa using hC0)
    (Cycle.isNullHomologous_univ C), Finset.sum_singleton, hw0, zero_mul, mul_zero, mul_zero]

end NormalizedContourIntegrals

section OrthogonalityFunctions

/-- Pad `uRt : Fin N → K` (`0`-indexed) to `1`-indexed `ℕ → K` (`1` outside `[1, N]`). -/
def padFin {K : Type*} [One K] {N : ℕ} (uRt : Fin N → K) (n : ℕ) : K :=
  if _ : 1 ≤ n ∧ n ≤ N then uRt ⟨n - 1, by omega⟩ else 1
theorem padFin_def {K : Type*} [One K] {N : ℕ} (uRt : Fin N → K) :
    padFin uRt = fun n ↦ if _ : 1 ≤ n ∧ n ≤ N then uRt ⟨n - 1, by omega⟩ else 1 := by rfl
@[simp] theorem padFin_apply {K : Type*} [One K] {N : ℕ} (uRt : Fin N → K) (n : ℕ) :
    padFin uRt n = if _ : 1 ≤ n ∧ n ≤ N then uRt ⟨n - 1, by omega⟩ else 1 := by rfl
theorem padFin_succ {K : Type*} [One K] {N : ℕ} (uRt : Fin N → K) (j : Fin N) :
    padFin uRt (j.1 + 1) = uRt j := by simp [padFin_apply, j.2]
theorem padFin_ne_zero {K : Type*} [Zero K] [One K] [NeZero (1 : K)] {N : ℕ}
    {uRt : Fin N → K} (hu : ∀ j : Fin N, uRt j ≠ 0) (n : ℕ) : padFin uRt n ≠ 0 := by
  rw [padFin_apply]; split_ifs; exacts [hu _, one_ne_zero]
private lemma fin_sub_one_eq {N : ℕ} {uRtNat : ℕ → ℂ} {uRt : Fin N → ℂ}
    (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1)) {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    uRt ⟨s - 1, by omega⟩ = uRtNat s := by rw [hu_eq]; congr 1; exact Nat.sub_add_cancel hs1
private lemma padFin_eq_of_mem {N : ℕ} {uRtNat : ℕ → ℂ} {uRt : Fin N → ℂ}
    (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1)) {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    padFin uRt s = uRtNat s := by simp [padFin_apply, hs1, hsN, fin_sub_one_eq hu_eq hs1 hsN]

/-- Normalization constant `C_k = (-1)^{\binom{k}{2}} (α^2 / (r^2 - 1))^{k^2}` from `(2.23)`. -/
noncomputable def orthogCk (k : ℕ) (r α : ℂ) : ℂ :=
  (-1 : ℂ) ^ k.choose 2 * (α ^ 2 / (r ^ 2 - 1)) ^ (k ^ 2)
theorem orthogCk_def (k : ℕ) (r α : ℂ) :
    orthogCk k r α = (-1 : ℂ) ^ k.choose 2 * (α ^ 2 / (r ^ 2 - 1)) ^ (k ^ 2) := by rfl
theorem orthogCk_ne_zero (k : ℕ) {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hα : α ≠ 0) :
    orthogCk k r α ≠ 0 := by
  rw [orthogCk_def]; exact mul_ne_zero (by simp) (pow_ne_zero _ <|
    div_ne_zero (by positivity) <| sub_ne_zero.mpr fun h ↦ hr1 (by linear_combination -h))

/-- Integration measure weight `ρ(Z)` from `(2.24)`. -/
noncomputable def orthogRho (N k : ℕ) (r : ℂ) (uRt : Fin N → ℂ) (z : Fin k → ℂ) : ℂ :=
  ∏ j : Fin k, z j ^ (-(k : ℤ)) *
    ∏ n : Fin N, (uRt n ^ 2 * (1 - r ^ 2)) / (uRt n ^ 2 - r ^ 2 * z j)
theorem orthogRho_def (N k : ℕ) (r : ℂ) (uRt : Fin N → ℂ) : orthogRho N k r uRt = fun z ↦
    ∏ j : Fin k, z j ^ (-(k : ℤ)) *
      ∏ n : Fin N, (uRt n ^ 2 * (1 - r ^ 2)) / (uRt n ^ 2 - r ^ 2 * z j) := by rfl
@[simp] theorem orthogRho_apply (N k : ℕ) (r : ℂ) (uRt : Fin N → ℂ) (z : Fin k → ℂ) :
    orthogRho N k r uRt z = ∏ j : Fin k, z j ^ (-(k : ℤ)) *
      ∏ n : Fin N, (uRt n ^ 2 * (1 - r ^ 2)) / (uRt n ^ 2 - r ^ 2 * z j) := by rfl

/-- Normalized single-particle factor `φ(x, z)` from `(2.41)` (`1`-based `x ≥ 1`). -/
noncomputable def orthogPhi (r : ℂ) (uRt : ℕ → ℂ) (x : ℕ) (w : ℂ) : ℂ :=
  (uRt x)⁻¹ * ∏ s ∈ Finset.Ico 1 x, (uRt s ^ 2 - r ^ 2 * w) / (uRt s ^ 2 * (1 - r ^ 2))
theorem orthogPhi_def (r : ℂ) (uRt : ℕ → ℂ) (x : ℕ) : orthogPhi r uRt x = fun w ↦ (uRt x)⁻¹ *
    ∏ s ∈ Finset.Ico 1 x, (uRt s ^ 2 - r ^ 2 * w) / (uRt s ^ 2 * (1 - r ^ 2)) := by rfl
@[simp] theorem orthogPhi_apply (r : ℂ) (uRt : ℕ → ℂ) (x : ℕ) (w : ℂ) : orthogPhi r uRt x w =
    (uRt x)⁻¹ * ∏ s ∈ Finset.Ico 1 x,
      (uRt s ^ 2 - r ^ 2 * w) / (uRt s ^ 2 * (1 - r ^ 2)) := by rfl

/-- Normalized dual single-particle factor `φ̃(x', z)` from `(2.42)` (`1`-based `1 ≤ x' ≤ N`). -/
noncomputable def orthogPhiT (r : ℂ) {N : ℕ} (uRt : Fin N → ℂ) (x' : ℕ) (w : ℂ) : ℂ :=
  if _ : 1 ≤ x' ∧ x' ≤ N then (uRt ⟨x' - 1, by omega⟩)⁻¹ *
    ∏ s ∈ Finset.Icc 1 x', (padFin uRt s ^ 2 * (1 - r ^ 2)) / (padFin uRt s ^ 2 - r ^ 2 * w)
  else 0
theorem orthogPhiT_def (r : ℂ) {N : ℕ} (uRt : Fin N → ℂ) (x' : ℕ) : orthogPhiT r uRt x' = fun w ↦
    if _ : 1 ≤ x' ∧ x' ≤ N then (uRt ⟨x' - 1, by omega⟩)⁻¹ * ∏ s ∈ Finset.Icc 1 x',
      (padFin uRt s ^ 2 * (1 - r ^ 2)) / (padFin uRt s ^ 2 - r ^ 2 * w) else 0 := by rfl
@[simp] theorem orthogPhiT_apply (r : ℂ) {N : ℕ} (uRt : Fin N → ℂ) (x' : ℕ) (w : ℂ) :
    orthogPhiT r uRt x' w = if _ : 1 ≤ x' ∧ x' ≤ N then (uRt ⟨x' - 1, by omega⟩)⁻¹ *
      ∏ s ∈ Finset.Icc 1 x', (padFin uRt s ^ 2 * (1 - r ^ 2)) / (padFin uRt s ^ 2 - r ^ 2 * w)
    else 0 := by rfl

/-- Left `k × k` determinant factor in `(2.36)`: `(r^2 / (r^2 - 1)) * z_j^{-i} * φ(x_i, z_j)`. -/
noncomputable def orthogMatL (r : ℂ) (uRt : ℕ → ℂ) {k : ℕ} (x : Fin k → ℕ)
    (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ (r ^ 2 / (r ^ 2 - 1)) * z j ^ (-(i.1 : ℤ)) * orthogPhi r uRt (x i) (z j)
theorem orthogMatL_def (r : ℂ) (uRt : ℕ → ℂ) {k : ℕ} (x : Fin k → ℕ) (z : Fin k → ℂ) :
    orthogMatL r uRt x z = Matrix.of fun i j ↦
      (r ^ 2 / (r ^ 2 - 1)) * z j ^ (-(i.1 : ℤ)) * orthogPhi r uRt (x i) (z j) := by rfl
@[simp] theorem orthogMatL_apply (r : ℂ) (uRt : ℕ → ℂ) {k : ℕ} (x : Fin k → ℕ) (z : Fin k → ℂ)
    (i j : Fin k) : orthogMatL r uRt x z i j =
    (r ^ 2 / (r ^ 2 - 1)) * z j ^ (-(i.1 : ℤ)) * orthogPhi r uRt (x i) (z j) := by rfl

/-- Right `k × k` determinant factor in `(2.36)`: `z_j^i * φ̃(x'_i, z_j)`. -/
noncomputable def orthogMatR (r : ℂ) {N k : ℕ} (uRt : Fin N → ℂ) (x' : Fin k → ℕ)
    (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ z j ^ (i.1 : ℤ) * orthogPhiT r uRt (x' i) (z j)
theorem orthogMatR_def (r : ℂ) {N k : ℕ} (uRt : Fin N → ℂ) (x' : Fin k → ℕ) (z : Fin k → ℂ) :
    orthogMatR r uRt x' z =
      Matrix.of fun i j ↦ z j ^ (i.1 : ℤ) * orthogPhiT r uRt (x' i) (z j) := by rfl
@[simp] theorem orthogMatR_apply (r : ℂ) {N k : ℕ} (uRt : Fin N → ℂ) (x' : Fin k → ℕ)
    (z : Fin k → ℂ) (i j : Fin k) :
    orthogMatR r uRt x' z i j = z j ^ (i.1 : ℤ) * orthogPhiT r uRt (x' i) (z j) := by rfl

private lemma prod_mul_phiFT_eq_orthogPhiT {N : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0)
    {uRt : Fin N → ℂ} (hu : ∀ n, uRt n ≠ 0) {w : ℂ}
    (hwu : ∀ n : Fin N, uRt n ^ 2 - r ^ 2 * w ^ 2 ≠ 0) {y : ℕ} (hy : 1 ≤ y ∧ y ≤ N) :
    (∏ n : Fin N, (uRt n ^ 2 * (1 - r ^ 2)) / (uRt n ^ 2 - r ^ 2 * w ^ 2)) *
        phiFT r α uRt w y = (r * w / α) * orthogPhiT r uRt y (w ^ 2) := by
  let a (n : Fin N) := (uRt n ^ 2 * (1 - r ^ 2)) / (uRt n ^ 2 - r ^ 2 * w ^ 2)
  have hlt : (∏ n with ¬ y ≤ n.1, a n) = ∏ s ∈ Finset.Icc 1 y,
      (padFin uRt s ^ 2 * (1 - r ^ 2)) / (padFin uRt s ^ 2 - r ^ 2 * w ^ 2) :=
    Finset.prod_bij (fun n _ ↦ n.1 + 1) (fun _ hn ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
      by simpa [not_le] using hn⟩) (fun _ _ _ _ hab ↦ Fin.ext (by omega))
      (fun s hs ↦ have := Finset.mem_Icc.mp hs; ⟨⟨s - 1, by omega⟩, by simp; omega,
        by simp; omega⟩) (fun _ _ ↦ by simp [a])
  have hcancel : (∏ n with y ≤ n.1, a n) * (∏ n with y ≤ n.1,
      (uRt n ^ 2 - r ^ 2 * w ^ 2) / (uRt n ^ 2 * (1 - r ^ 2))) = 1 :=
    Finset.prod_mul_distrib.symm.trans <| Finset.prod_eq_one fun n _ ↦ by
      dsimp [a]; field_simp [hu n, hr1, hwu n]
  rw [phiFT_def, dite_eq_left hy, orthogPhiT_apply, dite_eq_left hy, ← hlt,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun n : Fin N ↦ y ≤ n.1)]
  linear_combination (r * w / (α * uRt ⟨y - 1, by omega⟩)) * (∏ n with ¬ y ≤ n.1, a n) * hcancel

/-- **Integrand factorization `(2.36)`** (`eq:orthogonality-integrand`). -/
theorem orthogonality_integrand {N k : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (hα : α ≠ 0) (uRtNat : ℕ → ℂ) (uRt : Fin N → ℂ)
    (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1)) (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0)
    {x x' : Fin k → ℕ} (hx : IsStrictPos x) (hx' : IsBoundedPos N x') {z : Fin k → ℂ}
    (hz : ∀ j, z j ≠ 0) (hzu : ∀ j (n : Fin N), uRt n ^ 2 - r ^ 2 * z j ≠ 0) :
    orthogCk k r α * orthogRho N k r uRt z * vandermondeDet z ^ 2 *
      partitionF r α uRtNat (fun j ↦ Complex.sqrt (z j)) x *
      partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x' =
      (orthogMatL r uRtNat x z).det * (orthogMatR r uRt x' z).det := by
  by_cases hz_inj : Function.Injective z
  · cases k with
    | zero => simp [orthogCk_def, partitionF_def, partitionFFinite_def, partitionFTFinite_def,
        vandermondeDet_def, show ∀ M (y : Fin 0 → ℕ), posIndicator M y = fun _ ↦ false from
          fun _ _ ↦ funext fun _ ↦ by simp]
    | succ m =>
        let zRt (j : Fin (m + 1)) := Complex.sqrt (z j)
        have hzRt_sq (j) : zRt j ^ 2 = z j := Complex.sq_sqrt (z j)
        have hzRt (j) : zRt j ≠ 0 := fun h ↦ hz j (by rw [← hzRt_sq j, h]; simp)
        have hu_fin (j : Fin N) : uRt j ≠ 0 := hu_eq j ▸ hu _ (Nat.succ_pos _)
        have hr1' : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr1 (by linear_combination -h)
        have hvan : vandermondeDet z ≠ 0 := vandermondeDet_def z ▸ Finset.prod_ne_zero_iff.mpr
          fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hj ↦ sub_ne_zero.mpr fun h ↦
            (Finset.mem_Ioi.mp hj).ne' (hz_inj h)
        have hx'B := (isBoundedPos_iff N x').mp hx'
        rw [partitionF_eq_formulaFDet hr1 hr0 hα hu hzRt (by simpa only [hzRt_sq] using hz_inj)
            hx, partitionFTFinite_eq_formulaFTDet hr1 hr0 hα hu_fin hzRt
            (by simpa only [hzRt_sq] using hz_inj) hx', formulaFDet_def, formulaFTDet_def]
        simp_rw [hzRt_sq]
        let cL (j : Fin (m + 1)) := z j ^ (m : ℤ) * (r * zRt j / α) * ((r ^ 2 - 1) / r ^ 2)
        have hdetL : (Matrix.of fun i j : Fin (m + 1) ↦ z j ^ (m + 1 - 1 - i.1) *
              phiF r α uRtNat (zRt j) (x i)).det =
            (∏ j, cL j) * (orthogMatL r uRtNat x z).det := by
          rw [← Matrix.det_mul_row cL]; congr 1; ext i j
          simp only [Matrix.of_apply, orthogMatL_apply, cL, phiF_def, orthogPhi_apply, hzRt_sq,
            ← zpow_natCast, show ((m + 1 - 1 - i.1 : ℕ) : ℤ) = (m : ℤ) + -(i.1 : ℤ) by
              have := i.2; omega, zpow_add₀ (hz j), ← mul_assoc]
          congr 1; field_simp [hr0, hr1', hα, hu _ (((isStrictPos_iff x).mp hx).1 i)]
        let P_N (j : Fin (m + 1)) :=
          ∏ n : Fin N, (uRt n ^ 2 * (1 - r ^ 2)) / (uRt n ^ 2 - r ^ 2 * z j)
        set detR := (Matrix.of fun i j : Fin (m + 1) ↦
          z j ^ i.1 * phiFT r α uRt (zRt j) (x' i)).det
        have hdetR : (∏ j, P_N j) * detR =
            (∏ j, r * zRt j / α) * (orthogMatR r uRt x' z).det := by
          rw [← Matrix.det_mul_row P_N, ← Matrix.det_mul_row]; congr 1; ext i j
          have hphiT := prod_mul_phiFT_eq_orthogPhiT hr1 hu_fin (fun n ↦ hzRt_sq j ▸ hzu j n)
            ⟨hx'B.1.1 i, hx'B.2 i⟩ (α := α)
          simp only [Matrix.of_apply, orthogMatR_apply, P_N, hzRt_sq] at hphiT ⊢
          rw [← zpow_natCast (z j) i.1, mul_left_comm, hphiT]; ring
        let K := (r ^ 2 - 1) / α ^ 2
        have hcol : (∏ j : Fin (m + 1), z j ^ (-((m + 1 : ℕ) : ℤ))) * (∏ j, cL j) *
            (∏ j, r * zRt j / α) = K ^ (m + 1) := by
          simp_rw [← Finset.prod_mul_distrib]
          refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
            (by rw [Finset.prod_const, Finset.card_fin])
          dsimp [cL, K]; rw [neg_add, zpow_add₀ (hz j), zpow_neg, zpow_neg_one, ← hzRt_sq j]
          field_simp [zpow_ne_zero (m : ℤ) (pow_ne_zero 2 (hzRt j)), hzRt j, hr0, hα]
        have hpre : orthogCk (m + 1) r α * K ^ (m + 1).choose 2 * (-1 * K) ^ (m + 1).choose 2 *
            K ^ (m + 1) = 1 := by
          have hpow : 2 * (m + 1).choose 2 + (m + 1) = (m + 1) ^ 2 := by
            rw [Nat.choose_two_right, mul_comm 2 _,
              Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd, Nat.add_sub_cancel]; ring
          have hAK : (α ^ 2 / (r ^ 2 - 1)) * K = 1 := by dsimp [K]; field_simp [hα, hr1']
          have hK0 : K ≠ 0 := fun h ↦ by simp [h] at hAK
          rw [orthogCk_def, eq_inv_of_mul_eq_one_left hAK, inv_pow, ← hpow, two_mul, pow_add,
            pow_add, mul_pow]
          field_simp [hK0]; rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
        rw [orthogRho_apply, Finset.prod_mul_distrib, hdetL,
          show (-(1 - r ^ 2) / α ^ 2 : ℂ) = K by dsimp [K]; ring,
          show ((1 - r ^ 2) / α ^ 2 : ℂ) = -1 * K by dsimp [K]; ring]
        trans (orthogCk (m + 1) r α * K ^ (m + 1).choose 2 * (-1 * K) ^ (m + 1).choose 2) *
            (vandermondeDet z ^ 2 * (vandermondeDet z)⁻¹ * (vandermondeDet z)⁻¹) *
            ((∏ j, z j ^ (-((m + 1 : ℕ) : ℤ))) * (∏ j, cL j) * ((∏ j, P_N j) * detR)) *
            (orthogMatL r uRtNat x z).det
        · ring
        · rw [show vandermondeDet z ^ 2 * (vandermondeDet z)⁻¹ * (vandermondeDet z)⁻¹ = 1 by
            rw [sq]; field_simp [hvan], mul_one, hdetR, ← mul_assoc _ (∏ j, r * zRt j / α), hcol]
          linear_combination (orthogMatL r uRtNat x z).det * (orthogMatR r uRt x' z).det * hpre
  · obtain ⟨a, b, hz_eq, hab⟩ := Function.not_injective_iff.mp hz_inj
    rw [vandermondeDet_eq_det_vandermonde, Matrix.det_zero_of_row_eq hab (funext fun _ ↦ by
      simp [hz_eq]), Matrix.det_zero_of_column_eq hab fun _ ↦ by simp [hz_eq]]; ring

end OrthogonalityFunctions

section ContourMatrixAndFolding

/-- Unconditional entry integrand `(r^2 / (r^2 - 1)) w^{-i + j} φ(x_i, w) φ̃(x'_j, w)`. -/
noncomputable def orthogEntryRaw (r : ℂ) (uRtNat : ℕ → ℂ) {N : ℕ} (uRt : Fin N → ℂ)
    (x_i x'_j i j : ℕ) (w : ℂ) : ℂ :=
  (r ^ 2 / (r ^ 2 - 1)) * w ^ (-(i : ℤ) + (j : ℤ)) *
    orthogPhi r uRtNat x_i w * orthogPhiT r uRt x'_j w
theorem orthogEntryRaw_def (r : ℂ) (uRtNat : ℕ → ℂ) {N : ℕ} (uRt : Fin N → ℂ)
    (x_i x'_j i j : ℕ) : orthogEntryRaw r uRtNat uRt x_i x'_j i j = fun w ↦
      (r ^ 2 / (r ^ 2 - 1)) * w ^ (-(i : ℤ) + (j : ℤ)) *
        orthogPhi r uRtNat x_i w * orthogPhiT r uRt x'_j w := by rfl
@[simp] theorem orthogEntryRaw_apply (r : ℂ) (uRtNat : ℕ → ℂ) {N : ℕ} (uRt : Fin N → ℂ)
    (x_i x'_j i j : ℕ) (w : ℂ) : orthogEntryRaw r uRtNat uRt x_i x'_j i j w =
      (r ^ 2 / (r ^ 2 - 1)) * w ^ (-(i : ℤ) + (j : ℤ)) *
        orthogPhi r uRtNat x_i w * orthogPhiT r uRt x'_j w := by rfl

private lemma trace_den_ne_zero {r : ℂ} (hr0 : r ≠ 0) (uRtNat : ℕ → ℂ) {N : ℕ} (uRt : Fin N → ℂ)
    (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1)) {C : Cycle}
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C) {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N)
    {w : ℂ} (hw : w ∈ Cycle.trace C) : uRtNat s ^ 2 - r ^ 2 * w ≠ 0 := fun h0 ↦
  hCu ⟨s - 1, by omega⟩ <| (by rw [fin_sub_one_eq hu_eq hs1 hsN,
    eq_div_iff (pow_ne_zero 2 hr0)]; linear_combination -h0 :
    w = uRt ⟨s - 1, by omega⟩ ^ 2 / r ^ 2) ▸ hw

private lemma ico_cancel_eq_one {r : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (uRtNat : ℕ → ℂ)
    {N : ℕ} (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0) {C : Cycle}
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C) {m : ℕ} (hm : m ≤ N + 1)
    {w : ℂ} (hw : w ∈ Cycle.trace C) :
    (∏ s ∈ Finset.Ico 1 m, (uRtNat s ^ 2 - r ^ 2 * w) / (uRtNat s ^ 2 * (1 - r ^ 2))) *
      (∏ s ∈ Finset.Ico 1 m, (uRtNat s ^ 2 * (1 - r ^ 2)) / (uRtNat s ^ 2 - r ^ 2 * w)) = 1 :=
  Finset.prod_mul_distrib.symm.trans <| Finset.prod_eq_one fun s hs ↦ by
    have hs' := Finset.mem_Ico.mp hs
    field_simp [hu s hs'.1, hr1, trace_den_ne_zero hr0 uRtNat uRt hu_eq hCu hs'.1 (by omega) hw]

private lemma prod_Icc_padFin {r : ℂ} {N : ℕ} (uRtNat : ℕ → ℂ) (uRt : Fin N → ℂ)
    (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1)) {b : ℕ} (hb : b ≤ N) (w : ℂ) :
    (∏ s ∈ Finset.Icc 1 b, (padFin uRt s ^ 2 * (1 - r ^ 2)) / (padFin uRt s ^ 2 - r ^ 2 * w)) =
      ∏ s ∈ Finset.Ico 1 (b + 1),
        (uRtNat s ^ 2 * (1 - r ^ 2)) / (uRtNat s ^ 2 - r ^ 2 * w) :=
  (Finset.Ico_succ_right_eq_Icc 1 b).symm ▸ Finset.prod_congr rfl fun s hs ↦ by
    have hs' := Finset.mem_Ico.mp hs; rw [padFin_eq_of_mem hu_eq hs'.1 (by omega)]

/-- Vanishing of the normalized integral of `orthogEntryRaw` when `x'_j < x_i`. -/
theorem orthogEntryRaw_eq_zero_of_lt {r : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (uRtNat : ℕ → ℂ) {N : ℕ} (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0) {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C)
    (hw0 : Cycle.windingNumber 0 C = 0) (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    {x_i x'_j : ℕ} (hx'_1 : 1 ≤ x'_j) (hx'_N : x'_j ≤ N) (hlt : x'_j < x_i) (i j : ℕ) :
    normIntegral C (orthogEntryRaw r uRtNat uRt x_i x'_j i j) = 0 := by
  let P : Polynomial ℂ :=
    Polynomial.C ((r ^ 2 / (r ^ 2 - 1)) * (uRtNat x_i)⁻¹ * (uRt ⟨x'_j - 1, by omega⟩)⁻¹) *
      ∏ s ∈ Finset.Ico (x'_j + 1) x_i, (Polynomial.C ((uRtNat s ^ 2 * (1 - r ^ 2))⁻¹) *
        (Polynomial.C (uRtNat s ^ 2) - Polynomial.C (r ^ 2) * Polynomial.X))
  rw [normIntegral_congr (g := fun w ↦ w ^ (-(i : ℤ) + (j : ℤ)) * P.eval w) fun w hw ↦ by
    let q₁ s := (uRtNat s ^ 2 - r ^ 2 * w) / (uRtNat s ^ 2 * (1 - r ^ 2))
    rw [orthogEntryRaw_apply, orthogPhi_apply, orthogPhiT_apply, dite_eq_left ⟨hx'_1, hx'_N⟩,
      prod_Icc_padFin uRtNat uRt hu_eq hx'_N w,
      ← Finset.prod_Ico_consecutive q₁ (by omega : 1 ≤ x'_j + 1) hlt]; dsimp only
    conv_rhs => rw [← mul_one (w ^ _ * P.eval w),
      ← ico_cancel_eq_one hr1 hr0 uRtNat uRt hu_eq hu hCu (by omega : x'_j + 1 ≤ N + 1) hw]
    simp only [P, q₁, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul]; ring,
    normIntegral_zpow_mul_poly_eq_zero P _ hC0 hw0]

/-- Simplified form of `orthogEntryRaw` on `Cycle.trace C` when `1 ≤ x_i ≤ x'_j ≤ N`. -/
theorem orthogEntryRaw_eq_of_le {r : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (uRtNat : ℕ → ℂ)
    {N : ℕ} (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0) {C : Cycle}
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C) {x_i x'_j : ℕ} (hx_1 : 1 ≤ x_i)
    (hle : x_i ≤ x'_j) (hx'_N : x'_j ≤ N) (i j : ℕ) :
    Set.EqOn (orthogEntryRaw r uRtNat uRt x_i x'_j i j)
      (fun w ↦ (r ^ 2 / (r ^ 2 - 1)) * (uRtNat x_i)⁻¹ * (uRtNat x'_j)⁻¹ *
        w ^ (-(i : ℤ) + (j : ℤ)) *
        ∏ s ∈ Finset.Icc x_i x'_j, (uRtNat s ^ 2 * (1 - r ^ 2)) / (uRtNat s ^ 2 - r ^ 2 * w))
      (Cycle.trace C) := fun w hw ↦ by
  let q₂ s := (uRtNat s ^ 2 * (1 - r ^ 2)) / (uRtNat s ^ 2 - r ^ 2 * w)
  rw [orthogEntryRaw_apply, orthogPhi_apply, orthogPhiT_apply,
    dite_eq_left (⟨hx_1.trans hle, hx'_N⟩ : 1 ≤ x'_j ∧ x'_j ≤ N),
    fin_sub_one_eq hu_eq (hx_1.trans hle) hx'_N, prod_Icc_padFin uRtNat uRt hu_eq hx'_N w,
    ← Finset.prod_Ico_consecutive q₂ hx_1 (by omega : x_i ≤ x'_j + 1),
    show Finset.Ico x_i (x'_j + 1) = Finset.Icc x_i x'_j from Finset.Ico_succ_right_eq_Icc _ _]
  dsimp only; conv_rhs => rw [← mul_one (_ * ∏ s ∈ Finset.Icc x_i x'_j, q₂ s)]; rhs; rw
    [← ico_cancel_eq_one hr1 hr0 uRtNat uRt hu_eq hu hCu (by omega : x_i ≤ N + 1) hw]
  ring

/-- Contour-integral matrix `B` from `(2.55)-(2.60)`. -/
noncomputable def orthogMatrixB (r : ℂ) (uRtNat : ℕ → ℂ) {N k : ℕ} (uRt : Fin N → ℂ)
    (C : Cycle) (x x' : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦
  if x' j < x i then 0 else normIntegral C (orthogEntryRaw r uRtNat uRt (x i) (x' j) i.1 j.1)
theorem orthogMatrixB_def (r : ℂ) (uRtNat : ℕ → ℂ) {N k : ℕ} (uRt : Fin N → ℂ)
    (C : Cycle) (x x' : Fin k → ℕ) : orthogMatrixB r uRtNat uRt C x x' = Matrix.of fun i j ↦
    if x' j < x i then 0
    else normIntegral C (orthogEntryRaw r uRtNat uRt (x i) (x' j) i.1 j.1) := by rfl
@[simp] theorem orthogMatrixB_apply (r : ℂ) (uRtNat : ℕ → ℂ) {N k : ℕ} (uRt : Fin N → ℂ)
    (C : Cycle) (x x' : Fin k → ℕ) (i j : Fin k) : orthogMatrixB r uRtNat uRt C x x' i j =
    if x' j < x i then 0
    else normIntegral C (orthogEntryRaw r uRtNat uRt (x i) (x' j) i.1 j.1) := by rfl
theorem orthogMatrixB_apply_of_lt (r : ℂ) (uRtNat : ℕ → ℂ) {N k : ℕ} (uRt : Fin N → ℂ)
    (C : Cycle) (x x' : Fin k → ℕ) {i j : Fin k} (hlt : x' j < x i) :
    orthogMatrixB r uRtNat uRt C x x' i j = 0 := by rw [orthogMatrixB_apply, ite_eq_left hlt]
theorem orthogMatrixB_apply_eq_normIntegral {r : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (uRtNat : ℕ → ℂ) {N k : ℕ} (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0) {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C)
    (hw0 : Cycle.windingNumber 0 C = 0) (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    {x x' : Fin k → ℕ} (hx' : IsBoundedPos N x') (i j : Fin k) :
    orthogMatrixB r uRtNat uRt C x x' i j =
      normIntegral C (orthogEntryRaw r uRtNat uRt (x i) (x' j) i.1 j.1) := by
  rw [orthogMatrixB_apply]; split_ifs with hlt <;> [exact (orthogEntryRaw_eq_zero_of_lt hr1 hr0
    uRtNat uRt hu_eq hu hC0 hw0 hCu (((isBoundedPos_iff N x').mp hx').1.1 j)
    (((isBoundedPos_iff N x').mp hx').2 j) hlt _ _).symm; rfl]

/-- **Folding identity `(2.37)`**: integrating the determinant product equals `k! * det B`. -/
theorem multiNormIntegral_orthog_eq_det_B {r : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (uRtNat : ℕ → ℂ) {N k : ℕ} (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0) {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C)
    (hw0 : Cycle.windingNumber 0 C = 0) (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    {x x' : Fin k → ℕ} (hx' : IsBoundedPos N x') :
    multiNormIntegral C k (fun z ↦
        (orthogMatL r uRtNat x z).det * (orthogMatR r uRt x' z).det) =
      (k.factorial : ℂ) * (orthogMatrixB r uRtNat uRt C x x').det := by
  let φL (i : Fin k) (w : ℂ) :=
    (r ^ 2 / (r ^ 2 - 1)) * w ^ (-(i.1 : ℤ)) * orthogPhi r uRtNat (x i) w
  let φR (j : Fin k) (w : ℂ) := w ^ (j.1 : ℤ) * orthogPhiT r uRt (x' j) w
  have hcontL (i) : ContinuousOn (φL i) (Cycle.trace C) := (continuousOn_const.mul
    (continuousOn_id.zpow₀ _ fun _ hw ↦ Or.inl fun h ↦ hC0 (h ▸ hw))).mul <| by
    simp_rw [orthogPhi_def]; exact continuousOn_const.mul (continuousOn_finsetProd _ fun s hs ↦
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div continuousOn_const
        fun _ _ ↦ mul_ne_zero (pow_ne_zero 2 (hu s (Finset.mem_Ico.mp hs).1)) hr1)
  have hcontR (j) : ContinuousOn (φR j) (Cycle.trace C) := by
    have hx'B := (isBoundedPos_iff N x').mp hx'
    refine (continuousOn_id.zpow₀ _ fun _ _ ↦ Or.inr (Int.natCast_nonneg _)).mul ?_
    simp_rw [orthogPhiT_def, dite_eq_left (⟨hx'B.1.1 j, hx'B.2 j⟩ : 1 ≤ x' j ∧ x' j ≤ N)]
    exact continuousOn_const.mul (continuousOn_finsetProd _ fun s hs ↦ continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun w hw h0 ↦
        trace_den_ne_zero hr0 uRtNat uRt hu_eq hCu (Finset.mem_Icc.mp hs).1
          ((Finset.mem_Icc.mp hs).2.trans (hx'B.2 j)) hw (padFin_eq_of_mem hu_eq
            (Finset.mem_Icc.mp hs).1 ((Finset.mem_Icc.mp hs).2.trans (hx'B.2 j)) ▸ h0))
  let U : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) := Finset.univ
  rw [multiNormIntegral_congr C (k := k) (g := fun z ↦ ∑ p ∈ U, ((p.1.sign : ℂ) *
        (p.2.sign : ℂ)) * ∏ c : Fin k, (φL (p.1 c) (z c) * φR (p.2 c) (z c))) fun z _ ↦ by
        rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← Finset.sum_product']
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [orthogMatL_apply, orthogMatR_apply, φL, φR, Finset.prod_mul_distrib]; ring,
    multiNormIntegral_sum_prod C k U (fun p ↦ (p.1.sign : ℂ) * (p.2.sign : ℂ))
      (fun p c w ↦ φL (p.1 c) w * φR (p.2 c) w)
      fun p _ c ↦ (hcontL (p.1 c)).mul (hcontR (p.2 c)), Fintype.sum_prod_type]; dsimp only
  have hinner (σ : Equiv.Perm (Fin k)) : (∑ ρ : Equiv.Perm (Fin k), ((σ.sign : ℂ) *
        (ρ.sign : ℂ)) * ∏ c : Fin k, normIntegral C (fun w ↦ φL (σ c) w * φR (ρ c) w)) =
      (orthogMatrixB r uRtNat uRt C x x').det := by
    rw [← Matrix.det_transpose (orthogMatrixB r uRtNat uRt C x x'), Matrix.det_apply']
    refine (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun ρ ↦ ?_).symm
    rw [Equiv.coe_mulRight, show (σ.sign : ℂ) * ((ρ * σ).sign : ℂ) = (ρ.sign : ℂ) by
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_left_comm, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self]; simp]
    simp only [Matrix.transpose_apply]; congr 1; refine Fintype.prod_equiv σ⁻¹ _ _ fun c ↦ ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply σ c,
      orthogMatrixB_apply_eq_normIntegral hr1 hr0 uRtNat uRt hu_eq hu hC0 hw0 hCu hx']
    exact (normIntegral_congr fun w hw ↦ by
      simp only [φL, φR, orthogEntryRaw_apply, zpow_add₀ (fun h ↦ hC0 (h ▸ hw))]; ring).symm
  simp only [hinner]; simp [Fintype.card_perm]

end ContourMatrixAndFolding

section BlockTriangularAndTheorem25

private lemma strictMono_add_le {k : ℕ} {x : Fin k → ℕ} (hx : StrictMono x) {i j : Fin k}
    (hij : i ≤ j) : x i + (j.1 - i.1) ≤ x j := by
  induction hd : j.1 - i.1 generalizing j with
  | zero => obtain rfl : i = j := Fin.ext (by have := Fin.le_def.mp hij; omega); simp
  | succ d ih =>
      have := ih (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨i.1 + d, by omega⟩) (by dsimp; omega)
      have := hx (Fin.lt_def.mpr (by dsimp; omega) : (⟨i.1 + d, by omega⟩ : Fin k) < j); omega

private def orthogJumpSet {k : ℕ} (x x' : Fin k → ℕ) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun p : Fin k ↦ ∃ _ : p.1 < i.1,
    compare (x' p) (x p) ≠ compare (x' ⟨p.1 + 1, by omega⟩) (x ⟨p.1 + 1, by omega⟩)

private lemma mem_orthogJumpSet {k : ℕ} {x x' : Fin k → ℕ} {i p : Fin k} :
    p ∈ orthogJumpSet x x' i ↔ ∃ _ : p.1 < i.1, compare (x' p) (x p) ≠
      compare (x' ⟨p.1 + 1, by omega⟩) (x ⟨p.1 + 1, by omega⟩) := by simp [orthogJumpSet]

/-- Block index grouping consecutive indices where `compare (x' i) (x i)` stays constant. -/
def orthogBlockId {k : ℕ} (x x' : Fin k → ℕ) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun p : Fin k ↦ ∃ _ : p.1 < i.1,
    compare (x' p) (x p) ≠ compare (x' ⟨p.1 + 1, by omega⟩) (x ⟨p.1 + 1, by omega⟩)).card
theorem orthogBlockId_def {k : ℕ} (x x' : Fin k → ℕ) : orthogBlockId x x' = fun i ↦
    (Finset.univ.filter fun p : Fin k ↦ ∃ _ : p.1 < i.1, compare (x' p) (x p) ≠
      compare (x' ⟨p.1 + 1, by omega⟩) (x ⟨p.1 + 1, by omega⟩)).card := by rfl
@[simp] theorem orthogBlockId_apply {k : ℕ} (x x' : Fin k → ℕ) (i : Fin k) :
    orthogBlockId x x' i = (Finset.univ.filter fun p : Fin k ↦ ∃ _ : p.1 < i.1, compare
      (x' p) (x p) ≠ compare (x' ⟨p.1 + 1, by omega⟩) (x ⟨p.1 + 1, by omega⟩)).card := by rfl
theorem orthogBlockId_mono {k : ℕ} (x x' : Fin k → ℕ) : Monotone (orthogBlockId x x') :=
  fun _ _ hij ↦ Finset.card_le_card fun _ hp ↦ mem_orthogJumpSet.mpr
    ⟨(mem_orthogJumpSet.mp hp).1.trans_le hij, (mem_orthogJumpSet.mp hp).2⟩

theorem orthogBlockId_compare_eq {k : ℕ} (x x' : Fin k → ℕ) {i j : Fin k}
    (h : orthogBlockId x x' i = orthogBlockId x x' j) :
    compare (x' i) (x i) = compare (x' j) (x j) := by
  suffices hle : ∀ a b : Fin k, a ≤ b → orthogBlockId x x' a = orthogBlockId x x' b →
      compare (x' a) (x a) = compare (x' b) (x b) from
    (le_total i j).elim (hle i j · h) (fun hji ↦ (hle j i hji h.symm).symm)
  intro a b hab heq
  have hS := Finset.eq_of_subset_of_card_le (s := orthogJumpSet x x' a)
    (t := orthogJumpSet x x' b) (fun _ hp ↦ mem_orthogJumpSet.mpr
      ⟨(mem_orthogJumpSet.mp hp).1.trans_le hab, (mem_orthogJumpSet.mp hp).2⟩) heq.ge
  have hstep (d : ℕ) (hd : a.1 + d ≤ b.1) : compare (x' a) (x a) =
      compare (x' ⟨a.1 + d, by omega⟩) (x ⟨a.1 + d, by omega⟩) := by
    induction d with | zero => rfl | succ d ih =>
      exact (ih (by omega)).trans (not_not.mp fun hne ↦ absurd (mem_orthogJumpSet.mp
        (hS ▸ (mem_orthogJumpSet (i := b)).mpr ⟨by dsimp; omega, hne⟩)).1 (by dsimp; omega))
  simpa [Fin.ext_iff, Nat.add_sub_cancel' (Fin.le_def.mp hab)] using hstep (b.1 - a.1) (by omega)

/-- **Block upper-triangular lemma** (`main.tex:614-626`): `orthogMatrixB` is block
upper-triangular with respect to `orthogBlockId x x'`. -/
theorem orthogMatrixB_blockTriangular {r : ℂ} (uRtNat : ℕ → ℂ) {N k : ℕ} (uRt : Fin N → ℂ)
    (C : Cycle) {x x' : Fin k → ℕ} (hx : IsStrictPos x) (hx' : IsStrictPos x') :
    (orthogMatrixB r uRtNat uRt C x x').BlockTriangular (orthogBlockId x x') := by
  intro i j hblk
  have hji : j < i := by_contra fun h ↦ absurd (orthogBlockId_mono x x' (not_lt.mp h)) hblk.not_ge
  obtain ⟨p, hjp, hpi, hpx⟩ : ∃ p : Fin k, j ≤ p ∧ p ≤ i ∧ x' p ≤ x p := by
    by_contra hnone; push Not at hnone
    refine absurd (Finset.card_le_card (s := orthogJumpSet x x' i)
        (t := orthogJumpSet x x' j) fun p hp ↦ ?_) hblk.not_ge
    obtain ⟨hp_lt, hne⟩ := mem_orthogJumpSet.mp hp
    by_cases hpj : p.1 < j.1
    · exact mem_orthogJumpSet.mpr ⟨hpj, hne⟩
    · exact absurd ((compare_gt_iff_gt.mpr (hnone p (not_lt.mp hpj) hp_lt.le)).trans
        (compare_gt_iff_gt.mpr (hnone ⟨p.1 + 1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
          (Fin.le_def.mpr hp_lt))).symm) hne
  have hxm := ((isStrictPos_iff x).mp hx).2; have hx'm := ((isStrictPos_iff x').mp hx').2
  exact orthogMatrixB_apply_of_lt r uRtNat uRt C x x' <| (lt_or_eq_of_le hjp).elim
    (fun h ↦ (hx'm h).trans_le (hpx.trans (hxm.monotone hpi)))
    (fun h ↦ (h.symm ▸ hpx).trans_lt (hxm hji))

/-- Vanishing of the gap contour integral (`main.tex:641`) when `n + 1 ≤ b - a`. -/
private lemma normIntegral_Icc_eq_zero_of_gap {r : ℂ} (hr0 : r ≠ 0) (uRtNat : ℕ → ℂ) {N : ℕ}
    (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1)) {C : Cycle}
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1)
    {a b n : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) (hgap : n + 1 ≤ b - a) :
    normIntegral C (fun w : ℂ ↦ w ^ n * ∏ s ∈ Finset.Icc a b,
      (uRtNat s ^ 2 * (1 - r ^ 2)) / (uRtNat s ^ 2 - r ^ 2 * w)) = 0 := by
  classical
  let g (s : ℕ) (w : ℂ) := (uRtNat s ^ 2 * (1 - r ^ 2)) / (uRtNat s ^ 2 - r ^ 2 * w)
  let f (w : ℂ) := w ^ n * ∏ s ∈ Finset.Icc a b, g s w
  let S : Finset ℂ := (Finset.Icc a b).image fun s ↦ uRtNat s ^ 2 / r ^ 2
  have hdiff : DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ := fun w hw ↦
    ((differentiableAt_id.fun_pow n).fun_mul (DifferentiableAt.fun_finsetProd fun s hs ↦
      (differentiableAt_const _).fun_div ((differentiableAt_const _).fun_sub
        (differentiableAt_id.const_mul _)) fun h0 ↦ hw <| Finset.mem_image.mpr ⟨s, hs,
          (div_eq_iff (pow_ne_zero 2 hr0)).mpr <| by linear_combination h0⟩)).differentiableWithinAt
  let R₀ : ℝ := 1 + ∑ s ∈ Finset.Icc a b, 2 * ‖uRtNat s ^ 2 / r ^ 2‖
  have hR₀ : 1 ≤ R₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hsingle (s) (hs : s ∈ Finset.Icc a b) : 2 * ‖uRtNat s ^ 2 / r ^ 2‖ ≤ R₀ :=
    le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun m ↦ 2 * ‖uRtNat m ^ 2 / r ^ 2‖) (fun _ _ ↦ by positivity) hs)
  have hbdd : ∃ M' : ℝ, ∀ᶠ w in Bornology.cobounded ℂ, ‖w ^ 2 * f w‖ ≤ M' := by
    let Cfac (s : ℕ) : ℝ := 2 * ‖uRtNat s ^ 2 * (1 - r ^ 2)‖ / ‖r ^ 2‖
    refine ⟨∏ s ∈ Finset.Icc a b, Cfac s,
      (tendsto_norm_cobounded_atTop.eventually_ge_atTop R₀).mono fun w hw ↦ ?_⟩
    have ⟨hwp, hr2⟩ : 0 < ‖w‖ ∧ 0 < ‖r ^ 2‖ :=
      ⟨by linarith, norm_pos_iff.mpr (pow_ne_zero 2 hr0)⟩
    have hfac (s) (hs : s ∈ Finset.Icc a b) : ‖g s w‖ ≤ Cfac s * ‖w‖⁻¹ := by
      have h2u : 2 * ‖uRtNat s ^ 2‖ ≤ ‖w‖ * ‖r ^ 2‖ := (div_le_iff₀ hr2).mp <| by
        simpa only [norm_div, ← mul_div_assoc] using (hsingle s hs).trans hw
      have := norm_sub_norm_le (r ^ 2 * w) (uRtNat s ^ 2); rw [norm_mul, norm_sub_rev] at this
      rw [show Cfac s * ‖w‖⁻¹ = ‖uRtNat s ^ 2 * (1 - r ^ 2)‖ / ((‖r ^ 2‖ * ‖w‖) / 2) by
        dsimp [Cfac]; field_simp [hr2.ne', hwp.ne']]
      exact (norm_div _ _).le.trans <| div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (by linarith)
    rw [show ‖w ^ 2 * f w‖ = ‖w‖ ^ (n + 2) * ∏ s ∈ Finset.Icc a b, ‖g s w‖ by
      simp only [f, norm_mul, norm_pow, norm_prod]; ring]
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac)
      (by positivity)).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, mul_left_comm]
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ by positivity) ?_
    rw [← Nat.add_sub_cancel' (by omega : n + 2 ≤ b + 1 - a), pow_add (‖w‖⁻¹), ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hwp.ne', one_pow, one_mul]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (hR₀.trans hw))
  obtain ⟨M', hM'⟩ := hbdd
  obtain ⟨R₁', _, hR₁'⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hM'
  let R₁ : ℝ := max R₁' R₀
  have hR₀_le : R₀ ≤ R₁ := le_max_right _ _
  have hS_pt (z) (hz : z ∈ S) : z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1 := by
    rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩; have hs' := Finset.mem_Icc.mp hs
    rw [← fin_sub_one_eq hu_eq (ha1.trans hs'.1) (hs'.2.trans hbN)]; exact ⟨hCu _, hwu _⟩
  have hcircle_le {R : ℝ} (hR : max R₁ 1 ≤ R) :
      ‖Cycle.integral f C‖ ≤ 2 * Real.pi * |M'| / R := by
    have hR1 : 1 ≤ R := (le_max_right R₁ 1).trans hR
    have hRpos : 0 < R := by linarith
    have hS_dist (z) (hz : z ∈ S) : dist z 0 < R := by
      rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
      have hs' : ‖uRtNat s ^ 2 / r ^ 2‖ < R₀ := by linarith [hsingle s hs, hR₀]
      rw [dist_zero_right]
      exact hs'.trans_le (hR₀_le.trans ((le_max_left R₁ 1).trans hR))
    have hcircle_off (z) (hz : z ∈ S) : z ∉ Cycle.trace (circleCycle 0 R) := by
      rw [Cycle.trace_circleCycle, Metric.mem_sphere, abs_of_pos hRpos]
      exact (hS_dist z hz).ne
    have hint_eq : Cycle.integral f C = ∮ w in C(0, R), f w := by
      rw [← Cycle.integral_circleCycle f 0 R]
      refine Cycle.integral_eq_of_windingNumber_eq isOpen_univ S.finite_toSet.isClosed
        (hdiff.mono fun _ hw ↦ hw.2)
        (Cycle.isIn_iff.mpr fun w hw ↦ ⟨Set.mem_univ _, fun hm ↦ (hS_pt w hm).1 hw⟩)
        (Cycle.isIn_iff.mpr fun w hw ↦ ⟨Set.mem_univ _, fun hm ↦ hcircle_off w hm hw⟩)
        (Cycle.isNullHomologous_univ C) (Cycle.isNullHomologous_univ _)
        fun z hz ↦ ?_
      rw [(hS_pt z hz).2, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (hS_dist z hz)]
    rw [hint_eq]
    refine (circleIntegral.norm_integral_le_of_norm_le_const (C := |M'| / R ^ 2)
        hRpos.le fun w hw ↦ ?_).trans_eq ?_
    · have hwR : ‖w‖ = R := by simpa [dist_zero_right] using hw
      have hwf : ‖w ^ 2 * f w‖ ≤ |M'| :=
        (hR₁' (((le_max_left R₁' R₀).trans ((le_max_left R₁ 1).trans hR)).trans
          hwR.ge)).trans (le_abs_self M')
      rw [norm_mul, norm_pow, hwR, mul_comm] at hwf
      exact (le_div_iff₀ (by positivity)).mpr hwf
    · field_simp [hRpos.ne']
  have hI0 : Cycle.integral f C = 0 := by
    by_contra hI
    have hnorm : 0 < ‖Cycle.integral f C‖ := norm_pos_iff.mpr hI
    let R : ℝ := max (max R₁ 1) (4 * Real.pi * (|M'| + 1) / ‖Cycle.integral f C‖)
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right R₁ 1).trans (le_max_left _ _))
    have hle1 : ‖Cycle.integral f C‖ * R ≤ 2 * Real.pi * |M'| :=
      (le_div_iff₀ hRpos).mp (hcircle_le (le_max_left _ _))
    have hle2 : 4 * Real.pi * (|M'| + 1) ≤ ‖Cycle.integral f C‖ * R := by
      rw [mul_comm ‖Cycle.integral f C‖ R]
      exact (div_le_iff₀ hnorm).mp (le_max_right (max R₁ 1) _)
    nlinarith [Real.pi_pos, abs_nonneg M']
  rw [normIntegral_apply, hI0, mul_zero]

private lemma normIntegral_orthogEntryRaw_diag_eq_one {r : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (uRtNat : ℕ → ℂ) {N : ℕ} (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0) {C : Cycle}
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1)
    {x_i : ℕ} (hx1 : 1 ≤ x_i) (hxN : x_i ≤ N) (i : ℕ) :
    normIntegral C (orthogEntryRaw r uRtNat uRt x_i x_i i i) = 1 := by
  have hr1' : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr1 (by linear_combination -h)
  have heq : Set.EqOn (orthogEntryRaw r uRtNat uRt x_i x_i i i)
      (fun w ↦ (w - uRt ⟨x_i - 1, by omega⟩ ^ 2 / r ^ 2)⁻¹) (Cycle.trace C) := fun w hw ↦ by
    rw [orthogEntryRaw_eq_of_le hr1 hr0 uRtNat uRt hu_eq hu hCu hx1 le_rfl hxN i i hw]
    simp only [neg_add_cancel, zpow_zero, Finset.Icc_self, Finset.prod_singleton, mul_one,
      fin_sub_one_eq hu_eq hx1 hxN]
    exact eq_inv_of_mul_eq_one_left (by
      field_simp [hr1', hr0, hu x_i hx1, trace_den_ne_zero hr0 uRtNat uRt hu_eq hCu hx1 hxN hw]
      ring)
  rw [normIntegral_congr heq, normIntegral_apply,
    ← Cycle.windingNumber_eq_integral_of_not_mem_trace C (hCu ⟨x_i - 1, by omega⟩), hwu]

/-- **Diagonal block proposition** (`main.tex:628-654`): each diagonal block of
`orthogMatrixB` has determinant `δ_{x^{(m)}, x'^{(m)}}`. -/
theorem orthogMatrixB_block_det {r : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (uRtNat : ℕ → ℂ)
    {N k : ℕ} (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0) {C : Cycle}
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1) {x x' : Fin k → ℕ}
    (hx : IsBoundedPos N x) (hx' : IsBoundedPos N x') {m : ℕ}
    (hm : ∃ a : Fin k, orthogBlockId x x' a = m) :
    ((orthogMatrixB r uRtNat uRt C x x').toSquareBlock (orthogBlockId x x') m).det =
      if (fun i : {a : Fin k // orthogBlockId x x' a = m} ↦ x i.1) =
          (fun i : {a : Fin k // orthogBlockId x x' a = m} ↦ x' i.1)
      then 1 else 0 := by
  obtain ⟨a₀, ha₀⟩ := hm
  have hxB := (isBoundedPos_iff N x).mp hx; have hx'B := (isBoundedPos_iff N x').mp hx'
  let i₀ : {a : Fin k // orthogBlockId x x' a = m} := ⟨a₀, ha₀⟩
  let M := (orthogMatrixB r uRtNat uRt C x x').toSquareBlock (orthogBlockId x x') m
  have hcmp (i : {a : Fin k // orthogBlockId x x' a = m}) :=
    orthogBlockId_compare_eq x x' (i.2.trans ha₀.symm)
  rcases hord : compare (x' a₀) (x a₀) with _ | _ | _
  · have hlt (i : {a : Fin k // orthogBlockId x x' a = m}) : x' i.1 < x i.1 :=
      compare_lt_iff_lt.mp ((hcmp i).trans hord)
    rw [Matrix.det_of_isUpperTriangular (M := M) (fun _ _ hij ↦
        orthogMatrixB_apply_of_lt r uRtNat uRt C x x' ((hx'B.1.2 hij).trans (hlt _))),
      Finset.prod_eq_zero (Finset.mem_univ i₀) (orthogMatrixB_apply_of_lt r uRtNat uRt C x x'
        (hlt i₀)), ite_eq_right fun h ↦ absurd (hlt i₀) (by have := congrFun h i₀; omega)]
  · have heq (i : {a : Fin k // orthogBlockId x x' a = m}) : x' i.1 = x i.1 :=
      compare_eq_iff_eq.mp ((hcmp i).trans hord)
    rw [Matrix.det_of_isUpperTriangular (M := M) (fun i _ hij ↦
        orthogMatrixB_apply_of_lt r uRtNat uRt C x x' (by rw [← heq i]; exact hx'B.1.2 hij)),
      Finset.prod_eq_one fun i _ ↦ (by
        simpa [M, Matrix.toSquareBlock_def, heq i] using normIntegral_orthogEntryRaw_diag_eq_one
          hr1 hr0 uRtNat uRt hu_eq hu hCu hwu (hxB.1.1 i.1) (hxB.2 i.1) i.1.1),
      ite_eq_left (funext fun i ↦ (heq i).symm)]
  · have hgt (i : {a : Fin k // orthogBlockId x x' a = m}) : x i.1 < x' i.1 :=
      compare_gt_iff_gt.mp ((hcmp i).trans hord)
    have hvanish (i j : {a : Fin k // orthogBlockId x x' a = m}) (hij : i ≤ j) : M i j = 0 := by
      have hle_x := (hxB.1.2.monotone hij).trans (hgt j).le
      have hgap : j.1.1 - i.1.1 + 1 ≤ x' j.1 - x i.1 := by
        have := strictMono_add_le hxB.1.2 hij; have := hgt j; omega
      let c := r ^ 2 / (r ^ 2 - 1) * (uRtNat (x i.1))⁻¹ * (uRtNat (x' j.1))⁻¹
      simp only [M, Matrix.toSquareBlock_def, Matrix.of_apply, orthogMatrixB_apply,
        not_lt.mpr hle_x, ↓reduceIte]
      rw [← mul_zero c, ← normIntegral_Icc_eq_zero_of_gap hr0 uRtNat uRt hu_eq hCu hwu
        (hxB.1.1 i.1) hle_x (hx'B.2 j.1) hgap, ← normIntegral_const_mul]
      exact normIntegral_congr fun w hw ↦ by
        rw [orthogEntryRaw_eq_of_le hr1 hr0 uRtNat uRt hu_eq hu hCu (hxB.1.1 i.1) hle_x
          (hx'B.2 j.1) i.1.1 j.1.1 hw]
        dsimp only [c]
        rw [show -(i.1.1 : ℤ) + (j.1.1 : ℤ) = ((j.1.1 - i.1.1 : ℕ) : ℤ) by
          have : i.1.1 ≤ j.1.1 := hij; omega, zpow_natCast]; ring
    rw [Matrix.det_of_isLowerTriangular M (fun i j hij ↦ hvanish i j hij.le),
      Finset.prod_eq_zero (f := fun i ↦ M i i) (Finset.mem_univ i₀) (hvanish i₀ i₀ le_rfl),
      ite_eq_right fun h ↦ absurd (hgt i₀) (by have := congrFun h i₀; omega)]

/-- Determinant evaluation `det B = δ_{x, x'}` for `x, x' : Fin k → ℕ` in `[1, N]`. -/
theorem det_orthogMatrixB {r : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (uRtNat : ℕ → ℂ)
    {N k : ℕ} (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0) {C : Cycle}
    (hCu : ∀ n : Fin N, uRt n ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ n : Fin N, Cycle.windingNumber (uRt n ^ 2 / r ^ 2) C = 1)
    {x x' : Fin k → ℕ} (hx : IsBoundedPos N x) (hx' : IsBoundedPos N x') :
    (orthogMatrixB r uRtNat uRt C x x').det = if x = x' then 1 else 0 := by
  rw [Matrix.BlockTriangular.det (orthogMatrixB_blockTriangular uRtNat uRt C
    ((isStrictPos_iff x).mpr ((isBoundedPos_iff N x).mp hx).1)
    ((isStrictPos_iff x').mpr ((isBoundedPos_iff N x').mp hx').1) (r := r))]
  split_ifs with hxx'
  · subst hxx'; exact Finset.prod_eq_one fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩
      simp [orthogMatrixB_block_det hr1 hr0 uRtNat uRt hu_eq hu hCu hwu hx hx' ⟨a, rfl⟩]
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hxx'
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ a)) <| by
      rw [orthogMatrixB_block_det hr1 hr0 uRtNat uRt hu_eq hu hCu hwu hx hx' ⟨a, rfl⟩,
        ite_eq_right fun hfun ↦ ha (congrFun hfun ⟨a, rfl⟩)]

private lemma orthogonality_integral_eq_det_B {N k : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0)
    (hr0 : r ≠ 0) (hα : α ≠ 0) (uRtNat : ℕ → ℂ) (uRt : Fin N → ℂ)
    (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1)) (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0)
    (hCu : ∀ j : Fin N, uRt j ^ 2 / r ^ 2 ∉ Cycle.trace C) {x x' : Fin k → ℕ}
    (hx : IsStrictPos x) (hx' : IsBoundedPos N x') :
    orthogCk k r α * multiNormIntegral C k (fun z ↦
        orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionF r α uRtNat (fun j ↦ Complex.sqrt (z j)) x *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x') =
      (k.factorial : ℂ) * (orthogMatrixB r uRtNat uRt C x x').det := by
  rw [← multiNormIntegral_const_mul, multiNormIntegral_congr C (k := k) fun z hz ↦ by
    simpa only [mul_assoc] using orthogonality_integrand hr1 hr0 hα uRtNat uRt hu_eq hu hx hx'
      (fun j h ↦ hC0 (h ▸ hz j)) fun j n h0 ↦ hCu n <| (by
        rw [eq_div_iff (pow_ne_zero 2 hr0)]; linear_combination -h0 : z j = uRt n ^ 2 / r ^ 2) ▸
        hz j]
  exact multiNormIntegral_orthog_eq_det_B hr1 hr0 uRtNat uRt hu_eq hu hC0 hw0 hCu hx'

/-- **Theorem 2.5 (`thm:orthogonality`, `main.tex:568-579`)**: contour-integral orthogonality
of `partitionF` and `partitionFTFinite`. -/
theorem orthogonality_F_FT {N k : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (uRtNat : ℕ → ℂ) (uRt : Fin N → ℂ) (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1))
    (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0) {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C)
    (hw0 : Cycle.windingNumber 0 C = 0) (hCu : ∀ j : Fin N, uRt j ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ j : Fin N, Cycle.windingNumber (uRt j ^ 2 / r ^ 2) C = 1) {x x' : Fin k → ℕ}
    (hx : IsBoundedPos N x) (hx' : IsBoundedPos N x') :
    (k.factorial : ℂ)⁻¹ * multiNormIntegral C k (fun z ↦
        orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionF r α uRtNat (fun j ↦ Complex.sqrt (z j)) x *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x') =
      (orthogCk k r α)⁻¹ * (if x = x' then 1 else 0) := by
  have hCk := orthogCk_ne_zero k hr1 hα
  have hmult := (orthogonality_integral_eq_det_B hr1 hr0 hα uRtNat uRt hu_eq hu hC0 hw0 hCu
    ((isStrictPos_iff x).mpr ((isBoundedPos_iff N x).mp hx).1) hx').trans <| by
    rw [det_orthogMatrixB hr1 hr0 uRtNat uRt hu_eq hu hCu hwu hx hx']
  apply mul_left_cancel₀ hCk
  rw [mul_left_comm, hmult, mul_inv_cancel_left₀ hCk, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- Finite-width orthogonality (`partitionFFinite` and `partitionFTFinite`) via `padFin`. -/
theorem orthogonality_FFinite_FTFinite {N k : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (hα : α ≠ 0) (uRt : Fin N → ℂ) (hu : ∀ j : Fin N, uRt j ≠ 0) {C : Cycle}
    (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0)
    (hCu : ∀ j : Fin N, uRt j ^ 2 / r ^ 2 ∉ Cycle.trace C)
    (hwu : ∀ j : Fin N, Cycle.windingNumber (uRt j ^ 2 / r ^ 2) C = 1) {x x' : Fin k → ℕ}
    (hx : IsBoundedPos N x) (hx' : IsBoundedPos N x') :
    (k.factorial : ℂ)⁻¹ * multiNormIntegral C k (fun z ↦
        orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x') =
      (orthogCk k r α)⁻¹ * (if x = x' then 1 else 0) := by
  have hu_eq : ∀ j : Fin N, uRt j = padFin uRt (j.1 + 1) := fun j ↦ (padFin_succ uRt j).symm
  simp_rw [show ∀ z : Fin k → ℂ, partitionFFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x =
      partitionF r α (padFin uRt) (fun j ↦ Complex.sqrt (z j)) x from fun z ↦ by
    conv_lhs => rw [show uRt = fun j : Fin N ↦ padFin uRt (j.1 + 1) from funext hu_eq]
    exact partitionF_eq_partitionFFinite_of_le r α (padFin uRt) _ x
      (Finset.sup_le fun i _ ↦ ((isBoundedPos_iff N x).mp hx).2 i)]
  exact orthogonality_F_FT hr1 hr0 hα (padFin uRt) uRt hu_eq (fun n _ ↦ padFin_ne_zero hu n)
    hC0 hw0 hCu hwu hx hx'

/-- Out-of-box orthogonality vanishing: when `w` has a coordinate strictly exceeding `N`, the
contour pairing of `partitionF` against `partitionFTFinite` vanishes. -/
theorem orthogonality_F_FT_outOfBox {N k : ℕ} {r α : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0)
    (hα : α ≠ 0) (uRtNat : ℕ → ℂ) (uRt : Fin N → ℂ)
    (hu_eq : ∀ j : Fin N, uRt j = uRtNat (j.1 + 1)) (hu : ∀ n, 1 ≤ n → uRtNat n ≠ 0)
    {C : Cycle} (hC0 : (0 : ℂ) ∉ Cycle.trace C) (hw0 : Cycle.windingNumber 0 C = 0)
    (hCu : ∀ j : Fin N, uRt j ^ 2 / r ^ 2 ∉ Cycle.trace C) {w x' : Fin k → ℕ}
    (hw : IsStrictPos w) (hx' : IsBoundedPos N x') (hout : ∃ i : Fin k, N < w i) :
    (k.factorial : ℂ)⁻¹ * multiNormIntegral C k (fun z ↦
        orthogRho N k r uRt z * vandermondeDet z ^ 2 *
          partitionF r α uRtNat (fun j ↦ Complex.sqrt (z j)) w *
          partitionFTFinite r α uRt (fun j ↦ Complex.sqrt (z j)) x') = 0 := by
  obtain ⟨i₀, hi₀⟩ := hout
  have hmult := orthogonality_integral_eq_det_B hr1 hr0 hα uRtNat uRt hu_eq hu hC0 hw0 hCu hw hx'
  rw [Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ orthogMatrixB_apply_of_lt r uRtNat uRt C w x'
      (lt_of_le_of_lt (((isBoundedPos_iff N x').mp hx').2 j) hi₀), mul_zero] at hmult
  rw [(mul_eq_zero.mp hmult).resolve_left (orthogCk_ne_zero k hr1 hα), mul_zero]

end BlockTriangularAndTheorem25

end Papers.arxiv_2606_22004

end
