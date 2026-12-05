module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2610_28224.DiskHardy
public import Papers.arxiv_2610_28224.GmtOrthonormal
public import Papers.arxiv_2610_28224.ModelSpace

import PaperLib.Analysis.Complex.HardySpace.Beurling
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Lagrange–GMT Bases, Completeness, and Biorthogonal GMT Systems

Formalization of the second half of Section 5.2 of *Norm-optimal model order reduction in
reproducing kernel Hilbert spaces* (`arXiv:2610.28224`), re-exporting `GmtOrthonormal`
(`ass:GMTkers`, `def:GMT`, `thm:GMTONS`, `thm:GMTzers`, `thm:haar`, `thm:orthoProjGMT`,
`thm:interpGMT`) and formalizing Lagrange–GMT basis functions, complete GMT Hilbert bases in
separable infinite-dimensional RKHSs, and biorthogonal GMT (BGMT) systems in
`\mathcal{M}_{\mathrm{id}}`-invariant RKHSs together with a Disk-Hardy counterexample to the
paper's unconditional BGMT orthogonal-projection corollary.

## Main declarations

- Lagrange–GMT & completeness (`§5.2`): `swapLastEquiv`, `swapLastTuple`, `extendTuple`,
  `lagrangeGmt`, `gmtFun_swapLastTuple_eval_ne_zero`, `lagrangeGmt_mem_span`,
  `lagrangeGmt_eval_eq_ite`, `inner_lagrangeGmt_scalarKer_eq_ite`, `exists_complete_gmt_system`.
- Biorthogonal GMT & erratum (`§5.2`): `IdMultiplierClosed`, `scalarKerSubspace`,
  `gmtIdMultiplier`, `gmtPolyMultiplier`, `lagrangePoly`, `bgmtFun`, `bgmtFun_eval_eq_ite`,
  `inner_bgmtFun_scalarKer_eq_ite`, `mem_span_scalarKer_eq_sum_bgmt`, `bgmtProjector`,
  `bgmtProjector_isIdempotent`, `bgmtProjector_range_eq_span`,
  `bgmtProjector_eq_starProjection_iff`, `diskHardy_idMultiplierClosed`,
  `diskHardy_bgmtProjector_ne_starProjection`.

## Source correspondence

From `sections/gmt_systems.tex` (`§5.2`, lines 193–319):
- `def:Lagrange`, `thm:LagrangeProps`.
- Completeness theorem (`gmt_systems.tex:236-241`), `thm:shiftInv` (`eq:BGMT`), `thm:biorExp`.

## Formalization Notes

In `gmt_systems.tex:303-312`, the Corollary after `thm:biorExp` states unconditionally that the
BGMT projector `\mathcal{B}_n^{\boldsymbol{\lambda}}` equals the orthogonal projector onto
`V_n^{\boldsymbol{\lambda}}` whenever the RKHS is `\mathcal{M}_{\mathrm{id}}`-invariant and
`\xi(\lambda_k, \lambda_k) \ne 0`. `bgmtProjector_eq_starProjection_iff` proves this holds iff
every BGMT function `\psi_k^{\boldsymbol{\lambda}}` already belongs to
`V_n^{\boldsymbol{\lambda}}`, and `diskHardy_bgmtProjector_ne_starProjection` constructs an
explicit counterexample in `DiskHardy` with nodes `0, 1/2` and test vector `z^2 - z/2`.
-/

@[expose] public section
noncomputable section

open Complex Filter InnerProductSpace Matrix Metric Polynomial Set Submodule Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_28224

section LagrangeAndCompleteness

/-- Permutation placing index `l : Fin n` at position `n - 1` while keeping all remaining
indices in increasing order (`def:Lagrange`). -/
def swapLastEquiv {n : ℕ} (l : Fin n) : Fin n ≃ Fin n where
  toFun i :=
    if h1 : i.1 + 1 = n then l
    else if _ : i.1 < l.1 then i
    else ⟨i.1 + 1, by omega⟩
  invFun j :=
    if _ : j = l then ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.2) zero_lt_one⟩
    else if _ : j.1 < l.1 then j
    else ⟨j.1 - 1, by omega⟩
  left_inv i := by
    have hi : i.1 < n := i.2
    have hl : l.1 < n := l.2
    dsimp only
    by_cases h1 : i.1 + 1 = n
    · simp only [h1, ↓reduceDIte]
      ext; simp; omega
    · by_cases h2 : i.1 < l.1
      · have hne : i ≠ l := fun h ↦ by subst h; exact lt_irrefl _ h2
        simp [h1, h2, hne]
      · have hne : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ l := by
          intro h
          have hv : i.1 + 1 = l.1 := congrArg Fin.val h
          omega
        have hlt : ¬ i.1 + 1 < l.1 := by omega
        simp [h1, h2, hne, hlt]
  right_inv j := by
    have hj : j.1 < n := j.2
    have hl : l.1 < n := l.2
    dsimp only
    by_cases h1 : j = l
    · subst h1
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.zero_lt_of_lt j.2)
      simp [hsub]
    · have hjne : j.1 ≠ l.1 := fun h ↦ h1 (Fin.ext h)
      by_cases h2 : j.1 < l.1
      · have hne : j.1 + 1 ≠ n := by omega
        simp [h1, h2, hne]
      · have hne : j.1 - 1 + 1 ≠ n := by omega
        have hlt : ¬ j.1 - 1 < l.1 := by omega
        simp [h1, h2, hne, hlt, Fin.ext_iff]; omega

/-- Reordered center tuple `\boldsymbol{\lambda}^l = (\lambda_0, ..., \lambda_{l-1},
\lambda_{l+1}, ..., \lambda_{n-1}, \lambda_l)` (`def:Lagrange`). -/
def swapLastTuple {α : Type*} {n : ℕ} (lam : Fin n → α) (l : Fin n) : Fin n → α :=
  lam ∘ swapLastEquiv l

theorem swapLastTuple_last {α : Type*} {n : ℕ} (lam : Fin n → α) (l : Fin n) :
    swapLastTuple lam l ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.2) zero_lt_one⟩ = lam l := by
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.zero_lt_of_lt l.2)
  simp [swapLastTuple, swapLastEquiv, hsub]

theorem swapLastTuple_injective {α : Type*} {n : ℕ} {lam : Fin n → α}
    (hlam : Function.Injective lam) (l : Fin n) :
    Function.Injective (swapLastTuple lam l) :=
  hlam.comp (swapLastEquiv l).injective

private lemma swapLastEquiv_symm_val_lt {n : ℕ} {l j : Fin n} (hjl : j ≠ l) :
    ((swapLastEquiv l).symm j).1 < n - 1 := by
  have hj : j.1 < n := j.2
  have hl : l.1 < n := l.2
  have hjne : j.1 ≠ l.1 := fun h ↦ hjl (Fin.ext h)
  change (if _ : j = l then ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.2) zero_lt_one⟩
    else if _ : j.1 < l.1 then j else ⟨j.1 - 1, by omega⟩).1 < n - 1
  by_cases hlt : j.1 < l.1
  · simp [hjl, hlt]; omega
  · simp [hjl, hlt]; omega

/-- Extension of a finite tuple `lam : Fin n → α` to `ℕ → α` using `fallback` past `n`. -/
def extendTuple {α : Type*} {n : ℕ} (lam : Fin n → α) (fallback : α) (k : ℕ) : α :=
  if hk : k < n then lam ⟨k, hk⟩ else fallback

theorem extendTuple_of_lt {α : Type*} {n : ℕ} (lam : Fin n → α) (fallback : α) {k : ℕ}
    (hk : k < n) : extendTuple lam fallback k = lam ⟨k, hk⟩ := by
  simp [extendTuple, hk]

/-- Lagrange–GMT basis function `\psi_l = \varphi_{n-1}^{\boldsymbol{\lambda}^l} /
\varphi_{n-1}^{\boldsymbol{\lambda}^l}(\lambda_l)` (`def:Lagrange`). -/
def lagrangeGmt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {n : ℕ} (lam : Fin n → ↥Ω) (l : Fin n) : H :=
  let φ := gmtFun H Ω (extendTuple (swapLastTuple lam l) (lam l)) (n - 1)
  (φ (lam l))⁻¹ • φ

section LagrangeAndCompletenessLemmas

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

theorem lagrangeGmt_def {n : ℕ} (lam : Fin n → ↥Ω) (l : Fin n) :
    lagrangeGmt H Ω lam l =
      let φ := gmtFun H Ω (extendTuple (swapLastTuple lam l) (lam l)) (n - 1)
      (φ (lam l))⁻¹ • φ := rfl

private lemma gmtInputVec_extendTuple_eq_of_inj {n : ℕ} {μ : Fin n → ↥Ω}
    (hμ : Function.Injective μ) (fallback : ↥Ω) {k : ℕ} (hk : k < n) :
    gmtInputVec H Ω (extendTuple μ fallback) k = RKHS.scalarKer H (μ ⟨k, hk⟩) := by
  have hocc : gmtOccCount (extendTuple μ fallback) k = 0 := by
    refine gmtOccCount_eq_zero_of_lt fun i hik heq ↦ ?_
    rw [extendTuple_of_lt _ _ (hik.trans hk), extendTuple_of_lt _ _ hk] at heq
    exact hik.ne (Fin.val_eq_of_eq (hμ heq))
  rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero hocc, extendTuple_of_lt _ _ hk]

private lemma linearIndependent_gmtInputVec_extendTuple {n : ℕ} {lam : Fin n → ↥Ω}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ RKHS.scalarKer H (lam k))) (l : Fin n) :
    LinearIndependent ℂ
      (fun k : Fin n ↦ gmtInputVec H Ω (extendTuple (swapLastTuple lam l) (lam l)) k) := by
  have hlam : Function.Injective lam := fun _ _ hij ↦ hli.injective (congrArg _ hij)
  have heq : (fun k : Fin n ↦ gmtInputVec H Ω (extendTuple (swapLastTuple lam l) (lam l)) k) =
      fun k : Fin n ↦ RKHS.scalarKer H (swapLastTuple lam l k) := by
    funext k; exact gmtInputVec_extendTuple_eq_of_inj (swapLastTuple_injective hlam l) (lam l) k.2
  rw [heq]
  exact hli.comp (swapLastEquiv l) (swapLastEquiv l).injective

private lemma linearIndependent_Iic_of_fin {E : Type*} [AddCommGroup E] [Module ℂ E]
    {f : ℕ → E} {N : ℕ} (hli : LinearIndependent ℂ (fun k : Fin N ↦ f k)) {k : ℕ} (hk : k < N) :
    LinearIndependent ℂ (f ∘ ((↑) : Set.Iic k → ℕ)) :=
  hli.comp (fun i : Set.Iic k ↦ ⟨i.1, lt_of_le_of_lt i.2 hk⟩)
    fun _ _ hij ↦ Subtype.ext (congrArg Fin.val hij)

/-- Nonvanishing denominator `(\varphi_{n-1}^{\boldsymbol{\lambda}^l})(\lambda_l) \ne 0`
in `def:Lagrange`. -/
theorem gmtFun_swapLastTuple_eval_ne_zero {n : ℕ} {lam : Fin n → ↥Ω}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ RKHS.scalarKer H (lam k))) (l : Fin n) :
    gmtFun H Ω (extendTuple (swapLastTuple lam l) (lam l)) (n - 1) (lam l) ≠ 0 := by
  let seq := extendTuple (swapLastTuple lam l) (lam l)
  have hlam : Function.Injective lam := fun _ _ hij ↦ hli.injective (congrArg _ hij)
  have hn1 : n - 1 < n := Nat.sub_lt (Nat.zero_lt_of_lt l.2) zero_lt_one
  have heta : gmtInputVec H Ω seq (n - 1) = RKHS.scalarKer H (lam l) := by
    rw [gmtInputVec_extendTuple_eq_of_inj (swapLastTuple_injective hlam l) (lam l) hn1]
    exact congrArg (RKHS.scalarKer H) (swapLastTuple_last lam l)
  have hgs_ne : gramSchmidt ℂ (gmtInputVec H Ω seq) (n - 1) ≠ 0 :=
    gramSchmidt_ne_zero_coe (n - 1)
      (linearIndependent_Iic_of_fin (linearIndependent_gmtInputVec_extendTuple hli l) hn1)
  have heval : gmtFun H Ω seq (n - 1) (lam l) =
      (‖gramSchmidt ℂ (gmtInputVec H Ω seq) (n - 1)‖ : ℂ) := by
    rw [← RKHS.inner_scalarKer_left, ← inner_conj_symm, ← heta, gmtFun_def,
      inner_gramSchmidtNormed_eq_norm]
    simp only [RCLike.conj_ofReal]
    rfl
  rw [heval]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgs_ne)

/-- Each Lagrange–GMT function belongs to `V_n^{\boldsymbol{\lambda}} = span {\xi_{\lambda_k}}`
(`def:Lagrange`, `thm:LagrangeProps`). -/
theorem lagrangeGmt_mem_span {n : ℕ} {lam : Fin n → ↥Ω}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ RKHS.scalarKer H (lam k))) (l : Fin n) :
    lagrangeGmt H Ω lam l ∈
      Submodule.span ℂ (Set.range fun k : Fin n ↦ RKHS.scalarKer H (lam k)) := by
  let seq := extendTuple (swapLastTuple lam l) (lam l)
  have hlam : Function.Injective lam := fun _ _ hij ↦ hli.injective (congrArg _ hij)
  have hspan_sub : (gmtSubspace H Ω seq n : Submodule ℂ H) =
      Submodule.span ℂ (Set.range fun k : Fin n ↦ RKHS.scalarKer H (lam k)) := by
    rw [gmtSubspace_coe]
    have heq : (fun k : Fin n ↦ gmtInputVec H Ω seq k) =
        (fun k : Fin n ↦ RKHS.scalarKer H (lam k)) ∘ swapLastEquiv l := by
      funext k; exact gmtInputVec_extendTuple_eq_of_inj (swapLastTuple_injective hlam l) (lam l) k.2
    rw [heq, Set.range_comp, Set.range_eq_univ.mpr (swapLastEquiv l).surjective, Set.image_univ]
  rw [lagrangeGmt_def, ← hspan_sub, ← span_gmtFun_eq_gmtSubspace seq n]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt l.2) zero_lt_one⟩, rfl⟩)

/-- Pointwise Kronecker-delta Lagrange property (`thm:LagrangeProps`):
`\psi_k(\lambda_j) = \delta_{k, j}`. -/
theorem lagrangeGmt_eval_eq_ite {n : ℕ} {lam : Fin n → ↥Ω}
    (hli : LinearIndependent ℂ (fun i : Fin n ↦ RKHS.scalarKer H (lam i))) (k j : Fin n) :
    lagrangeGmt H Ω lam k (lam j) = if k = j then 1 else 0 := by
  classical
  let seq := extendTuple (swapLastTuple lam k) (lam k)
  let φ := gmtFun H Ω seq (n - 1)
  have hlam : Function.Injective lam := fun _ _ hab ↦ hli.injective (congrArg _ hab)
  rw [lagrangeGmt_def]
  change ((φ (lam k))⁻¹ • φ) (lam j) = _
  rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with hkj
  · subst hkj; exact inv_mul_cancel₀ (gmtFun_swapLastTuple_eval_ne_zero hli k)
  · have heta : gmtInputVec H Ω seq ((swapLastEquiv k).symm j).1 = RKHS.scalarKer H (lam j) := by
      rw [gmtInputVec_extendTuple_eq_of_inj (swapLastTuple_injective hlam k) (lam k)
        ((swapLastEquiv k).symm j).2]
      dsimp [swapLastTuple]
      rw [(swapLastEquiv k).apply_symm_apply]
    have hphi_j : φ (lam j) = 0 := by
      rw [← RKHS.inner_scalarKer_left, ← inner_conj_symm, ← heta,
        gmtFun_inner_gmtInputVec_eq_zero seq (swapLastEquiv_symm_val_lt (Ne.symm hkj)), map_zero]
    rw [hphi_j, mul_zero]

/-- Biorthogonality of Lagrange–GMT functions with kernel slices (`thm:LagrangeProps`):
`\langle \psi_k, \xi_{\lambda_j} \rangle = \delta_{k, j}`. -/
theorem inner_lagrangeGmt_scalarKer_eq_ite {n : ℕ} {lam : Fin n → ↥Ω}
    (hli : LinearIndependent ℂ (fun i : Fin n ↦ RKHS.scalarKer H (lam i))) (k j : Fin n) :
    ⟪lagrangeGmt H Ω lam k, RKHS.scalarKer H (lam j)⟫_ℂ = if k = j then 1 else 0 := by
  rw [RKHS.inner_scalarKer_right, lagrangeGmt_eval_eq_ite hli k j]
  split_ifs <;> simp

/-- Complete GMT systems (`gmt_systems.tex:236-241`): every infinite-dimensional separable complex
RKHS whose distinct kernel slices are linearly independent admits an injective `lam : ℕ → ↥Ω`
whose GMT system `gmtFun H Ω lam` forms a `HilbertBasis ℕ ℂ H`. -/
theorem exists_complete_gmt_system [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ Module.Finite ℂ H)
    (hli : ∀ (n : ℕ) (x : Fin n → ↥Ω),
      Function.Injective x → LinearIndependent ℂ (fun k ↦ RKHS.scalarKer H (x k))) :
    ∃ (lam : ℕ → ↥Ω) (b : HilbertBasis ℕ ℂ H),
      Function.Injective lam ∧ Orthonormal ℂ (gmtFun H Ω lam) ∧
        (Submodule.span ℂ (Set.range (gmtFun H Ω lam))).topologicalClosure = ⊤ ∧
        ⇑b = gmtFun H Ω lam := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := countable_dense_kernelSlices_of_separable (H := H) (Ω := Ω)
  have hs_inf : s.Infinite := by
    intro hs_fin
    have hsp_fin : FiniteDimensional ℂ (Submodule.span ℂ (RKHS.scalarKer H '' s)) :=
      FiniteDimensional.span_of_finite ℂ (hs_fin.image (RKHS.scalarKer H))
    have htop : Submodule.span ℂ (RKHS.scalarKer H '' s) = ⊤ := by
      rwa [(Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hs_dense
    have htop_fin : Module.Finite ℂ (⊤ : Submodule ℂ H) := htop ▸ hsp_fin
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H)))
  obtain ⟨ds⟩ := Set.countable_infinite_iff_nonempty_denumerable.mp ⟨hs_cnt, hs_inf⟩
  let e : s ≃ ℕ := @Denumerable.eqv s ds
  let lam : ℕ → ↥Ω := fun n ↦ (e.symm n).1
  have hlam_inj : Function.Injective lam := Subtype.val_injective.comp e.symm.injective
  have hrange : Set.range lam = s := by
    ext x
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e.symm n).2,
      fun hx ↦ ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩⟩
  have hinp : gmtInputVec H Ω lam = fun k ↦ RKHS.scalarKer H (lam k) := by
    funext k; exact gmtInputVec_eq_scalarKer_of_injective hlam_inj k
  have hli_nat : ∀ N : ℕ, LinearIndependent ℂ (fun m : Fin N ↦ gmtInputVec H Ω lam m) := by
    intro N
    have heq : (fun m : Fin N ↦ gmtInputVec H Ω lam m) =
        fun m : Fin N ↦ RKHS.scalarKer H (lam m) := by rw [hinp]
    rw [heq]
    exact hli N (fun m ↦ lam m.1) fun _ _ h ↦ Fin.ext (hlam_inj h)
  have hortho : Orthonormal ℂ (gmtFun H Ω lam) := by
    refine ⟨fun k ↦ (gmtFun_orthonormal (hli_nat (k + 1))).1 ⟨k, Nat.lt_succ_self k⟩, ?_⟩
    intro i j hij
    exact (gmtFun_orthonormal (hli_nat (max i j + 1))).2
      (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (by simpa [Fin.ext_iff] using hij)
  have hdense : (Submodule.span ℂ (Set.range (gmtFun H Ω lam))).topologicalClosure = ⊤ := by
    rw [gmtFun_def, span_gramSchmidtNormed_range, span_gramSchmidt, hinp]
    have himg : Set.range (fun k ↦ RKHS.scalarKer H (lam k)) = RKHS.scalarKer H '' s := by
      rw [← hrange]; exact Set.range_comp (RKHS.scalarKer H) lam
    rw [himg]
    exact hs_dense
  have horth_bot : (Submodule.span ℂ (Set.range (gmtFun H Ω lam)))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hsub : (Submodule.span ℂ (Set.range (gmtFun H Ω lam)) : Set H) ⊆
        {y : H | ⟪y, x⟫_ℂ = 0} := fun y hy ↦ (Submodule.mem_orthogonal _ _).mp hx y hy
    have hcl : IsClosed {y : H | ⟪y, x⟫_ℂ = 0} :=
      isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
    have htop_sub : ((Submodule.span ℂ (Set.range (gmtFun H Ω lam))).topologicalClosure : Set H) ⊆
        {y : H | ⟪y, x⟫_ℂ = 0} := closure_minimal hsub hcl
    have hx_mem : x ∈ {y : H | ⟪y, x⟫_ℂ = 0} := htop_sub (by rw [hdense]; trivial)
    exact inner_self_eq_zero.mp hx_mem
  exact ⟨lam, HilbertBasis.mkOfOrthogonalEqBot hortho horth_bot, hlam_inj, hortho, hdense,
    HilbertBasis.coe_mkOfOrthogonalEqBot hortho horth_bot⟩

end LagrangeAndCompletenessLemmas

end LagrangeAndCompleteness

section BiorthogonalGmt

/-- Closure of an RKHS `H` under pointwise multiplication by the coordinate identity `\lambda`
(`def:multipliers`, `thm:shiftInv`). -/
def IdMultiplierClosed (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] : Prop :=
  ∀ F : H, ∃ G : H, ∀ z : ↥Ω, G z = z.1 * F z

theorem idMultiplierClosed_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] :
    IdMultiplierClosed H Ω = ∀ F : H, ∃ G : H, ∀ z : ↥Ω, G z = z.1 * F z := rfl

/-- Span `V_n^{\boldsymbol{\lambda}} = span {\xi_{\lambda_0}, ..., \xi_{\lambda_{n-1}}}`
packaged as a `ClosedSubmodule ℂ H`. -/
def scalarKerSubspace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {n : ℕ} (lam : Fin n → ↥Ω) :
    ClosedSubmodule ℂ H :=
  ⟨Submodule.span ℂ (Set.range fun k : Fin n ↦ RKHS.scalarKer H (lam k)), by
    have hfin : FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun k : Fin n ↦ RKHS.scalarKer H (lam k))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact Submodule.isClosed_of_finiteDimensional _⟩

/-- Bounded coordinate multiplier `\mathcal{M}_{\mathrm{id}} : H \to H` on an
`\mathcal{M}_{\mathrm{id}}`-invariant RKHS, shown continuous via the Closed Graph Theorem
(`thm:shiftInv`). -/
def gmtIdMultiplier {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : Set ℂ} [RKHS ℂ H ↥Ω ℂ] (hId : IdMultiplierClosed H Ω) : H →L[ℂ] H :=
  let toFun : H → H := fun F ↦ (hId F).choose
  have hspec : ∀ (F : H) (z : ↥Ω), toFun F z = z.1 * F z := fun F z ↦ (hId F).choose_spec z
  let lin : H →ₗ[ℂ] H :=
    { toFun := toFun
      map_add' := fun F₁ F₂ ↦ RKHS.ext fun z ↦ by simp [hspec]; ring
      map_smul' := fun c F ↦ RKHS.ext fun z ↦ by simp [hspec]; ring }
  ContinuousLinearMap.ofSeqClosedGraph (g := lin) fun u F G hu hGu ↦ RKHS.ext fun z ↦ by
    have heval := RKHS.continuous_eval_const (H := H) (X := ↥Ω) z
    have h2 : Tendsto (fun n ↦ z.1 * u n z) atTop (𝓝 (z.1 * F z)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp ((heval.tendsto F).comp hu)
    have h3 : Tendsto (fun n ↦ lin (u n) z) atTop (𝓝 (G z)) := (heval.tendsto G).comp hGu
    have heq_fn : (fun n ↦ lin (u n) z) = fun n ↦ z.1 * u n z := funext fun n ↦ hspec (u n) z
    rw [heq_fn] at h3
    exact (tendsto_nhds_unique h3 h2).trans (hspec F z).symm

/-- Polynomial multiplier `p(\mathcal{M}_{\mathrm{id}}) : H \to H` (`thm:shiftInv`). -/
def gmtPolyMultiplier {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : Set ℂ} [RKHS ℂ H ↥Ω ℂ] (hId : IdMultiplierClosed H Ω) (p : Polynomial ℂ) : H →L[ℂ] H :=
  Polynomial.aeval (gmtIdMultiplier hId) p

/-- Lagrange basis polynomial `\ell_k(x)` on nodes `\lambda_0, ..., \lambda_{n-1}`
(`thm:shiftInv`). -/
def lagrangePoly {Ω : Set ℂ} {n : ℕ} (lam : Fin n → ↥Ω) (k : Fin n) : Polynomial ℂ := by
  classical
  exact Lagrange.basis Finset.univ (fun j : Fin n ↦ (lam j).1) k

/-- Biorthogonal GMT (BGMT) function `\psi_k^{\boldsymbol{\lambda}} = \xi(\lambda_k, \lambda_k)^{-1}
\ell_k(\mathcal{M}_{\mathrm{id}}) \xi_{\lambda_k}` (`thm:shiftInv`, `eq:BGMT`). -/
def bgmtFun (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (hId : IdMultiplierClosed H Ω) {n : ℕ}
    (lam : Fin n → ↥Ω) (k : Fin n) : H :=
  (RKHS.scalarKer H (lam k) (lam k))⁻¹ •
    gmtPolyMultiplier hId (lagrangePoly lam k) (RKHS.scalarKer H (lam k))

/-- BGMT oblique projector `\mathcal{B}_n^{\boldsymbol{\lambda}}[G] =
\sum_{k=0}^{n-1} \langle G, \psi_k^{\boldsymbol{\lambda}} \rangle \xi_{\lambda_k}`
(`gmt_systems.tex:304-311`). -/
def bgmtProjector (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (hId : IdMultiplierClosed H Ω) {n : ℕ}
    (lam : Fin n → ↥Ω) : H →L[ℂ] H :=
  ∑ k : Fin n, (innerSL ℂ (bgmtFun H Ω hId lam k)).smulRight (RKHS.scalarKer H (lam k))

section AbstractBgmt

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

theorem scalarKerSubspace_coe {n : ℕ} (lam : Fin n → ↥Ω) :
    (scalarKerSubspace H Ω lam : Submodule ℂ H) =
      Submodule.span ℂ (Set.range fun k : Fin n ↦ RKHS.scalarKer H (lam k)) := rfl

@[simp]
theorem gmtIdMultiplier_apply (hId : IdMultiplierClosed H Ω) (F : H) (z : ↥Ω) :
    gmtIdMultiplier hId F z = z.1 * F z :=
  (hId F).choose_spec z

@[simp]
theorem gmtPolyMultiplier_apply (hId : IdMultiplierClosed H Ω) (p : Polynomial ℂ) (F : H)
    (z : ↥Ω) : gmtPolyMultiplier hId p F z = p.eval z.1 * F z := by
  induction p using Polynomial.induction_on generalizing F with
  | C a =>
    rw [gmtPolyMultiplier, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [smul_eq_mul]
  | add p q hp hq =>
    rw [gmtPolyMultiplier, map_add]
    change (gmtPolyMultiplier hId p + gmtPolyMultiplier hId q) F z = _
    rw [add_apply, RKHS.coe_add, Pi.add_apply, hp, hq, Polynomial.eval_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, gmtPolyMultiplier, map_mul, Polynomial.aeval_X, ← gmtPolyMultiplier]
    change gmtPolyMultiplier hId (C a * X ^ n) (gmtIdMultiplier hId F) z = _
    rw [ih, gmtIdMultiplier_apply]
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring

theorem lagrangePoly_eval_eq_ite {n : ℕ} {lam : Fin n → ↥Ω} (hlam : Function.Injective lam)
    (k j : Fin n) : (lagrangePoly lam k).eval (lam j).1 = if k = j then 1 else 0 := by
  classical
  have hinj : Set.InjOn (fun i : Fin n ↦ (lam i).1) (Finset.univ : Finset (Fin n)) :=
    fun _ _ _ _ h ↦ hlam (Subtype.ext h)
  rw [lagrangePoly]
  split_ifs with hkj
  · subst hkj; exact Lagrange.eval_basis_self hinj (Finset.mem_univ k)
  · exact Lagrange.eval_basis_of_ne (v := fun i : Fin n ↦ (lam i).1) hkj (Finset.mem_univ j)

theorem bgmtFun_def (hId : IdMultiplierClosed H Ω) {n : ℕ} (lam : Fin n → ↥Ω) (k : Fin n) :
    bgmtFun H Ω hId lam k =
      (RKHS.scalarKer H (lam k) (lam k))⁻¹ •
        gmtPolyMultiplier hId (lagrangePoly lam k) (RKHS.scalarKer H (lam k)) := rfl

/-- Pointwise evaluation `\psi_k^{\boldsymbol{\lambda}}(\lambda_j) = \delta_{k, j}`
(`thm:shiftInv`). -/
theorem bgmtFun_eval_eq_ite (hId : IdMultiplierClosed H Ω) {n : ℕ} {lam : Fin n → ↥Ω}
    (hlam : Function.Injective lam) (hdiag : ∀ k : Fin n, RKHS.scalarKer H (lam k) (lam k) ≠ 0)
    (k j : Fin n) : bgmtFun H Ω hId lam k (lam j) = if k = j then 1 else 0 := by
  rw [bgmtFun_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, gmtPolyMultiplier_apply,
    lagrangePoly_eval_eq_ite hlam k j]
  split_ifs with hkj
  · subst hkj; rw [one_mul, inv_mul_cancel₀ (hdiag k)]
  · simp

/-- Biorthogonality of BGMT functions (`thm:shiftInv`):
`\langle \psi_k, \xi_{\lambda_j} \rangle = \delta_{k, j}`. -/
theorem inner_bgmtFun_scalarKer_eq_ite (hId : IdMultiplierClosed H Ω) {n : ℕ} {lam : Fin n → ↥Ω}
    (hlam : Function.Injective lam) (hdiag : ∀ k : Fin n, RKHS.scalarKer H (lam k) (lam k) ≠ 0)
    (k j : Fin n) :
    ⟪bgmtFun H Ω hId lam k, RKHS.scalarKer H (lam j)⟫_ℂ = if k = j then 1 else 0 := by
  rw [RKHS.inner_scalarKer_right, bgmtFun_eval_eq_ite hId hlam hdiag k j]
  split_ifs <;> simp

/-- Biorthogonal expansion in `V_n^{\boldsymbol{\lambda}}` (`thm:biorExp`): any `G` in
`span {\xi_{\lambda_0}, ..., \xi_{\lambda_{n-1}}}` satisfies
`G = \sum_{k=0}^{n-1} \langle G, \psi_k^{\boldsymbol{\lambda}} \rangle \xi_{\lambda_k}`. -/
theorem mem_span_scalarKer_eq_sum_bgmt (hId : IdMultiplierClosed H Ω) {n : ℕ} {lam : Fin n → ↥Ω}
    (hlam : Function.Injective lam) (hdiag : ∀ k : Fin n, RKHS.scalarKer H (lam k) (lam k) ≠ 0)
    {G : H} (hG : G ∈ (scalarKerSubspace H Ω lam : Submodule ℂ H)) :
    G = ∑ k : Fin n, ⟪bgmtFun H Ω hId lam k, G⟫_ℂ • RKHS.scalarKer H (lam k) := by
  rw [scalarKerSubspace_coe, Submodule.mem_span_range_iff_exists_fun] at hG
  obtain ⟨r, rfl⟩ := hG
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [inner_sum, Finset.sum_eq_single k]
  · simp only [inner_smul_right, inner_bgmtFun_scalarKer_eq_ite hId hlam hdiag k k,
      ↓reduceIte, mul_one]
  · intro j _ hjk
    simp only [inner_smul_right, inner_bgmtFun_scalarKer_eq_ite hId hlam hdiag k j,
      hjk.symm, ↓reduceIte, mul_zero]
  · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem

theorem bgmtProjector_apply (hId : IdMultiplierClosed H Ω) {n : ℕ} (lam : Fin n → ↥Ω) (G : H) :
    bgmtProjector H Ω hId lam G =
      ∑ k : Fin n, ⟪bgmtFun H Ω hId lam k, G⟫_ℂ • RKHS.scalarKer H (lam k) := by
  simp [bgmtProjector, sum_apply, ContinuousLinearMap.smulRight_apply]

theorem bgmtProjector_mem_span (hId : IdMultiplierClosed H Ω) {n : ℕ} (lam : Fin n → ↥Ω)
    (G : H) : bgmtProjector H Ω hId lam G ∈ (scalarKerSubspace H Ω lam : Submodule ℂ H) := by
  rw [bgmtProjector_apply, scalarKerSubspace_coe]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- `bgmtProjector` is a bounded linear idempotent onto `span {\xi_{\lambda_k}}`. -/
theorem bgmtProjector_isIdempotent (hId : IdMultiplierClosed H Ω) {n : ℕ} {lam : Fin n → ↥Ω}
    (hlam : Function.Injective lam) (hdiag : ∀ k : Fin n, RKHS.scalarKer H (lam k) (lam k) ≠ 0) :
    IsIdempotentElem (bgmtProjector H Ω hId lam) := ContinuousLinearMap.ext fun G ↦ by
  change bgmtProjector H Ω hId lam (bgmtProjector H Ω hId lam G) = bgmtProjector H Ω hId lam G
  rw [bgmtProjector_apply]
  exact (mem_span_scalarKer_eq_sum_bgmt hId hlam hdiag (bgmtProjector_mem_span hId lam G)).symm

theorem bgmtProjector_range_eq_span (hId : IdMultiplierClosed H Ω) {n : ℕ} {lam : Fin n → ↥Ω}
    (hlam : Function.Injective lam) (hdiag : ∀ k : Fin n, RKHS.scalarKer H (lam k) (lam k) ≠ 0) :
    LinearMap.range (bgmtProjector H Ω hId lam : H →ₗ[ℂ] H) =
      (scalarKerSubspace H Ω lam : Submodule ℂ H) := by
  refine le_antisymm ?_ fun G hG ↦ ⟨G, ?_⟩
  · rintro _ ⟨G, rfl⟩; exact bgmtProjector_mem_span hId lam G
  · rw [ContinuousLinearMap.coe_coe, bgmtProjector_apply]
    exact (mem_span_scalarKer_eq_sum_bgmt hId hlam hdiag hG).symm

private lemma starProjection_eq_zero_of_mem_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] {v : E}
    (hv : v ∈ Kᗮ) : K.starProjection v = 0 :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem K) fun w hw ↦ by
    rw [sub_zero, inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal K _).mp hv w hw)]

private theorem linearIndependent_bior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (f g : Fin n → E) (hfg : ∀ k j : Fin n, ⟪f k, g j⟫_ℂ = if k = j then 1 else 0) :
    LinearIndependent ℂ g ∧ LinearIndependent ℂ f := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_,
    Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_⟩
  · have hinn := congrArg (fun v : E ↦ ⟪f k, v⟫_ℂ) hc
    rw [inner_zero_right, inner_sum, Finset.sum_eq_single k] at hinn
    · simpa [inner_smul_right, hfg k k] using hinn
    · intro j _ hjk; simp [inner_smul_right, hfg k j, hjk.symm]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  · have hinn := congrArg (fun v : E ↦ ⟪v, g k⟫_ℂ) hc
    rw [inner_zero_left, sum_inner, Finset.sum_eq_single k] at hinn
    · simpa [inner_smul_left, hfg k k] using hinn
    · intro j _ hjk; simp [inner_smul_left, hfg j k, hjk]
    · intro hm; exact absurd (Finset.mem_univ k) hm

/-- Sharp characterization of the §5.2 BGMT Corollary (`gmt_systems.tex:303-312`):
`bgmtProjector = P_{V_n^λ}` iff every BGMT function `\psi_k^{\boldsymbol{\lambda}}` lies in
`V_n^{\boldsymbol{\lambda}}`. -/
theorem bgmtProjector_eq_starProjection_iff (hId : IdMultiplierClosed H Ω) {n : ℕ}
    {lam : Fin n → ↥Ω} (hlam : Function.Injective lam)
    (hdiag : ∀ k : Fin n, RKHS.scalarKer H (lam k) (lam k) ≠ 0) :
    (∀ G : H, bgmtProjector H Ω hId lam G =
        ((scalarKerSubspace H Ω lam : Submodule ℂ H).starProjection G : H)) ↔
      ∀ k : Fin n, bgmtFun H Ω hId lam k ∈ (scalarKerSubspace H Ω lam : Submodule ℂ H) := by
  let Vm : Submodule ℂ H := (scalarKerSubspace H Ω lam : Submodule ℂ H)
  constructor
  · intro hproj k
    let w : H := bgmtFun H Ω hId lam k - (Vm.starProjection (bgmtFun H Ω hId lam k) : H)
    have hw_orth : w ∈ Vmᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have hPw : (Vm.starProjection w : H) = 0 :=
      starProjection_eq_zero_of_mem_orthogonal _ hw_orth
    have hBw : bgmtProjector H Ω hId lam w = 0 := (hproj w).trans hPw
    have hinner_Bw : ⟪bgmtFun H Ω hId lam k, bgmtProjector H Ω hId lam w⟫_ℂ =
        ⟪bgmtFun H Ω hId lam k, w⟫_ℂ := by
      rw [bgmtProjector_apply, inner_sum, Finset.sum_eq_single k]
      · simp [inner_smul_right, inner_bgmtFun_scalarKer_eq_ite hId hlam hdiag k k]
      · intro j _ hjk; simp [inner_smul_right, inner_bgmtFun_scalarKer_eq_ite hId hlam hdiag k j,
          hjk.symm]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    have hPw_w : ⟪(Vm.starProjection (bgmtFun H Ω hId lam k) : H), w⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal Vm _).mp hw_orth _ (Submodule.starProjection_apply_mem Vm _)
    have hw0 : w = 0 := inner_self_eq_zero.mp <| by
      change ⟪bgmtFun H Ω hId lam k - (Vm.starProjection (bgmtFun H Ω hId lam k) : H), w⟫_ℂ = 0
      rw [inner_sub_left, ← hinner_Bw, hBw, inner_zero_right, hPw_w, sub_zero]
    rw [sub_eq_zero.mp hw0]
    exact Submodule.starProjection_apply_mem Vm _
  · intro hmem G
    have hle : Submodule.span ℂ (Set.range fun k : Fin n ↦ bgmtFun H Ω hId lam k) ≤ Vm :=
      Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ hmem k
    have hfinV : FiniteDimensional ℂ Vm := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    obtain ⟨hli_xi, hli_bgmt⟩ :=
      linearIndependent_bior _ _ (inner_bgmtFun_scalarKer_eq_ite hId hlam hdiag)
    have hspan_eq : Submodule.span ℂ (Set.range fun k : Fin n ↦ bgmtFun H Ω hId lam k) = Vm := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [finrank_span_eq_card hli_bgmt]
      exact (finrank_span_eq_card hli_xi).symm
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (bgmtProjector_mem_span hId lam G) ?_
    intro w hw
    change w ∈ Vm at hw
    rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hdiff : ⟪bgmtFun H Ω hId lam k, G - bgmtProjector H Ω hId lam G⟫_ℂ = 0 := by
      rw [inner_sub_right, bgmtProjector_apply, inner_sum, Finset.sum_eq_single k]
      · simp [inner_smul_right, inner_bgmtFun_scalarKer_eq_ite hId hlam hdiag k k]
      · intro j _ hjk; simp [inner_smul_right, inner_bgmtFun_scalarKer_eq_ite hId hlam hdiag k j,
          hjk.symm]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    rw [inner_smul_right, inner_eq_zero_symm.mp hdiff, mul_zero]

end AbstractBgmt

section DiskHardyCounterexample

/-- `DiskHardy` is `\mathcal{M}_{\mathrm{id}}`-invariant via `TauCeti.hardyShift`. -/
theorem diskHardy_idMultiplierClosed :
    IdMultiplierClosed DiskHardy (Metric.ball (0 : ℂ) 1) := fun F ↦
  ⟨⟨TauCeti.hardyShift F.val⟩, fun z ↦
    TauCeti.diskFunction_hardyShift F.val (mem_ball_zero_iff.mp z.2)⟩

private lemma diskHardy_idMultiplier_apply (hId : IdMultiplierClosed DiskHardy (Metric.ball 0 1))
    (F : DiskHardy) : gmtIdMultiplier hId F = ⟨TauCeti.hardyShift F.val⟩ :=
  RKHS.ext fun z ↦ by
    rw [gmtIdMultiplier_apply]
    exact (TauCeti.diskFunction_hardyShift F.val (mem_ball_zero_iff.mp z.2)).symm

private lemma diskHardy_scalarKer_zero :
    RKHS.scalarKer DiskHardy ⟨(0 : ℂ), by simp⟩ = ⟨TauCeti.hardyBasis 0⟩ := by
  rw [scalarKer_diskHardy_eq]
  apply DiskHardy.ext
  apply TauCeti.hardyBasis.repr.injective
  apply lp.ext
  funext n
  change TauCeti.hardyBasis.repr (TauCeti.HardySpace.reproducingKernel ⟨0, by simp⟩) n =
    TauCeti.hardyBasis.repr (TauCeti.hardyBasis 0) n
  rw [TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self, lp.single_apply]
  cases n <;> simp

/-- Explicit counterexample refuting the unconditional BGMT orthogonal-projection Corollary in
`gmt_systems.tex:303-312`: in `DiskHardy` with `n = 2`, nodes `lam = ![0, 1/2]`, and
`G(z) = z^2 - z/2`, `bgmtProjector G ≠ P_{V_2^λ}[G]` and `\psi_0 \notin V_2^λ`. -/
theorem diskHardy_bgmtProjector_ne_starProjection :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
    let lam : Fin 2 → ↥Ω :=
      ![⟨(0 : ℂ), by simp [Ω]⟩, ⟨(1 / 2 : ℂ), by dsimp [Ω]; rw [mem_ball_zero_iff]; norm_num⟩]
    let hId := diskHardy_idMultiplierClosed
    let V := scalarKerSubspace DiskHardy Ω lam
    let G : DiskHardy := ⟨TauCeti.hardyBasis 2 - (1 / 2 : ℂ) • TauCeti.hardyBasis 1⟩
    bgmtProjector DiskHardy Ω hId lam G ≠
        ((V : Submodule ℂ DiskHardy).starProjection G : DiskHardy) ∧
      bgmtFun DiskHardy Ω hId lam 0 ∉ (V : Submodule ℂ DiskHardy) := by
  intro Ω lam hId V G
  have hlam_inj : Function.Injective lam := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hdiag : ∀ k : Fin 2, RKHS.scalarKer DiskHardy (lam k) (lam k) ≠ 0 := fun k ↦ by
    rw [scalarKer_diskHardy_apply]
    fin_cases k
    · simp [lam]
    · simp [lam]; norm_num
  have hG_orth : G ∈ (V : Submodule ℂ DiskHardy)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [scalarKerSubspace_coe, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [sum_inner]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_left, RKHS.inner_scalarKer_left, DiskHardy.coe_apply]
    have hGeval : G.eval (lam k).1 = 0 := by
      change (TauCeti.hardyBasis 2 - (1 / 2 : ℂ) • TauCeti.hardyBasis 1).diskFunction (lam k).1 = 0
      rw [sub_eq_add_neg, ← neg_one_smul ℂ ((1 / 2 : ℂ) • TauCeti.hardyBasis 1),
        TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp (lam k).2),
        TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_smul,
        TauCeti.HardySpace.diskFunction_hardyBasis, TauCeti.HardySpace.diskFunction_hardyBasis]
      fin_cases k
      · simp [lam]
      · simp [lam]; norm_num
    rw [hGeval, mul_zero]
  have hPG_zero : ((V : Submodule ℂ DiskHardy).starProjection G : DiskHardy) = 0 :=
    starProjection_eq_zero_of_mem_orthogonal _ hG_orth
  have hL0 : lagrangePoly lam 0 = C (-2 : ℂ) * (X - C (1 / 2 : ℂ)) := by
    classical
    rw [lagrangePoly, Lagrange.basis,
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} from by decide,
      Finset.prod_singleton, Lagrange.basisDivisor]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub]; norm_num
  have hpsi0 : bgmtFun DiskHardy Ω hId lam 0 =
      ⟨TauCeti.hardyBasis 0 - (2 : ℂ) • TauCeti.hardyBasis 1⟩ := by
    have hlam0 : lam 0 = ⟨(0 : ℂ), by simp [Ω]⟩ := rfl
    have hker00 : RKHS.scalarKer DiskHardy (lam 0) (lam 0) = 1 := by
      rw [scalarKer_diskHardy_apply]
      have h0 : (lam 0).1 = 0 := rfl
      simp [h0]
    rw [bgmtFun_def, hL0, hker00, inv_one, one_smul, hlam0, diskHardy_scalarKer_zero,
      gmtPolyMultiplier, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    change (-2 : ℂ) •
      (gmtIdMultiplier hId ⟨TauCeti.hardyBasis 0⟩ - (1 / 2 : ℂ) • ⟨TauCeti.hardyBasis 0⟩) = _
    rw [diskHardy_idMultiplier_apply hId, TauCeti.hardyShift_hardyBasis]
    apply DiskHardy.ext
    change (-2 : ℂ) • (TauCeti.hardyBasis 1 - (1 / 2 : ℂ) • TauCeti.hardyBasis 0) = _
    rw [smul_sub, smul_smul]; norm_num; abel
  have hinn0 : ⟪bgmtFun DiskHardy Ω hId lam 0, G⟫_ℂ = 1 := by
    rw [hpsi0]
    change ⟪TauCeti.hardyBasis 0 - (2 : ℂ) • TauCeti.hardyBasis 1,
      TauCeti.hardyBasis 2 - (1 / 2 : ℂ) • TauCeti.hardyBasis 1⟫_ℂ = 1
    have horth := orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      horth 0 2, horth 0 1, horth 1 2, horth 1 1, map_ofNat]
    norm_num
  have hli : LinearIndependent ℂ (fun k : Fin 2 ↦ RKHS.scalarKer DiskHardy (lam k)) := by
    rw [show (fun k : Fin 2 ↦ RKHS.scalarKer DiskHardy (lam k)) = fun k ↦ szegoKer (lam k) from
      funext fun k ↦ scalarKer_diskHardy_eq (lam k)]
    exact szegoKer_linearIndependent hlam_inj
  have hne : bgmtProjector DiskHardy Ω hId lam G ≠
      ((V : Submodule ℂ DiskHardy).starProjection G : DiskHardy) := by
    rw [hPG_zero]
    intro h0
    rw [bgmtProjector_apply, Fin.sum_univ_two, hinn0] at h0
    simpa using Fintype.linearIndependent_iff.mp hli
      ![(1 : ℂ), ⟪bgmtFun DiskHardy Ω hId lam 1, G⟫_ℂ] (by simpa [Fin.sum_univ_two] using h0) 0
  refine ⟨hne, fun hmem ↦ ?_⟩
  have hpsi1_mem : bgmtFun DiskHardy Ω hId lam 1 ∈ (V : Submodule ℂ DiskHardy) := by
    have hL1 : lagrangePoly lam 1 = C (2 : ℂ) * X := by
      classical
      rw [lagrangePoly, Lagrange.basis,
        show (Finset.univ : Finset (Fin 2)).erase 1 = {0} from by decide,
        Finset.prod_singleton, Lagrange.basisDivisor]
      simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]; norm_num
    have hker11 : RKHS.scalarKer DiskHardy (lam 1) (lam 1) = (4 / 3 : ℂ) := by
      rw [scalarKer_diskHardy_apply]
      have h1 : (lam 1).1 = 1 / 2 := rfl
      rw [h1]; norm_num
    have hpsi1 : bgmtFun DiskHardy Ω hId lam 1 =
        (3 / 2 : ℂ) • gmtIdMultiplier hId (RKHS.scalarKer DiskHardy (lam 1)) := by
      rw [bgmtFun_def, hL1, hker11, gmtPolyMultiplier, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
      change (4 / 3 : ℂ)⁻¹ •
        ((2 : ℂ) • gmtIdMultiplier hId (RKHS.scalarKer DiskHardy (lam 1))) = _
      rw [smul_smul]; norm_num
    have hid_xi1 : gmtIdMultiplier hId (RKHS.scalarKer DiskHardy (lam 1)) =
        (2 : ℂ) • RKHS.scalarKer DiskHardy (lam 1) -
          (2 : ℂ) • RKHS.scalarKer DiskHardy (lam 0) := by
      refine RKHS.ext fun z ↦ ?_
      have h1 : RKHS.scalarKer DiskHardy (lam 1) z = (1 - (1 / 2 : ℂ) * z.1)⁻¹ := by
        rw [scalarKer_diskHardy_apply]
        have hl1 : (lam 1).1 = 1 / 2 := rfl
        rw [hl1]; norm_num
      have h0 : RKHS.scalarKer DiskHardy (lam 0) z = 1 := by
        rw [scalarKer_diskHardy_apply]
        have hl0 : (lam 0).1 = 0 := rfl
        rw [hl0]; simp
      have hz1 : (1 - (1 / 2 : ℂ) * z.1) ≠ 0 := fun hz ↦ by
        have hzn : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
        have hn1 : ‖(1 / 2 : ℂ) * z.1‖ = 1 := by rw [(sub_eq_zero.mp hz).symm, norm_one]
        rw [norm_mul, norm_div, norm_one, norm_ofNat] at hn1
        linarith
      have hz2 : (2 : ℂ) - z.1 ≠ 0 := fun h ↦ by
        have hfac : 1 - (1 / 2 : ℂ) * z.1 = (1 / 2 : ℂ) * (2 - z.1) := by ring
        rw [h, mul_zero] at hfac
        exact hz1 hfac
      rw [gmtIdMultiplier_apply, RKHS.coe_sub, RKHS.coe_smul, RKHS.coe_smul, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1, h0]
      field_simp [hz1, hz2]; ring
    rw [hpsi1, hid_xi1]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)))
  exact hne (((bgmtProjector_eq_starProjection_iff hId hlam_inj hdiag).mpr fun k ↦ by
    fin_cases k <;> [exact hmem; exact hpsi1_mem]) G)

end DiskHardyCounterexample

end BiorthogonalGmt

end Papers.arxiv_2610_28224
