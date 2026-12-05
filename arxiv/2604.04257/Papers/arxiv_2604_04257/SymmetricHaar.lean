module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Bernoulli cylinder frame
   operators: filtration, Haar structure, and self-similarity", arXiv:2604.04257,
   https://arxiv.org/abs/2604.04257. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2604_04257.CylinderFrame
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Symmetric Case, Haar Structure, and Schatten Threshold (`arxiv-2604.04257`)

Complete formalization of Section 3 of `arXiv:2604.04257` for the symmetric Bernoulli Cantor
measure $\mu = \mu_{1/2}$ on `CantorL2 (1 / 2)` under standard Lean axioms: finite-level Haar
diagonalization and filtration expansion of $K_m$, martingale difference projections $d_n$ and
subspaces $\mathcal{D}_n$, Hilbert direct sum decomposition and spectral multiplicities of $K_m$,
norm convergence and spectrum of $K_\infty$, and the Schatten threshold $r > 1$.

## Main declarations

* `Papers.arxiv_2604_04257.symmHaarVec`, `Papers.arxiv_2604_04257.symmHaarUnit`,
  `Papers.arxiv_2604_04257.symmHaarFamily`,
  `Papers.arxiv_2604_04257.symmHaarOrthonormalBasis`,
  `Papers.arxiv_2604_04257.symmHaarHilbertBasis`: symmetric Haar vectors $h_w$ and bases.
* `Papers.arxiv_2604_04257.cantorFrameOp_half_rootVector`,
  `Papers.arxiv_2604_04257.cantorFrameOp_half_symmHaarVec`,
  `Papers.arxiv_2604_04257.cantorFrameOp_half_eq_sum_condExp`: Haar diagonalization and
  $K_m = \sum_{n=0}^m 2^{-n} E_n$.
* `Papers.arxiv_2604_04257.symmMartingaleDiffProj`, `Papers.arxiv_2604_04257.symmEigenvalue`,
  `Papers.arxiv_2604_04257.symmMartingaleSubspace`,
  `Papers.arxiv_2604_04257.cantorFrameOp_half_eq_martingaleDiff`: martingale differences $d_n$,
  subspaces $\mathcal{D}_n$, eigenvalues $\lambda_{n,m}$, and $K_m$ expansion.
* `Papers.arxiv_2604_04257.isHilbertSum_symmMartingaleSubspace`,
  `Papers.arxiv_2604_04257.finrank_symmMartingaleSubspace_of_pos`,
  `Papers.arxiv_2604_04257.spectrum_cantorFrameOp_half_diff_zero`: orthogonal decomposition
  $L^2(\mu) = \bigoplus_{n=0}^\infty \mathcal{D}_n$, dimensions, and nonzero spectrum of $K_m$.
* `Papers.arxiv_2604_04257.symmLimitOp`, `Papers.arxiv_2604_04257.tendsto_cantorFrameOp_half`,
  `Papers.arxiv_2604_04257.symmLimitOp_eq_martingaleDiff`,
  `Papers.arxiv_2604_04257.spectrum_symmLimitOp`, `Papers.arxiv_2604_04257.norm_symmLimitOp`:
  limit operator $K_\infty$, martingale difference expansion, spectrum, and $\|K_\infty\| = 2$.
* `Papers.arxiv_2604_04257.symmLimitOp_mem_schatten_iff`,
  `Papers.arxiv_2604_04257.symmLimitOp_mem_hilbertSchmidt`,
  `Papers.arxiv_2604_04257.symmLimitOp_notMem_traceClass`: Schatten threshold $r > 1$.

## Source correspondence

* Source: `cantor.tex` (`arXiv:2604.04257`), Section 3:
  Proposition 3.1 (`\ref{prop:3-1}`, `\eqref{eq:3-1}`--`\eqref{eq:3-3}`), Proposition 3.4
  (`\ref{prop:3-4}`, `\eqref{eq:3-4}`--`\eqref{eq:3-5}`), Corollary 3.5 (`\ref{cor:3-5}`),
  Corollary 3.6 (`\ref{cor:3-6}`, `\eqref{eq:3-6}`--`\eqref{eq:3-7}`), and Corollary 3.7
  (`\ref{cor:3-7}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_04257

section SymmetricHaarBasis

/-- Finite binary words of length strictly less than `m` (symmetric Haar index support). -/
def symmWordsLt (m : ℕ) : Finset (List Bool) := (Finset.range m).biUnion cantorWordsOfLen

lemma symmWordsLt_def (m : ℕ) :
    symmWordsLt m = (Finset.range m).biUnion cantorWordsOfLen := by rfl

@[simp] theorem mem_symmWordsLt {m : ℕ} {w : List Bool} :
    w ∈ symmWordsLt m ↔ w.length < m := by simp [symmWordsLt_def]

@[simp] lemma symmWordsLt_zero : symmWordsLt 0 = ∅ := by ext w; simp

lemma symmWordsLt_succ (m : ℕ) : symmWordsLt (m + 1) = cantorWordsUpTo m := by ext w; simp

/-- There are `2 ^ m - 1` binary words of length strictly less than `m`. -/
theorem card_symmWordsLt (m : ℕ) : (symmWordsLt m).card = 2 ^ m - 1 := by
  cases m with | zero => simp | succ k => rw [symmWordsLt_succ, card_cantorWordsUpTo]

/-- Finite-level Haar index (`none` for `φ = 1_C`, `some w` for `h_w` with `|w| < m`). -/
abbrev SymmHaarIdx (m : ℕ) : Type := Option (symmWordsLt m)

/-- Symmetric Haar sibling difference vector `h_w = 1_{C_{w0}} - 1_{C_{w2}}`. -/
noncomputable def symmHaarVec (w : List Bool) : CantorL2 (1 / 2) :=
  cantorIndicator (1 / 2) (w ++ [false]) - cantorIndicator (1 / 2) (w ++ [true])

lemma symmHaarVec_def (w : List Bool) :
    symmHaarVec w =
      cantorIndicator (1 / 2) (w ++ [false]) - cantorIndicator (1 / 2) (w ++ [true]) := by rfl

/-- Normalized unit Haar vector `2^{|w|/2} h_w` in `CantorL2 (1 / 2)`. -/
noncomputable def symmHaarUnit (w : List Bool) : CantorL2 (1 / 2) :=
  (((Real.sqrt 2 : ℝ) ^ w.length : ℝ) : ℂ) • symmHaarVec w

lemma symmHaarUnit_def (w : List Bool) :
    symmHaarUnit w = (((Real.sqrt 2 : ℝ) ^ w.length : ℝ) : ℂ) • symmHaarVec w := by rfl

private lemma rootVector_half_ne_zero : rootVector (1 / 2) ≠ 0 := by
  intro h0; have hn := norm_rootVector (1 / 2); rw [h0, norm_zero] at hn; norm_num at hn

private lemma prefix_append_singleton_iff {u w : List Bool} {b : Bool} :
    u <+: w ++ [b] ↔ u <+: w ∨ u = w ++ [b] := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_,
    fun h ↦ h.elim (·.trans (List.prefix_append w [b])) (· ▸ List.prefix_refl _)⟩
  by_cases htnil : t = []
  · subst htnil; rw [List.append_nil] at ht; exact Or.inr ht
  · refine Or.inl ⟨t.dropLast, ?_⟩
    have hcat : (u ++ t.dropLast) ++ [t.getLast htnil] = w ++ [b] := by
      rw [List.append_assoc, List.dropLast_append_getLast htnil, ht]
    simpa only [List.dropLast_concat] using congrArg List.dropLast hcat

private lemma not_prefix_sibling_of_prefix {u w : List Bool} {b₁ b₂ : Bool} (hb : b₁ ≠ b₂)
    (h : w ++ [b₁] <+: u) : ¬ w ++ [b₂] <+: u ∧ ¬ u <+: w ++ [b₂] := by
  refine ⟨fun ⟨t₂, heq⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · rcases h with ⟨t₁, rfl⟩; rw [List.append_assoc, List.append_assoc] at heq
    have htail := List.append_cancel_left heq
    simp only [List.singleton_append, List.cons.injEq] at htail
    exact hb htail.1.symm
  · have hlast := List.append_cancel_left ((h.trans h2).eq_of_length (by simp))
    simp only [List.cons.injEq, and_true] at hlast
    exact hb hlast

/-- Exact inner product between any cylinder indicator `1_{C_u}` and a Haar vector `h_w`. -/
theorem inner_cantorIndicator_half_symmHaarVec (u w : List Bool) :
    ⟪cantorIndicator (1 / 2) u, symmHaarVec w⟫_ℂ =
      if w ++ [false] <+: u then (2 : ℂ)⁻¹ ^ u.length
      else if w ++ [true] <+: u then -((2 : ℂ)⁻¹ ^ u.length) else 0 := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [symmHaarVec_def, inner_sub_right]
  split_ifs with hf ht
  · obtain ⟨hnt, hnu⟩ := not_prefix_sibling_of_prefix Bool.false_ne_true hf
    rw [inner_cantorIndicator_of_prefix_symm hp0 hp1 hf,
      inner_cantorIndicator_of_incomparable (1 / 2) hnu hnt, cantorWordWeight_half]
    push_cast; ring
  · obtain ⟨hnf, hnu⟩ := not_prefix_sibling_of_prefix Bool.false_ne_true.symm ht
    rw [inner_cantorIndicator_of_incomparable (1 / 2) hnu hnf,
      inner_cantorIndicator_of_prefix_symm hp0 hp1 ht, cantorWordWeight_half]
    push_cast; ring
  · by_cases huw : u <+: w
    · rw [inner_cantorIndicator_of_prefix hp0 hp1 (huw.trans (List.prefix_append w [false])),
        inner_cantorIndicator_of_prefix hp0 hp1 (huw.trans (List.prefix_append w [true])),
        cantorWordWeight_half, cantorWordWeight_half]; simp
    · have hnf' : ¬ u <+: w ++ [false] := fun h ↦
        (prefix_append_singleton_iff.mp h).elim huw fun heq ↦ hf (heq ▸ List.prefix_refl _)
      have hnt' : ¬ u <+: w ++ [true] := fun h ↦
        (prefix_append_singleton_iff.mp h).elim huw fun heq ↦ ht (heq ▸ List.prefix_refl _)
      rw [inner_cantorIndicator_of_incomparable (1 / 2) hnf' hf,
        inner_cantorIndicator_of_incomparable (1 / 2) hnt' ht, sub_zero]

/-- Squared norm `‖h_w‖² = 2^{-|w|}` of a symmetric Haar vector. -/
theorem norm_symmHaarVec_sq (w : List Bool) : ‖symmHaarVec w‖ ^ 2 = (2 : ℝ)⁻¹ ^ w.length := by
  have hinner : ⟪symmHaarVec w, symmHaarVec w⟫_ℂ = (((2 : ℝ)⁻¹ ^ w.length : ℝ) : ℂ) := by
    nth_rw 1 [symmHaarVec_def]
    rw [inner_sub_left, inner_cantorIndicator_half_symmHaarVec,
      inner_cantorIndicator_half_symmHaarVec]
    have hnf := (not_prefix_sibling_of_prefix Bool.false_ne_true.symm
      (List.prefix_refl (w ++ [true]))).1
    simp only [List.prefix_refl, hnf, ↓reduceIte, List.length_append, List.length_singleton,
      pow_succ]
    push_cast; ring
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
  exact RCLike.ofReal_re _

/-- Norm `‖h_w‖ = (√2)^{-|w|}` of a symmetric Haar vector. -/
theorem norm_symmHaarVec (w : List Bool) : ‖symmHaarVec w‖ = (Real.sqrt 2)⁻¹ ^ w.length := by
  have hsq : ((Real.sqrt 2)⁻¹ ^ w.length) ^ 2 = (2 : ℝ)⁻¹ ^ w.length := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [norm_symmHaarVec_sq w, norm_nonneg (symmHaarVec w),
    (by positivity : 0 ≤ (Real.sqrt 2)⁻¹ ^ w.length)]

/-- Every symmetric Haar vector is nonzero in `CantorL2 (1 / 2)`. -/
theorem symmHaarVec_ne_zero (w : List Bool) : symmHaarVec w ≠ 0 := fun h0 ↦ by
  have hsq := norm_symmHaarVec_sq w; rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  exact (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ w.length).ne hsq

/-- Every normalized Haar vector `symmHaarUnit w` has unit norm. -/
@[simp] theorem norm_symmHaarUnit (w : List Bool) : ‖symmHaarUnit w‖ = 1 := by
  rw [symmHaarUnit_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt 2) ^ w.length), norm_symmHaarVec,
    ← mul_pow, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_pow]

/-- Every symmetric Haar vector `h_w` is orthogonal to the root vector `φ = 1_C`. -/
@[simp] theorem inner_rootVector_symmHaarVec (w : List Bool) :
    ⟪rootVector (1 / 2), symmHaarVec w⟫_ℂ = 0 := by
  rw [rootVector_def, inner_cantorIndicator_half_symmHaarVec]; simp

/-- Symmetry form `⟪h_w, φ⟫ = 0` of root-Haar orthogonality. -/
@[simp] theorem inner_symmHaarVec_rootVector (w : List Bool) :
    ⟪symmHaarVec w, rootVector (1 / 2)⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp (inner_rootVector_symmHaarVec w)

/-- The symmetric Haar vectors `{h_w : w ∈ List Bool}` are pairwise orthogonal. -/
theorem pairwise_orthogonal_symmHaarVec :
    Pairwise fun u v : List Bool ↦ ⟪symmHaarVec u, symmHaarVec v⟫_ℂ = 0 := by
  intro u v huv; nth_rw 1 [symmHaarVec_def]
  rw [inner_sub_left, inner_cantorIndicator_half_symmHaarVec,
    inner_cantorIndicator_half_symmHaarVec]
  have hpref : ∀ b c : Bool, v ++ [c] <+: u ++ [b] ↔ v ++ [c] <+: u := fun b c ↦ by
    rw [prefix_append_singleton_iff]
    refine ⟨fun h ↦ h.elim id fun heq ↦ False.elim (huv ?_), Or.inl⟩
    simpa only [List.dropLast_concat] using (congrArg List.dropLast heq).symm
  simp only [hpref, List.length_append, List.length_singleton, sub_self]

/-- Unnormalized finite-level symmetric Haar family `{φ} ∪ {h_w : |w| < m}`. -/
noncomputable def symmHaarFamily (m : ℕ) : SymmHaarIdx m → CantorL2 (1 / 2)
  | none => rootVector (1 / 2)
  | some w => symmHaarVec w.1

@[simp] lemma symmHaarFamily_none (m : ℕ) : symmHaarFamily m none = rootVector (1 / 2) := by rfl
@[simp] lemma symmHaarFamily_some (m : ℕ) (w : symmWordsLt m) :
    symmHaarFamily m (some w) = symmHaarVec w.1 := by rfl

/-- Every vector in `symmHaarFamily m` is nonzero. -/
theorem symmHaarFamily_ne_zero (m : ℕ) (i : SymmHaarIdx m) : symmHaarFamily m i ≠ 0 := by
  cases i with | none => exact rootVector_half_ne_zero | some w => exact symmHaarVec_ne_zero w.1

/-- The finite-level Haar family `symmHaarFamily m` is pairwise orthogonal. -/
theorem pairwise_orthogonal_symmHaarFamily (m : ℕ) :
    Pairwise fun i j : SymmHaarIdx m ↦ ⟪symmHaarFamily m i, symmHaarFamily m j⟫_ℂ = 0 := by
  intro i j hij; cases i <;> cases j
  · exact False.elim (hij rfl)
  · exact inner_rootVector_symmHaarVec _
  · exact inner_symmHaarVec_rootVector _
  · exact pairwise_orthogonal_symmHaarVec (fun h ↦ hij (congrArg some (Subtype.ext h)))

private lemma cantorIndicator_append_false_eq_half (w : List Bool) :
    cantorIndicator (1 / 2) (w ++ [false]) =
      (2 : ℂ)⁻¹ • (cantorIndicator (1 / 2) w + symmHaarVec w) := by
  rw [cantorIndicator_eq_add_children (1 / 2) w, symmHaarVec_def]; module

private lemma cantorIndicator_append_true_eq_half (w : List Bool) :
    cantorIndicator (1 / 2) (w ++ [true]) =
      (2 : ℂ)⁻¹ • (cantorIndicator (1 / 2) w - symmHaarVec w) := by
  rw [cantorIndicator_eq_add_children (1 / 2) w, symmHaarVec_def]; module

/-- The linear span of `{φ} ∪ {h_w : |w| < m}` equals `cantorFrameSubspace (1 / 2) m`. -/
theorem span_symmHaarFamily_eq (m : ℕ) :
    Submodule.span ℂ (Set.range (symmHaarFamily m)) = cantorFrameSubspace (1 / 2) m := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact rootVector_mem_cantorFrameSubspace (1 / 2) m
    | some w =>
      have hw : w.1.length < m := mem_symmWordsLt.mp w.2
      rw [symmHaarFamily_some, symmHaarVec_def]
      refine Submodule.sub_mem _ ?_ ?_ <;>
        exact cantorIndicator_mem_cantorFrameSubspace (1 / 2) (by simp; omega)
  · rw [cantorFrameSubspace_def, Submodule.span_le]; rintro _ ⟨u, hu, rfl⟩
    have hulen : u.length ≤ m := mem_cantorWordsUpTo.mp (Finset.mem_coe.mp hu)
    induction u using List.reverseRecOn with
    | nil => rw [cantorIndicator_nil]; exact Submodule.subset_span ⟨none, rfl⟩
    | append_singleton w b ih =>
      simp only [List.length_append, List.length_singleton] at hulen
      have hw_mem := ih (Finset.mem_coe.mpr (mem_cantorWordsUpTo.mpr (by omega))) (by omega)
      have hh_mem : symmHaarVec w ∈ Submodule.span ℂ (Set.range (symmHaarFamily m)) :=
        Submodule.subset_span ⟨some ⟨w, mem_symmWordsLt.mpr (by omega)⟩, rfl⟩
      cases b
      · rw [cantorIndicator_append_false_eq_half]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ hw_mem hh_mem)
      · rw [cantorIndicator_append_true_eq_half]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hw_mem hh_mem)

/-- Full orthonormal Haar family on `CantorL2 (1 / 2)` indexed by `Option (List Bool)`. -/
noncomputable def symmHaarUnitFamily : Option (List Bool) → CantorL2 (1 / 2)
  | none => rootVector (1 / 2)
  | some w => symmHaarUnit w

@[simp] lemma symmHaarUnitFamily_none : symmHaarUnitFamily none = rootVector (1 / 2) := by rfl
@[simp] lemma symmHaarUnitFamily_some (w : List Bool) :
    symmHaarUnitFamily (some w) = symmHaarUnit w := by rfl

/-- The full family `symmHaarUnitFamily` is orthonormal in `CantorL2 (1 / 2)`. -/
theorem orthonormal_symmHaarUnitFamily : Orthonormal ℂ symmHaarUnitFamily := by
  refine ⟨fun i ↦ by cases i <;> simp, fun {i j} hij ↦ ?_⟩
  cases i <;> cases j
  · exact False.elim (hij rfl)
  · simp [symmHaarUnit_def, inner_smul_right]
  · simp [symmHaarUnit_def, inner_smul_left]
  · rw [symmHaarUnitFamily_some, symmHaarUnitFamily_some, symmHaarUnit_def, symmHaarUnit_def,
      inner_smul_left, inner_smul_right,
      pairwise_orthogonal_symmHaarVec (fun h ↦ hij (congrArg some h)), mul_zero, mul_zero]

private noncomputable def symmHaarSubspaceVec (m : ℕ) (i : SymmHaarIdx m) :
    cantorFrameSubspace (1 / 2) m :=
  ⟨symmHaarUnitFamily (i.map Subtype.val), by
    rw [← span_symmHaarFamily_eq m]; cases i with
    | none => exact Submodule.subset_span ⟨none, rfl⟩
    | some w =>
      simp only [Option.map_some, symmHaarUnitFamily_some, symmHaarUnit_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some w, rfl⟩)⟩

private lemma orthonormal_symmHaarSubspaceVec (m : ℕ) :
    Orthonormal ℂ (symmHaarSubspaceVec m) := by
  have hinj : Function.Injective (fun i : SymmHaarIdx m ↦ i.map Subtype.val) := fun i j hij ↦ by
    cases i <;> cases j <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hij
    · rfl
    · exact congrArg some (Subtype.ext hij)
  have hon := orthonormal_symmHaarUnitFamily.comp _ hinj
  exact ⟨fun i ↦ hon.1 i, fun {i j} hij ↦ by simpa [symmHaarSubspaceVec] using hon.2 hij⟩

private lemma span_symmHaarSubspaceVec (m : ℕ) :
    ⊤ ≤ Submodule.span ℂ (Set.range (symmHaarSubspaceVec m)) := by
  rintro ⟨x, hx⟩ -; rw [← span_symmHaarFamily_eq m] at hx
  have hmem : ∀ y ∈ Submodule.span ℂ (Set.range (symmHaarFamily m)),
      ∃ z ∈ Submodule.span ℂ (Set.range (symmHaarSubspaceVec m)), (z : CantorL2 (1 / 2)) = y := by
    intro y hy
    refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, rfl⟩
      (fun _ _ _ _ ⟨zu, hzu, hu⟩ ⟨zv, hzv, hv⟩ ↦
        ⟨zu + zv, Submodule.add_mem _ hzu hzv, by simp [hu, hv]⟩)
      (fun a _ _ ⟨zu, hzu, hu⟩ ↦ ⟨a • zu, Submodule.smul_mem _ a hzu, by simp [hu]⟩) hy
    rintro _ ⟨i, rfl⟩; cases i with
    | none => exact ⟨symmHaarSubspaceVec m none, Submodule.subset_span ⟨none, rfl⟩, rfl⟩
    | some w =>
      let c : ℂ := (((Real.sqrt 2 : ℝ) ^ w.1.length : ℝ) : ℂ)⁻¹
      refine ⟨c • symmHaarSubspaceVec m (some w),
        Submodule.smul_mem _ c (Submodule.subset_span ⟨some w, rfl⟩), ?_⟩
      simp [c, symmHaarSubspaceVec, symmHaarUnit_def, smul_smul]
  obtain ⟨z, hz, heq⟩ := hmem x hx
  have hzx : z = ⟨x, by rwa [← span_symmHaarFamily_eq m]⟩ := Subtype.ext heq
  simpa [hzx] using hz

/-- Finite-level orthonormal Haar basis of `cantorFrameSubspace (1 / 2) m`. -/
noncomputable def symmHaarOrthonormalBasis (m : ℕ) :
    OrthonormalBasis (SymmHaarIdx m) ℂ (cantorFrameSubspace (1 / 2) m) :=
  OrthonormalBasis.mk (orthonormal_symmHaarSubspaceVec m) (span_symmHaarSubspaceVec m)

@[simp] theorem coe_symmHaarOrthonormalBasis_none (m : ℕ) :
    (symmHaarOrthonormalBasis m none : CantorL2 (1 / 2)) = rootVector (1 / 2) := by
  rw [symmHaarOrthonormalBasis, OrthonormalBasis.coe_mk]; rfl
@[simp] theorem coe_symmHaarOrthonormalBasis_some (m : ℕ) (w : symmWordsLt m) :
    (symmHaarOrthonormalBasis m (some w) : CantorL2 (1 / 2)) = symmHaarUnit w.1 := by
  rw [symmHaarOrthonormalBasis, OrthonormalBasis.coe_mk]; rfl

/-- Full orthonormal Haar `HilbertBasis` of `CantorL2 (1 / 2)` indexed by `Option (List Bool)`. -/
noncomputable def symmHaarHilbertBasis :
    HilbertBasis (Option (List Bool)) ℂ (CantorL2 (1 / 2)) :=
  HilbertBasis.mk orthonormal_symmHaarUnitFamily <| by
    have hle : Submodule.span ℂ (Set.range (cantorIndicator (1 / 2))) ≤
        Submodule.span ℂ (Set.range symmHaarUnitFamily) := by
      rw [Submodule.span_le]; rintro _ ⟨w, rfl⟩
      have hw : cantorIndicator (1 / 2) w ∈
          Submodule.span ℂ (Set.range (symmHaarFamily w.length)) := by
        rw [span_symmHaarFamily_eq]; exact cantorIndicator_mem_cantorFrameSubspace (1 / 2) le_rfl
      refine (Submodule.span_le.mpr ?_) hw; rintro _ ⟨i, rfl⟩; cases i with
      | none => exact Submodule.subset_span ⟨none, rfl⟩
      | some u =>
        have hne : (((Real.sqrt 2 : ℝ) ^ u.1.length : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast pow_ne_zero u.1.length (Real.sqrt_ne_zero'.mpr (by norm_num))
        rw [symmHaarFamily_some, show symmHaarVec u.1 =
            (((Real.sqrt 2 : ℝ) ^ u.1.length : ℝ) : ℂ)⁻¹ • symmHaarUnit u.1 by
          rw [symmHaarUnit_def, inv_smul_smul₀ hne]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some u.1, rfl⟩)
    rw [← dense_span_cantorIndicators (1 / 2)]; exact Submodule.topologicalClosure_mono hle

@[simp] theorem symmHaarHilbertBasis_none : symmHaarHilbertBasis none = rootVector (1 / 2) := by
  rw [symmHaarHilbertBasis, HilbertBasis.coe_mk, symmHaarUnitFamily_none]
@[simp] theorem symmHaarHilbertBasis_some (w : List Bool) :
    symmHaarHilbertBasis (some w) = symmHaarUnit w := by
  rw [symmHaarHilbertBasis, HilbertBasis.coe_mk, symmHaarUnitFamily_some]

end SymmetricHaarBasis

section FiniteLevelDiagonalization

private lemma sum_inv_two_pow_range (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), ((2 : ℂ)⁻¹ ^ r) = 2 - (2 : ℂ)⁻¹ ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma sum_inv_two_pow_Icc {j m : ℕ} (hjm : j ≤ m) :
    ∑ r ∈ Finset.Icc j m, ((2 : ℂ)⁻¹ ^ r) =
      (2 : ℂ)⁻¹ ^ j * (2 - (2 : ℂ)⁻¹ ^ (m - j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjm
  have hbij : ∑ r ∈ Finset.Icc j (j + k), ((2 : ℂ)⁻¹ ^ r) =
      ∑ i ∈ Finset.range (k + 1), ((2 : ℂ)⁻¹ ^ (j + i)) :=
    Finset.sum_bij (fun r _ ↦ r - j)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
      (fun r₁ hr₁ r₂ hr₂ _ ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun i hi ↦ ⟨j + i, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩,
        by omega⟩)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [Nat.add_sub_of_le hr.1])
  rw [hbij]; simp_rw [pow_add, ← Finset.mul_sum, sum_inv_two_pow_range, Nat.add_sub_cancel_left]

private lemma sum_filter_gt_inv_two_pow {ℓ m : ℕ} (h : ℓ < m) :
    ∑ r ∈ (Finset.range (m + 1)).filter (fun r ↦ ℓ < r), ((2 : ℂ)⁻¹ ^ r) =
      (2 : ℂ)⁻¹ ^ ℓ * (1 - (2 : ℂ)⁻¹ ^ (m - ℓ)) := by
  rw [show (Finset.range (m + 1)).filter (fun r ↦ ℓ < r) = Finset.Icc (ℓ + 1) m by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega,
    sum_inv_two_pow_Icc (by omega), pow_succ, show m - ℓ = (m - (ℓ + 1)) + 1 by omega, pow_succ]
  ring

/-- Action of `E_n` on `h_w`: `E_n h_w = 0` for `n ≤ |w|` and `E_n h_w = h_w` for `|w| < n`. -/
theorem cantorCondExp_half_symmHaarVec (n : ℕ) (w : List Bool) :
    cantorCondExp (1 / 2) n (symmHaarVec w) = if n ≤ w.length then 0 else symmHaarVec w := by
  split_ifs with hle
  · rw [cantorCondExp_eq_sum (by norm_num) (by norm_num) n]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hulen := mem_cantorWordsOfLen.mp hu
    have hnb : ∀ b, ¬ w ++ [b] <+: u := fun b h ↦ by
      have hl := h.length_le; simp only [List.length_append, List.length_singleton] at hl; omega
    simp [inner_cantorIndicator_half_symmHaarVec, hnb false, hnb true]
  · rw [symmHaarVec_def, map_sub,
      cantorCondExp_cantorIndicator_of_len_le (1 / 2) (by simp; omega),
      cantorCondExp_cantorIndicator_of_len_le (1 / 2) (by simp; omega)]

/-- Action of `K_m` on `φ`: `K_m φ = (2 - 2^{-m}) φ`. -/
theorem cantorFrameOp_half_rootVector (m : ℕ) :
    cantorFrameOp (1 / 2) m (rootVector (1 / 2)) =
      ((2 - (2 : ℂ)⁻¹ ^ m) : ℂ) • rootVector (1 / 2) := by
  rw [cantorFrameOp_apply, sum_cantorWordsUpTo_eq_sum_range]
  have hlevel : ∀ r ∈ Finset.range (m + 1),
      ∑ u ∈ cantorWordsOfLen r,
        ⟪cantorIndicator (1 / 2) u, rootVector (1 / 2)⟫_ℂ • cantorIndicator (1 / 2) u =
        ((2 : ℂ)⁻¹ ^ r) • rootVector (1 / 2) := fun r _ ↦ by
    have hterm : ∀ u ∈ cantorWordsOfLen r,
        ⟪cantorIndicator (1 / 2) u, rootVector (1 / 2)⟫_ℂ • cantorIndicator (1 / 2) u =
          ((2 : ℂ)⁻¹ ^ r) • cantorIndicator (1 / 2) u := fun u hu ↦ by
      rw [rootVector_def, inner_cantorIndicator_of_prefix_symm (by norm_num) (by norm_num)
        List.nil_prefix, cantorWordWeight_half, mem_cantorWordsOfLen.mp hu]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
    simpa using congrArg (((2 : ℂ)⁻¹ ^ r) • ·)
      (cantorIndicator_eq_sum_descendants (1 / 2) [] r).symm
  rw [Finset.sum_congr rfl hlevel, ← Finset.sum_smul, sum_inv_two_pow_range]

/-- Action of `K_m` on `h_w` (`|w| < m`): `K_m h_w = 2^{-|w|} (1 - 2^{-(m - |w|)}) h_w`. -/
theorem cantorFrameOp_half_symmHaarVec {m : ℕ} {w : List Bool} (hw : w.length < m) :
    cantorFrameOp (1 / 2) m (symmHaarVec w) =
      (((2 : ℂ)⁻¹ ^ w.length * (1 - (2 : ℂ)⁻¹ ^ (m - w.length))) : ℂ) • symmHaarVec w := by
  rw [cantorFrameOp_apply, sum_cantorWordsUpTo_eq_sum_range]
  have hlevel : ∀ r ∈ Finset.range (m + 1),
      ∑ u ∈ cantorWordsOfLen r,
        ⟪cantorIndicator (1 / 2) u, symmHaarVec w⟫_ℂ • cantorIndicator (1 / 2) u =
        if w.length < r then ((2 : ℂ)⁻¹ ^ r) • symmHaarVec w else 0 := fun r _ ↦ by
    split_ifs with hr
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
      have hb_sum : ∀ b : Bool, ∑ u ∈ (cantorWordsOfLen r).filter (fun u ↦ w ++ [b] <+: u),
          cantorIndicator (1 / 2) u = cantorIndicator (1 / 2) (w ++ [b]) := fun b ↦ by
        rw [show r = (w ++ [b]).length + k by rw [List.length_append]; simpa using hk,
          ← cantorIndicator_eq_sum_len_descendants]
      have hsplit : ∀ u ∈ cantorWordsOfLen r,
          ⟪cantorIndicator (1 / 2) u, symmHaarVec w⟫_ℂ • cantorIndicator (1 / 2) u =
            (if w ++ [false] <+: u then ((2 : ℂ)⁻¹ ^ r) • cantorIndicator (1 / 2) u else 0) -
              (if w ++ [true] <+: u then ((2 : ℂ)⁻¹ ^ r) • cantorIndicator (1 / 2) u else 0) := by
        intro u hu; rw [inner_cantorIndicator_half_symmHaarVec, mem_cantorWordsOfLen.mp hu]
        by_cases h1 : w ++ [false] <+: u
        · simp [h1, (not_prefix_sibling_of_prefix Bool.false_ne_true h1).1]
        · by_cases h2 : w ++ [true] <+: u <;> simp [h1, h2, neg_smul]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, ← Finset.smul_sum, ← Finset.smul_sum, hb_sum false, hb_sum true,
        ← smul_sub, ← symmHaarVec_def]
    · refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hulen := mem_cantorWordsOfLen.mp hu
      have hnb : ∀ b, ¬ w ++ [b] <+: u := fun b h ↦ by
        have hl := h.length_le; simp only [List.length_append, List.length_singleton] at hl; omega
      simp [inner_cantorIndicator_half_symmHaarVec, hnb false, hnb true]
  rw [Finset.sum_congr rfl hlevel, ← Finset.sum_filter, ← Finset.sum_smul,
    sum_filter_gt_inv_two_pow hw]

/-- Filtration expansion `K_m = ∑_{n=0}^m 2^{-n} E_n` of the symmetric frame operator. -/
theorem cantorFrameOp_half_eq_sum_condExp (m : ℕ) :
    cantorFrameOp (1 / 2) m =
      ∑ n ∈ Finset.range (m + 1), ((2 : ℂ)⁻¹ ^ n) • cantorCondExp (1 / 2) n := by
  let R : CantorL2 (1 / 2) →L[ℂ] CantorL2 (1 / 2) :=
    ∑ n ∈ Finset.range (m + 1), ((2 : ℂ)⁻¹ ^ n) • cantorCondExp (1 / 2) n
  change cantorFrameOp (1 / 2) m = R
  have hR_orth : ∀ f ∈ (cantorFrameSubspace (1 / 2) m)ᗮ, R f = 0 := fun f hf ↦ by
    simp only [R, sum_apply, smul_apply]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hf_n := Submodule.orthogonal_le
      (cantorFrameSubspace_mono (1 / 2) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))) hf
    rw [cantorCondExp_eq_starProjection,
      (Submodule.starProjection_apply_eq_zero_iff (cantorFrameSubspace (1 / 2) n)).mpr hf_n,
      smul_zero]
  have hsub : ∀ f ∈ cantorFrameSubspace (1 / 2) m, cantorFrameOp (1 / 2) m f = R f := by
    rw [← span_symmHaarFamily_eq m]; intro f hf
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
      (fun a _ _ hu ↦ by rw [map_smul, map_smul, hu]) hf
    rintro _ ⟨i, rfl⟩; cases i with
    | none =>
      simp only [symmHaarFamily_none, cantorFrameOp_half_rootVector, R, sum_apply, smul_apply,
        cantorCondExp_rootVector, ← Finset.sum_smul, sum_inv_two_pow_range]
    | some w =>
      have hw : w.1.length < m := mem_symmWordsLt.mp w.2
      simp only [symmHaarFamily_some, cantorFrameOp_half_symmHaarVec hw, R, sum_apply, smul_apply,
        cantorCondExp_half_symmHaarVec]
      have hterm : ∀ n : ℕ,
          ((2 : ℂ)⁻¹ ^ n) • (if n ≤ w.1.length then (0 : CantorL2 (1 / 2)) else symmHaarVec w.1) =
            if w.1.length < n then ((2 : ℂ)⁻¹ ^ n) • symmHaarVec w.1 else 0 := fun n ↦ by
        by_cases h : n ≤ w.1.length <;>
          simp [h, show (w.1.length < n) ↔ ¬ n ≤ w.1.length by omega]
      simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_smul, sum_filter_gt_inv_two_pow hw]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  let P := cantorCondExp (1 / 2) m
  have hPf_mem : P f ∈ cantorFrameSubspace (1 / 2) m := by
    rw [cantorFrameSubspace_eq_span_len, ← mem_lpMeas_cantorSigmaAlg_iff]
    exact cantorCondExp_mem_lpMeas (1 / 2) m f
  have hrem_orth : f - P f ∈ (cantorFrameSubspace (1 / 2) m)ᗮ := by
    rw [← Submodule.ker_starProjection, ← cantorCondExp_eq_starProjection, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_sub]
    exact sub_eq_zero.mpr
      (ContinuousLinearMap.ext_iff.mp (isIdempotentElem_cantorCondExp (1 / 2) m) f).symm
  rw [show f = P f + (f - P f) by abel, map_add, map_add, hsub (P f) hPf_mem,
    cantorFrameOp_eq_zero_of_mem_orthogonal hrem_orth, hR_orth (f - P f) hrem_orth, add_zero]

end FiniteLevelDiagonalization

section MartingaleDifferences

/-- Martingale difference projections `d_0 = E_0` and `d_{n+1} = E_{n+1} - E_n`. -/
noncomputable def symmMartingaleDiffProj : ℕ → (CantorL2 (1 / 2) →L[ℂ] CantorL2 (1 / 2))
  | 0 => cantorCondExp (1 / 2) 0
  | n + 1 => cantorCondExp (1 / 2) (n + 1) - cantorCondExp (1 / 2) n

@[simp] lemma symmMartingaleDiffProj_zero :
    symmMartingaleDiffProj 0 = cantorCondExp (1 / 2) 0 := by rfl

@[simp] lemma symmMartingaleDiffProj_succ (n : ℕ) :
    symmMartingaleDiffProj (n + 1) =
      cantorCondExp (1 / 2) (n + 1) - cantorCondExp (1 / 2) n := by rfl

theorem symmMartingaleDiffProj_of_pos {n : ℕ} (hn : 1 ≤ n) :
    symmMartingaleDiffProj n = cantorCondExp (1 / 2) n - cantorCondExp (1 / 2) (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 k, symmMartingaleDiffProj_succ, Nat.add_sub_cancel]

/-- Martingale difference subspace `𝒟_n = d_n L²(μ_{1/2})`. -/
noncomputable def symmMartingaleSubspace (n : ℕ) : Submodule ℂ (CantorL2 (1 / 2)) :=
  (symmMartingaleDiffProj n).range

lemma symmMartingaleSubspace_def (n : ℕ) :
    symmMartingaleSubspace n = (symmMartingaleDiffProj n).range := by rfl

/-- Level-`0` conditional expectation `E_0` coincides with `rootProj (1 / 2)`. -/
theorem cantorCondExp_half_zero_eq_rootProj : cantorCondExp (1 / 2) 0 = rootProj (1 / 2) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [cantorCondExp_eq_sum (by norm_num) (by norm_num) 0 f, cantorWordsOfLen_zero,
    Finset.sum_singleton, cantorWordWeight_nil, cantorIndicator_nil, rootProj_apply]; simp

/-- `d_0` coincides with the rank-one projection `P_φ`. -/
theorem symmMartingaleDiffProj_zero_eq_rootProj :
    symmMartingaleDiffProj 0 = rootProj (1 / 2) := cantorCondExp_half_zero_eq_rootProj

/-- `𝒟_0 = E_0 L²(μ) = span {φ}`. -/
theorem symmMartingaleSubspace_zero :
    symmMartingaleSubspace 0 = Submodule.span ℂ {rootVector (1 / 2)} := by
  ext f; rw [symmMartingaleSubspace_def, symmMartingaleDiffProj_zero_eq_rootProj,
    LinearMap.mem_range, Submodule.mem_span_singleton]
  refine ⟨by rintro ⟨g, rfl⟩; exact ⟨⟪rootVector (1 / 2), g⟫_ℂ, by simp⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  subst hc; refine ⟨c • rootVector (1 / 2), ?_⟩
  rw [ContinuousLinearMap.coe_coe, rootProj_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_rootVector]; simp

/-- Each `d_n` is self-adjoint on `CantorL2 (1 / 2)`. -/
theorem isSelfAdjoint_symmMartingaleDiffProj (n : ℕ) :
    IsSelfAdjoint (symmMartingaleDiffProj n) := by
  cases n with
  | zero => exact isSelfAdjoint_cantorCondExp (1 / 2) 0
  | succ k =>
    rw [IsSelfAdjoint, symmMartingaleDiffProj_succ, ContinuousLinearMap.star_eq_adjoint, map_sub,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_cantorCondExp (1 / 2) (k + 1)).star_eq,
      (isSelfAdjoint_cantorCondExp (1 / 2) k).star_eq]

/-- Each `d_n` is idempotent on `CantorL2 (1 / 2)`. -/
theorem isIdempotentElem_symmMartingaleDiffProj (n : ℕ) :
    IsIdempotentElem (symmMartingaleDiffProj n) := by
  cases n with
  | zero => exact isIdempotentElem_cantorCondExp (1 / 2) 0
  | succ k =>
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def, symmMartingaleDiffProj_succ,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp,
      ← ContinuousLinearMap.mul_def, (isIdempotentElem_cantorCondExp (1 / 2) (k + 1)).eq,
      cantorCondExp_comp_of_ge (1 / 2) (Nat.le_succ k),
      cantorCondExp_comp_of_le (1 / 2) (Nat.le_succ k),
      ← ContinuousLinearMap.mul_def, (isIdempotentElem_cantorCondExp (1 / 2) k).eq]; abel

/-- Each `d_n` is an orthogonal star projection on `CantorL2 (1 / 2)`. -/
theorem isStarProjection_symmMartingaleDiffProj (n : ℕ) :
    IsStarProjection (symmMartingaleDiffProj n) :=
  ⟨isIdempotentElem_symmMartingaleDiffProj n, isSelfAdjoint_symmMartingaleDiffProj n⟩

/-- Operator norm bound `‖d_n‖ ≤ 1`. -/
theorem norm_symmMartingaleDiffProj_le_one (n : ℕ) : ‖symmMartingaleDiffProj n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  have hidem : symmMartingaleDiffProj n (symmMartingaleDiffProj n f) =
      symmMartingaleDiffProj n f :=
    ContinuousLinearMap.ext_iff.mp (isIdempotentElem_symmMartingaleDiffProj n) f
  have horth : ⟪symmMartingaleDiffProj n f, f - symmMartingaleDiffProj n f⟫_ℂ = 0 := by
    have hsym := (isSelfAdjoint_symmMartingaleDiffProj n).isSymmetric
      (symmMartingaleDiffProj n f) f
    dsimp only [ContinuousLinearMap.coe_coe] at hsym
    rw [inner_sub_right, ← hsym, hidem, sub_self]
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [show symmMartingaleDiffProj n f + (f - symmMartingaleDiffProj n f) = f by abel] at hn
  nlinarith [mul_self_nonneg ‖f - symmMartingaleDiffProj n f‖,
    norm_nonneg (symmMartingaleDiffProj n f), norm_nonneg f]

private lemma symmMartingaleDiffProj_comp_of_lt {i j : ℕ} (hij : i < j) :
    symmMartingaleDiffProj i ∘L symmMartingaleDiffProj j = 0 := by
  cases j with
  | zero => omega
  | succ k =>
    have hik : i ≤ k := Nat.lt_succ_iff.mp hij
    cases i with
    | zero =>
      rw [symmMartingaleDiffProj_zero, symmMartingaleDiffProj_succ, ContinuousLinearMap.comp_sub,
        cantorCondExp_comp_of_le (1 / 2) (Nat.zero_le (k + 1)),
        cantorCondExp_comp_of_le (1 / 2) (Nat.zero_le k), sub_self]
    | succ r =>
      rw [symmMartingaleDiffProj_succ, symmMartingaleDiffProj_succ, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp,
        cantorCondExp_comp_of_le (1 / 2) (hik.trans (Nat.le_succ k)),
        cantorCondExp_comp_of_le (1 / 2) hik,
        cantorCondExp_comp_of_le (1 / 2) ((Nat.le_succ r).trans (hik.trans (Nat.le_succ k))),
        cantorCondExp_comp_of_le (1 / 2) ((Nat.le_succ r).trans hik), sub_self]

/-- Distinct martingale difference projections are orthogonal: `d_i d_j = 0` for `i ≠ j`. -/
theorem symmMartingaleDiffProj_comp_of_ne {i j : ℕ} (hij : i ≠ j) :
    symmMartingaleDiffProj i ∘L symmMartingaleDiffProj j = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact symmMartingaleDiffProj_comp_of_lt hlt
  · exact False.elim (hij rfl)
  · have h := congrArg ContinuousLinearMap.adjoint (symmMartingaleDiffProj_comp_of_lt hgt)
    rwa [ContinuousLinearMap.adjoint_comp, map_zero, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_symmMartingaleDiffProj i).star_eq,
      (isSelfAdjoint_symmMartingaleDiffProj j).star_eq] at h

private lemma symmMartingaleDiffProj_proj_apply (i j : ℕ) (f : CantorL2 (1 / 2)) :
    symmMartingaleDiffProj i (symmMartingaleDiffProj j f) =
      if i = j then symmMartingaleDiffProj i f else 0 := by
  split_ifs with hij
  · subst hij; exact ContinuousLinearMap.ext_iff.mp (isIdempotentElem_symmMartingaleDiffProj i) f
  · rw [← ContinuousLinearMap.comp_apply, symmMartingaleDiffProj_comp_of_ne hij, zero_apply]

/-- Action of `d_i` on `f ∈ 𝒟_j`: `d_i f = f` if `i = j` and `0` otherwise. -/
theorem symmMartingaleDiffProj_apply_of_mem {i j : ℕ} {f : CantorL2 (1 / 2)}
    (hf : f ∈ symmMartingaleSubspace j) :
    symmMartingaleDiffProj i f = if i = j then f else 0 := by
  rcases hf with ⟨g, rfl⟩; dsimp only [ContinuousLinearMap.coe_coe]
  rw [symmMartingaleDiffProj_proj_apply]; split_ifs with hij <;> subst_vars <;> rfl

/-- Telescoping decomposition `E_n = ∑_{j=0}^n d_j` at `p = 1 / 2`. -/
theorem cantorCondExp_half_eq_sum_martingaleDiff (n : ℕ) :
    cantorCondExp (1 / 2) n = ∑ j ∈ Finset.range (n + 1), symmMartingaleDiffProj j := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih, symmMartingaleDiffProj_succ, add_sub_cancel]

/-- Eigenvalues `λ_{n, m}` of `K_m` on the martingale difference subspaces `𝒟_n`. -/
noncomputable def symmEigenvalue (n m : ℕ) : ℝ :=
  if n = 0 then 2 - (2 : ℝ)⁻¹ ^ m
  else if n ≤ m then (2 : ℝ)⁻¹ ^ (n - 1) * (1 - (2 : ℝ)⁻¹ ^ (m - n + 1)) else 0

lemma symmEigenvalue_def (n m : ℕ) :
    symmEigenvalue n m =
      if n = 0 then 2 - (2 : ℝ)⁻¹ ^ m
      else if n ≤ m then (2 : ℝ)⁻¹ ^ (n - 1) * (1 - (2 : ℝ)⁻¹ ^ (m - n + 1)) else 0 := by rfl

@[simp] lemma symmEigenvalue_zero (m : ℕ) : symmEigenvalue 0 m = 2 - (2 : ℝ)⁻¹ ^ m := by
  simp [symmEigenvalue_def]

lemma symmEigenvalue_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    symmEigenvalue n m = (2 : ℝ)⁻¹ ^ (n - 1) * (1 - (2 : ℝ)⁻¹ ^ (m - n + 1)) := by
  simp [symmEigenvalue_def, show n ≠ 0 by omega, hnm]

lemma symmEigenvalue_of_gt {n m : ℕ} (hmn : m < n) : symmEigenvalue n m = 0 := by
  simp [symmEigenvalue_def, show n ≠ 0 by omega, show ¬ n ≤ m by omega]

private lemma symmEigenvalue_eq_sub {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    symmEigenvalue n m = (2 : ℝ)⁻¹ ^ (n - 1) - (2 : ℝ)⁻¹ ^ m := by
  rw [symmEigenvalue_of_le hn hnm, mul_sub, mul_one, ← pow_add,
    show n - 1 + (m - n + 1) = m by omega]

/-- Compact range-sum form `K_m = ∑_{n=0}^m λ_{n, m} d_n` of the symmetric frame operator. -/
theorem cantorFrameOp_half_eq_sum_martingaleDiff_range (m : ℕ) :
    cantorFrameOp (1 / 2) m =
      ∑ j ∈ Finset.range (m + 1), (symmEigenvalue j m : ℂ) • symmMartingaleDiffProj j := by
  rw [cantorFrameOp_half_eq_sum_condExp]
  simp_rw [cantorCondExp_half_eq_sum_martingaleDiff, Finset.smul_sum]
  have hswap : ∑ n ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      ((2 : ℂ)⁻¹ ^ n) • symmMartingaleDiffProj j =
      ∑ j ∈ Finset.range (m + 1),
        (∑ n ∈ Finset.Icc j m, ((2 : ℂ)⁻¹ ^ n)) • symmMartingaleDiffProj j := by
    trans ∑ n ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ n then ((2 : ℂ)⁻¹ ^ n) • symmMartingaleDiffProj j else 0
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← Finset.sum_filter, show (Finset.range (m + 1)).filter (· ≤ n) =
        Finset.range (n + 1) by
          ext j; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_filter, show (Finset.range (m + 1)).filter (j ≤ ·) = Finset.Icc j m by
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega]
      exact Finset.sum_smul.symm
  rw [hswap]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [sum_inv_two_pow_Icc hjm]; congr 1
  by_cases hj0 : j = 0
  · subst hj0; rw [Nat.sub_zero, symmEigenvalue_zero]; push_cast; ring
  · rw [symmEigenvalue_of_le (Nat.pos_of_ne_zero hj0) hjm]; push_cast
    rw [show (2 : ℂ)⁻¹ ^ j = (2 : ℂ)⁻¹ ^ (j - 1) * (2 : ℂ)⁻¹ by
      rw [← pow_succ, show j - 1 + 1 = j by omega], pow_succ]; ring

/-- Martingale difference formula
`K_m = (2 - 2^{-m}) d_0 + ∑_{n=1}^m 2^{-(n-1)} (1 - 2^{-(m - n + 1)}) d_n`. -/
theorem cantorFrameOp_half_eq_martingaleDiff (m : ℕ) :
    cantorFrameOp (1 / 2) m =
      ((2 - (2 : ℂ)⁻¹ ^ m) : ℂ) • symmMartingaleDiffProj 0 +
        ∑ n ∈ Finset.Icc 1 m,
          (((2 : ℂ)⁻¹ ^ (n - 1) * (1 - (2 : ℂ)⁻¹ ^ (m - n + 1))) : ℂ) •
            symmMartingaleDiffProj n := by
  rw [cantorFrameOp_half_eq_sum_martingaleDiff_range, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), symmEigenvalue_zero]
  congr 1
  · push_cast; rfl
  · rw [show Finset.Ico 1 (m + 1) = Finset.Icc 1 m by ext n; simp]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn; rw [symmEigenvalue_of_le hn.1 hn.2]; push_cast; rfl

/-- Commutation / projection identity `d_n K_m = λ_{n, m} d_n`. -/
theorem symmMartingaleDiffProj_comp_cantorFrameOp_half (n m : ℕ) :
    symmMartingaleDiffProj n ∘L cantorFrameOp (1 / 2) m =
      (symmEigenvalue n m : ℂ) • symmMartingaleDiffProj n := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, cantorFrameOp_half_eq_sum_martingaleDiff_range, sum_apply,
    map_sum, smul_apply]
  simp_rw [smul_apply, map_smul, symmMartingaleDiffProj_proj_apply]
  by_cases hnm : n ≤ m
  · rw [Finset.sum_eq_single n (fun j _ hjn ↦ by simp [hjn.symm])
      (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm))))]; simp
  · rw [symmEigenvalue_of_gt (not_le.mp hnm), Complex.ofReal_zero, zero_smul]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [show n ≠ j by have := Finset.mem_range.mp hj; omega]

/-- On every `𝒟_n`, `K_m` acts as scalar multiplication by `symmEigenvalue n m`. -/
theorem cantorFrameOp_half_apply_of_mem_symmMartingaleSubspace {n m : ℕ}
    {f : CantorL2 (1 / 2)} (hf : f ∈ symmMartingaleSubspace n) :
    cantorFrameOp (1 / 2) m f = (symmEigenvalue n m : ℂ) • f := by
  rw [cantorFrameOp_half_eq_sum_martingaleDiff_range, sum_apply]
  by_cases hnm : n ≤ m
  · rw [Finset.sum_eq_single n (fun j _ hjn ↦ by
        rw [smul_apply, symmMartingaleDiffProj_apply_of_mem hf]
        simp only [hjn, ↓reduceIte, smul_zero])
      (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm)))),
      smul_apply, symmMartingaleDiffProj_apply_of_mem hf]
    simp only [↓reduceIte]
  · rw [symmEigenvalue_of_gt (not_le.mp hnm), Complex.ofReal_zero, zero_smul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≠ n := by have := Finset.mem_range.mp hj; omega
    rw [smul_apply, symmMartingaleDiffProj_apply_of_mem hf]
    simp only [hjn, ↓reduceIte, smul_zero]

/-- Each martingale difference subspace `𝒟_n` is invariant under `K_m`. -/
theorem cantorFrameOp_half_mapsTo_symmMartingaleSubspace (n m : ℕ) :
    ∀ f ∈ symmMartingaleSubspace n, cantorFrameOp (1 / 2) m f ∈ symmMartingaleSubspace n :=
  fun f hf ↦ by
    rw [cantorFrameOp_half_apply_of_mem_symmMartingaleSubspace hf]
    exact Submodule.smul_mem _ _ hf

/-- For `m + 1 ≤ n`, `K_m` vanishes identically on `𝒟_n`. -/
theorem cantorFrameOp_half_eq_zero_of_mem_symmMartingaleSubspace {n m : ℕ} (hmn : m + 1 ≤ n)
    {f : CantorL2 (1 / 2)} (hf : f ∈ symmMartingaleSubspace n) :
    cantorFrameOp (1 / 2) m f = 0 := by
  rw [cantorFrameOp_half_apply_of_mem_symmMartingaleSubspace hf,
    symmEigenvalue_of_gt (by omega), Complex.ofReal_zero, zero_smul]

end MartingaleDifferences

section OrthogonalDecompositionAndFiniteSpectrum

/-- Action of `d_n` on `h_w`: `d_{|w| + 1} h_w = h_w` and `d_n h_w = 0` otherwise. -/
theorem symmMartingaleDiffProj_symmHaarVec (n : ℕ) (w : List Bool) :
    symmMartingaleDiffProj n (symmHaarVec w) = if n = w.length + 1 then symmHaarVec w else 0 := by
  cases n with
  | zero => simp [cantorCondExp_half_symmHaarVec]
  | succ k =>
    rw [symmMartingaleDiffProj_succ, sub_apply, cantorCondExp_half_symmHaarVec,
      cantorCondExp_half_symmHaarVec]
    split_ifs <;> simp_all <;> omega

/-- Action of `d_n` on `rootVector (1 / 2)`: `d_0 φ = φ` and `d_n φ = 0` for `n ≥ 1`. -/
theorem symmMartingaleDiffProj_rootVector (n : ℕ) :
    symmMartingaleDiffProj n (rootVector (1 / 2)) =
      if n = 0 then rootVector (1 / 2) else 0 := by cases n <;> simp

/-- For `n ≥ 1`, `𝒟_n` equals the span of level-`(n - 1)` symmetric Haar vectors. -/
theorem symmMartingaleSubspace_eq_span_symmHaarVec {n : ℕ} (hn : 1 ≤ n) :
    symmMartingaleSubspace n =
      Submodule.span ℂ ((cantorWordsOfLen (n - 1) : Set (List Bool)).image symmHaarVec) := by
  apply le_antisymm
  · rintro f ⟨g, rfl⟩; dsimp only [ContinuousLinearMap.coe_coe]
    have hmem_frame : symmMartingaleDiffProj n g ∈ cantorFrameSubspace (1 / 2) n := by
      rw [symmMartingaleDiffProj_of_pos hn, sub_apply]
      refine Submodule.sub_mem _ ?_ (cantorFrameSubspace_mono (1 / 2) (Nat.sub_le n 1) ?_) <;>
        (rw [cantorFrameSubspace_eq_span_len, ← mem_lpMeas_cantorSigmaAlg_iff];
         exact cantorCondExp_mem_lpMeas (1 / 2) _ g)
    rw [← span_symmHaarFamily_eq n] at hmem_frame
    have hidem : symmMartingaleDiffProj n (symmMartingaleDiffProj n g) =
        symmMartingaleDiffProj n g :=
      ContinuousLinearMap.ext_iff.mp (isIdempotentElem_symmMartingaleDiffProj n) g
    rw [← hidem]
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun a _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ a hu) hmem_frame
    rintro _ ⟨i, rfl⟩; cases i with
    | none => simp [symmMartingaleDiffProj_rootVector, show n ≠ 0 by omega]
    | some w =>
      rw [symmHaarFamily_some, symmMartingaleDiffProj_symmHaarVec]
      split_ifs with hw
      · exact Submodule.subset_span
          ⟨w.1, Finset.mem_coe.mpr (mem_cantorWordsOfLen.mpr (by omega)), rfl⟩
      · exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨w, hw, rfl⟩
    have hwlen : w.length + 1 = n := by
      have := mem_cantorWordsOfLen.mp (Finset.mem_coe.mp hw); omega
    refine ⟨symmHaarVec w, ?_⟩
    simp [ContinuousLinearMap.coe_coe, symmMartingaleDiffProj_symmHaarVec, hwlen]

/-- Every `𝒟_n` is finite-dimensional over `ℂ`. -/
instance finiteDimensional_symmMartingaleSubspace (n : ℕ) :
    FiniteDimensional ℂ (symmMartingaleSubspace n) := by
  by_cases hn : n = 0
  · subst hn; rw [symmMartingaleSubspace_zero]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  · rw [symmMartingaleSubspace_eq_span_symmHaarVec (Nat.pos_of_ne_zero hn)]
    exact FiniteDimensional.span_of_finite ℂ ((cantorWordsOfLen (n - 1)).finite_toSet.image _)

/-- `dim 𝒟_0 = 1`. -/
theorem finrank_symmMartingaleSubspace_zero :
    Module.finrank ℂ (symmMartingaleSubspace 0) = 1 := by
  rw [symmMartingaleSubspace_zero, finrank_span_singleton]; exact rootVector_half_ne_zero

/-- For `n ≥ 1`, `dim 𝒟_n = 2 ^ (n - 1)`. -/
theorem finrank_symmMartingaleSubspace_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (symmMartingaleSubspace n) = 2 ^ (n - 1) := by
  rw [symmMartingaleSubspace_eq_span_symmHaarVec hn]
  have hli : LinearIndependent ℂ (fun w : cantorWordsOfLen (n - 1) ↦ symmHaarVec w.1) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun w ↦ symmHaarVec_ne_zero w.1)
      fun u v huv ↦ pairwise_orthogonal_symmHaarVec (fun h ↦ huv (Subtype.ext h))
  rw [← show Set.range (fun w : cantorWordsOfLen (n - 1) ↦ symmHaarVec w.1) =
      (cantorWordsOfLen (n - 1) : Set (List Bool)).image symmHaarVec by ext x; simp,
    finrank_span_eq_card hli, Fintype.card_coe, card_cantorWordsOfLen]

/-- Distinct martingale difference subspaces `𝒟_i` and `𝒟_j` are mutually orthogonal. -/
theorem pairwise_orthogonal_symmMartingaleSubspace :
    Pairwise fun i j : ℕ ↦ symmMartingaleSubspace i ⟂ symmMartingaleSubspace j := by
  intro i j hij; rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
  have hsym := (isSelfAdjoint_symmMartingaleDiffProj i).isSymmetric x y
  dsimp only [ContinuousLinearMap.coe_coe] at hsym
  rw [← (by simpa using symmMartingaleDiffProj_apply_of_mem (i := i) hx :
      symmMartingaleDiffProj i x = x),
    hsym, show symmMartingaleDiffProj i y = 0 by
      simp [symmMartingaleDiffProj_apply_of_mem hy, hij], inner_zero_right]

/-- The subspaces `𝒟_n` form an `OrthogonalFamily` in `CantorL2 (1 / 2)`. -/
theorem orthogonalFamily_symmMartingaleSubspace :
    OrthogonalFamily ℂ (fun n : ℕ ↦ symmMartingaleSubspace n)
      (fun n ↦ (symmMartingaleSubspace n).subtypeₗᵢ) :=
  fun _ _ hij x y ↦
    (Submodule.isOrtho_iff_inner_eq.mp (pairwise_orthogonal_symmMartingaleSubspace hij))
      x.1 x.2 y.1 y.2

/-- The algebraic sum `⨆ n, 𝒟_n` is dense in `CantorL2 (1 / 2)`. -/
theorem dense_iSup_symmMartingaleSubspace :
    (⨆ n : ℕ, symmMartingaleSubspace n).topologicalClosure = ⊤ := by
  have hle : Submodule.span ℂ (Set.range (cantorIndicator (1 / 2))) ≤
      ⨆ n : ℕ, symmMartingaleSubspace n := by
    rw [Submodule.span_le]; rintro _ ⟨w, rfl⟩
    rw [← cantorCondExp_cantorIndicator_of_len_le (1 / 2) (le_rfl : w.length ≤ w.length),
      cantorCondExp_half_eq_sum_martingaleDiff, sum_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)
  rw [← top_le_iff, ← dense_span_cantorIndicators (1 / 2)]
  exact Submodule.topologicalClosure_mono hle

/-- Hilbert direct sum decomposition `L²(μ_{1/2}) = ⨁_{n=0}^∞ 𝒟_n`. -/
theorem isHilbertSum_symmMartingaleSubspace :
    IsHilbertSum ℂ (fun n : ℕ ↦ symmMartingaleSubspace n)
      (fun n ↦ (symmMartingaleSubspace n).subtypeₗᵢ) :=
  IsHilbertSum.mkInternal (fun n : ℕ ↦ symmMartingaleSubspace n)
    orthogonalFamily_symmMartingaleSubspace dense_iSup_symmMartingaleSubspace.ge

/-- Unconditional `L²` martingale difference series `∑_{n=0}^∞ d_n f = f`. -/
theorem hasSum_symmMartingaleDiffProj (f : CantorL2 (1 / 2)) :
    HasSum (fun n : ℕ ↦ symmMartingaleDiffProj n f) f := by
  let hH := isHilbertSum_symmMartingaleSubspace
  let w := hH.linearIsometryEquiv f
  have hsum : HasSum (fun n : ℕ ↦ ((w n : symmMartingaleSubspace n) : CantorL2 (1 / 2))) f := by
    simpa [w] using hH.hasSum_linearIsometryEquiv_symm w
  have hcoord : ∀ k : ℕ,
      ((w k : symmMartingaleSubspace k) : CantorL2 (1 / 2)) = symmMartingaleDiffProj k f := by
    intro k; have hk := (symmMartingaleDiffProj k).hasSum hsum
    have hite : (fun n : ℕ ↦ symmMartingaleDiffProj k
        ((w n : symmMartingaleSubspace n) : CantorL2 (1 / 2))) =
        fun n : ℕ ↦ if n = k then
          ((w k : symmMartingaleSubspace k) : CantorL2 (1 / 2)) else 0 := by
      funext n; rw [symmMartingaleDiffProj_apply_of_mem (w n).2]
      rcases eq_or_ne n k with rfl | hnk
      · simp
      · simp [hnk, Ne.symm hnk]
    rw [hite] at hk
    exact (hasSum_ite_eq k ((w k : symmMartingaleSubspace k) : CantorL2 (1 / 2))).unique hk
  simpa [hcoord] using hsum

private lemma symmMartingaleDiffProj_eq_zero_of_eigenvector
    {T : CantorL2 (1 / 2) →L[ℂ] CantorL2 (1 / 2)} {c : ℕ → ℂ}
    (hT : ∀ k : ℕ, symmMartingaleDiffProj k ∘L T = c k • symmMartingaleDiffProj k)
    {μ : ℂ} {f : CantorL2 (1 / 2)} (hf : T f = μ • f) {k : ℕ} (hk : c k ≠ μ) :
    symmMartingaleDiffProj k f = 0 := by
  have h1 := ContinuousLinearMap.ext_iff.mp (hT k) f
  rw [ContinuousLinearMap.comp_apply, hf, map_smul, smul_apply] at h1
  have hsub : (μ - c k) • symmMartingaleDiffProj k f = 0 := by rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hk.symm)

private lemma eigenspace_eq_symmMartingaleSubspace_of_comp
    {T : CantorL2 (1 / 2) →L[ℂ] CantorL2 (1 / 2)} {c : ℕ → ℂ}
    (hT_comp : ∀ k : ℕ, symmMartingaleDiffProj k ∘L T = c k • symmMartingaleDiffProj k)
    (hT_mem : ∀ {n : ℕ} {f : CantorL2 (1 / 2)}, f ∈ symmMartingaleSubspace n → T f = c n • f)
    {n : ℕ} (hinj : ∀ k : ℕ, c k = c n → k = n) :
    Module.End.eigenspace (T : Module.End ℂ (CantorL2 (1 / 2))) (c n) =
      symmMartingaleSubspace n := by
  apply le_antisymm
  · intro f hf; rw [Module.End.mem_eigenspace_iff] at hf
    have hsum := hasSum_symmMartingaleDiffProj f
    have hite : (fun k : ℕ ↦ symmMartingaleDiffProj k f) =
        fun k : ℕ ↦ if k = n then symmMartingaleDiffProj n f else 0 := by
      funext k; split_ifs with hkn
      · subst hkn; rfl
      · exact symmMartingaleDiffProj_eq_zero_of_eigenvector hT_comp hf (fun h ↦ hkn (hinj k h))
    rw [hite] at hsum; rw [← (hasSum_ite_eq n (symmMartingaleDiffProj n f)).unique hsum]
    exact LinearMap.mem_range_self _ f
  · intro f hf; rw [Module.End.mem_eigenspace_iff]; exact hT_mem hf

private lemma mem_spectrum_of_eigenvector {T : CantorL2 (1 / 2) →L[ℂ] CantorL2 (1 / 2)}
    {μ : ℂ} {v : CantorL2 (1 / 2)} (hv : v ≠ 0) (heig : T v = μ • v) : μ ∈ spectrum ℂ T := by
  rw [ContinuousLinearMap.spectrum_eq]
  apply Module.End.HasEigenvalue.mem_spectrum
  rw [Module.End.hasEigenvalue_iff]
  exact fun hbot ↦ hv ((Submodule.mem_bot ℂ).mp
    (hbot ▸ Module.End.mem_eigenspace_iff.mpr heig))

private lemma symmEigenvalue_pos_of_le {n m : ℕ} (hnm : n ≤ m) : 0 < symmEigenvalue n m := by
  by_cases hn0 : n = 0
  · subst hn0; rw [symmEigenvalue_zero]
    linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := m)]
  · rw [symmEigenvalue_eq_sub (Nat.pos_of_ne_zero hn0) hnm, sub_pos]
    exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)

private lemma symmEigenvalue_strictAntiOn (m : ℕ) :
    StrictAntiOn (fun n ↦ symmEigenvalue n m) (Set.Iic m) := by
  intro n₁ hn₁ n₂ hn₂ hlt; rw [Set.mem_Iic] at hn₁ hn₂; dsimp only
  by_cases h1 : n₁ = 0
  · subst h1; rw [symmEigenvalue_zero, symmEigenvalue_eq_sub (by omega) hn₂]
    linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
      (n := n₂ - 1)]
  · rw [symmEigenvalue_eq_sub (by omega) hn₁, symmEigenvalue_eq_sub (by omega) hn₂]
    linarith [pow_lt_pow_right_of_lt_one₀ (a := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
      (by omega : n₁ - 1 < n₂ - 1)]

private lemma symmEigenvalue_inj {n₁ n₂ m : ℕ} (hn₁ : n₁ ≤ m)
    (hk : symmEigenvalue n₂ m = symmEigenvalue n₁ m) : n₂ = n₁ := by
  by_cases hn₂ : n₂ ≤ m
  · rcases lt_trichotomy n₂ n₁ with hlt | rfl | hgt
    · exact False.elim ((symmEigenvalue_strictAntiOn m hn₂ hn₁ hlt).ne' hk)
    · rfl
    · exact False.elim ((symmEigenvalue_strictAntiOn m hn₁ hn₂ hgt).ne hk)
  · rw [symmEigenvalue_of_gt (not_le.mp hn₂)] at hk
    exact False.elim ((symmEigenvalue_pos_of_le hn₁).ne' hk.symm)

private lemma exists_ne_zero_symmMartingaleSubspace (n : ℕ) :
    ∃ v ∈ symmMartingaleSubspace n, v ≠ 0 := by
  by_cases hn : n = 0
  · subst hn; refine ⟨rootVector (1 / 2), ?_, rootVector_half_ne_zero⟩
    rw [symmMartingaleSubspace_zero]; exact Submodule.subset_span (Set.mem_singleton _)
  · refine ⟨symmHaarVec (List.replicate (n - 1) false), ?_, symmHaarVec_ne_zero _⟩
    rw [symmMartingaleSubspace_eq_span_symmHaarVec (Nat.pos_of_ne_zero hn)]
    exact Submodule.subset_span ⟨_, Finset.mem_coe.mpr (mem_cantorWordsOfLen.mpr (by simp)), rfl⟩

/-- For every `0 ≤ n ≤ m`, the `λ_{n, m}`-eigenspace of `K_m` equals `𝒟_n`. -/
theorem eigenspace_cantorFrameOp_half_eq {n m : ℕ} (hnm : n ≤ m) :
    Module.End.eigenspace (cantorFrameOp (1 / 2) m : Module.End ℂ (CantorL2 (1 / 2)))
      (symmEigenvalue n m : ℂ) = symmMartingaleSubspace n :=
  eigenspace_eq_symmMartingaleSubspace_of_comp
    (fun k ↦ symmMartingaleDiffProj_comp_cantorFrameOp_half k m)
    cantorFrameOp_half_apply_of_mem_symmMartingaleSubspace
    (fun _ heq ↦ symmEigenvalue_inj hnm (Complex.ofReal_injective heq))

/-- Multiplicity `1` of the top eigenvalue `2 - 2^{-m}` of `K_m`. -/
theorem finrank_eigenspace_cantorFrameOp_half_zero (m : ℕ) :
    Module.finrank ℂ
      (Module.End.eigenspace (cantorFrameOp (1 / 2) m : Module.End ℂ (CantorL2 (1 / 2)))
        ((2 - (2 : ℂ)⁻¹ ^ m) : ℂ)) = 1 := by
  rw [show ((2 - (2 : ℂ)⁻¹ ^ m) : ℂ) = (symmEigenvalue 0 m : ℂ) by
      rw [symmEigenvalue_zero]; push_cast; rfl,
    eigenspace_cantorFrameOp_half_eq (Nat.zero_le m), finrank_symmMartingaleSubspace_zero]

/-- Multiplicity `2 ^ (n - 1)` of the `n`-th eigenvalue of `K_m` for `1 ≤ n ≤ m`. -/
theorem finrank_eigenspace_cantorFrameOp_half_of_pos {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Module.finrank ℂ
      (Module.End.eigenspace (cantorFrameOp (1 / 2) m : Module.End ℂ (CantorL2 (1 / 2)))
        (((2 : ℂ)⁻¹ ^ (n - 1) * (1 - (2 : ℂ)⁻¹ ^ (m - n + 1))) : ℂ)) = 2 ^ (n - 1) := by
  rw [show (((2 : ℂ)⁻¹ ^ (n - 1) * (1 - (2 : ℂ)⁻¹ ^ (m - n + 1))) : ℂ) =
      (symmEigenvalue n m : ℂ) by rw [symmEigenvalue_of_le hn hnm]; push_cast; rfl,
    eigenspace_cantorFrameOp_half_eq hnm, finrank_symmMartingaleSubspace_of_pos hn]

/-- Exact nonzero spectrum of the finite symmetric frame operator `K_m`. -/
theorem spectrum_cantorFrameOp_half_diff_zero (m : ℕ) :
    spectrum ℂ (cantorFrameOp (1 / 2) m) \ {0} =
      {((2 - (2 : ℂ)⁻¹ ^ m) : ℂ)} ∪
        ((fun n : ℕ ↦ ((2 : ℂ)⁻¹ ^ (n - 1) * (1 - (2 : ℂ)⁻¹ ^ (m - n + 1)))) ''
          Set.Icc 1 m) := by
  ext μ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨hmem, hμ0⟩
    have heig := ((isCompactOperator_cantorFrameOp (1 / 2) m).hasEigenvalue_iff_mem_spectrum
      hμ0).mpr hmem
    obtain ⟨f, hf_mem, hf_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp heig)
    rw [Module.End.mem_eigenspace_iff] at hf_mem
    by_contra! hnot
    have hproj0 : ∀ k : ℕ, symmMartingaleDiffProj k f = 0 := fun k ↦ by
      refine symmMartingaleDiffProj_eq_zero_of_eigenvector
        (fun j ↦ symmMartingaleDiffProj_comp_cantorFrameOp_half j m) hf_mem ?_
      by_cases hkm : k ≤ m
      · by_cases hk0 : k = 0
        · subst hk0; rw [symmEigenvalue_zero]; push_cast; exact Ne.symm hnot.1
        · have hk1 := Nat.pos_of_ne_zero hk0
          rw [symmEigenvalue_of_le hk1 hkm]; push_cast; exact hnot.2 k ⟨hk1, hkm⟩
      · rw [symmEigenvalue_of_gt (not_le.mp hkm), Complex.ofReal_zero]; exact Ne.symm hμ0
    have hsum := hasSum_symmMartingaleDiffProj f; simp only [hproj0] at hsum
    exact hf_ne (hasSum_zero.unique hsum).symm
  · intro h
    have hex : ∃ n ≤ m, μ = (symmEigenvalue n m : ℂ) := by
      rcases h with rfl | ⟨n, ⟨hn1, hnm⟩, rfl⟩
      · exact ⟨0, Nat.zero_le m, by rw [symmEigenvalue_zero]; push_cast; rfl⟩
      · exact ⟨n, hnm, by rw [symmEigenvalue_of_le hn1 hnm]; push_cast; rfl⟩
    obtain ⟨n, hnm, rfl⟩ := hex
    obtain ⟨v, hv, hv0⟩ := exists_ne_zero_symmMartingaleSubspace n
    exact ⟨mem_spectrum_of_eigenvector hv0
      (cantorFrameOp_half_apply_of_mem_symmMartingaleSubspace hv),
      by exact_mod_cast (symmEigenvalue_pos_of_le hnm).ne'⟩

/-- Full spectrum of `K_m`, including `0` from the infinite-dimensional kernel `ℱ_m^⊥`. -/
theorem spectrum_cantorFrameOp_half (m : ℕ) :
    spectrum ℂ (cantorFrameOp (1 / 2) m) =
      {((2 - (2 : ℂ)⁻¹ ^ m) : ℂ)} ∪
        ((fun n : ℕ ↦ ((2 : ℂ)⁻¹ ^ (n - 1) * (1 - (2 : ℂ)⁻¹ ^ (m - n + 1)))) ''
          Set.Icc 1 m) ∪ {0} := by
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_symmMartingaleSubspace (m + 1)
  have h0 : (0 : ℂ) ∈ spectrum ℂ (cantorFrameOp (1 / 2) m) :=
    mem_spectrum_of_eigenvector hv0
      (by simpa using cantorFrameOp_half_eq_zero_of_mem_symmMartingaleSubspace le_rfl hv)
  rw [← spectrum_cantorFrameOp_half_diff_zero m, Set.sdiff_union_self,
    Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h0)]

end OrthogonalDecompositionAndFiniteSpectrum

section SymmetricLimitOperator

/-- Symmetric limit operator `K_∞ = ∑_{n=0}^∞ 2^{-n} E_n` on `CantorL2 (1 / 2)`. -/
noncomputable def symmLimitOp : CantorL2 (1 / 2) →L[ℂ] CantorL2 (1 / 2) :=
  ∑' n : ℕ, ((2 : ℂ)⁻¹ ^ n) • cantorCondExp (1 / 2) n

lemma symmLimitOp_def :
    symmLimitOp = ∑' n : ℕ, ((2 : ℂ)⁻¹ ^ n) • cantorCondExp (1 / 2) n := by rfl

private lemma norm_inv_two_pow_smul_cantorCondExp (n : ℕ) :
    ‖((2 : ℂ)⁻¹ ^ n) • cantorCondExp (1 / 2) n‖ = (2 : ℝ)⁻¹ ^ n := by
  rw [norm_smul, norm_cantorCondExp, mul_one, norm_pow, norm_inv, Complex.norm_ofNat]

/-- Absolute operator-norm summability `∑_{n=0}^∞ ‖2^{-n} E_n‖ < ∞`. -/
theorem summable_norm_symmLimitOp_term :
    Summable (fun n : ℕ ↦ ‖((2 : ℂ)⁻¹ ^ n) • cantorCondExp (1 / 2) n‖) := by
  simp_rw [norm_inv_two_pow_smul_cantorCondExp]
  exact summable_geometric_of_lt_one (by positivity) (by norm_num)

/-- Operator-norm convergence of `∑_{n=0}^∞ 2^{-n} E_n` to `symmLimitOp`. -/
theorem hasSum_symmLimitOp :
    HasSum (fun n : ℕ ↦ ((2 : ℂ)⁻¹ ^ n) • cantorCondExp (1 / 2) n) symmLimitOp := by
  rw [symmLimitOp_def]; exact summable_norm_symmLimitOp_term.of_norm.hasSum

/-- Norm convergence `K_m → K_∞` as `m → ∞`. -/
theorem tendsto_cantorFrameOp_half : Tendsto (cantorFrameOp (1 / 2)) atTop (𝓝 symmLimitOp) :=
  (hasSum_symmLimitOp.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦
    (cantorFrameOp_half_eq_sum_condExp m).symm

/-- Eigenvalues of `K_∞` on `𝒟_n`: `2` at `n = 0` and `2^{-(n-1)}` for `n ≥ 1`. -/
noncomputable def symmLimitEigenvalue (n : ℕ) : ℝ :=
  if n = 0 then 2 else (2 : ℝ)⁻¹ ^ (n - 1)

lemma symmLimitEigenvalue_def (n : ℕ) :
    symmLimitEigenvalue n = if n = 0 then 2 else (2 : ℝ)⁻¹ ^ (n - 1) := by rfl

@[simp] lemma symmLimitEigenvalue_zero : symmLimitEigenvalue 0 = 2 := by rfl

lemma symmLimitEigenvalue_of_pos {n : ℕ} (hn : 1 ≤ n) :
    symmLimitEigenvalue n = (2 : ℝ)⁻¹ ^ (n - 1) := by
  rw [symmLimitEigenvalue_def]; split_ifs with h <;> first | rfl | omega

/-- Operator-norm summability of the martingale difference series for `K_∞`. -/
theorem summable_norm_symmLimitOp_martingaleDiff :
    Summable (fun n : ℕ ↦ ‖(symmLimitEigenvalue n : ℂ) • symmMartingaleDiffProj n‖) := by
  refine (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num))
  rw [norm_smul, symmLimitEigenvalue_of_pos (Nat.succ_pos n), Nat.succ_sub_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (norm_symmMartingaleDiffProj_le_one (n + 1))

/-- Operator-norm convergence of `2 d_0 + ∑_{n=1}^∞ 2^{-(n-1)} d_n` to `symmLimitOp`. -/
theorem hasSum_symmLimitOp_martingaleDiff :
    HasSum (fun n : ℕ ↦ (symmLimitEigenvalue n : ℂ) • symmMartingaleDiffProj n) symmLimitOp := by
  have hsum := summable_norm_symmLimitOp_martingaleDiff.of_norm.hasSum
  have hpart := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hid : ∀ m : ℕ,
      (∑ n ∈ Finset.range (m + 1), (symmLimitEigenvalue n : ℂ) • symmMartingaleDiffProj n) =
        cantorFrameOp (1 / 2) m + ((2 : ℂ)⁻¹ ^ m) • cantorCondExp (1 / 2) m := fun m ↦ by
    rw [cantorFrameOp_half_eq_sum_martingaleDiff_range, cantorCondExp_half_eq_sum_martingaleDiff,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    symm; rw [← add_smul (symmEigenvalue n m : ℂ) ((2 : ℂ)⁻¹ ^ m) (symmMartingaleDiffProj n)]
    congr 1; have hnm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [symmLimitEigenvalue_of_pos (Nat.pos_of_ne_zero hn0),
        symmEigenvalue_eq_sub (Nat.pos_of_ne_zero hn0) hnm]; push_cast; ring
  have hrem : Tendsto (fun m : ℕ ↦ ((2 : ℂ)⁻¹ ^ m) • cantorCondExp (1 / 2) m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_inv_two_pow_smul_cantorCondExp]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have htend : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range (m + 1),
      (symmLimitEigenvalue n : ℂ) • symmMartingaleDiffProj n) atTop (𝓝 symmLimitOp) := by
    simp_rw [hid]; simpa using tendsto_cantorFrameOp_half.add hrem
  rwa [tendsto_nhds_unique hpart htend] at hsum

/-- Martingale difference identity `K_∞ = 2 d_0 + ∑_{n=0}^∞ 2^{-n} d_{n+1}`. -/
theorem symmLimitOp_eq_martingaleDiff :
    symmLimitOp =
      (2 : ℂ) • symmMartingaleDiffProj 0 +
        ∑' n : ℕ, ((2 : ℂ)⁻¹ ^ n) • symmMartingaleDiffProj (n + 1) := by
  have hs := summable_norm_symmLimitOp_martingaleDiff.of_norm
  rw [← hasSum_symmLimitOp_martingaleDiff.tsum_eq, hs.tsum_eq_zero_add]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [symmLimitEigenvalue_of_pos (Nat.succ_pos n), Nat.succ_sub_one]; push_cast; rfl

/-- `symmLimitOp` is a compact operator on `CantorL2 (1 / 2)`. -/
theorem isCompactOperator_symmLimitOp : IsCompactOperator symmLimitOp :=
  isCompactOperator_of_tendsto tendsto_cantorFrameOp_half
    (Filter.Eventually.of_forall (isCompactOperator_cantorFrameOp (1 / 2)))

/-- `symmLimitOp` is self-adjoint on `CantorL2 (1 / 2)`. -/
theorem isSelfAdjoint_symmLimitOp : IsSelfAdjoint symmLimitOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro f g
  dsimp only [ContinuousLinearMap.coe_coe]
  have heval : ∀ x, Tendsto (fun m : ℕ ↦ cantorFrameOp (1 / 2) m x) atTop
      (𝓝 (symmLimitOp x)) := fun x ↦
    ((ContinuousLinearMap.apply ℂ (CantorL2 (1 / 2)) x).continuous.tendsto _).comp
      tendsto_cantorFrameOp_half
  have h1 : Tendsto (fun m : ℕ ↦ ⟪cantorFrameOp (1 / 2) m f, g⟫_ℂ) atTop
      (𝓝 ⟪symmLimitOp f, g⟫_ℂ) := (heval f).inner tendsto_const_nhds
  rw [show (fun m : ℕ ↦ ⟪cantorFrameOp (1 / 2) m f, g⟫_ℂ) =
      fun m : ℕ ↦ ⟪f, cantorFrameOp (1 / 2) m g⟫_ℂ from
    funext fun m ↦ (isSelfAdjoint_cantorFrameOp (1 / 2) m).isSymmetric f g] at h1
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.inner (heval g))

/-- `symmLimitOp` is a positive operator on `CantorL2 (1 / 2)`. -/
theorem isPositive_symmLimitOp : symmLimitOp.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro x
  have hin : Tendsto (fun m : ℕ ↦ ⟪cantorFrameOp (1 / 2) m x, x⟫_ℂ) atTop
      (𝓝 ⟪symmLimitOp x, x⟫_ℂ) :=
    (((ContinuousLinearMap.apply ℂ (CantorL2 (1 / 2)) x).continuous.tendsto _).comp
      tendsto_cantorFrameOp_half).inner tendsto_const_nhds
  have hre := (Complex.continuous_re.tendsto _).comp hin
  have hpos := fun m ↦
    (ContinuousLinearMap.isPositive_iff_complex _).mp (isPositive_cantorFrameOp (1 / 2) m) x
  exact ⟨tendsto_nhds_unique (((Complex.continuous_ofReal.tendsto _).comp hre).congr
    fun m ↦ (hpos m).1) hin, ge_of_tendsto' hre fun m ↦ (hpos m).2⟩

/-- Commutation / projection identity `d_n K_∞ = μ_n d_n`. -/
theorem symmMartingaleDiffProj_comp_symmLimitOp (n : ℕ) :
    symmMartingaleDiffProj n ∘L symmLimitOp =
      (symmLimitEigenvalue n : ℂ) • symmMartingaleDiffProj n := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have heval : HasSum (fun k : ℕ ↦ (symmLimitEigenvalue k : ℂ) • symmMartingaleDiffProj k f)
      (symmLimitOp f) :=
    (ContinuousLinearMap.apply ℂ (CantorL2 (1 / 2)) f).hasSum hasSum_symmLimitOp_martingaleDiff
  have hcomp := (symmMartingaleDiffProj n).hasSum heval
  have hite : (fun k : ℕ ↦ symmMartingaleDiffProj n
      ((symmLimitEigenvalue k : ℂ) • symmMartingaleDiffProj k f)) =
      fun k : ℕ ↦ if k = n then
        (symmLimitEigenvalue n : ℂ) • symmMartingaleDiffProj n f else 0 := by
    funext k; rw [map_smul, symmMartingaleDiffProj_proj_apply]
    rcases eq_or_ne k n with rfl | hkn
    · simp
    · simp [hkn, Ne.symm hkn]
  rw [hite] at hcomp
  exact hcomp.unique
    (hasSum_ite_eq n ((symmLimitEigenvalue n : ℂ) • symmMartingaleDiffProj n f))

/-- Action of `symmLimitOp` on `𝒟_n`: scalar multiplication by `symmLimitEigenvalue n`. -/
theorem symmLimitOp_apply_of_mem_symmMartingaleSubspace {n : ℕ} {f : CantorL2 (1 / 2)}
    (hf : f ∈ symmMartingaleSubspace n) :
    symmLimitOp f = (symmLimitEigenvalue n : ℂ) • f := by
  have heval : HasSum (fun k : ℕ ↦ (symmLimitEigenvalue k : ℂ) • symmMartingaleDiffProj k f)
      (symmLimitOp f) :=
    (ContinuousLinearMap.apply ℂ (CantorL2 (1 / 2)) f).hasSum hasSum_symmLimitOp_martingaleDiff
  have hite : (fun k : ℕ ↦ (symmLimitEigenvalue k : ℂ) • symmMartingaleDiffProj k f) =
      fun k : ℕ ↦ if k = n then (symmLimitEigenvalue n : ℂ) • f else 0 := by
    funext k; rw [symmMartingaleDiffProj_apply_of_mem hf]; split_ifs with h <;> simp [h]
  rw [hite] at heval
  exact heval.unique (hasSum_ite_eq n ((symmLimitEigenvalue n : ℂ) • f))

/-- On `𝒟_0`, `K_∞` acts as multiplication by `2`. -/
theorem symmLimitOp_apply_of_mem_symmMartingaleSubspace_zero {f : CantorL2 (1 / 2)}
    (hf : f ∈ symmMartingaleSubspace 0) : symmLimitOp f = (2 : ℂ) • f := by
  simpa using symmLimitOp_apply_of_mem_symmMartingaleSubspace hf

/-- For `n ≥ 1`, `K_∞` acts on `𝒟_n` as multiplication by `2^{-(n-1)}`. -/
theorem symmLimitOp_apply_of_mem_symmMartingaleSubspace_of_pos {n : ℕ} (hn : 1 ≤ n)
    {f : CantorL2 (1 / 2)} (hf : f ∈ symmMartingaleSubspace n) :
    symmLimitOp f = ((2 : ℂ)⁻¹ ^ (n - 1)) • f := by
  rw [symmLimitOp_apply_of_mem_symmMartingaleSubspace hf, symmLimitEigenvalue_of_pos hn]
  push_cast; rfl

/-- `K_∞ φ = 2 φ`. -/
@[simp] theorem symmLimitOp_rootVector :
    symmLimitOp (rootVector (1 / 2)) = (2 : ℂ) • rootVector (1 / 2) := by
  apply symmLimitOp_apply_of_mem_symmMartingaleSubspace_zero
  rw [symmMartingaleSubspace_zero]; exact Submodule.subset_span (Set.mem_singleton _)

/-- `K_∞ h_w = 2^{-|w|} h_w` for every finite word `w`. -/
theorem symmLimitOp_symmHaarVec (w : List Bool) :
    symmLimitOp (symmHaarVec w) = ((2 : ℂ)⁻¹ ^ w.length) • symmHaarVec w := by
  have hmem : symmHaarVec w ∈ symmMartingaleSubspace (w.length + 1) := by
    rw [symmMartingaleSubspace_eq_span_symmHaarVec (Nat.succ_pos _)]
    exact Submodule.subset_span ⟨w, Finset.mem_coe.mpr (mem_cantorWordsOfLen.mpr rfl), rfl⟩
  simpa using symmLimitOp_apply_of_mem_symmMartingaleSubspace_of_pos (Nat.succ_pos _) hmem

/-- `K_∞` multiplies every normalized Haar basis vector `symmHaarUnit w` by `2^{-|w|}`. -/
theorem symmLimitOp_symmHaarUnit (w : List Bool) :
    symmLimitOp (symmHaarUnit w) = ((2 : ℂ)⁻¹ ^ w.length) • symmHaarUnit w := by
  rw [symmHaarUnit_def, map_smul, symmLimitOp_symmHaarVec, smul_comm]

private lemma symmLimitEigenvalue_strictAnti : StrictAnti symmLimitEigenvalue := by
  intro n₁ n₂ hlt; by_cases hn₁ : n₁ = 0
  · subst hn₁; rw [symmLimitEigenvalue_zero, symmLimitEigenvalue_of_pos (by omega)]
    linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
      (n := n₂ - 1)]
  · rw [symmLimitEigenvalue_of_pos (by omega), symmLimitEigenvalue_of_pos (by omega)]
    exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)

/-- For every `n : ℕ`, the `symmLimitEigenvalue n`-eigenspace of `K_∞` equals `𝒟_n`. -/
theorem eigenspace_symmLimitOp_eq (n : ℕ) :
    Module.End.eigenspace (symmLimitOp : Module.End ℂ (CantorL2 (1 / 2)))
      (symmLimitEigenvalue n : ℂ) = symmMartingaleSubspace n :=
  eigenspace_eq_symmMartingaleSubspace_of_comp symmMartingaleDiffProj_comp_symmLimitOp
    symmLimitOp_apply_of_mem_symmMartingaleSubspace
    (fun _ heq ↦ symmLimitEigenvalue_strictAnti.injective (Complex.ofReal_injective heq))

/-- The `2`-eigenspace of `K_∞` equals `𝒟_0` and has dimension `1`. -/
theorem finrank_eigenspace_symmLimitOp_two :
    Module.finrank ℂ
      (Module.End.eigenspace (symmLimitOp : Module.End ℂ (CantorL2 (1 / 2))) (2 : ℂ)) = 1 := by
  rw [show (2 : ℂ) = (symmLimitEigenvalue 0 : ℂ) by simp,
    eigenspace_symmLimitOp_eq 0, finrank_symmMartingaleSubspace_zero]

/-- For `n ≥ 1`, the `2^{-(n-1)}`-eigenspace of `K_∞` has dimension `2 ^ (n - 1)`. -/
theorem finrank_eigenspace_symmLimitOp_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ
      (Module.End.eigenspace (symmLimitOp : Module.End ℂ (CantorL2 (1 / 2)))
        ((2 : ℂ)⁻¹ ^ (n - 1))) = 2 ^ (n - 1) := by
  rw [show ((2 : ℂ)⁻¹ ^ (n - 1)) = (symmLimitEigenvalue n : ℂ) by
      rw [symmLimitEigenvalue_of_pos hn]; push_cast; rfl,
    eigenspace_symmLimitOp_eq n, finrank_symmMartingaleSubspace_of_pos hn]

/-- Exact spectrum of `symmLimitOp`: `σ(K_∞) = {2} ∪ {2^{-n} : n ∈ ℕ} ∪ {0}`. -/
theorem spectrum_symmLimitOp :
    spectrum ℂ symmLimitOp =
      {(2 : ℂ)} ∪ Set.range (fun n : ℕ ↦ (2 : ℂ)⁻¹ ^ n) ∪ {0} := by
  have hmem_pow : ∀ k : ℕ, ((2 : ℂ)⁻¹ ^ k) ∈ spectrum ℂ symmLimitOp := fun k ↦
    mem_spectrum_of_eigenvector (symmHaarVec_ne_zero (List.replicate k false))
      (by simpa using symmLimitOp_symmHaarVec (List.replicate k false))
  have hmem_two : (2 : ℂ) ∈ spectrum ℂ symmLimitOp :=
    mem_spectrum_of_eigenvector rootVector_half_ne_zero symmLimitOp_rootVector
  have htend0 : Tendsto (fun k : ℕ ↦ (2 : ℂ)⁻¹ ^ k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_pow, norm_inv, Complex.norm_ofNat]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmem_zero : (0 : ℂ) ∈ spectrum ℂ symmLimitOp :=
    (spectrum.isClosed symmLimitOp).mem_of_tendsto htend0 (Filter.Eventually.of_forall hmem_pow)
  ext μ; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨fun hμ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hμ0 : μ = 0
    · exact Or.inr hμ0
    · left
      have heig := (isCompactOperator_symmLimitOp.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ
      obtain ⟨f, hf_mem, hf_ne⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp heig)
      rw [Module.End.mem_eigenspace_iff] at hf_mem; by_contra! hnot
      have hproj0 : ∀ k : ℕ, symmMartingaleDiffProj k f = 0 := fun k ↦ by
        refine symmMartingaleDiffProj_eq_zero_of_eigenvector
          symmMartingaleDiffProj_comp_symmLimitOp hf_mem ?_
        cases k with
        | zero => simpa using Ne.symm hnot.1
        | succ m =>
          rw [symmLimitEigenvalue_of_pos (Nat.succ_pos m), Nat.succ_sub_one]
          push_cast; exact hnot.2 m
      have hsum := hasSum_symmMartingaleDiffProj f; simp only [hproj0] at hsum
      exact hf_ne (hasSum_zero.unique hsum).symm
  · rcases h with ((rfl | ⟨k, rfl⟩) | rfl)
    · exact hmem_two
    · exact hmem_pow k
    · exact hmem_zero

/-- Operator norm `‖K_∞‖ = 2`. -/
@[simp] theorem norm_symmLimitOp : ‖symmLimitOp‖ = 2 := by
  apply le_antisymm
  · rw [symmLimitOp_def]
    calc ‖∑' n : ℕ, ((2 : ℂ)⁻¹ ^ n) • cantorCondExp (1 / 2) n‖
        ≤ ∑' n : ℕ, ‖((2 : ℂ)⁻¹ ^ n) • cantorCondExp (1 / 2) n‖ :=
          norm_tsum_le_tsum_norm summable_norm_symmLimitOp_term
      _ = ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
          tsum_congr fun n ↦ by rw [norm_inv_two_pow_smul_cantorCondExp, one_div]
      _ = 2 := tsum_geometric_two
  · simpa [symmLimitOp_rootVector, norm_smul] using symmLimitOp.le_opNorm (rootVector (1 / 2))

end SymmetricLimitOperator

section SchattenThreshold

private lemma symmLimitOp_hilbertBasis (i : Option (List Bool)) :
    symmLimitOp (symmHaarHilbertBasis i) =
      (match i with | none => (2 : ℂ) | some w => (2 : ℂ)⁻¹ ^ w.length) •
        symmHaarHilbertBasis i := by
  cases i with
  | none => rw [symmHaarHilbertBasis_none, symmLimitOp_rootVector]
  | some w => rw [symmHaarHilbertBasis_some, symmLimitOp_symmHaarUnit]

private lemma pairwise_orthogonal_symmLimitOp_hilbertBasis :
    Pairwise fun i j : Option (List Bool) ↦
      ⟪symmLimitOp (symmHaarHilbertBasis i), symmLimitOp (symmHaarHilbertBasis j)⟫_ℂ = 0 := by
  intro i j hij
  rw [symmLimitOp_hilbertBasis i, symmLimitOp_hilbertBasis j, inner_smul_left, inner_smul_right,
    symmHaarHilbertBasis.orthonormal.2 hij, mul_zero, mul_zero]

private lemma norm_symmLimitOp_hilbertBasis (i : Option (List Bool)) :
    ‖symmLimitOp (symmHaarHilbertBasis i)‖ =
      match i with | none => 2 | some w => (2 : ℝ)⁻¹ ^ w.length := by
  cases i with
  | none =>
    rw [symmHaarHilbertBasis_none, symmLimitOp_rootVector, norm_smul, Complex.norm_ofNat,
      norm_rootVector, mul_one]
  | some w =>
    rw [symmHaarHilbertBasis_some, symmLimitOp_symmHaarUnit, norm_smul, norm_pow, norm_inv,
      Complex.norm_ofNat, norm_symmHaarUnit, mul_one]

private lemma tendsto_norm_symmLimitOp_hilbertBasis :
    Tendsto (fun i : Option (List Bool) ↦ ‖symmLimitOp (symmHaarHilbertBasis i)‖)
      cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  rw [Filter.eventually_cofinite]
  refine ((Set.finite_singleton none).union
      ((symmWordsLt N).finite_toSet.image Option.some)).subset fun i hi ↦ ?_
  cases i with
  | none => exact Or.inl rfl
  | some w =>
    refine Or.inr ⟨w, Finset.mem_coe.mpr (mem_symmWordsLt.mpr ?_), rfl⟩
    by_contra! hwge; apply hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_symmLimitOp_hilbertBasis]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) hwge) hN

private def sigmaCantorWordsEquiv : (Σ ℓ : ℕ, cantorWordsOfLen ℓ) ≃ List Bool where
  toFun p := p.2.1
  invFun w := ⟨w.length, ⟨w, mem_cantorWordsOfLen.mpr rfl⟩⟩
  left_inv := fun ⟨ℓ, ⟨w, hw⟩⟩ ↦ by cases mem_cantorWordsOfLen.mp hw; rfl
  right_inv _ := rfl

/-- Singular-value power sum `∑_{k=0}^∞ s_k(K_∞)^r = 2^r + ∑_{ℓ=0}^∞ 2^{(1 - r) ℓ}` (`r > 0`). -/
theorem tsum_singularValue_symmLimitOp_rpow {r : ℝ} (hr : 0 < r) :
    (∑' k : ℕ, (symmLimitOp.singularValue k : ℝ≥0∞) ^ r) =
      (2 : ℝ≥0∞) ^ r + ∑' ℓ : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (1 - r))) ^ ℓ := by
  have hsing : ∀ k : ℕ, (symmLimitOp.singularValue k : ℝ≥0∞) =
      ENNReal.ofReal (TauCeti.decreasingRearrangement
        (fun i ↦ ‖symmLimitOp (symmHaarHilbertBasis i)‖) k) := fun k ↦ by
    rw [← ENNReal.ofReal_coe_nnreal,
      symmHaarHilbertBasis.singularValue_eq_decreasingRearrangement
        pairwise_orthogonal_symmLimitOp_hilbertBasis k]
  simp_rw [hsing]
  rw [TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun _ ↦ norm_nonneg _)
      tendsto_norm_symmLimitOp_hilbertBasis hr,
    tsum_eq_add_tsum_ite (none : Option (List Bool))]
  congr 1
  · rw [norm_symmLimitOp_hilbertBasis, ENNReal.ofReal_ofNat]
  · rw [← (Option.some_injective (List Bool)).tsum_eq (fun i hi ↦ by cases i <;> simp at hi ⊢)]
    simp only [reduceCtorEq, ↓reduceIte]
    rw [← sigmaCantorWordsEquiv.tsum_eq, tsum_sigma']; refine tsum_congr fun ℓ ↦ ?_
    rw [tsum_fintype]
    have hconst : ∀ w : cantorWordsOfLen ℓ,
        ENNReal.ofReal ‖symmLimitOp (symmHaarHilbertBasis
          (some (sigmaCantorWordsEquiv ⟨ℓ, w⟩)))‖ ^ r =
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ ℓ) ^ r) := fun w ↦ by
      simp only [sigmaCantorWordsEquiv, Equiv.coe_fn_mk, norm_symmLimitOp_hilbertBasis,
        mem_cantorWordsOfLen.mp w.2,
        ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ ℓ) hr.le]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_cantorWordsOfLen, nsmul_eq_mul,
      show ((2 ^ ℓ : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ ℓ) by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, Nat.cast_pow,
          Nat.cast_ofNat],
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 1; rw [inv_pow, Real.inv_rpow (by positivity)]; simp_rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_add (by norm_num)]
    congr 1; ring

/-- Schatten class threshold: for `1 ≤ r`, `symmLimitOp` lies in `S_r` iff `1 < r`. -/
theorem symmLimitOp_mem_schatten_iff (r : ℝ) (hr : 1 ≤ r) :
    symmLimitOp ∈
      ((TauCeti.OperatorIdealFamily.schatten ℂ r hr).operatorGauge
        (CantorL2 (1 / 2)) (CantorL2 (1 / 2))).finiteSubmodule ↔ 1 < r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_schatten_iff,
    ← ENNReal.tsum_coe_ne_top_iff_summable]
  simp_rw [ENNReal.coe_rpow_of_nonneg _ hr0.le]
  rw [tsum_singularValue_symmLimitOp_rpow hr0, ENNReal.tsum_geometric, ne_eq,
    ENNReal.add_eq_top, not_or]
  have htwo_ne : ¬ (2 : ℝ≥0∞) ^ r = ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofNat_ne_top
  rw [iff_true_intro htwo_ne, true_and, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le,
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
    show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by norm_num,
    Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Singular-value power summability `∑ s_k(K_∞)^r < ∞ ↔ 1 < r` for `1 ≤ r`. -/
theorem summable_singularValue_symmLimitOp_rpow_iff {r : ℝ} (hr : 1 ≤ r) :
    Summable (fun k : ℕ ↦ (symmLimitOp.singularValue k : ℝ) ^ r) ↔ 1 < r := by
  rw [← symmLimitOp_mem_schatten_iff r hr,
    TauCeti.OperatorIdealFamily.mem_finiteSubmodule_schatten_iff, ← NNReal.summable_coe]
  simp_rw [NNReal.coe_rpow]

/-- `symmLimitOp` belongs to the Hilbert–Schmidt class `S_2`. -/
theorem symmLimitOp_mem_hilbertSchmidt :
    symmLimitOp ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
        (CantorL2 (1 / 2)) (CantorL2 (1 / 2))).finiteSubmodule := by
  rw [← TauCeti.OperatorIdealFamily.schatten_two, symmLimitOp_mem_schatten_iff]; norm_num

/-- `symmLimitOp` does not belong to the trace class `S_1`. -/
theorem symmLimitOp_notMem_traceClass :
    symmLimitOp ∉
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (CantorL2 (1 / 2)) (CantorL2 (1 / 2))).finiteSubmodule := by
  rw [← TauCeti.OperatorIdealFamily.schatten_one, symmLimitOp_mem_schatten_iff]; norm_num

end SchattenThreshold

end Papers.arxiv_2604_04257
