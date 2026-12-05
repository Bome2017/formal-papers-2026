module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00201.R1Conditions

import PaperLib.Statistics.OptimalDesign.KieferWolfowitz
import Papers.arxiv_2608_00201.ModelBounds
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Weighted A-Optimal Selection Paths and Deterministic Eigen-Growth

This module develops Loewner inverse antitonicity, the weighted A-optimal sequential selection
predicate, full-rank warm starts from spanning discrimination vectors, and the deterministic
smallest-eigenvalue lower bound for weighted A-optimal item selection under the M2PL model.

## Main declarations

- **Loewner inverse antitonicity**:
  `Papers.«arxiv-2608.00201».posDef_inv_le_inv_of_le`.
- **Weighted A-optimal paths and warm starts**: `Papers.«arxiv-2608.00201».IsWeightedAOptStep`,
  `Papers.«arxiv-2608.00201».IsWeightedAOptFrom`,
  `Papers.«arxiv-2608.00201».m2plCumInfo_posDef_of_ge`,
  `Papers.«arxiv-2608.00201».exists_r1_warmStart_of_spanning`,
  `Papers.«arxiv-2608.00201».exists_weightedAOptFrom`.
- **Deterministic eigen-growth**:
`Papers.«arxiv-2608.00201».m2pl_minEig_lower_bound_of_weightedAOpt`.

## Source correspondence

From `main.tex` (`arXiv:2608.00201`):
- `\label{e:wa-optimal}`: `Papers.«arxiv-2608.00201».IsWeightedAOptStep`,
  `Papers.«arxiv-2608.00201».IsWeightedAOptFrom`.
- Proposition 1 deterministic eigen-growth core:
  `Papers.«arxiv-2608.00201».m2pl_minEig_lower_bound_of_weightedAOpt`.
-/

@[expose] public section

noncomputable section

open Filter Matrix ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00201

/-! ### 1. Loewner Inverse Antitonicity -/

/-- Loewner antitonicity of inversion for positive-definite real matrices:
if `A.PosDef`, `B.PosDef`, and `A ≤ B`, then `B⁻¹ ≤ A⁻¹`. -/
theorem posDef_inv_le_inv_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hle : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.inv.isHermitian.sub hB.inv.isHermitian, fun x ↦ ?_⟩
  have hAt : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hBBinv : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  let v : ι → ℝ := B⁻¹ *ᵥ x
  let u : ι → ℝ := A⁻¹ *ᵥ x - v
  have hAu_nn : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg u
  have hv_le : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
    have h0 := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
    simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using h0
  have hAx : A *ᵥ (A⁻¹ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  have hBx : B *ᵥ v = x := by dsimp only [v]; rw [Matrix.mulVec_mulVec, hBBinv, Matrix.one_mulVec]
  have hcross1 : (A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ v) = x ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt, hAx]
  have hcross2 : v ⬝ᵥ x = x ⬝ᵥ v := dotProduct_comm v x
  have hquad : u ⬝ᵥ (A *ᵥ u) = (A⁻¹ *ᵥ x) ⬝ᵥ x - 2 * (x ⬝ᵥ v) + v ⬝ᵥ (A *ᵥ v) := by
    dsimp only [u]
    rw [Matrix.mulVec_sub, hAx, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross1, hcross2]
    ring
  have hAx_comm : (A⁻¹ *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (A⁻¹ *ᵥ x) := dotProduct_comm _ x
  have hvB_eq : v ⬝ᵥ (B *ᵥ v) = x ⬝ᵥ (B⁻¹ *ᵥ x) := by rw [hBx, hcross2]
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  linarith


/-! ### 2. Weighted A-Optimal Sequence and Full-Rank Warm Start -/

section WeightedAOptSequence

/-- Single step of the weighted A-optimal item-selection rule `\eqref{e:wa-optimal}` at step `t`
evaluated at ability parameter `θ`: `a_next` minimizes `a ↦ Φ_{1, δ}((Λ_t(θ) + I_a(θ))⁻¹)`. -/
def IsWeightedAOptStep {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (δ : ℝ)
    (seq : ℕ → Fin M) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (a_next : Fin M) : Prop :=
  ∀ a : Fin M,
    weightedAOptCriterion δ (m2plCumInfo α b seq t θ + m2plItemInfo α b a_next θ)⁻¹ ≤
      weightedAOptCriterion δ (m2plCumInfo α b seq t θ + m2plItemInfo α b a θ)⁻¹

theorem isWeightedAOptStep_def {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (δ : ℝ)
    (seq : ℕ → Fin M) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (a_next : Fin M) :
    IsWeightedAOptStep α b δ seq t θ a_next =
      (∀ a : Fin M,
        weightedAOptCriterion δ (m2plCumInfo α b seq t θ + m2plItemInfo α b a_next θ)⁻¹ ≤
          weightedAOptCriterion δ (m2plCumInfo α b seq t θ + m2plItemInfo α b a θ)⁻¹) := rfl

@[simp, grind =]
theorem isWeightedAOptStep_iff {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (δ : ℝ)
    (seq : ℕ → Fin M) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (a_next : Fin M) :
    IsWeightedAOptStep α b δ seq t θ a_next ↔
      ∀ a : Fin M,
        weightedAOptCriterion δ (m2plCumInfo α b seq t θ + m2plItemInfo α b a_next θ)⁻¹ ≤
          weightedAOptCriterion δ (m2plCumInfo α b seq t θ + m2plItemInfo α b a θ)⁻¹ := Iff.rfl

/-- Sequence `seq : ℕ → Fin M` satisfying the weighted A-optimal selection rule
`\eqref{e:wa-optimal}` from a full-rank warm-start horizon `t₀ ≥ 1` driven by plug-in
estimates `θ_seq`. -/
def IsWeightedAOptFrom {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (δ : ℝ)
    (t₀ : ℕ) (seq : ℕ → Fin M)
    (θ_seq : ℕ → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : Prop :=
  1 ≤ t₀ ∧
    (∃ θ₀ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N), (m2plCumInfo α b seq t₀ θ₀).PosDef) ∧
    ∀ t, t₀ ≤ t → IsWeightedAOptStep α b δ seq t (θ_seq t) (seq (t + 1))

theorem isWeightedAOptFrom_def {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (δ : ℝ)
    (t₀ : ℕ) (seq : ℕ → Fin M)
    (θ_seq : ℕ → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    IsWeightedAOptFrom α b δ t₀ seq θ_seq =
      (1 ≤ t₀ ∧
        (∃ θ₀ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N), (m2plCumInfo α b seq t₀ θ₀).PosDef) ∧
        ∀ t, t₀ ≤ t → IsWeightedAOptStep α b δ seq t (θ_seq t) (seq (t + 1))) := rfl

@[simp, grind =]
theorem isWeightedAOptFrom_iff {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (δ : ℝ)
    (t₀ : ℕ) (seq : ℕ → Fin M)
    (θ_seq : ℕ → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    IsWeightedAOptFrom α b δ t₀ seq θ_seq ↔
      1 ≤ t₀ ∧
        (∃ θ₀ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N), (m2plCumInfo α b seq t₀ θ₀).PosDef) ∧
        ∀ t, t₀ ≤ t → IsWeightedAOptStep α b δ seq t (θ_seq t) (seq (t + 1)) := Iff.rfl

/-- Positive definiteness of cumulative Fisher information persists for all `t ≥ t₀` and all `θ`.
-/
theorem m2plCumInfo_posDef_of_ge {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (seq : ℕ → J) {t₀ : ℕ}
    {θ₀ : EuclideanSpace ℝ ι} (hpos : (m2plCumInfo α b seq t₀ θ₀).PosDef) :
    ∀ t, t₀ ≤ t → ∀ θ, (m2plCumInfo α b seq t θ).PosDef := by
  intro t ht θ
  induction t, ht using Nat.le_induction with
  | base => exact m2plCumInfo_posDef_of_posDef hpos θ
  | succ k _ ih =>
    rw [m2plCumInfo_succ]
    exact ih.add_posSemidef (m2plItemInfo_posSemidef α b (seq (k + 1)) θ)

/-- **Full-rank warm start from spanning (`AssDimension`)**: when `0 < d_I` and `AssDimension α`,
there exist a warm-start horizon `1 ≤ t₀ ≤ Fintype.card (Fin d_I ⊕ Fin d_N)` and a prefix
sequence `seq_init` whose cumulative Fisher information `m2plCumInfo α b seq_init t₀ θ` is
positive definite for every `θ`. -/
theorem exists_r1_warmStart_of_spanning {d_I d_N M : ℕ} (hdI : 0 < d_I)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (hdim : AssDimension α) :
    ∃ (t₀ : ℕ) (seq_init : ℕ → Fin M),
      1 ≤ t₀ ∧ t₀ ≤ Fintype.card (Fin d_I ⊕ Fin d_N) ∧
      ∀ θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N), (m2plCumInfo α b seq_init t₀ θ).PosDef := by
  classical
  let _ : Nonempty (Fin d_I ⊕ Fin d_N) := ⟨Sum.inl ⟨0, hdI⟩⟩
  let d : ℕ := Fintype.card (Fin d_I ⊕ Fin d_N)
  have hd_pos : 0 < d := Fintype.card_pos
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range α)
  have hs_top : Submodule.span ℝ (Set.range ((↑) : s → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))) =
      ⊤ := by
    simpa [Subtype.range_coe] using hs_span.trans (assDimension_iff.mp hdim)
  let bas : Module.Basis s ℝ (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :=
    Module.Basis.mk hs_li (le_of_eq hs_top.symm)
  have _ : Finite s := Module.Finite.finite_basis bas
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = d := by
    simpa [d, finrank_euclideanSpace] using (Module.finrank_eq_card_basis bas).symm
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose a ha using fun i : Fin d ↦ hs_sub (e i).2
  let seq_init : ℕ → Fin M := fun k ↦
    if hk : 1 ≤ k ∧ k ≤ d then a ⟨k - 1, by omega⟩ else a ⟨0, hd_pos⟩
  refine ⟨d, seq_init, hd_pos, le_rfl, fun θ ↦ ?_⟩
  rw [m2plCumInfo_posDef_iff_span, eq_top_iff]
  intro v _
  refine Submodule.span_mono ?_ (hs_top ▸ Submodule.mem_top : v ∈ _)
  rintro _ ⟨u, rfl⟩
  let i : Fin d := e.symm u
  have hi_mem : i.1 + 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩
  have hseq_eq : seq_init (i.1 + 1) = a i := by
    have hk : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ d := ⟨Nat.succ_pos _, i.isLt⟩
    simp only [seq_init, hk, and_self, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  refine ⟨seq_init (i.1 + 1), ⟨i.1 + 1, hi_mem, rfl⟩, ?_⟩
  rw [hseq_eq, ha i]; simp [i]

private theorem m2plCumInfo_congr_le {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) {seq₁ seq₂ : ℕ → J} {t : ℕ}
    (h : ∀ s, 1 ≤ s → s ≤ t → seq₁ s = seq₂ s) (θ : EuclideanSpace ℝ ι) :
    m2plCumInfo α b seq₁ t θ = m2plCumInfo α b seq₂ t θ := by
  rw [m2plCumInfo_def, m2plCumInfo_def]
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2]

/-- Existence of a weighted A-optimal sequence extending any full-rank warm-start prefix
`seq_init` given `0 < M`. -/
theorem exists_weightedAOptFrom {d_I d_N M : ℕ} (hM : 0 < M)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (δ : ℝ)
    {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (seq_init : ℕ → Fin M)
    {θ₀ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hinit : (m2plCumInfo α b seq_init t₀ θ₀).PosDef)
    (θ_seq : ℕ → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    ∃ seq : ℕ → Fin M, (∀ k ≤ t₀, seq k = seq_init k) ∧
      IsWeightedAOptFrom α b δ t₀ seq θ_seq := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hstep_ex : ∀ (t : ℕ) (cur : ℕ → Fin M) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)),
      ∃ a_next : Fin M, IsWeightedAOptStep α b δ cur t θ a_next := fun t cur θ ↦ by
    obtain ⟨a_min, _, ha_min⟩ := Finset.exists_min_image Finset.univ
      (fun a ↦ weightedAOptCriterion δ (m2plCumInfo α b cur t θ + m2plItemInfo α b a θ)⁻¹)
      Finset.univ_nonempty
    exact ⟨a_min, fun a ↦ ha_min a (Finset.mem_univ a)⟩
  choose step hstep using hstep_ex
  let pref : (n : ℕ) → ℕ → Fin M := Nat.rec seq_init fun n g k ↦
    if k = n + 1 then
      if n + 1 ≤ t₀ then seq_init (n + 1) else step n g (θ_seq n)
    else g k
  let seq : ℕ → Fin M := fun k ↦ pref k k
  have hpref_eq : ∀ n k, k ≤ n → pref n k = seq k := by
    intro n
    induction n with
    | zero => intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; rfl
    | succ m ih =>
      intro k hk; rcases Nat.of_le_succ hk with hkm | rfl
      · simpa only [pref, show k ≠ m + 1 by omega, ↓reduceIte] using ih k hkm
      · rfl
  have hinit_eq : ∀ k ≤ t₀, seq k = seq_init k
    | 0, _ => rfl
    | m + 1, hk => by simp only [seq, pref, ↓reduceIte, hk]
  refine ⟨seq, hinit_eq, ht₀, ⟨θ₀, ?_⟩, fun t ht ↦ ?_⟩
  · rwa [m2plCumInfo_congr_le α b (fun s _ hs ↦ hinit_eq s hs) θ₀]
  · have hseq_t : seq (t + 1) = step t (pref t) (θ_seq t) := by
      dsimp only [seq, pref]; simp only [↓reduceIte, show ¬ (t + 1 ≤ t₀) by omega]
    have hcongr : IsWeightedAOptStep α b δ (pref t) t (θ_seq t) (seq (t + 1)) ↔
        IsWeightedAOptStep α b δ seq t (θ_seq t) (seq (t + 1)) := by
      rw [isWeightedAOptStep_iff, isWeightedAOptStep_iff,
        m2plCumInfo_congr_le α b (fun s _ hs ↦ hpref_eq t s hs) (θ_seq t)]
    rw [← hcongr, hseq_t]; exact hstep t (pref t) (θ_seq t)

end WeightedAOptSequence

/-! ### 3. Deterministic Eigen-Growth under Weighted A-Optimality -/

section EigenGrowth

section SpectralHelpers

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_self_of_norm_eq_one {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) :
    v.ofLp ⬝ᵥ v.ofLp = 1 := by
  have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [← hsq, hv, one_pow]

variable [DecidableEq ι] [Nonempty ι]

private def minEig (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

private lemma minEig_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    0 < minEig A hA.isHermitian := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : ι := e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have heig : minEig A hA.isHermitian = hA.isHermitian.eigenvalues i₀ := by
    simp [i₀, minEig, Matrix.IsHermitian.eigenvalues, e]
  rw [heig]; exact hA.eigenvalues_pos i₀

private lemma minEig_mul_norm_sq_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    minEig A hA * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set bas := hT.eigenvectorBasis finrank_euclideanSpace
  have hparseval : ∑ k : Fin (Fintype.card ι), ‖bas.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [bas.repr_apply_apply] using bas.sum_sq_norm_inner_right x
  have hdiag : ⟪x, A.toEuclideanLin x⟫_ℝ =
      ∑ k : Fin (Fintype.card ι), hA.eigenvalues₀ k * ‖bas.repr x k‖ ^ 2 := by
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real, Matrix.IsHermitian.eigenvalues₀] using
      LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hT
        finrank_euclideanSpace x
  rw [hdiag, ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
    (hA.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := k.isLt; omega)) (sq_nonneg _)

/-- A smallest-eigenvalue lower bound `c ≤ λ_min(A)` implies `c • 1 ≤ A`. -/
theorem smul_one_le_of_minEig_ge {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : c ≤ hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    c • (1 : Matrix ι ι ℝ) ≤ A := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.sub (Matrix.isHermitian_one.smul (star_trivial c)), fun w ↦ ?_⟩
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  have hinner : star w ⬝ᵥ ((A - c • 1) *ᵥ w) = ⟪x, A.toEuclideanLin x⟫_ℝ - c * ‖x‖ ^ 2 := by
    have hAx : star w ⬝ᵥ (A *ᵥ w) = ⟪x, A.toEuclideanLin x⟫_ℝ := by
      rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]; simp [x, star_trivial]
    have h1x : w ⬝ᵥ w = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, dotProduct, Real.norm_eq_abs, sq]
    rw [Matrix.sub_mulVec, dotProduct_sub, hAx, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, star_trivial, h1x]
  rw [hinner, sub_nonneg]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (minEig_mul_norm_sq_le hA x)

private lemma exists_unit_eigenvector_minEig {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ A *ᵥ v.ofLp = minEig A hA • v.ofLp := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : ι := e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have heig : hA.eigenvalues i₀ = minEig A hA := by
    simp [i₀, minEig, Matrix.IsHermitian.eigenvalues, e]
  exact ⟨hA.eigenvectorBasis i₀, hA.eigenvectorBasis.norm_eq_one i₀,
    by rw [← heig]; exact hA.mulVec_eigenvectorBasis i₀⟩

private lemma minEig_le_minEig_of_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hle : A ≤ B) : minEig A hA ≤ minEig B hB := by
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_minEig hB
  have h1 : minEig A hA ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    have hq := minEig_mul_norm_sq_le hA v
    rwa [hv_norm, one_pow, mul_one, ← Matrix.toEuclideanCLM_apply,
      Matrix.inner_toEuclideanCLM] at hq
  have h2 : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ≤ v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
    have h0 := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v.ofLp
    simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using h0
  have h3 : v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = minEig B hB := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul, dotProduct_self_of_norm_eq_one hv_norm, mul_one]
  exact h1.trans (h2.trans_eq h3)

private lemma minEig_smul_pos {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hcA : (c • A).IsHermitian) :
    minEig (c • A) hcA = c * minEig A hA := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_minEig hA
    have hq := minEig_mul_norm_sq_le hcA v
    rw [hv_norm, one_pow, mul_one, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
      Matrix.smul_mulVec, hv_eig, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_self_of_norm_eq_one hv_norm, mul_one] at hq
    simpa [mul_one] using hq
  · obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_minEig hcA
    have hq := minEig_mul_norm_sq_le hA v
    rw [hv_norm, one_pow, mul_one, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM] at hq
    have hc_le : c * minEig A hA ≤ v.ofLp ⬝ᵥ ((c • A) *ᵥ v.ofLp) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hq hc.le
    rw [hv_eig, dotProduct_smul, smul_eq_mul, dotProduct_self_of_norm_eq_one hv_norm,
      mul_one] at hc_le
    exact hc_le

private lemma norm_inv_mulVec_sq_ge_of_eigenvector {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv_norm : ‖v‖ = 1)
    (hv_eig : A *ᵥ v.ofLp = minEig A hA.isHermitian • v.ofLp) (u : EuclideanSpace ℝ ι) :
    ⟪v, u⟫_ℝ ^ 2 / (minEig A hA.isHermitian) ^ 2 ≤ ‖WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp)‖ ^ 2 := by
  have hμ_pos : 0 < minEig A hA.isHermitian := minEig_pos_of_posDef hA
  have hAinv_A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hAinv_v : A⁻¹ *ᵥ v.ofLp = (minEig A hA.isHermitian)⁻¹ • v.ofLp := by
    have h1 := congrArg (A⁻¹ *ᵥ ·) hv_eig
    rw [Matrix.mulVec_mulVec, hAinv_A, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg ((minEig A hA.isHermitian)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul] at h2; exact h2.symm
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  have hinner : ⟪v, WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp)⟫_ℝ =
      (minEig A hA.isHermitian)⁻¹ * ⟪v, u⟫_ℝ := by
    have hdot : v.ofLp ⬝ᵥ (A⁻¹ *ᵥ u.ofLp) = (minEig A hA.isHermitian)⁻¹ * (v.ofLp ⬝ᵥ u.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAinv_symm, hAinv_v,
        smul_dotProduct, smul_eq_mul]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hdot
  have hcs : |⟪v, WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp)⟫_ℝ| ≤ ‖WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp)‖ := by
    simpa [hv_norm] using abs_real_inner_le_norm v (WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp))
  rw [hinner, abs_mul, abs_of_pos (inv_pos.mpr hμ_pos)] at hcs
  have hsq : ((minEig A hA.isHermitian)⁻¹ * |⟪v, u⟫_ℝ|) ^ 2 ≤
      ‖WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hcs 2
  rwa [mul_pow, inv_pow, sq_abs, ← div_eq_inv_mul] at hsq

private lemma norm_inv_mulVec_sq_le_inv_minEig_mul_quadForm {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (u : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp)‖ ^ 2 ≤
      (minEig A hA.isHermitian)⁻¹ * (u.ofLp ⬝ᵥ (A⁻¹ *ᵥ u.ofLp)) := by
  have hμ_pos : 0 < minEig A hA.isHermitian := minEig_pos_of_posDef hA
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp)
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hAw : A *ᵥ w.ofLp = u.ofLp := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  have hq : minEig A hA.isHermitian * ‖w‖ ^ 2 ≤ u.ofLp ⬝ᵥ (A⁻¹ *ᵥ u.ofLp) := by
    have h1 := minEig_mul_norm_sq_le hA.isHermitian w
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM, hAw] at h1
    simpa only [star_trivial, dotProduct_comm w.ofLp u.ofLp] using h1
  exact (le_inv_mul_iff₀ hμ_pos).mpr hq

private lemma det_le_minEig_mul_pow_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {B : ℝ} (hB : ‖A‖ ≤ B) :
    A.det ≤ minEig A hA.isHermitian * B ^ (Fintype.card ι - 1) := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image Finset.univ hA.isHermitian.eigenvalues Finset.univ_nonempty
  have hmin_eq : minEig A hA.isHermitian = hA.isHermitian.eigenvalues i₀ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let i₁ : ι := e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hle1 : hA.isHermitian.eigenvalues i₀ ≤ hA.isHermitian.eigenvalues i₁ :=
      hi₀ i₁ (Finset.mem_univ i₁)
    have hle2 : minEig A hA.isHermitian ≤ hA.isHermitian.eigenvalues i₀ := by
      dsimp only [minEig]
      have hmin := hA.isHermitian.eigenvalues₀_antitone (a := e.symm i₀)
        (b := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
        (by rw [Fin.le_def]; dsimp; have := (e.symm i₀).isLt; omega)
      simpa [Matrix.IsHermitian.eigenvalues, e] using hmin
    have hi₁_eq : hA.isHermitian.eigenvalues i₁ = minEig A hA.isHermitian := by
      simp [i₁, minEig, Matrix.IsHermitian.eigenvalues, e]
    linarith
  have heig_le : ∀ i : ι, hA.isHermitian.eigenvalues i ≤ B := fun i ↦ by
    have hnorm := hA.isHermitian.l2_opNorm_eq_norm_eigenvalues
    have hi := norm_le_pi_norm hA.isHermitian.eigenvalues i
    rw [← hnorm, Real.norm_eq_abs, abs_of_pos (hA.eigenvalues_pos i)] at hi
    exact hi.trans hB
  have hdet : A.det = ∏ i : ι, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  rw [hdet, hmin_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  refine mul_le_mul_of_nonneg_left ?_ (hA.eigenvalues_pos i₀).le
  calc ∏ i ∈ Finset.univ.erase i₀, hA.isHermitian.eigenvalues i
      ≤ ∏ _i ∈ Finset.univ.erase i₀, B :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hA.eigenvalues_pos i).le) (fun i _ ↦ heig_le i)
    _ = B ^ (Finset.univ.erase i₀).card := Finset.prod_const B
    _ = B ^ (Fintype.card ι - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]

private lemma det_ge_minEig_pow_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    minEig A hA.isHermitian ^ Fintype.card ι ≤ A.det := by
  have hdet : A.det = ∏ i : ι, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  have hle : ∀ i : ι, minEig A hA.isHermitian ≤ hA.isHermitian.eigenvalues i := fun i ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have hmin := hA.isHermitian.eigenvalues₀_antitone (a := e.symm i)
      (b := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
      (by rw [Fin.le_def]; dsimp; have := (e.symm i).isLt; omega)
    simpa [minEig, Matrix.IsHermitian.eigenvalues, e] using hmin
  rw [hdet, ← Finset.card_univ (α := ι), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (minEig_pos_of_posDef hA).le) (fun i _ ↦ hle i)

end SpectralHelpers

section EigenGrowthProof

/-- Exact rank-one drop identity for scalar-weighted outer-product updates `Λ + w u uᵀ`. -/
theorem one_step_weighted_drop {d_I d_N : ℕ} (δ : ℝ)
    {Λ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hΛ : Λ.PosDef)
    {w : ℝ} (hw : 0 ≤ w) (u : Fin d_I ⊕ Fin d_N → ℝ) :
    weightedAOptCriterion δ Λ⁻¹ -
        weightedAOptCriterion δ (Λ + w • Matrix.vecMulVec u u)⁻¹ =
      (w * ((Λ⁻¹ *ᵥ u) ⬝ᵥ (weightSqDiag d_I d_N δ *ᵥ (Λ⁻¹ *ᵥ u)))) /
        (1 + w * (u ⬝ᵥ (Λ⁻¹ *ᵥ u))) := by
  have hvec : Matrix.vecMulVec (Real.sqrt w • u) (Real.sqrt w • u) =
      w • Matrix.vecMulVec u u := by
    ext i k
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hw]
  have hdrop := weightedAOpt_inv_sub_rankOne δ hΛ (Real.sqrt w • u)
  rw [hvec] at hdrop
  rw [hdrop, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc (Real.sqrt w), ← mul_assoc (Real.sqrt w), Real.mul_self_sqrt hw]

private lemma quadForm_weightSqDiag_bounds {d_I d_N : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1)
    (v : Fin d_I ⊕ Fin d_N → ℝ) :
    δ * ‖WithLp.toLp 2 v‖ ^ 2 ≤ v ⬝ᵥ (weightSqDiag d_I d_N δ *ᵥ v) ∧
      v ⬝ᵥ (weightSqDiag d_I d_N δ *ᵥ v) ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hquad : v ⬝ᵥ (weightSqDiag d_I d_N δ *ᵥ v) =
      ∑ i : Fin d_I ⊕ Fin d_N, Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ) i * v i ^ 2 := by
    simp only [dotProduct, weightSqDiag_def, Matrix.mulVec_diagonal, pow_two]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d_I ⊕ Fin d_N, v i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hquad, hnorm, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (sq_nonneg _) ?_⟩
  · cases i <;> [exact hδ1; exact le_rfl]
  · cases i <;> [exact le_rfl; exact hδ1]

private lemma m2plCumInfo_sandwich {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ) (seq : ℕ → Fin M)
    (t : ℕ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) {m₁ m₂ : ℝ}
    (hm : ∀ a, m₁ ≤ m2plScalarFisher α b a θ ∧ m2plScalarFisher α b a θ ≤ m₂) :
    m₁ • empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t ≤
        (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ ∧
      (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ ≤
        m₂ • empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have hrew : ∀ c : ℝ,
      (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ - c • empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t =
        (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, (m2plScalarFisher α b (seq s) θ - c) •
          Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp := fun c ↦ by
    simp only [empiricalInfoMatrix_def, elemInfoMatrix_def, m2plCumInfo_def, m2plItemInfo_def,
      Finset.smul_sum, smul_smul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← sub_smul]; congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [hrew m₁]
    exact (Matrix.posSemidef_sum _ fun s _ ↦ (Matrix.posSemidef_vecMulVec_self_star _).smul
      (sub_nonneg.mpr (hm (seq s)).1)).smul (inv_nonneg.mpr (Nat.cast_nonneg t))
  · have h2 : m₂ • empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t -
        (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ =
        (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, (m₂ - m2plScalarFisher α b (seq s) θ) •
          Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp := by
      have h := hrew m₂
      rw [← neg_sub, h, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [← neg_smul, neg_sub]
    rw [h2]
    exact (Matrix.posSemidef_sum _ fun s _ ↦ (Matrix.posSemidef_vecMulVec_self_star _).smul
      (sub_nonneg.mpr (hm (seq s)).2)).smul (inv_nonneg.mpr (Nat.cast_nonneg t))

private lemma scalar_drop_subcase_le_C {c_0 C s X m₁ m₂ t d_n : ℝ}
    (hc_0 : 0 < c_0) (hC : 0 < C) (hs : 0 < s) (hsC : s ≤ C) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ht : 0 < t) (hX : 0 ≤ X)
    (h1 : c_0 / (s * (s + C)) ≤ (X / (1 + X)) / s)
    (h2 : X ≤ (m₂ / m₁) * (d_n / t)) :
    (m₁ / m₂) * min (c_0 / (2 * C)) (1 / 2) ≤ d_n / t := by
  have hX_frac : c_0 / (2 * C) ≤ X / (1 + X) := by
    have hm := mul_le_mul_of_nonneg_right h1 hs.le
    have hL : c_0 / (s * (s + C)) * s = c_0 / (s + C) := by
      field_simp [hs.ne', (by positivity : 0 < s + C).ne']
    rw [hL, div_mul_cancel₀ _ hs.ne'] at hm
    exact (div_le_div_of_nonneg_left hc_0.le (by positivity) (by linarith)).trans hm
  set η : ℝ := min (c_0 / (2 * C)) (1 / 2)
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  have hη_X : η ≤ X := by
    have h3 : η * (1 + X) ≤ X :=
      (le_div_iff₀ (by positivity : 0 < 1 + X)).mp ((min_le_left _ _).trans hX_frac)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left (hη_X.trans h2) (div_nonneg hm₁.le hm₂.le)
  have hcancel : (m₁ / m₂) * ((m₂ / m₁) * (d_n / t)) = d_n / t := by
    field_simp [hm₁.ne', hm₂.ne']
  exact hmul.trans_eq hcancel

private lemma scalar_drop_subcase_gt_C {c_0 C s t μ_min m₁ m₂ d R_n d_n ε₀ : ℝ}
    (hc_0 : 0 < c_0) (hC : 0 ≤ C) (hs : 0 < s) (hsC : C < s) (ht : 0 < t) (hμ : 0 < μ_min)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 ≤ d) (hs_eq : s = t * μ_min)
    (hε_eq : ε₀ = (m₁ * c_0) / (4 * m₂ ^ 2 * (d + 1))) (hμ_le : μ_min ≤ m₂ * ε₀)
    (h1 : c_0 / (s * (s + C)) ≤ m₂ * R_n / (t * s)) (h2 : R_n ≤ m₁⁻¹ * d_n) :
    2 * (d + 1) ≤ d_n := by
  have hlt : c_0 / (2 * s) ≤ c_0 / (s + C) :=
    div_le_div_of_nonneg_left hc_0.le (by positivity) (by linarith)
  have hm := mul_le_mul_of_nonneg_right h1 hs.le
  have hL : c_0 / (s * (s + C)) * s = c_0 / (s + C) := by
    field_simp [hs.ne', (by positivity : 0 < s + C).ne']
  have hR : m₂ * R_n / (t * s) * s = m₂ * R_n / t := by field_simp [hs.ne', ht.ne']
  rw [hL, hR] at hm
  have h3 : c_0 / (2 * s) ≤ m₂ * R_n / t := hlt.trans hm
  have hm2 := mul_le_mul_of_nonneg_right h3 ht.le
  have hL2 : c_0 / (2 * s) * t = c_0 / (2 * μ_min) := by
    rw [hs_eq]; field_simp [ht.ne', hμ.ne']
  rw [hL2, div_mul_cancel₀ _ ht.ne'] at hm2
  have hR_ge : c_0 / (2 * m₂ * μ_min) ≤ R_n :=
    ((div_le_iff₀ hm₂).mpr (by linarith)).trans_eq' (by ring)
  have hd_ge1 : m₁ * (c_0 / (2 * m₂ * μ_min)) ≤ d_n := by
    have hmul := mul_le_mul_of_nonneg_left (hR_ge.trans h2) hm₁.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm₁.ne', one_mul] at hmul
  have hden : 0 < 2 * m₂ * μ_min := by positivity
  have hmul_ε := mul_le_mul_of_nonneg_left hμ_le (by positivity : 0 ≤ 4 * m₂ * (d + 1))
  have hε_id : 4 * m₂ * (d + 1) * (m₂ * ε₀) = m₁ * c_0 := by
    rw [hε_eq]; field_simp [hm₂.ne', (by positivity : 0 < d + 1).ne']
  have hd_ge2 : 2 * (d + 1) ≤ m₁ * (c_0 / (2 * m₂ * μ_min)) := by
    rw [← mul_div_assoc]; exact (le_div_iff₀ hden).mpr (by linarith)
  exact hd_ge2.trans hd_ge1

private lemma log_det_step_pos_of_const_div {d t : ℝ} (ht : 0 < t) (hd_nn : 0 ≤ d) {c d_n : ℝ}
    (hc : 0 < c) (hd_n : c ≤ d_n / t) (hN : 2 * d / Real.log (1 + c) < t) :
    0 < -d * Real.log (1 + t⁻¹) + Real.log (1 + d_n / t) := by
  have hlog1 : Real.log (1 + t⁻¹) ≤ t⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t⁻¹)]
  have hmul_log : d * Real.log (1 + t⁻¹) ≤ d * t⁻¹ := mul_le_mul_of_nonneg_left hlog1 hd_nn
  have hlog_ge : Real.log (1 + c) ≤ Real.log (1 + d_n / t) :=
    Real.log_le_log (by positivity) (add_le_add_right hd_n 1)
  have hlogc_pos : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  have hd_lt : d * t⁻¹ < Real.log (1 + c) / 2 := by
    have h1 := (div_lt_iff₀ hlogc_pos).mp hN
    rw [mul_inv_lt_iff₀ ht]; linarith
  linarith

private lemma log_det_step_pos_of_large_quad {d t d_n : ℝ} (ht : 0 < t) (hd_nn : 0 ≤ d)
    (hd_n : 2 * (d + 1) ≤ d_n) (hN : 2 * (d + 1) ≤ t) :
    0 < -d * Real.log (1 + t⁻¹) + Real.log (1 + d_n / t) := by
  have hlog1 : Real.log (1 + t⁻¹) ≤ t⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t⁻¹)]
  let u : ℝ := 2 * (d + 1) / t
  have hu_pos : 0 < u := by positivity
  have hu_le1 : u ≤ 1 := (div_le_one ht).mpr hN
  have hmon : Real.log (1 + u) ≤ Real.log (1 + d_n / t) :=
    Real.log_le_log (by positivity) (add_le_add_right (div_le_div_of_nonneg_right hd_n ht.le) 1)
  have hlog_inv : u / (1 + u) ≤ Real.log (1 + u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1 + u))
    rw [Real.log_inv] at h
    have heq : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by
      field_simp [(by positivity : 0 < 1 + u).ne']; ring
    linarith
  have hhalf : (d + 1) * t⁻¹ ≤ u / (1 + u) := by
    have h1 : u / 2 ≤ u / (1 + u) :=
      div_le_div_of_nonneg_left hu_pos.le (by positivity) (by linarith)
    have h2 : u / 2 = (d + 1) * t⁻¹ := by dsimp only [u]; ring
    linarith
  have hcomb : (d + 1) * t⁻¹ ≤ Real.log (1 + d_n / t) := (hhalf.trans hlog_inv).trans hmon
  nlinarith [inv_pos.mpr ht]

private lemma eigen_step_log_det_pos {d_I d_N M : ℕ} [Nonempty (Fin d_I ⊕ Fin d_N)]
    {δ m₁ m₂ γ κ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hγ : 0 < γ) (hκ : 0 < κ)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (hγ_b : ∀ a, ‖α a‖ ≤ γ)
    (hκ_b : ∀ v : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N), ‖v‖ = 1 →
      ∃ a₀ : Fin M, κ ≤ ⟪α a₀, v⟫_ℝ ^ 2)
    {seq : ℕ → Fin M} {t : ℕ} (ht : 1 ≤ t)
    {θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hm_b : ∀ a, m₁ ≤ m2plScalarFisher α b a θ ∧ m2plScalarFisher α b a θ ≤ m₂)
    (hG_pd : (empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t).PosDef)
    (hstep : IsWeightedAOptStep α b δ seq t θ (seq (t + 1)))
    (hN₁ : 2 * (Fintype.card (Fin d_I ⊕ Fin d_N) : ℝ) /
      Real.log (1 + (m₁ / m₂) * min (m₁ * δ * κ / (2 * (m₂ * γ * Real.sqrt κ))) (1 / 2)) <
      (t : ℝ))
    (hN₂ : 2 * ((Fintype.card (Fin d_I ⊕ Fin d_N) : ℝ) + 1) ≤ (t : ℝ))
    (hmin_le : minEig (empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t) hG_pd.isHermitian ≤
      (m₁ * (m₁ * δ * κ)) / (4 * m₂ ^ 2 * ((Fintype.card (Fin d_I ⊕ Fin d_N) : ℝ) + 1))) :
    0 < Real.log (empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq (t + 1)).det -
      Real.log (empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t).det := by
  let d : ℝ := Fintype.card (Fin d_I ⊕ Fin d_N)
  let c_0 : ℝ := m₁ * δ * κ
  let C : ℝ := m₂ * γ * Real.sqrt κ
  let c_sub1 : ℝ := (m₁ / m₂) * min (c_0 / (2 * C)) (1 / 2)
  let ε₀ : ℝ := (m₁ * c_0) / (4 * m₂ ^ 2 * (d + 1))
  let G : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
    empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t
  let Gt : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
    (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hm₁₂
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hGt_sandwich : m₁ • G ≤ Gt ∧ Gt ≤ m₂ • G :=
    m2plCumInfo_sandwich α b seq t θ hm_b
  have hGt_pd : Gt.PosDef := by
    have hm1G : (m₁ • G).PosDef := hG_pd.smul hm₁
    have hadd : m₁ • G + (Gt - m₁ • G) = Gt := add_sub_cancel _ _
    rw [← hadd]; exact hm1G.add_posSemidef (Matrix.le_iff.mp hGt_sandwich.1)
  have hinv_le : Gt⁻¹ ≤ m₁⁻¹ • G⁻¹ := by
    have h1 := posDef_inv_le_inv_of_le (hG_pd.smul hm₁) hGt_pd hGt_sandwich.1
    have hinv_smul : (m₁ • G)⁻¹ = m₁⁻¹ • G⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hm₁.ne', one_smul,
        Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne')]
    rwa [hinv_smul] at h1
  have hμ_le : minEig Gt hGt_pd.isHermitian ≤ m₂ * ε₀ := by
    have hm₂G_herm : (m₂ • G).IsHermitian := hG_pd.isHermitian.smul (star_trivial m₂)
    have hle := minEig_le_minEig_of_le hGt_pd.isHermitian hm₂G_herm hGt_sandwich.2
    rw [minEig_smul_pos hG_pd.isHermitian hm₂ hm₂G_herm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hmin_le hm₂.le)
  set μ_min := minEig Gt hGt_pd.isHermitian
  have hμ_pos : 0 < μ_min := minEig_pos_of_posDef hGt_pd
  obtain ⟨v_min, hv_norm, hv_eig⟩ := exists_unit_eigenvector_minEig hGt_pd.isHermitian
  obtain ⟨a₀, ha₀⟩ := hκ_b v_min hv_norm
  have hΛ_eq : m2plCumInfo α b seq t θ = (t : ℝ) • Gt := by
    dsimp only [Gt]; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  have hΛ_pd : (m2plCumInfo α b seq t θ).PosDef := hΛ_eq ▸ hGt_pd.smul ht_pos
  have hΛ_inv : (m2plCumInfo α b seq t θ)⁻¹ = (t : ℝ)⁻¹ • Gt⁻¹ := by
    rw [hΛ_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
      Matrix.mul_nonsing_inv Gt (isUnit_iff_ne_zero.mpr hGt_pd.det_pos.ne')]
  let drop : Fin M → ℝ := fun a ↦
    weightedAOptCriterion δ (m2plCumInfo α b seq t θ)⁻¹ -
      weightedAOptCriterion δ (m2plCumInfo α b seq t θ + m2plItemInfo α b a θ)⁻¹
  have hdrop_eq : ∀ a : Fin M,
      let w := m2plScalarFisher α b a θ
      let u := Gt⁻¹ *ᵥ (α a).ofLp
      let Q := u ⬝ᵥ (weightSqDiag d_I d_N δ *ᵥ u)
      let R := (α a).ofLp ⬝ᵥ u
      drop a = (w * Q) / ((t : ℝ) ^ 2 + (t : ℝ) * (w * R)) := fun a ↦ by
    dsimp only [drop]
    rw [m2plItemInfo_def, one_step_weighted_drop δ hΛ_pd (m2plScalarFisher_nonneg α b a θ), hΛ_inv,
      Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [ht_pos.ne']
  let a_next := seq (t + 1)
  have hopt_drop : drop a₀ ≤ drop a_next := sub_le_sub_left (hstep a₀) _
  let u₀ := Gt⁻¹ *ᵥ (α a₀).ofLp
  let Q₀ := u₀ ⬝ᵥ (weightSqDiag d_I d_N δ *ᵥ u₀)
  let R₀ := (α a₀).ofLp ⬝ᵥ u₀
  let w₀ := m2plScalarFisher α b a₀ θ
  have hw₀_pos : 0 < w₀ := lt_of_lt_of_le hm₁ (hm_b a₀).1
  have hR₀_nn : 0 ≤ R₀ := by
    simpa [R₀, star_trivial] using hGt_pd.inv.posSemidef.dotProduct_mulVec_nonneg (α a₀).ofLp
  have hu₀_norm : Real.sqrt κ / μ_min ≤ ‖WithLp.toLp 2 u₀‖ := by
    have hge := norm_inv_mulVec_sq_ge_of_eigenvector hGt_pd hv_norm hv_eig (α a₀)
    have ha₀' : κ ≤ ⟪v_min, α a₀⟫_ℝ ^ 2 := by simpa only [real_inner_comm] using ha₀
    have hdiv : κ / μ_min ^ 2 ≤ ‖WithLp.toLp 2 u₀‖ ^ 2 :=
      (div_le_div_of_nonneg_right ha₀' (sq_nonneg μ_min)).trans hge
    have hsq : (Real.sqrt κ / μ_min) ^ 2 ≤ ‖WithLp.toLp 2 u₀‖ ^ 2 := by
      rwa [div_pow, Real.sq_sqrt hκ.le]
    nlinarith [div_nonneg (Real.sqrt_nonneg κ) hμ_pos.le, norm_nonneg (WithLp.toLp 2 u₀)]
  have hR₀_le : R₀ ≤ γ * ‖WithLp.toLp 2 u₀‖ := by
    have hcs := (abs_real_inner_le_norm (α a₀) (WithLp.toLp 2 u₀)).trans
      (mul_le_mul_of_nonneg_right (hγ_b a₀) (norm_nonneg _))
    have hdot : R₀ = ⟪α a₀, WithLp.toLp 2 u₀⟫_ℝ := by
      simp [R₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hdot]; exact (le_abs_self _).trans hcs
  let s : ℝ := (t : ℝ) * μ_min
  have hs_pos : 0 < s := mul_pos ht_pos hμ_pos
  have hdrop_a₀_ge : c_0 / (s * (s + C)) ≤ drop a₀ := by
    rw [hdrop_eq a₀]
    set x := ‖WithLp.toLp 2 u₀‖
    have hnum_ge : m₁ * (δ * x ^ 2) ≤ w₀ * Q₀ :=
      mul_le_mul (hm_b a₀).1 (quadForm_weightSqDiag_bounds hδ1 u₀).1 (by positivity) hw₀_pos.le
    have hden_le : (t : ℝ) ^ 2 + (t : ℝ) * (w₀ * R₀) ≤ (t : ℝ) ^ 2 + (t : ℝ) * (m₂ * γ * x) := by
      have hwR : w₀ * R₀ ≤ m₂ * (γ * x) := mul_le_mul (hm_b a₀).2 hR₀_le hR₀_nn hm₂.le
      nlinarith
    have hmon_x : c_0 / (s * (s + C)) ≤
        (m₁ * (δ * x ^ 2)) / ((t : ℝ) ^ 2 + (t : ℝ) * (m₂ * γ * x)) := by
      have hden_pos : 0 < (t : ℝ) ^ 2 + (t : ℝ) * (m₂ * γ * x) := by positivity
      have hLHS_eq : c_0 / (s * (s + C)) =
          (m₁ * (δ * (Real.sqrt κ / μ_min) ^ 2)) /
            ((t : ℝ) ^ 2 + (t : ℝ) * (m₂ * γ * (Real.sqrt κ / μ_min))) := by
        dsimp only [c_0, C, s]
        rw [div_pow, Real.sq_sqrt hκ.le]; field_simp [ht_pos.ne', hμ_pos.ne']
      rw [hLHS_eq, div_le_div_iff₀ (by positivity) hden_pos]
      set y := Real.sqrt κ / μ_min
      have hy0 : 0 ≤ y := div_nonneg (Real.sqrt_nonneg κ) hμ_pos.le
      have hdiff : 0 ≤ x - y := sub_nonneg.mpr hu₀_norm
      have hx0 : 0 ≤ x := hy0.trans hu₀_norm
      have hquad : m₁ * δ * ((t : ℝ) ^ 2 * (x ^ 2 - y ^ 2) +
          (t : ℝ) * m₂ * γ * x * y * (x - y)) ≥ 0 := by
        have h1 : 0 ≤ (t : ℝ) ^ 2 * (x ^ 2 - y ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
        have h2 : 0 ≤ (t : ℝ) * m₂ * γ * x * y * (x - y) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht_pos.le hm₂.le)
            hγ.le) hx0) hy0) hdiff
        exact mul_nonneg (mul_nonneg hm₁.le hδ0.le) (add_nonneg h1 h2)
      nlinarith
    have hden_a₀_pos : 0 < (t : ℝ) ^ 2 + (t : ℝ) * (w₀ * R₀) :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos ht_pos)
        (mul_nonneg ht_pos.le (mul_nonneg hw₀_pos.le hR₀_nn))
    have hQ₀_nn : 0 ≤ Q₀ := by
      simpa [Q₀, star_trivial] using
        (weightSqDiag_posDef hδ0).posSemidef.dotProduct_mulVec_nonneg u₀
    exact hmon_x.trans (div_le_div₀ (mul_nonneg hw₀_pos.le hQ₀_nn) hnum_ge hden_a₀_pos hden_le)
  let u_n := Gt⁻¹ *ᵥ (α a_next).ofLp
  let Q_n := u_n ⬝ᵥ (weightSqDiag d_I d_N δ *ᵥ u_n)
  let R_n := (α a_next).ofLp ⬝ᵥ u_n
  let w_n := m2plScalarFisher α b a_next θ
  have hw_n_pos : 0 < w_n := lt_of_lt_of_le hm₁ (hm_b a_next).1
  have hR_n_nn : 0 ≤ R_n := by
    simpa [R_n, star_trivial] using hGt_pd.inv.posSemidef.dotProduct_mulVec_nonneg (α a_next).ofLp
  have hQ_n_le : Q_n ≤ μ_min⁻¹ * R_n :=
    (quadForm_weightSqDiag_bounds hδ1 u_n).2.trans
      (norm_inv_mulVec_sq_le_inv_minEig_mul_quadForm hGt_pd (α a_next))
  let d_n : ℝ := (α a_next).ofLp ⬝ᵥ (G⁻¹ *ᵥ (α a_next).ofLp)
  have hR_n_le_d : R_n ≤ m₁⁻¹ * d_n := by
    have hquad := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg (α a_next).ofLp
    simpa [R_n, d_n, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using hquad
  have hdrop_next_le_A : drop a_next ≤ m₂ * R_n / ((t : ℝ) * s) := by
    rw [hdrop_eq a_next]
    have hden_ge : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 + (t : ℝ) * (w_n * R_n) := by
      linarith [mul_nonneg ht_pos.le (mul_nonneg hw_n_pos.le hR_n_nn)]
    have hnum_le : w_n * Q_n ≤ m₂ * (μ_min⁻¹ * R_n) :=
      mul_le_mul (hm_b a_next).2 hQ_n_le (by
        simpa [Q_n, star_trivial] using
          ((weightSqDiag_posDef hδ0).posSemidef.dotProduct_mulVec_nonneg u_n)) hm₂.le
    calc (w_n * Q_n) / ((t : ℝ) ^ 2 + (t : ℝ) * (w_n * R_n))
        ≤ (m₂ * (μ_min⁻¹ * R_n)) / (t : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos ht_pos) hden_ge
      _ = m₂ * R_n / ((t : ℝ) * s) := by dsimp only [s]; field_simp [ht_pos.ne', hμ_pos.ne']
  let X : ℝ := w_n * R_n / (t : ℝ)
  have hdrop_next_le_B : drop a_next ≤ (X / (1 + X)) / s := by
    rw [hdrop_eq a_next]
    have hnum_le : w_n * Q_n ≤ w_n * (μ_min⁻¹ * R_n) :=
      mul_le_mul_of_nonneg_left hQ_n_le hw_n_pos.le
    have hid : (w_n * (μ_min⁻¹ * R_n)) / ((t : ℝ) ^ 2 + (t : ℝ) * (w_n * R_n)) =
        (X / (1 + X)) / s := by dsimp only [X, s]; field_simp [ht_pos.ne', hμ_pos.ne']
    have hden_pos : 0 < (t : ℝ) ^ 2 + (t : ℝ) * (w_n * R_n) :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos ht_pos)
        (mul_nonneg ht_pos.le (mul_nonneg hw_n_pos.le hR_n_nn))
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans_eq hid
  have hlog_eq : Real.log (empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq (t + 1)).det -
      Real.log (empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t).det =
      -d * Real.log (1 + (t : ℝ)⁻¹) + Real.log (1 + d_n / (t : ℝ)) := by
    simpa [d, d_n, elemInfoMatrix_def] using
      log_det_empiricalInfoMatrix_succ_sub (fun a ↦ (α a).ofLp) seq ht hG_pd
  rw [hlog_eq]
  by_cases hsC : s ≤ C
  · have hX_le : X ≤ (m₂ / m₁) * (d_n / (t : ℝ)) := by
      dsimp only [X]; rw [show (m₂ / m₁) * (d_n / (t : ℝ)) = m₂ * (m₁⁻¹ * d_n) / (t : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (hm_b a_next).2 hR_n_le_d hR_n_nn hm₂.le) ht_pos.le
    have hd_div := scalar_drop_subcase_le_C (by positivity) (by positivity) hs_pos hsC hm₁ hm₂
      ht_pos (by positivity) ((hdrop_a₀_ge.trans hopt_drop).trans hdrop_next_le_B) hX_le
    exact log_det_step_pos_of_const_div ht_pos (Nat.cast_nonneg _)
      (mul_pos (div_pos hm₁ hm₂) (lt_min (by positivity) (by norm_num))) hd_div hN₁
  · push Not at hsC
    have hd_n_ge := scalar_drop_subcase_gt_C (by positivity) (by positivity) hs_pos hsC ht_pos
      hμ_pos hm₁ hm₂ (Nat.cast_nonneg _) rfl rfl hμ_le
      ((hdrop_a₀_ge.trans hopt_drop).trans hdrop_next_le_A) hR_n_le_d
    exact log_det_step_pos_of_large_quad ht_pos (Nat.cast_nonneg _) hd_n_ge hN₂

private lemma empiricalInfoMatrix_vecMulVec_ge_ratio {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (seq : ℕ → Fin M)
    {t₀ t : ℕ} (ht₀ : 1 ≤ t₀) (ht : t₀ ≤ t) :
    ((t₀ : ℝ) / (t : ℝ)) • empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t₀ ≤
      empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t := by
  rw [Matrix.le_iff]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (lt_of_lt_of_le ht₀ ht)
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  have hsub : Finset.Icc 1 t₀ ⊆ Finset.Icc 1 t := Finset.Icc_subset_Icc_right ht
  have hrew : empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t -
      ((t₀ : ℝ) / (t : ℝ)) • empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t₀ =
      (t : ℝ)⁻¹ • (∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp -
        ∑ s ∈ Finset.Icc 1 t₀, Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp) := by
    simp only [empiricalInfoMatrix_def, elemInfoMatrix_def, smul_smul, smul_sub]
    congr 2; field_simp [ht_pos.ne', ht₀_pos.ne']
  rw [hrew, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  exact (Matrix.posSemidef_sum _ fun s _ ↦
    Matrix.posSemidef_vecMulVec_self_star (α (seq s)).ofLp).smul (inv_nonneg.mpr ht_pos.le)

/-- **Deterministic eigen-growth under weighted A-optimality
(`m2pl_minEig_lower_bound_of_weightedAOpt`)**: for any compact `Θ`, spanning `α` (`AssDimension α`),
`0 < δ ≤ 1`, and positive-definite initial design `G₀` at `t₀ ≥ 1`, there exist explicit constants
`m₁ > 0` and `c_G > 0` (depending only on `d, M, δ, Θ, α, b, t₀, G₀`) such that for ANY parameter
sequence `θ_seq` in `Θ` and ANY sequence `seq` satisfying `IsWeightedAOptFrom α b δ t₀ seq θ_seq`
with initial average design `G₀`, for all `t ≥ t₀`:
`c_G • 1 ≤ t⁻¹ • ∑ s ∈ Finset.Icc 1 t, Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp`, and
`m₁ * c_G ≤ λ_min (t⁻¹ • m2plCumInfo α b seq t θ)` for all `θ ∈ Θ`. -/
theorem m2pl_minEig_lower_bound_of_weightedAOpt {d_I d_N M : ℕ} (hdI : 0 < d_I) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))} (hΘ : IsCompact Θ)
    (hdim : AssDimension α) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    {G₀ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hG₀ : G₀.PosDef) :
    ∃ m₁ c_G : ℝ, 0 < m₁ ∧ 0 < c_G ∧
      (∀ a, ∀ θ ∈ Θ, m₁ ≤ m2plScalarFisher α b a θ) ∧
      ∀ (θ_seq : ℕ → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (seq : ℕ → Fin M),
        (∀ t, θ_seq t ∈ Θ) → IsWeightedAOptFrom α b δ t₀ seq θ_seq →
        (t₀ : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t₀,
            Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp = G₀ →
        ∀ t, t₀ ≤ t →
          c_G • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤
            (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t,
              Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp ∧
          ∀ θ ∈ Θ, m₁ * c_G ≤
            ((m2plCumInfo_isHermitian α b seq t θ).smul (star_trivial (t : ℝ)⁻¹)).eigenvalues₀
              ⟨Fintype.card (Fin d_I ⊕ Fin d_N) - 1,
                Nat.sub_lt (by simp; omega) Nat.one_pos⟩ := by
  classical
  have _ : Nonempty (Fin d_I ⊕ Fin d_N) := ⟨Sum.inl ⟨0, hdI⟩⟩
  have hS_pd : (∑ a : Fin M, Matrix.vecMulVec (α a).ofLp (α a).ofLp).PosDef :=
    (assDimension_iff_posDef_sum_vecMulVec α).mp hdim
  have hM_pos : 0 < M := by
    by_contra h0; have hM0 : M = 0 := by omega
    subst hM0; have hzero : (∑ a : Fin 0, Matrix.vecMulVec (α a).ofLp (α a).ofLp) = 0 :=
      Finset.sum_empty
    rw [hzero] at hS_pd; exact (hS_pd.diag_pos (i := Sum.inl ⟨0, hdI⟩)).ne rfl
  let hα_bdd : ∀ a : Fin M, ‖α a‖ ≤ ∑ k : Fin M, ‖α k‖ := fun a ↦
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (α k)) (Finset.mem_univ a)
  let hb_bdd : ∀ a : Fin M, |b a| ≤ ∑ k : Fin M, |b k| := fun a ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_univ a)
  obtain ⟨m₁, m₂, hm₁_pos, hm₁₂, _, hm_bounds⟩ :=
    exists_m2plScalarFisher_bounds_of_compact α b hΘ hα_bdd hb_bdd
  let γ : ℝ := max (∑ k : Fin M, ‖α k‖) 1
  have hγ_pos : 0 < γ := by positivity
  have hγ_b : ∀ a, ‖α a‖ ≤ γ := fun a ↦ (hα_bdd a).trans (le_max_left _ _)
  let κ₀ : ℝ := minEig (∑ a : Fin M, Matrix.vecMulVec (α a).ofLp (α a).ofLp) hS_pd.isHermitian
  have hκ₀_pos : 0 < κ₀ := minEig_pos_of_posDef hS_pd
  let κ : ℝ := κ₀ / (M : ℝ)
  have hκ_pos : 0 < κ := div_pos hκ₀_pos (Nat.cast_pos.mpr hM_pos)
  let _ : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  have hκ_b : ∀ v : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N), ‖v‖ = 1 →
      ∃ a₀ : Fin M, κ ≤ ⟪α a₀, v⟫_ℝ ^ 2 := fun v hv ↦ by
    have hq := minEig_mul_norm_sq_le hS_pd.isHermitian v
    rw [hv, one_pow, mul_one, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM] at hq
    have hsum : v.ofLp ⬝ᵥ ((∑ a : Fin M, Matrix.vecMulVec (α a).ofLp (α a).ofLp) *ᵥ v.ofLp) =
        ∑ a : Fin M, ⟪α a, v⟫_ℝ ^ 2 := by
      simp only [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.mul_sum, Finset.sum_mul,
        pow_two]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum] at hq
    by_contra hall; push Not at hall
    have hlt : ∑ a : Fin M, ⟪α a, v⟫_ℝ ^ 2 < ∑ _a : Fin M, κ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hall a
    have hMκ : ∑ _a : Fin M, κ = κ₀ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, κ]
      field_simp [(Nat.cast_ne_zero.mpr hM_pos.ne')]
    linarith
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos hm₁₂
  let d : ℝ := Fintype.card (Fin d_I ⊕ Fin d_N)
  let c_0 : ℝ := m₁ * δ * κ
  let C : ℝ := m₂ * γ * Real.sqrt κ
  let c_sub1 : ℝ := (m₁ / m₂) * min (c_0 / (2 * C)) (1 / 2)
  let ε₀ : ℝ := (m₁ * c_0) / (4 * m₂ ^ 2 * (d + 1))
  let N₀ : ℕ := max (Nat.ceil (2 * d / Real.log (1 + c_sub1)) + 1)
    (2 * (Fintype.card (Fin d_I ⊕ Fin d_N) + 1))
  let N₁ : ℕ := max t₀ N₀
  have hN₁_ge1 : 1 ≤ N₁ := ht₀.trans (le_max_left _ _)
  have hε₀_pos : 0 < ε₀ := by positivity
  let L : ℝ := min (d * Real.log ((t₀ : ℝ) / (N₁ : ℝ)) + Real.log G₀.det)
    (d * Real.log (ε₀ / 2))
  let c_tail : ℝ := min ε₀ (Real.exp L / (γ ^ 2) ^ (Fintype.card (Fin d_I ⊕ Fin d_N) - 1))
  let c_G : ℝ := min ((t₀ : ℝ) / (N₁ : ℝ) * minEig G₀ hG₀.isHermitian) c_tail
  have hc_G_pos : 0 < c_G := by
    have ht₀_p : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
    have hN₁_p : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁_ge1
    have hmin_G₀ := minEig_pos_of_posDef hG₀
    have hexp_pos : 0 < Real.exp L / (γ ^ 2) ^ (Fintype.card (Fin d_I ⊕ Fin d_N) - 1) :=
      div_pos (Real.exp_pos L) (pow_pos (sq_pos_of_pos hγ_pos) _)
    exact lt_min (mul_pos (div_pos ht₀_p hN₁_p) hmin_G₀) (lt_min hε₀_pos hexp_pos)
  refine ⟨m₁, c_G, hm₁_pos, hc_G_pos, fun a θ hθ ↦ (hm_bounds a θ hθ).1,
    fun θ_seq seq hθ_mem hopt hG₀_eq t ht ↦ ?_⟩
  let G : ℕ → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
    empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq
  have hG_t₀ : G t₀ = G₀ := hG₀_eq
  have hG_t₀_pd : (empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t₀).PosDef := by
    change (G t₀).PosDef; rw [hG_t₀]; exact hG₀
  have hG_pd : ∀ n, t₀ ≤ n → (G n).PosDef := fun n hn ↦
    empiricalInfoMatrix_posDef_of_ge (fun a ↦ (α a).ofLp) seq ht₀ hG_t₀_pd n hn
  have hG_norm_le : ∀ n, 1 ≤ n → ‖G n‖ ≤ γ ^ 2 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show G n = (n : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 n,
        Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
    have hsum_le : ‖∑ s ∈ Finset.Icc 1 n,
        Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp‖ ≤ (n : ℝ) * γ ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ s ∈ Finset.Icc 1 n,
          ‖Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp‖ ≤ γ ^ 2 := fun s _ ↦ by
        rw [l2_opNorm_vecMulVec_self]; exact pow_le_pow_left₀ (norm_nonneg _) (hγ_b (seq s)) 2
      exact (Finset.sum_le_sum hterm).trans (by simp [Nat.card_Icc])
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
  have hcG_le_minEig : c_G ≤ minEig (G t) (hG_pd t ht).isHermitian := by
    by_cases htN : t ≤ N₁
    · have hle := empiricalInfoMatrix_vecMulVec_ge_ratio α seq ht₀ ht
      have hr : ((t₀ : ℝ) / (N₁ : ℝ)) • G₀ ≤ G t := by
        have h1 : ((t₀ : ℝ) / (N₁ : ℝ)) • G₀ ≤ ((t₀ : ℝ) / (t : ℝ)) • G₀ := by
          rw [Matrix.le_iff, ← sub_smul]
          refine hG₀.posSemidef.smul (sub_nonneg.mpr ?_)
          have ht_p : (0 : ℝ) < t := Nat.cast_pos.mpr (ht₀.trans ht)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg t₀) ht_p (Nat.cast_le.mpr htN)
        exact h1.trans (hG_t₀ ▸ hle)
      have hsm_herm : (((t₀ : ℝ) / (N₁ : ℝ)) • G₀).IsHermitian :=
        hG₀.isHermitian.smul (star_trivial _)
      have hmin := minEig_le_minEig_of_le hsm_herm (hG_pd t ht).isHermitian hr
      rw [minEig_smul_pos hG₀.isHermitian (by positivity) hsm_herm] at hmin
      exact (min_le_left _ _).trans hmin
    · have hN₁_le : N₁ ≤ t := (Nat.lt_of_not_ge htN).le
      have hdrop_step : ∀ k : ℕ, 1 ≤ k → t₀ ≤ k →
          Real.log (G k).det - d * Real.log (1 + (k : ℝ)⁻¹) ≤ Real.log (G (k + 1)).det := by
        intro k hk hkt₀
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hsub := log_det_empiricalInfoMatrix_succ_sub (fun a ↦ (α a).ofLp) seq hk
          (hG_pd k hkt₀)
        have hd_nn : 0 ≤ (α (seq (k + 1))).ofLp ⬝ᵥ ((G k)⁻¹ *ᵥ (α (seq (k + 1))).ofLp) := by
          simpa [star_trivial] using (hG_pd k hkt₀).inv.posSemidef.dotProduct_mulVec_nonneg _
        have hlog_nn : 0 ≤ Real.log (1 + ((α (seq (k + 1))).ofLp ⬝ᵥ
            ((G k)⁻¹ *ᵥ (α (seq (k + 1))).ofLp)) / (k : ℝ)) :=
          Real.log_nonneg (by linarith [div_nonneg hd_nn hk_pos.le])
        dsimp only [G, d]; linarith
      have hbase_L : L ≤ Real.log (G N₁).det := by
        have htele : ∀ m : ℕ, t₀ ≤ m →
            Real.log G₀.det - d * (Real.log (m : ℝ) - Real.log (t₀ : ℝ)) ≤
              Real.log (G m).det := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp [hG_t₀]
          | succ k hk ih =>
            have hk1 : 1 ≤ k := ht₀.trans hk
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
            have hlog_ratio : Real.log (1 + (k : ℝ)⁻¹) =
                Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
              rw [show (1 + (k : ℝ)⁻¹) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) by
                push_cast; field_simp [hk_pos.ne']]
              exact Real.log_div (by exact_mod_cast (Nat.succ_pos k).ne') hk_pos.ne'
            have hd_step := hdrop_step k hk1 hk
            rw [hlog_ratio] at hd_step; linarith
        have ht₀_p : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
        have hN₁_p : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁_ge1
        have hdiv_log : Real.log ((t₀ : ℝ) / (N₁ : ℝ)) =
            -(Real.log (N₁ : ℝ) - Real.log (t₀ : ℝ)) := by
          rw [Real.log_div ht₀_p.ne' hN₁_p.ne']; ring
        exact (min_le_left _ _).trans (by rw [hdiv_log]; linarith [htele N₁ (le_max_left _ _)])
      have hind : ∀ n (hn : N₁ ≤ n),
          ε₀ ≤ minEig (G n) (hG_pd n ((le_max_left t₀ N₀).trans hn)).isHermitian ∨
            L ≤ Real.log (G n).det := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact Or.inr hbase_L
        | succ k hk ih =>
          have hkt₀ : t₀ ≤ k := (le_max_left t₀ N₀).trans hk
          have hk1 : 1 ≤ k := ht₀.trans hkt₀
          by_cases heig : ε₀ ≤ minEig (G k) (hG_pd k hkt₀).isHermitian
          · refine Or.inr ?_
            have hdet_k : d * Real.log ε₀ ≤ Real.log (G k).det := by
              have hpow := det_ge_minEig_pow_of_posDef (hG_pd k hkt₀)
              have hle_pow : ε₀ ^ Fintype.card (Fin d_I ⊕ Fin d_N) ≤ (G k).det :=
                (pow_le_pow_left₀ hε₀_pos.le heig _).trans hpow
              simpa only [Real.log_pow] using Real.log_le_log (pow_pos hε₀_pos _) hle_pow
            have hlog_le2 : Real.log (1 + (k : ℝ)⁻¹) ≤ Real.log 2 := by
              refine Real.log_le_log (by positivity) ?_
              have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              linarith [inv_le_one_of_one_le₀ hk_ge1]
            have hstep_k := hdrop_step k hk1 hkt₀
            have hmul_le : d * Real.log (1 + (k : ℝ)⁻¹) ≤ d * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog_le2 (Nat.cast_nonneg _)
            have hlog_div : d * Real.log (ε₀ / 2) = d * Real.log ε₀ - d * Real.log 2 := by
              rw [Real.log_div hε₀_pos.ne' two_ne_zero]; ring
            exact (min_le_right _ _).trans (by linarith)
          · push Not at heig
            have hkN₀ : N₀ ≤ k := (le_max_right t₀ N₀).trans hk
            have hN₁_k : 2 * d / Real.log (1 + c_sub1) < (k : ℝ) := by
              have h1 : (Nat.ceil (2 * d / Real.log (1 + c_sub1)) : ℝ) + 1 ≤ (k : ℝ) := by
                exact_mod_cast (le_max_left _ _).trans hkN₀
              linarith [Nat.le_ceil (2 * d / Real.log (1 + c_sub1))]
            have hN₂_k : 2 * (d + 1) ≤ (k : ℝ) := by
              have h2 : ((2 * (Fintype.card (Fin d_I ⊕ Fin d_N) + 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (le_max_right _ _).trans hkN₀
              simpa [d] using h2
            have hpos_step := eigen_step_log_det_pos hδ0 hδ1 hm₁_pos hm₁₂ hγ_pos hκ_pos α b
              hγ_b hκ_b hk1 (fun a ↦ hm_bounds a (θ_seq k) (hθ_mem k)) (hG_pd k hkt₀)
              (hopt.2.2 k hkt₀) hN₁_k hN₂_k heig.le
            rcases ih with hk_ge | hk_L
            · exact absurd hk_ge (not_le_of_gt heig)
            · exact Or.inr (by linarith [hk_L, hpos_step])
      have hc_tail_le : c_tail ≤ minEig (G t) (hG_pd t ht).isHermitian := by
        rcases hind t hN₁_le with ht_ge | ht_L
        · exact (min_le_left _ _).trans ht_ge
        · have hdet_le := det_le_minEig_mul_pow_of_posDef (hG_pd t ht) (hG_norm_le t (ht₀.trans ht))
          have hexp_le : Real.exp L ≤ (G t).det := by
            rw [← Real.exp_log (hG_pd t ht).det_pos]; exact Real.exp_le_exp.mpr ht_L
          have hpow_pos : 0 < (γ ^ 2) ^ (Fintype.card (Fin d_I ⊕ Fin d_N) - 1) := by positivity
          exact (min_le_right _ _).trans ((div_le_iff₀ hpow_pos).mpr (hexp_le.trans hdet_le))
      exact (min_le_right _ _).trans hc_tail_le
  have hcG_loewner : c_G • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤ G t :=
    smul_one_le_of_minEig_ge (hG_pd t ht).isHermitian hcG_le_minEig
  refine ⟨hcG_loewner, fun θ hθ ↦ ?_⟩
  have hm₁G_le : m₁ • G t ≤ (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ :=
    (m2plCumInfo_sandwich α b seq t θ fun a ↦ hm_bounds a θ hθ).1
  have hm₁G_herm : (m₁ • G t).IsHermitian := (hG_pd t ht).isHermitian.smul (star_trivial m₁)
  have hmin_eq := minEig_le_minEig_of_le hm₁G_herm
    ((m2plCumInfo_isHermitian α b seq t θ).smul (star_trivial (t : ℝ)⁻¹)) hm₁G_le
  rw [minEig_smul_pos (hG_pd t ht).isHermitian hm₁_pos hm₁G_herm] at hmin_eq
  exact (mul_le_mul_of_nonneg_left hcG_le_minEig hm₁_pos.le).trans hmin_eq

end EigenGrowthProof

end EigenGrowth

end Papers.arxiv_2608_00201
