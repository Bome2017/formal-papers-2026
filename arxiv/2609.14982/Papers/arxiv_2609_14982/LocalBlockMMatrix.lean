module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuwei Huang, Pingchuan Ma, Peng Yu, Takao
   Koyama, Luolei Zhang, Chongjin Zhao, Mingxin Chu, "efficient matrix-free gauss-newton
   traveltime tomography on full-metric deformed grids", arXiv:2609.14982,
   https://arxiv.org/abs/2609.14982v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Local Cyclic M-Matrix Invertibility, Reusable Pivoted LU Solves, and Complexity

Formalization of Sections 4.2, 4.3, and 4.6 of Huang et al., *Efficient Matrix-Free Gauss-Newton
Traveltime Tomography on Full-Metric Deformed Grids* (`arXiv:2609.14982v1`):

1. **Local cyclic blocks and sufficient M-matrix invertibility (Section 4.2, Theorem 4.2)**:
   Principal submatrices `sccSubmatrix W C` on strongly connected components `C : G.SCC`,
   irreducibility on nontrivial SCCs (`isIrreducible_sccSubmatrix`), row-sum bounds and strict
   sub-stochasticity from incoming external dependencies (`sccSubmatrix_rowSum_le_one`,
   `exists_sccSubmatrix_rowSum_lt_one_of_incoming`), and Theorem 4.2 (`thm_local_invertibility`):
   if `W` is irreducible and nonnegative with row sums at most `1` and at least one row sum
   strictly less than `1`, then `Matrix.perronRoot W < 1`, `1 - W` is a nonsingular M-matrix,
   and `(1 - W)⁻¹ = ∑' n : ℕ, W ^ n ≥ 0`.
2. **Reusable pivoted LU primal and transpose local block solves (Section 4.3)**:
   Factorization structure `LocalBlockLU` (`P_σ * A_C = L * U`), unconditional existence for
   invertible blocks (`exists_localBlockLU`), primal solve `solveLocalPrimal`
   (`U⁻¹ *ᵥ (L⁻¹ *ᵥ (P_σ *ᵥ b)) = A_C⁻¹ *ᵥ b`), transpose solve `solveLocalTranspose`
   (`P_σᵀ *ᵥ (Lᵀ⁻¹ *ᵥ (Uᵀ⁻¹ *ᵥ r)) = (A_Cᵀ)⁻¹ *ᵥ r`) reusing the same factors via
   `A_Cᵀ = Uᵀ * Lᵀ * P_σ`, and the discrete adjoint pairing `solveLocal_adjoint_pairing`.
3. **Setup and repeated-application complexity (Section 4.6, Equations 31–33)**:
   One-time setup cost `btfSetupCost`, per-application cost `btfApplyCost`, amortized block cost
   `btfAmortizedCost`, repeated sweep cost `sweepAmortizedCost`, and the amortization threshold
   equivalence `btf_amortized_lt_sweep_iff`.

## Main declarations

* `Papers.arxiv_2609_14982.sccSubmatrix`, `Papers.arxiv_2609_14982.isIrreducible_sccSubmatrix`,
  `Papers.arxiv_2609_14982.sccSubmatrix_rowSum_le_one`,
  `Papers.arxiv_2609_14982.exists_sccSubmatrix_rowSum_lt_one_of_incoming`,
  `Papers.arxiv_2609_14982.thm_local_invertibility`.
* `Papers.arxiv_2609_14982.LocalBlockLU`, `Papers.arxiv_2609_14982.exists_localBlockLU`,
  `Papers.arxiv_2609_14982.solveLocalPrimal`,
  `Papers.arxiv_2609_14982.solveLocalPrimal_eq_inv_mulVec`,
  `Papers.arxiv_2609_14982.solveLocalTranspose`,
  `Papers.arxiv_2609_14982.solveLocalTranspose_eq_transpose_inv_mulVec`,
  `Papers.arxiv_2609_14982.solveLocal_adjoint_pairing`.
* `Papers.arxiv_2609_14982.btfSetupCost`, `Papers.arxiv_2609_14982.btfApplyCost`,
  `Papers.arxiv_2609_14982.btfAmortizedCost`, `Papers.arxiv_2609_14982.sweepAmortizedCost`,
  `Papers.arxiv_2609_14982.btf_amortized_lt_sweep_iff`.

## Source correspondence

Corresponds to `METRIC_SISC_final_submission.tex`
(`arXiv:2609.14982v1`), Section 4:
* Section 4.2,
  Theorem 4.2 (`\label{thm:local-invertibility}`, Equations 20–21): `sccSubmatrix`,
  `isIrreducible_sccSubmatrix`, `sccSubmatrix_rowSum_le_one`,
  `exists_sccSubmatrix_rowSum_lt_one_of_incoming`, `thm_local_invertibility`.
* Section 4.3: `LocalBlockLU`,
  `exists_localBlockLU`, `solveLocalPrimal`, `solveLocalPrimal_eq_inv_mulVec`,
  `solveLocalTranspose`, `solveLocalTranspose_eq_transpose_inv_mulVec`,
  `solveLocal_adjoint_pairing`.
* Section 4.6 (`\label{setup-and-repeated-application-complexity}`, Equations 31–33):
  `btfSetupCost`, `btfApplyCost`, `btfAmortizedCost`, `sweepAmortizedCost`,
  `btf_amortized_lt_sweep_iff`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Topology
open Filter

namespace Papers.arxiv_2609_14982

/-! ### Section 4.2: Local cyclic block irreducibility and sufficient M-matrix invertibility -/

section LocalMMatrix

/-- Principal submatrix `W_{CC}` of `W` restricted to a strongly connected component `C` of `G`. -/
@[expose] def sccSubmatrix {ι : Type*} [Fintype ι] {G : Digraph ι} (W : Matrix ι ι ℝ) (C : G.SCC) :
    Matrix C.finset C.finset ℝ :=
  W.submatrix Subtype.val Subtype.val

theorem sccSubmatrix_def {ι : Type*} [Fintype ι] {G : Digraph ι} (W : Matrix ι ι ℝ) (C : G.SCC) :
    sccSubmatrix W C = W.submatrix Subtype.val Subtype.val := rfl

@[simp]
theorem sccSubmatrix_apply {ι : Type*} [Fintype ι] {G : Digraph ι} (W : Matrix ι ι ℝ) (C : G.SCC)
    (i j : C.finset) : sccSubmatrix W C i j = W i.1 j.1 := rfl

private lemma mem_finset_of_mem_carrier {ι : Type*} [Fintype ι] {G : Digraph ι} {C : G.SCC}
    {x : ι} (hx : x ∈ C.carrier) : x ∈ C.finset := C.mem_finset.mpr (C.mem_carrier.mp hx)

private lemma mem_carrier_of_mem_finset {ι : Type*} [Fintype ι] {G : Digraph ι} {C : G.SCC}
    {x : ι} (hx : x ∈ C.finset) : x ∈ C.carrier := C.mem_carrier.mpr (C.mem_finset.mp hx)

private lemma sccSubmatrix_hasAccess_of_reflTransGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW_nn : ∀ i j, 0 ≤ W i j) {G : Digraph ι}
    (hG : ∀ j i, G.Adj j i ↔ i ≠ j ∧ 0 < W i j) (C : G.SCC)
    {u v : C.carrier} (huv : Relation.ReflTransGen (G.induce C.carrier).Adj u v)
    (hne : u ≠ v) :
    Matrix.HasAccess (sccSubmatrix W C)
      ⟨v.1, mem_finset_of_mem_carrier v.2⟩ ⟨u.1, mem_finset_of_mem_carrier u.2⟩ := by
  have hnn : ∀ a b : C.finset, 0 ≤ sccSubmatrix W C a b := fun a b ↦ hW_nn a.1 b.1
  induction huv with
  | refl => exact absurd rfl hne
  | @tail b c hub hbc ih =>
    have hbc_pos : 0 < sccSubmatrix W C
        ⟨c.1, mem_finset_of_mem_carrier c.2⟩ ⟨b.1, mem_finset_of_mem_carrier b.2⟩ :=
      ((hG b.1 c.1).mp (Digraph.induce_adj.mp hbc)).2
    have hstep : Matrix.HasAccess (sccSubmatrix W C)
        ⟨c.1, mem_finset_of_mem_carrier c.2⟩ ⟨b.1, mem_finset_of_mem_carrier b.2⟩ :=
      Matrix.hasAccess_of_pos hbc_pos
    by_cases hub_eq : u = b
    · subst hub_eq; exact hstep
    · exact hstep.trans hnn (ih hub_eq)

/-- If `G` is the dependency digraph of `A = I - W` (`G.Adj j i ↔ i ≠ j ∧ 0 < W i j`) with
`W ≥ 0`, then on every nontrivial SCC `C` (`2 ≤ C.finset.card`), the principal submatrix
`sccSubmatrix W C` is irreducible. -/
theorem isIrreducible_sccSubmatrix {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW_nn : ∀ i j, 0 ≤ W i j) {G : Digraph ι}
    (hG : ∀ j i, G.Adj j i ↔ i ≠ j ∧ 0 < W i j) (C : G.SCC) (hcard : 2 ≤ C.finset.card) :
    (sccSubmatrix W C).IsIrreducible := by
  classical
  have hnn : ∀ a b : C.finset, 0 ≤ sccSubmatrix W C a b := fun a b ↦ hW_nn a.1 b.1
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  have hsc := Digraph.isStronglyConnected_induce_scc C
  intro a b
  let a' : C.carrier := ⟨a.1, mem_carrier_of_mem_finset a.2⟩
  let b' : C.carrier := ⟨b.1, mem_carrier_of_mem_finset b.2⟩
  by_cases hab : a = b
  · subst hab
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < C.finset.card)
    have hex : ∃ c : C.finset, c ≠ a := by
      by_cases hxa : x = a.1
      · exact ⟨⟨y, hy⟩, fun h ↦ hxy (hxa.trans (congrArg Subtype.val h).symm)⟩
      · exact ⟨⟨x, hx⟩, fun h ↦ hxa (congrArg Subtype.val h)⟩
    obtain ⟨c, hca⟩ := hex
    let c' : C.carrier := ⟨c.1, mem_carrier_of_mem_finset c.2⟩
    have hac : Matrix.HasAccess (sccSubmatrix W C) a c :=
      sccSubmatrix_hasAccess_of_reflTransGen hW_nn hG C (hsc c' a')
        (fun h ↦ hca (Subtype.ext (congrArg (Subtype.val : C.carrier → ι) h)))
    have hca' : Matrix.HasAccess (sccSubmatrix W C) c a :=
      sccSubmatrix_hasAccess_of_reflTransGen hW_nn hG C (hsc a' c')
        (fun h ↦ hca.symm (Subtype.ext (congrArg (Subtype.val : C.carrier → ι) h)))
    exact hac.trans hnn hca'
  · exact sccSubmatrix_hasAccess_of_reflTransGen hW_nn hG C (hsc b' a')
      (fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : C.carrier → ι) h.symm)))

/-- When `W ≥ 0` has row sums at most `1`, every row sum of `sccSubmatrix W C` is at most `1`. -/
theorem sccSubmatrix_rowSum_le_one {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}
    (hW_nn : ∀ i j, 0 ≤ W i j) (hrow_le : ∀ i, ∑ j, W i j ≤ 1) {G : Digraph ι} (C : G.SCC)
    (i : C.finset) : ∑ j : C.finset, sccSubmatrix W C i j ≤ 1 := by
  calc ∑ j : C.finset, sccSubmatrix W C i j
      = ∑ j ∈ C.finset, W i.1 j := by
        rw [← Finset.sum_coe_sort C.finset (fun j ↦ W i.1 j)]; rfl
    _ ≤ ∑ j : ι, W i.1 j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hW_nn i.1 j
    _ ≤ 1 := hrow_le i.1

/-- If `W ≥ 0` has row sums at most `1` and some vertex `i ∈ C` receives a positive dependency
weight `0 < W i j` from a predecessor `j ∉ C`, then the internal row sum of `sccSubmatrix W C` at
`i` is strictly less than `1`. -/
theorem exists_sccSubmatrix_rowSum_lt_one_of_incoming {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW_nn : ∀ i j, 0 ≤ W i j) (hrow_le : ∀ i, ∑ j, W i j ≤ 1)
    {G : Digraph ι} (C : G.SCC) (hin : ∃ i ∈ C.finset, ∃ j ∉ C.finset, 0 < W i j) :
    ∃ i : C.finset, ∑ j : C.finset, sccSubmatrix W C i j < 1 := by
  classical
  obtain ⟨i₀, hi₀, j₀, hj₀, hpos⟩ := hin
  refine ⟨⟨i₀, hi₀⟩, ?_⟩
  have hsum_ins : ∑ j ∈ insert j₀ C.finset, W i₀ j = W i₀ j₀ + ∑ j ∈ C.finset, W i₀ j :=
    Finset.sum_insert hj₀
  have hle_univ : ∑ j ∈ insert j₀ C.finset, W i₀ j ≤ ∑ j : ι, W i₀ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hW_nn i₀ j
  have hrow_i₀ : ∑ j : ι, W i₀ j ≤ 1 := hrow_le i₀
  have hlt_finset : ∑ j ∈ C.finset, W i₀ j < 1 := by linarith
  have heq : ∑ j : C.finset, sccSubmatrix W C ⟨i₀, hi₀⟩ j = ∑ j ∈ C.finset, W i₀ j := by
    rw [← Finset.sum_coe_sort C.finset (fun j ↦ W i₀ j)]; rfl
  rwa [heq]

private lemma perronRoot_lt_one_of_isIrreducible_rowSum_le_one {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hW : W.IsIrreducible)
    (hrow_le : ∀ i, ∑ j, W i j ≤ 1) (hrow_lt : ∃ i, ∑ j, W i j < 1) :
    Matrix.perronRoot W < 1 := by
  classical
  obtain ⟨i₀, _⟩ := hrow_lt
  have _ : Nonempty ι := ⟨i₀⟩
  obtain ⟨r, hr, z, hz, hWz⟩ := hW.exists_mulVec_eq_smul
  rw [Matrix.perronRoot_eq_of_isIrreducible_mulVec hW hr.le hz hWz]
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty z
  obtain ⟨imax, _, himax_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have himax : z imax = M := himax_sup.symm
  have hM_pos : 0 < M := himax ▸ hz imax
  have hz_le_M : ∀ j : ι, z j ≤ M := fun j ↦ Finset.le_sup' z (Finset.mem_univ j)
  have hrow_mul (i : ι) : (W *ᵥ z) i ≤ (∑ j, W i j) * M := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hz_le_M j) (hW.nonneg i j)
  have hr_le_one : r ≤ 1 := by
    have h1 : r * M = (W *ᵥ z) imax := by
      simpa [Pi.smul_apply, smul_eq_mul, himax] using (congrFun hWz imax).symm
    have h2 : (∑ j, W imax j) * M ≤ 1 * M := mul_le_mul_of_nonneg_right (hrow_le imax) hM_pos.le
    exact le_of_mul_le_mul_right (h1 ▸ (hrow_mul imax).trans h2) hM_pos
  by_contra hnot_lt
  have hr_one : r = 1 := le_antisymm hr_le_one (not_lt.mp hnot_lt)
  subst hr_one; rw [one_smul] at hWz
  let S : Finset ι := Finset.univ.filter fun i ↦ z i = M
  have himax_S : imax ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ imax, himax⟩
  have hS_step : ∀ i ∈ S, (∑ j, W i j = 1) ∧ ∀ j, 0 < W i j → j ∈ S := by
    intro i hiS
    have hzi : z i = M := (Finset.mem_filter.mp hiS).2
    have hWi_eq : (W *ᵥ z) i = M := by rw [hWz, hzi]
    have hrow_eq_one : ∑ j, W i j = 1 := by
      have hge : 1 * M ≤ (∑ j, W i j) * M := by simpa [one_mul, hWi_eq] using hrow_mul i
      exact le_antisymm (hrow_le i) (le_of_mul_le_mul_right hge hM_pos)
    refine ⟨hrow_eq_one, fun j hWij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    have hsum_zero : ∑ k, W i k * (M - z k) = 0 := by
      have h1 : ∑ k, W i k * M = M := by rw [← Finset.sum_mul, hrow_eq_one, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, h1, show ∑ k, W i k * z k = M from hWi_eq,
        sub_self]
    have hterm_zero : W i j * (M - z j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hW.nonneg i k) (sub_nonneg.mpr (hz_le_M k))).mp hsum_zero j (Finset.mem_univ j)
    have hsub_zero : M - z j = 0 := (mul_eq_zero.mp hterm_zero).resolve_left hWij.ne'
    linarith
  have hS_pow : ∀ (m : ℕ) (a b : ι), a ∈ S → 0 < (W ^ m) a b → b ∈ S := by
    intro m
    induction m with
    | zero =>
      intro a b ha hpos
      rw [pow_zero, Matrix.one_apply] at hpos
      split_ifs at hpos with hab
      · subst hab; exact ha
      · exact (lt_irrefl 0 hpos).elim
    | succ m ih =>
      intro a b ha hpos
      rw [pow_succ, Matrix.mul_apply] at hpos
      have hex : ∃ k : ι, 0 < (W ^ m) a k * W k b := by
        by_contra hno; push Not at hno
        exact not_le_of_gt hpos (Finset.sum_nonpos fun k _ ↦ hno k)
      obtain ⟨k, hk⟩ := hex
      have hpos1 : 0 < (W ^ m) a k :=
        lt_of_le_of_ne (Matrix.pow_apply_nonneg hW.nonneg m a k) fun h0 ↦ by simp [← h0] at hk
      have hpos2 : 0 < W k b := lt_of_le_of_ne (hW.nonneg k b) fun h0 ↦ by simp [← h0] at hk
      exact (hS_step k (ih a k ha hpos1)).2 b hpos2
  have hall_one : ∀ j : ι, ∑ k, W j k = 1 := fun j ↦ by
    obtain ⟨m, _, hm⟩ := hW.hasAccess imax j
    exact (hS_step j (hS_pow m imax j himax_S hm)).1
  linarith [hall_one i₀]

private lemma matrix_tsum_apply {ι : Type*} (f : ℕ → Matrix ι ι ℝ)
    (hf : Summable f) (i j : ι) : (∑' n : ℕ, f n) i j = ∑' n : ℕ, f n i j := by
  have h1 : HasSum (fun n ↦ f n i) ((∑' n : ℕ, f n) i) := (Pi.hasSum.mp hf.hasSum) i
  exact ((Pi.hasSum.mp h1) j).tsum_eq.symm

private lemma inv_one_sub_eq_tsum_pow_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW_nn : ∀ i j, 0 ≤ W i j) (hρ : Matrix.perronRoot W < 1) :
    (1 - W).IsNonsingularMMatrix ∧ IsUnit (1 - W) ∧ Summable (fun n : ℕ ↦ W ^ n) ∧
      (1 - W)⁻¹ = ∑' n : ℕ, W ^ n ∧ ∀ i j, 0 ≤ (1 - W)⁻¹ i j := by
  have hM : (1 - W).IsNonsingularMMatrix :=
    Matrix.isNonsingularMMatrix_iff.mpr
      ⟨1, W, zero_le_one, Matrix.isEntrywiseNonneg_iff.mpr hW_nn, hρ, by rw [one_smul]⟩
  obtain ⟨C, _, ρ, hρIoo, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  have hsum_entry : ∀ i j : ι, Summable (fun n : ℕ ↦ (W ^ n) i j) := fun i j ↦
    Summable.of_norm_bounded (g := fun n : ℕ ↦ C * ρ ^ n)
      ((summable_geometric_of_lt_one hρIoo.1.le hρIoo.2).mul_left C) fun n ↦ by
        rw [Real.norm_eq_abs]; exact hbound n i j
  have hsum : Summable (fun n : ℕ ↦ W ^ n) :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ hsum_entry i j
  have hright : (1 - W) * (∑' n : ℕ, W ^ n) = 1 := by
    ext i j
    have hcomm : (∑ k : ι, (1 - W) i k * (∑' n : ℕ, W ^ n) k j) =
        ∑ k : ι, ∑' n : ℕ, (1 - W) i k * (W ^ n) k j :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [matrix_tsum_apply _ hsum k j, (hsum_entry k j).tsum_mul_left]
    rw [Matrix.mul_apply, hcomm,
      ← Summable.tsum_finsetSum fun k _ ↦ (hsum_entry k j).mul_left ((1 - W) i k)]
    have hstep : ∀ n : ℕ,
        (∑ k : ι, (1 - W) i k * (W ^ n) k j) = (W ^ n) i j - (W ^ (n + 1)) i j := fun n ↦ by
      rw [← Matrix.mul_apply, sub_mul, one_mul, ← pow_succ', Matrix.sub_apply]
    simp_rw [hstep]
    have hsum_diff : Summable (fun n : ℕ ↦ (W ^ n) i j - (W ^ (n + 1)) i j) :=
      (hsum_entry i j).sub ((summable_nat_add_iff 1).mpr (hsum_entry i j))
    have hlimC : Tendsto (fun n : ℕ ↦ C * ρ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρIoo.1.le hρIoo.2).const_mul C
    have hlim0 : Tendsto (fun N : ℕ ↦ (W ^ N) i j) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by rw [Real.norm_eq_abs]; exact hbound n i j)
          hlimC)
    have hpart : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((W ^ n) i j - (W ^ (n + 1)) i j))
        atTop (𝓝 ((W ^ 0) i j)) := by
      have hsub := tendsto_const_nhds (x := (W ^ 0) i j).sub hlim0
      rw [sub_zero] at hsub
      convert hsub using 1
      ext N; exact Finset.sum_range_sub' (fun n ↦ (W ^ n) i j) N
    rw [tendsto_nhds_unique hsum_diff.hasSum.tendsto_sum_nat hpart, pow_zero]
  have hinv : (1 - W)⁻¹ = ∑' n : ℕ, W ^ n := Matrix.inv_eq_right_inv hright
  refine ⟨hM, hM.isUnit, hsum, hinv, fun i j ↦ ?_⟩
  rw [hinv, matrix_tsum_apply _ hsum i j]
  exact tsum_nonneg fun n ↦ Matrix.pow_apply_nonneg hW_nn n i j

/-- **Theorem 4.2 (Sufficient local invertibility, Equations 20–21)**:
If `W` is irreducible and nonnegative with every row sum at most `1` and at least one row sum
strictly less than `1`, then `Matrix.perronRoot W < 1` (Eq. 20), `1 - W` is a nonsingular
M-matrix and unit, and `(1 - W)⁻¹ = ∑' n : ℕ, W ^ n ≥ 0` (Eq. 21). -/
theorem thm_local_invertibility {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsIrreducible)
    (hrow_le : ∀ i, ∑ j, W i j ≤ 1) (hrow_lt : ∃ i, ∑ j, W i j < 1) :
    Matrix.perronRoot W < 1 ∧ (1 - W).IsNonsingularMMatrix ∧ IsUnit (1 - W) ∧
      Summable (fun n : ℕ ↦ W ^ n) ∧ (1 - W)⁻¹ = ∑' n : ℕ, W ^ n ∧
      ∀ i j, 0 ≤ (1 - W)⁻¹ i j := by
  have hρ : Matrix.perronRoot W < 1 :=
    perronRoot_lt_one_of_isIrreducible_rowSum_le_one hW hrow_le hrow_lt
  exact ⟨hρ, inv_one_sub_eq_tsum_pow_of_perronRoot_lt_one hW.nonneg hρ⟩

end LocalMMatrix

/-! ### Section 4.3: Primal and transpose block solves with reusable factors -/

section ReusableBlockLU

/-- Reusable pivoted LU factorization `P_σ * A_C = L * U` of a local diagonal SCC block
`A_C : Matrix (Fin k) (Fin k) ℝ`, with unit lower-triangular `L` and nonsingular
upper-triangular `U`. -/
structure LocalBlockLU {k : ℕ} (A_C : Matrix (Fin k) (Fin k) ℝ) where
  /-- Row pivot permutation `σ` (`P_σ = σ.permMatrix ℝ`). -/
  σ : Equiv.Perm (Fin k)
  /-- Unit lower-triangular factor `L`. -/
  L : Matrix (Fin k) (Fin k) ℝ
  /-- Upper-triangular factor `U`. -/
  U : Matrix (Fin k) (Fin k) ℝ
  isUnitLowerTriangular_L : L.IsUnitLowerTriangular
  isUpperTriangular_U : U.IsUpperTriangular
  perm_mul_eq : σ.permMatrix ℝ * A_C = L * U
  diag_U_ne_zero : ∀ i : Fin k, U i i ≠ 0

theorem LocalBlockLU.det_L {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ} (F : LocalBlockLU A_C) :
    F.L.det = 1 := Matrix.det_of_isUnitLowerTriangular F.isUnitLowerTriangular_L

theorem LocalBlockLU.isUnit_L {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ} (F : LocalBlockLU A_C) :
    IsUnit F.L := (Matrix.isUnit_iff_isUnit_det F.L).mpr (by rw [F.det_L]; exact isUnit_one)

theorem LocalBlockLU.det_U_ne_zero {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ}
    (F : LocalBlockLU A_C) : F.U.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular F.isUpperTriangular_U]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ F.diag_U_ne_zero i

theorem LocalBlockLU.isUnit_U {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ} (F : LocalBlockLU A_C) :
    IsUnit F.U := (Matrix.isUnit_iff_isUnit_det F.U).mpr (isUnit_iff_ne_zero.mpr F.det_U_ne_zero)

private lemma permMatrix_mul_transpose_self {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private lemma permMatrix_transpose_mul_self {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

theorem LocalBlockLU.isUnit_block {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ}
    (F : LocalBlockLU A_C) : IsUnit A_C := by
  have hperm_t : IsUnit (F.σ.permMatrix ℝ)ᵀ :=
    ⟨⟨(F.σ.permMatrix ℝ)ᵀ, F.σ.permMatrix ℝ,
      permMatrix_transpose_mul_self F.σ, permMatrix_mul_transpose_self F.σ⟩, rfl⟩
  have heq : A_C = (F.σ.permMatrix ℝ)ᵀ * (F.L * F.U) := by
    rw [← F.perm_mul_eq, ← Matrix.mul_assoc, permMatrix_transpose_mul_self, Matrix.one_mul]
  rw [heq]; exact hperm_t.mul (F.isUnit_L.mul F.isUnit_U)

/-- Transposing the stored pivoted factorization `P_σ * A_C = L * U` yields
`A_Cᵀ = Uᵀ * Lᵀ * P_σ` without refactoring `A_Cᵀ`. -/
theorem LocalBlockLU.transpose_eq {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ}
    (F : LocalBlockLU A_C) : A_Cᵀ = F.Uᵀ * F.Lᵀ * F.σ.permMatrix ℝ := by
  have ht : A_Cᵀ * (F.σ.permMatrix ℝ)ᵀ = F.Uᵀ * F.Lᵀ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose F.perm_mul_eq
  calc A_Cᵀ = A_Cᵀ * ((F.σ.permMatrix ℝ)ᵀ * F.σ.permMatrix ℝ) := by
        rw [permMatrix_transpose_mul_self, Matrix.mul_one]
    _ = (A_Cᵀ * (F.σ.permMatrix ℝ)ᵀ) * F.σ.permMatrix ℝ := (Matrix.mul_assoc _ _ _).symm
    _ = F.Uᵀ * F.Lᵀ * F.σ.permMatrix ℝ := by rw [ht]

/-- Every invertible local diagonal block `A_C : Matrix (Fin k) (Fin k) ℝ` admits a reusable
pivoted LU factorization `LocalBlockLU A_C`. -/
theorem exists_localBlockLU {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ} (hA : IsUnit A_C) :
    Nonempty (LocalBlockLU A_C) := by
  obtain ⟨τ, L₀, U₀, hL₀, hU₀, hfact⟩ := Matrix.exists_isTransposeLU A_Cᵀ
  rw [Matrix.transpose_transpose] at hfact
  let σ : Equiv.Perm (Fin k) := τ⁻¹
  have hperm_eq : σ.permMatrix ℝ * A_C = L₀ * U₀ := by
    calc σ.permMatrix ℝ * A_C = τ⁻¹.permMatrix ℝ * (τ.permMatrix ℝ * L₀ * U₀) := by rw [hfact]
      _ = (τ⁻¹.permMatrix ℝ * τ.permMatrix ℝ) * (L₀ * U₀) := by simp only [Matrix.mul_assoc]
      _ = L₀ * U₀ := by
          rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, Matrix.one_mul]
  have hdetA : A_C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A_C).mp hA).ne_zero
  have hdet_prod : ∏ i : Fin k, U₀ i i ≠ 0 := by
    have h1 := congrArg Matrix.det hperm_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_permutation,
      Matrix.det_of_isUnitLowerTriangular hL₀, one_mul,
      Matrix.det_of_isUpperTriangular hU₀] at h1
    rw [← h1]; exact mul_ne_zero (Int.cast_ne_zero.mpr (Equiv.Perm.sign σ).ne_zero) hdetA
  exact ⟨⟨σ, L₀, U₀, hL₀, hU₀, hperm_eq,
    fun i ↦ Finset.prod_ne_zero_iff.mp hdet_prod i (Finset.mem_univ i)⟩⟩

/-- Primal local block solve `U⁻¹ *ᵥ (L⁻¹ *ᵥ (P_σ *ᵥ b))` reusing `P_σ * A_C = L * U`. -/
@[expose] noncomputable def solveLocalPrimal {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ}
    (F : LocalBlockLU A_C) (b : Fin k → ℝ) : Fin k → ℝ :=
  F.U⁻¹ *ᵥ (F.L⁻¹ *ᵥ (F.σ.permMatrix ℝ *ᵥ b))

theorem solveLocalPrimal_def {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ} (F : LocalBlockLU A_C)
    (b : Fin k → ℝ) :
    solveLocalPrimal F b = F.U⁻¹ *ᵥ (F.L⁻¹ *ᵥ (F.σ.permMatrix ℝ *ᵥ b)) := rfl

/-- Exactness of the primal local block solve: `solveLocalPrimal F b = A_C⁻¹ *ᵥ b`. -/
theorem solveLocalPrimal_eq_inv_mulVec {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ}
    (F : LocalBlockLU A_C) (b : Fin k → ℝ) :
    solveLocalPrimal F b = A_C⁻¹ *ᵥ b := by
  have hU_inv : F.U * F.U⁻¹ = 1 :=
    Matrix.mul_nonsing_inv F.U ((Matrix.isUnit_iff_isUnit_det F.U).mp F.isUnit_U)
  have hL_inv : F.L * F.L⁻¹ = 1 :=
    Matrix.mul_nonsing_inv F.L ((Matrix.isUnit_iff_isUnit_det F.L).mp F.isUnit_L)
  have hA_inv : A_C⁻¹ * A_C = 1 :=
    Matrix.nonsing_inv_mul A_C ((Matrix.isUnit_iff_isUnit_det A_C).mp F.isUnit_block)
  have hperm_mul : F.σ.permMatrix ℝ *ᵥ (A_C *ᵥ solveLocalPrimal F b) =
      F.σ.permMatrix ℝ *ᵥ b := by
    rw [Matrix.mulVec_mulVec, F.perm_mul_eq, solveLocalPrimal_def, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec (F.L⁻¹ *ᵥ (F.σ.permMatrix ℝ *ᵥ b)) F.U F.U⁻¹, hU_inv,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, hL_inv, Matrix.one_mulVec]
  have hmul : A_C *ᵥ solveLocalPrimal F b = b := by
    calc A_C *ᵥ solveLocalPrimal F b
        = ((F.σ.permMatrix ℝ)ᵀ * F.σ.permMatrix ℝ) *ᵥ (A_C *ᵥ solveLocalPrimal F b) := by
          rw [permMatrix_transpose_mul_self, Matrix.one_mulVec]
      _ = (F.σ.permMatrix ℝ)ᵀ *ᵥ (F.σ.permMatrix ℝ *ᵥ (A_C *ᵥ solveLocalPrimal F b)) := by
          rw [← Matrix.mulVec_mulVec]
      _ = ((F.σ.permMatrix ℝ)ᵀ * F.σ.permMatrix ℝ) *ᵥ b := by
          rw [hperm_mul, Matrix.mulVec_mulVec]
      _ = b := by rw [permMatrix_transpose_mul_self, Matrix.one_mulVec]
  calc solveLocalPrimal F b
      = (A_C⁻¹ * A_C) *ᵥ solveLocalPrimal F b := by rw [hA_inv, Matrix.one_mulVec]
    _ = A_C⁻¹ *ᵥ b := by rw [← Matrix.mulVec_mulVec, hmul]

/-- Transpose local block solve `P_σᵀ *ᵥ (Lᵀ⁻¹ *ᵥ (Uᵀ⁻¹ *ᵥ r))` reusing `(σ, L, U)`. -/
@[expose] noncomputable def solveLocalTranspose {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ}
    (F : LocalBlockLU A_C) (r : Fin k → ℝ) : Fin k → ℝ :=
  (F.σ.permMatrix ℝ)ᵀ *ᵥ (F.Lᵀ⁻¹ *ᵥ (F.Uᵀ⁻¹ *ᵥ r))

theorem solveLocalTranspose_def {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ} (F : LocalBlockLU A_C)
    (r : Fin k → ℝ) :
    solveLocalTranspose F r = (F.σ.permMatrix ℝ)ᵀ *ᵥ (F.Lᵀ⁻¹ *ᵥ (F.Uᵀ⁻¹ *ᵥ r)) := rfl

/-- Exactness of the transpose local block solve: `solveLocalTranspose F r = (A_Cᵀ)⁻¹ *ᵥ r`. -/
theorem solveLocalTranspose_eq_transpose_inv_mulVec {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ}
    (F : LocalBlockLU A_C) (r : Fin k → ℝ) :
    solveLocalTranspose F r = (A_Cᵀ)⁻¹ *ᵥ r := by
  have hUt_inv : F.Uᵀ * F.Uᵀ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv F.Uᵀ (by rw [Matrix.det_transpose]; exact F.det_U_ne_zero.isUnit)
  have hLt_inv : F.Lᵀ * F.Lᵀ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv F.Lᵀ (by rw [Matrix.det_transpose, F.det_L]; exact isUnit_one)
  have hAt_inv : (A_Cᵀ)⁻¹ * A_Cᵀ = 1 :=
    Matrix.nonsing_inv_mul A_Cᵀ
      (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det A_C).mp F.isUnit_block)
  have hmul : A_Cᵀ *ᵥ solveLocalTranspose F r = r := by
    calc A_Cᵀ *ᵥ solveLocalTranspose F r
        = (F.Uᵀ * F.Lᵀ) *ᵥ (F.σ.permMatrix ℝ *ᵥ
            ((F.σ.permMatrix ℝ)ᵀ *ᵥ (F.Lᵀ⁻¹ *ᵥ (F.Uᵀ⁻¹ *ᵥ r)))) := by
          rw [F.transpose_eq, solveLocalTranspose_def, ← Matrix.mulVec_mulVec]
      _ = (F.Uᵀ * F.Lᵀ) *ᵥ (F.Lᵀ⁻¹ *ᵥ (F.Uᵀ⁻¹ *ᵥ r)) := by
          rw [Matrix.mulVec_mulVec _ (F.σ.permMatrix ℝ) (F.σ.permMatrix ℝ)ᵀ,
            permMatrix_mul_transpose_self, Matrix.one_mulVec]
      _ = F.Uᵀ *ᵥ (F.Uᵀ⁻¹ *ᵥ r) := by
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ F.Lᵀ F.Lᵀ⁻¹, hLt_inv,
            Matrix.one_mulVec]
      _ = r := by rw [Matrix.mulVec_mulVec _ F.Uᵀ F.Uᵀ⁻¹, hUt_inv, Matrix.one_mulVec]
  calc solveLocalTranspose F r
      = ((A_Cᵀ)⁻¹ * A_Cᵀ) *ᵥ solveLocalTranspose F r := by rw [hAt_inv, Matrix.one_mulVec]
    _ = (A_Cᵀ)⁻¹ *ᵥ r := by rw [← Matrix.mulVec_mulVec, hmul]

/-- Discrete adjoint pairing between the primal and transpose local block solves:
`dotProduct (solveLocalPrimal F b) r = dotProduct b (solveLocalTranspose F r)`. -/
theorem solveLocal_adjoint_pairing {k : ℕ} {A_C : Matrix (Fin k) (Fin k) ℝ}
    (F : LocalBlockLU A_C) (b r : Fin k → ℝ) :
    dotProduct (solveLocalPrimal F b) r = dotProduct b (solveLocalTranspose F r) := by
  calc dotProduct (solveLocalPrimal F b) r
      = dotProduct (A_C⁻¹ *ᵥ b) r := by rw [solveLocalPrimal_eq_inv_mulVec]
    _ = dotProduct b ((A_C⁻¹)ᵀ *ᵥ r) := by
        rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
    _ = dotProduct b (solveLocalTranspose F r) := by
        rw [Matrix.transpose_nonsing_inv, solveLocalTranspose_eq_transpose_inv_mulVec]

end ReusableBlockLU

/-! ### Section 4.6: Setup and repeated-application complexity -/

section Complexity

/-- One-time setup cost `C_setup = c_g * (N + E) + c_lu * ∑ c, k_c ^ 3` (Equation 31). -/
@[expose] def btfSetupCost (c_g c_lu : ℝ) (N E : ℕ) {κ : Type*} [Fintype κ] (k : κ → ℕ) : ℝ :=
  c_g * ((N : ℝ) + (E : ℝ)) + c_lu * ∑ c : κ, (k c : ℝ) ^ 3

theorem btfSetupCost_def (c_g c_lu : ℝ) (N E : ℕ) {κ : Type*} [Fintype κ] (k : κ → ℕ) :
    btfSetupCost c_g c_lu N E k =
      c_g * ((N : ℝ) + (E : ℝ)) + c_lu * ∑ c : κ, (k c : ℝ) ^ 3 := rfl

/-- Per-RHS application cost `C_apply = c_tr * (N + E) + c_sub * ∑ c, k_c ^ 2` (Equation 32). -/
@[expose] def btfApplyCost (c_tr c_sub : ℝ) (N E : ℕ) {κ : Type*} [Fintype κ] (k : κ → ℕ) : ℝ :=
  c_tr * ((N : ℝ) + (E : ℝ)) + c_sub * ∑ c : κ, (k c : ℝ) ^ 2

theorem btfApplyCost_def (c_tr c_sub : ℝ) (N E : ℕ) {κ : Type*} [Fintype κ] (k : κ → ℕ) :
    btfApplyCost c_tr c_sub N E k =
      c_tr * ((N : ℝ) + (E : ℝ)) + c_sub * ∑ c : κ, (k c : ℝ) ^ 2 := rfl

/-- Total cost `C_block(m) = C_setup + m * C_apply` (Equation 33) across `m` right-hand sides. -/
@[expose] def btfAmortizedCost (C_setup C_apply : ℝ) (m : ℕ) : ℝ := C_setup + (m : ℝ) * C_apply

theorem btfAmortizedCost_def (C_setup C_apply : ℝ) (m : ℕ) :
    btfAmortizedCost C_setup C_apply m = C_setup + (m : ℝ) * C_apply := rfl

/-- Total cost `C_sweep(m) = m * n_pass * C_pass` (Equation 33) of repeated sweeping. -/
@[expose] def sweepAmortizedCost (m : ℕ) (n_pass C_pass : ℝ) : ℝ := (m : ℝ) * n_pass * C_pass

theorem sweepAmortizedCost_def (m : ℕ) (n_pass C_pass : ℝ) :
    sweepAmortizedCost m n_pass C_pass = (m : ℝ) * n_pass * C_pass := rfl

/-- In the acyclic DAG regime (`IsEmpty κ`), setup and application costs reduce to `O(N + E)`. -/
theorem btf_costs_of_isEmpty (c_g c_lu c_tr c_sub : ℝ) (N E : ℕ) {κ : Type*} [Fintype κ]
    [IsEmpty κ] (k : κ → ℕ) :
    btfSetupCost c_g c_lu N E k = c_g * ((N : ℝ) + (E : ℝ)) ∧
      btfApplyCost c_tr c_sub N E k = c_tr * ((N : ℝ) + (E : ℝ)) := by
  simp [btfSetupCost_def, btfApplyCost_def]

/-- Amortization condition (Equation 33): for `0 < m` right-hand sides, the reusable SCC/BTF
solver beats repeated directional sweeping iff `C_setup / m + C_apply < n_pass * C_pass`. -/
theorem btf_amortized_lt_sweep_iff {C_setup C_apply n_pass C_pass : ℝ} {m : ℕ} (hm : 0 < m) :
    btfAmortizedCost C_setup C_apply m < sweepAmortizedCost m n_pass C_pass ↔
      C_setup / (m : ℝ) + C_apply < n_pass * C_pass := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [btfAmortizedCost_def, sweepAmortizedCost_def, div_add' _ _ _ hm_pos.ne',
    div_lt_iff₀ hm_pos]
  ring_nf

end Complexity

/-! ### Non-vacuity witness: concrete `Fin 2` cyclic M-matrix and LU solve -/

section Witness

/-- Concrete `2 × 2` cyclic coupling block `W = !![0, 1 / 2; 1 / 3, 0]` satisfying every
hypothesis of Theorem 4.2 and admitting an explicit `LocalBlockLU (1 - W)`. -/
theorem exists_cyclic_fin_two_mmatrix_and_lu :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![1 / 3, 0]]
    W.IsIrreducible ∧ (∀ i, ∑ j, W i j ≤ 1) ∧ (∃ i, ∑ j, W i j < 1) ∧
      Matrix.perronRoot W < 1 ∧ (1 - W).IsNonsingularMMatrix ∧
      Nonempty (LocalBlockLU (1 - W)) := by
  intro W
  have hnn : ∀ i j, 0 ≤ W i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [W]
  have hsq : W ^ 2 = Matrix.of ![![1 / 6, 0], ![0, 1 / 6]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [W, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hirr : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by omega, by rw [hsq]; norm_num⟩
    · exact ⟨1, le_rfl, by norm_num [W]⟩
    · exact ⟨1, le_rfl, by norm_num [W]⟩
    · exact ⟨2, by omega, by rw [hsq]; norm_num⟩
  have hrow_le : ∀ i, ∑ j, W i j ≤ 1 := fun i ↦ by
    fin_cases i <;> norm_num [W, Fin.sum_univ_two]
  have hrow_lt : ∃ i, ∑ j, W i j < 1 := ⟨0, by norm_num [W, Fin.sum_univ_two]⟩
  obtain ⟨hρ, hM, hunit, _, _, _⟩ := thm_local_invertibility hirr hrow_le hrow_lt
  exact ⟨hirr, hrow_le, hrow_lt, hρ, hM, exists_localBlockLU hunit⟩

end Witness

end Papers.arxiv_2609_14982
