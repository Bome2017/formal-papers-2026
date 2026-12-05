module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Rational arrival processes
   with strictly positive densities need not be Markovian", arXiv:2603.28047 (v1),
   https://arxiv.org/abs/2603.28047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MomentGeneratingFunction
public import PaperLib.LinearAlgebra.Matrix.PeripheralSpectrum
public import Papers.arxiv_2603_28047.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Obstruction for Bounded Nonnegative Matrix Realisations

Formalizes Proposition 8 of Oscar Peralta (`arXiv:2603.28047v1`, Section 5), addressing the
reachability hypothesis used in the proof of the spectral obstruction:

* **Perron root bound under reachability**: When every state is reachable from `supp(α)` and
  `α C^k 1` is bounded for `k ≥ 1`, `Matrix.perronRoot C ≤ 1`
  (`perronRoot_le_one_of_bounded_of_reachable`).
* **Sharp repair of Proposition 8**: Under reachability (`∀ j, IsReachableFrom α C j`), all
  three parts (i)–(iii) hold (`matrixObstruction_of_reachable`).
* **Unconditional reduction to the reachable subsystem**: Without assuming reachability,
  restricting `(α, C)` to `reachableSet α C` yields `perronRoot (submatrixClass C S) = 1` and
  shows that `z₀⁻¹` is a root of unity eigenvalue of `C` (`matrixObstruction_reachable_submatrix`).
* **Counterexamples without reachability**: Without reachability, `α = ![1, 0]` and
  `C = diagonal ![1, 2]` satisfy all literal hypotheses of Proposition 8 with
  `B(z) = z / (1 - z)` and pole `z₀ = 1`, yet `Matrix.perronRoot C = 2 ≠ 1`
  (`counterexample_matrixObstruction_without_reachability`); similarly, a `4 × 4` block
  counterexample refutes part (iii) for general unit-modulus eigenvalues `‖μ‖ = 1` as well as
  part (ii) (`counterexample_matrixObstruction_unit_eigenvalue_not_root_of_unity`).

## Source correspondence

Corresponds to `RAPnotMAP_Final.tex` (`arXiv:2603.28047v1`), Section 5, Proposition 8.
See `README.md` (`## Formalization Notes`) for further discussion of the reachability hypothesis.
-/

namespace Papers.arxiv_2603_28047

open scoped Matrix Topology ENNReal
open Filter

public section

/-! ### 1. Reachability and Perron-root bound (Proposition 8) -/

private theorem matrixPow_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (n : ℕ) (i j : ι) :
    0 ≤ (C ^ n) i j := by
  induction n generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih i r) (hC r j)

private theorem vecMul_matrixPow_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (hα : ∀ i, 0 ≤ α i)
    (n : ℕ) (i : ι) :
    0 ≤ (α ᵥ* (C ^ n)) i :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (hα r) (matrixPow_nonneg_of_nonneg hC n r i)

/-- State `j` is reachable from `supp(α)` under `C` if `(α C^m)_j > 0` for some `m ≥ 0`. -/
def IsReachableFrom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (C : Matrix ι ι ℝ) (j : ι) : Prop :=
  ∃ m : ℕ, 0 < (α ᵥ* (C ^ m)) j

theorem isReachableFrom_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (C : Matrix ι ι ℝ) (j : ι) :
    IsReachableFrom α C j ↔ ∃ m : ℕ, 0 < (α ᵥ* (C ^ m)) j := Iff.rfl

private theorem norm_le_perronRoot_of_mem_spectrum_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ Matrix.perronRoot A := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_trans (le_iSup (fun _ : μ ∈ spectrum ℂ (A.map Complex.ofReal) ↦ (‖μ‖₊ : ℝ≥0∞)) hμ)
      (le_iSup (fun k : ℂ ↦ ⨆ (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)), (‖k‖₊ : ℝ≥0∞)) μ)
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hle
  have hnorm_nn : (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rwa [hnorm_nn, ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)] at hle

/-- If `C ≥ 0`, `α ≥ 0`, every state is reachable from `supp(α)`, and `α C^k 1` is bounded for
`k ≥ 1`, then `Matrix.perronRoot C ≤ 1`. -/
theorem perronRoot_le_one_of_bounded_of_reachable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (hα : ∀ i, 0 ≤ α i)
    (hreach : ∀ j : ι, IsReachableFrom α C j)
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq α C k| ≤ M) :
    Matrix.perronRoot C ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hρpos : 0 < Matrix.perronRoot C := by linarith
  obtain ⟨J, hJ, _⟩ := Matrix.exists_isBasicClass_mem_spectrum_of_perronRoot_pos hC hρpos
  classical
  rw [Matrix.isBasicClass_iff_of_fintype] at hJ
  rcases hJ with ⟨hJ_comm, hρJ⟩
  have hD_irr : (Matrix.submatrixClass C J).IsIrreducible :=
    Matrix.isIrreducible_submatrixClass hC hJ_comm
  obtain ⟨j₀, hj₀⟩ := hJ_comm.1
  have : Nonempty J := ⟨⟨j₀, hj₀⟩⟩
  obtain ⟨m, hm⟩ := hreach j₀
  obtain ⟨r, u, _v, hr0, hu, _hv, hDu, _hvD, _hvu⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hD_irr
  have hr_eq : r = Matrix.perronRoot C := by
    have := Matrix.perronRoot_eq_of_isIrreducible_mulVec hD_irr hr0.le hu hDu
    linarith
  have hr1 : 1 < r := hr_eq ▸ hgt
  let S_u : ℝ := ∑ x : J, u x
  have hSu_pos : 0 < S_u :=
    Finset.sum_pos (fun x _ ↦ hu x) Finset.univ_nonempty
  let q : J → ℝ := fun x ↦ u x / S_u
  have hq_pos : ∀ x : J, 0 < q x := fun x ↦ div_pos (hu x) hSu_pos
  have hq_le_one : ∀ x : J, q x ≤ 1 := fun x ↦ by
    have hsum : ∑ y : J, q y = 1 := by
      simp only [q, ← Finset.sum_div]
      exact div_self hSu_pos.ne'
    calc q x ≤ ∑ y : J, q y :=
          Finset.single_le_sum (fun y _ ↦ (hq_pos y).le) (Finset.mem_univ x)
      _ = 1 := hsum
  have hDq : (Matrix.submatrixClass C J) *ᵥ q = r • q := by
    ext x
    have hqx : q = S_u⁻¹ • u := by
      ext y; simp [q, div_eq_mul_inv, mul_comm]
    rw [hqx, Matrix.mulVec_smul, hDu, smul_comm]
  have hDpow_q : ∀ n : ℕ, ((Matrix.submatrixClass C J) ^ n) *ᵥ q = (r ^ n) • q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hDq, smul_smul,
        ← pow_succ]
  let β : J → ℝ := fun x ↦ (α ᵥ* (C ^ m)) x.1
  have hβ_nonneg : ∀ x : J, 0 ≤ β x := fun x ↦ vecMul_matrixPow_nonneg_of_nonneg hC hα m x.1
  have hβq_pos : 0 < β ⬝ᵥ q := by
    have hterm : 0 < β ⟨j₀, hj₀⟩ * q ⟨j₀, hj₀⟩ := mul_pos hm (hq_pos ⟨j₀, hj₀⟩)
    have hle : β ⟨j₀, hj₀⟩ * q ⟨j₀, hj₀⟩ ≤ ∑ x : J, β x * q x :=
      Finset.single_le_sum (fun x _ ↦ mul_nonneg (hβ_nonneg x) (hq_pos x).le)
        (Finset.mem_univ _)
    exact lt_of_lt_of_le hterm hle
  obtain ⟨M, hM⟩ := hbdd
  have hlower : ∀ n : ℕ, 1 ≤ n → (β ⬝ᵥ q) * r ^ n ≤ Matrix.momentSeq α C (m + n) := by
    intro n _
    have hmom :
        Matrix.momentSeq α C (m + n) =
          ∑ y : ι, ∑ x : ι, (α ᵥ* (C ^ m)) x * (C ^ n) x y := by
      rw [Matrix.momentSeq_def, pow_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.mulVec, mul_one, Finset.mul_sum]
      exact Finset.sum_comm
    have h1 :
        ∑ y : J, ∑ x : J, β x * (C ^ n) x.1 y.1 ≤
          ∑ y : ι, ∑ x : ι, (α ᵥ* (C ^ m)) x * (C ^ n) x y := by
      have hinner : ∀ y : ι, ∑ x : J, (α ᵥ* (C ^ m)) x.1 * (C ^ n) x.1 y ≤
          ∑ x : ι, (α ᵥ* (C ^ m)) x * (C ^ n) x y := by
        intro y
        have hmap :
            ∑ x : J, (α ᵥ* (C ^ m)) x.1 * (C ^ n) x.1 y =
              ∑ x ∈ (Finset.univ : Finset J).map ⟨Subtype.val, Subtype.coe_injective⟩,
                (α ᵥ* (C ^ m)) x * (C ^ n) x y := by
          rw [Finset.sum_map]; rfl
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ ↦ mul_nonneg (vecMul_matrixPow_nonneg_of_nonneg hC hα m x)
            (matrixPow_nonneg_of_nonneg hC n x y))
      calc ∑ y : J, ∑ x : J, β x * (C ^ n) x.1 y.1
          ≤ ∑ y : J, ∑ x : ι, (α ᵥ* (C ^ m)) x * (C ^ n) x y.1 :=
            Finset.sum_le_sum fun y _ ↦ hinner y.1
        _ = ∑ y ∈ (Finset.univ : Finset J).map ⟨Subtype.val, Subtype.coe_injective⟩,
              ∑ x : ι, (α ᵥ* (C ^ m)) x * (C ^ n) x y := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ y : ι, ∑ x : ι, (α ᵥ* (C ^ m)) x * (C ^ n) x y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun y _ _ ↦ Finset.sum_nonneg fun x _ ↦
                mul_nonneg (vecMul_matrixPow_nonneg_of_nonneg hC hα m x)
                  (matrixPow_nonneg_of_nonneg hC n x y))
    have h2 :
        ∑ y : J, ∑ x : J, β x * ((Matrix.submatrixClass C J) ^ n) x y * q y ≤
          ∑ y : J, ∑ x : J, β x * (C ^ n) x.1 y.1 := by
      refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
      have hD_nonneg := matrixPow_nonneg_of_nonneg (fun a b : J ↦ hC a.1 b.1) n x y
      have hsub_le := Matrix.pow_submatrixClass_le_of_nonneg hC J n x y
      calc β x * ((Matrix.submatrixClass C J) ^ n) x y * q y
          ≤ β x * ((Matrix.submatrixClass C J) ^ n) x y * 1 :=
            mul_le_mul_of_nonneg_left (hq_le_one y) (mul_nonneg (hβ_nonneg x) hD_nonneg)
        _ = β x * ((Matrix.submatrixClass C J) ^ n) x y := mul_one _
        _ ≤ β x * (C ^ n) x.1 y.1 := mul_le_mul_of_nonneg_left hsub_le (hβ_nonneg x)
    have h3 :
        (β ⬝ᵥ q) * r ^ n =
          ∑ y : J, ∑ x : J, β x * ((Matrix.submatrixClass C J) ^ n) x y * q y := by
      calc (β ⬝ᵥ q) * r ^ n
          = β ⬝ᵥ ((r ^ n) • q) := by rw [dotProduct_smul, smul_eq_mul, mul_comm]
        _ = β ⬝ᵥ (((Matrix.submatrixClass C J) ^ n) *ᵥ q) := by rw [hDpow_q]
        _ = ∑ x : J, ∑ y : J, β x * (((Matrix.submatrixClass C J) ^ n) x y * q y) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = ∑ y : J, ∑ x : J, β x * ((Matrix.submatrixClass C J) ^ n) x y * q y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            ring
    rw [hmom]
    calc (β ⬝ᵥ q) * r ^ n
        = ∑ y : J, ∑ x : J, β x * ((Matrix.submatrixClass C J) ^ n) x y * q y := h3
      _ ≤ ∑ y : J, ∑ x : J, β x * (C ^ n) x.1 y.1 := h2
      _ ≤ ∑ y : ι, ∑ x : ι, (α ᵥ* (C ^ m)) x * (C ^ n) x y := h1
  have hlim : Tendsto (fun n : ℕ ↦ (β ⬝ᵥ q) * r ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr1).const_mul_atTop hβq_pos
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hlim (M + 1)).exists_forall_of_atTop
  have hN1 : 1 ≤ max N 1 := le_max_right _ _
  have hbd := (abs_le.mp (hM (m + max N 1) (by omega))).2
  have hlow := hlower (max N 1) hN1
  have hbig := hN (max N 1) (le_max_left _ _)
  linarith

/-- Sharp repair of **Proposition 8** of `arXiv:2603.28047v1`
under the missing reachability assumption `∀ j, IsReachableFrom α C j`. -/
theorem matrixObstruction_of_reachable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (hα : ∀ i, 0 ≤ α i)
    (hreach : ∀ j : ι, IsReachableFrom α C j)
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq α C k| ≤ M)
    {U : Set ℂ} (hU_conn : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {B : ℂ → ℂ} (hB_ana : AnalyticOnNhd ℂ B U)
    (hB_series : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun k : ℕ ↦ (Matrix.momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (B z))
    {z₀ : ℂ} (hz₀_norm : ‖z₀‖ = 1)
    (hz₀_punct : ∃ δ : ℝ, 0 < δ ∧ Metric.ball z₀ δ \ {z₀} ⊆ U)
    (hz₀_pole : Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] z₀) atTop) :
    (∀ w : ℂ, (∃ δ : ℝ, 0 < δ ∧ Metric.ball w δ \ {w} ⊆ U) →
      Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] w) atTop →
      w ≠ 0 ∧ w⁻¹ ∈ spectrum ℂ (C.map Complex.ofReal)) ∧
    (Matrix.perronRoot C = 1 ∧ z₀⁻¹ ∈ spectrum ℂ (C.map Complex.ofReal) ∧ ‖z₀⁻¹‖ = 1) ∧
    (∀ μ ∈ spectrum ℂ (C.map Complex.ofReal), ‖μ‖ = 1 → ∃ N : ℕ, 1 ≤ N ∧ μ ^ N = 1) := by
  have hi : ∀ w : ℂ, (∃ δ : ℝ, 0 < δ ∧ Metric.ball w δ \ {w} ⊆ U) →
      Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] w) atTop →
      w ≠ 0 ∧ w⁻¹ ∈ spectrum ℂ (C.map Complex.ofReal) := fun w hw_p hw_pole ↦
    Matrix.resolventGfPole_mem_spectrum α C hU_conn h0 hB_ana hB_series hw_p hw_pole
  obtain ⟨_, hz₀_spec⟩ := hi z₀ hz₀_punct hz₀_pole
  have hz₀_inv_norm : ‖z₀⁻¹‖ = 1 := by simp [hz₀_norm]
  have hρ_ge : 1 ≤ Matrix.perronRoot C := by
    rw [← hz₀_inv_norm]
    exact norm_le_perronRoot_of_mem_spectrum_aux C hz₀_spec
  have hρ_le : Matrix.perronRoot C ≤ 1 :=
    perronRoot_le_one_of_bounded_of_reachable hC hα hreach hbdd
  have hρ : Matrix.perronRoot C = 1 := le_antisymm hρ_le hρ_ge
  refine ⟨hi, ⟨hρ, hz₀_spec, hz₀_inv_norm⟩, fun μ hμ hnorm ↦ ?_⟩
  exact Matrix.is_root_of_unity_of_nonneg_perronRoot_one hC hρ hμ hnorm

/-! ### 2. Unconditional reduction to the reachable subsystem -/

/-- Set of states reachable from `supp(α)` under `C`. -/
def reachableSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (C : Matrix ι ι ℝ) : Set ι :=
  {j : ι | IsReachableFrom α C j}

theorem mem_reachableSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (C : Matrix ι ι ℝ) (j : ι) :
    j ∈ reachableSet α C ↔ IsReachableFrom α C j := Iff.rfl

/-- The reachable set is exit-closed under `C ≥ 0`. -/
theorem reachableSet_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (hα : ∀ i, 0 ≤ α i) :
    ∀ a ∈ reachableSet α C, ∀ b, b ∉ reachableSet α C → C a b = 0 := by
  intro a ha b hb
  by_contra hne
  have hpos : 0 < C a b := lt_of_le_of_ne (hC a b) (Ne.symm hne)
  obtain ⟨m, hm⟩ := ha
  have hterm : 0 < (α ᵥ* (C ^ m)) a * C a b := mul_pos hm hpos
  have hstep : (α ᵥ* (C ^ m)) a * C a b ≤ (α ᵥ* (C ^ (m + 1))) b := by
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    exact Finset.single_le_sum
      (fun x _ ↦ mul_nonneg (vecMul_matrixPow_nonneg_of_nonneg hC hα m x) (hC x b))
      (Finset.mem_univ a)
  exact hb ⟨m + 1, lt_of_lt_of_le hterm hstep⟩

private theorem vecMul_submatrixClass_reachableSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (hα : ∀ i, 0 ≤ α i)
    [Fintype ↥(reachableSet α C)] [DecidableEq ↥(reachableSet α C)] (k : ℕ) :
    (∀ x : ↥(reachableSet α C),
      ((fun y : ↥(reachableSet α C) ↦ α y.1) ᵥ*
        ((Matrix.submatrixClass C (reachableSet α C)) ^ k)) x = (α ᵥ* (C ^ k)) x.1) ∧
    (∀ y : ι, y ∉ reachableSet α C → (α ᵥ* (C ^ k)) y = 0) := by
  induction k with
  | zero =>
    refine ⟨fun x ↦ by simp [Matrix.vecMul_one], fun y hy ↦ ?_⟩
    have hnonneg : 0 ≤ α y := hα y
    have hnot : ¬ 0 < α y := fun hpos ↦ hy ⟨0, by simpa using hpos⟩
    simp only [pow_zero, Matrix.vecMul_one]
    exact le_antisymm (le_of_not_gt hnot) hnonneg
  | succ k ih =>
    rcases ih with ⟨ih_in, ih_out⟩
    have hout : ∀ y : ι, y ∉ reachableSet α C → (α ᵥ* (C ^ (k + 1))) y = 0 := by
      intro y hy
      have hnonneg := vecMul_matrixPow_nonneg_of_nonneg hC hα (k + 1) y
      have hnot : ¬ 0 < (α ᵥ* (C ^ (k + 1))) y := fun hpos ↦ hy ⟨k + 1, hpos⟩
      exact le_antisymm (le_of_not_gt hnot) hnonneg
    refine ⟨fun x ↦ ?_, hout⟩
    let αS : ↥(reachableSet α C) → ℝ := fun y ↦ α y.1
    let CS := Matrix.submatrixClass C (reachableSet α C)
    have hxL : (αS ᵥ* (CS ^ (k + 1))) x =
        ∑ z : ↥(reachableSet α C), (αS ᵥ* (CS ^ k)) z * CS z x := by
      rw [pow_succ, ← Matrix.vecMul_vecMul]; rfl
    have hxR : (α ᵥ* (C ^ (k + 1))) x.1 = ∑ z : ι, (α ᵥ* (C ^ k)) z * C z x.1 := by
      rw [pow_succ, ← Matrix.vecMul_vecMul]; rfl
    have h1 :
        ∑ z : ↥(reachableSet α C), (αS ᵥ* (CS ^ k)) z * CS z x =
          ∑ z : ↥(reachableSet α C), (α ᵥ* (C ^ k)) z.1 * C z.1 x.1 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ih_in z]
      rfl
    have h2 :
        ∑ z : ↥(reachableSet α C), (α ᵥ* (C ^ k)) z.1 * C z.1 x.1 =
          ∑ z ∈ (Finset.univ : Finset ↥(reachableSet α C)).map
            ⟨Subtype.val, Subtype.coe_injective⟩, (α ᵥ* (C ^ k)) z * C z x.1 := by
      rw [Finset.sum_map]; rfl
    rw [hxL, hxR, h1, h2]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    have hz_not : z ∉ reachableSet α C := fun hmem ↦
      hz (Finset.mem_map.mpr ⟨⟨z, hmem⟩, Finset.mem_univ _, rfl⟩)
    rw [ih_out z hz_not, zero_mul]

/-- Restricting `(α, C)` to `reachableSet α C` preserves all moments `α C^k 1`. -/
theorem matrixMoment_submatrixClass_reachableSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (hα : ∀ i, 0 ≤ α i)
    [Fintype ↥(reachableSet α C)] [DecidableEq ↥(reachableSet α C)] (k : ℕ) :
    Matrix.momentSeq (fun x : ↥(reachableSet α C) ↦ α x.1)
      (Matrix.submatrixClass C (reachableSet α C)) k = Matrix.momentSeq α C k := by
  obtain ⟨hin, hout⟩ := vecMul_submatrixClass_reachableSet hC hα k
  have hL :
      Matrix.momentSeq (fun x : ↥(reachableSet α C) ↦ α x.1)
          (Matrix.submatrixClass C (reachableSet α C)) k =
        ∑ x : ↥(reachableSet α C),
          ((fun y : ↥(reachableSet α C) ↦ α y.1) ᵥ*
            (Matrix.submatrixClass C (reachableSet α C) ^ k)) x := by
    rw [Matrix.momentSeq_def, Matrix.dotProduct_mulVec]
    simp [dotProduct]
  have hR : Matrix.momentSeq α C k = ∑ y : ι, (α ᵥ* (C ^ k)) y := by
    rw [Matrix.momentSeq_def, Matrix.dotProduct_mulVec]
    simp [dotProduct]
  rw [hL, hR]
  calc ∑ x : ↥(reachableSet α C),
          ((fun y : ↥(reachableSet α C) ↦ α y.1) ᵥ*
            (Matrix.submatrixClass C (reachableSet α C) ^ k)) x
      = ∑ x : ↥(reachableSet α C), (α ᵥ* (C ^ k)) x.1 :=
        Finset.sum_congr rfl fun x _ ↦ hin x
    _ = ∑ y ∈ (Finset.univ : Finset ↥(reachableSet α C)).map
          ⟨Subtype.val, Subtype.coe_injective⟩, (α ᵥ* (C ^ k)) y := by
        rw [Finset.sum_map]; rfl
    _ = ∑ y : ι, (α ᵥ* (C ^ k)) y :=
        Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦
          hout y fun hmem ↦ hy (Finset.mem_map.mpr ⟨⟨y, hmem⟩, Finset.mem_univ _, rfl⟩)

/-- Every state in `reachableSet α C` is reachable within the restricted subsystem. -/
theorem isReachableFrom_submatrixClass_reachableSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (hα : ∀ i, 0 ≤ α i)
    [Fintype ↥(reachableSet α C)] [DecidableEq ↥(reachableSet α C)]
    (x : ↥(reachableSet α C)) :
    IsReachableFrom (fun y : ↥(reachableSet α C) ↦ α y.1)
      (Matrix.submatrixClass C (reachableSet α C)) x := by
  obtain ⟨m, hm⟩ := x.2
  refine ⟨m, ?_⟩
  rw [(vecMul_submatrixClass_reachableSet hC hα m).1 x]
  exact hm

/-- Unrestricted reachable-subsystem form of **Proposition 8**
used in **Theorem 9**: without assuming reachability of all states of `C`, the
conclusion holds on `reachableSet α C`, and in particular `z₀⁻¹` is a root-of-unity eigenvalue of
`C`. -/
theorem matrixObstruction_reachable_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (hα : ∀ i, 0 ≤ α i)
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq α C k| ≤ M)
    {U : Set ℂ} (hU_conn : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {B : ℂ → ℂ} (hB_ana : AnalyticOnNhd ℂ B U)
    (hB_series : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun k : ℕ ↦ (Matrix.momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (B z))
    {z₀ : ℂ} (hz₀_norm : ‖z₀‖ = 1)
    (hz₀_punct : ∃ δ : ℝ, 0 < δ ∧ Metric.ball z₀ δ \ {z₀} ⊆ U)
    (hz₀_pole : Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] z₀) atTop) :
    (∀ w : ℂ, (∃ δ : ℝ, 0 < δ ∧ Metric.ball w δ \ {w} ⊆ U) →
      Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] w) atTop →
      w ≠ 0 ∧ w⁻¹ ∈ spectrum ℂ (C.map Complex.ofReal)) ∧
    (∀ [Fintype ↥(reachableSet α C)] [DecidableEq ↥(reachableSet α C)],
      Matrix.perronRoot (Matrix.submatrixClass C (reachableSet α C)) = 1 ∧
        z₀⁻¹ ∈ spectrum ℂ ((Matrix.submatrixClass C (reachableSet α C)).map Complex.ofReal)) ∧
    (z₀⁻¹ ∈ spectrum ℂ (C.map Complex.ofReal) ∧
      ∃ N : ℕ, 1 ≤ N ∧ (z₀⁻¹) ^ N = 1) := by
  have hi : ∀ w : ℂ, (∃ δ : ℝ, 0 < δ ∧ Metric.ball w δ \ {w} ⊆ U) →
      Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] w) atTop →
      w ≠ 0 ∧ w⁻¹ ∈ spectrum ℂ (C.map Complex.ofReal) := fun w hw_p hw_pole ↦
    Matrix.resolventGfPole_mem_spectrum α C hU_conn h0 hB_ana hB_series hw_p hw_pole
  obtain ⟨_, hz₀_spec⟩ := hi z₀ hz₀_punct hz₀_pole
  have hsub :
      ∀ [Fintype ↥(reachableSet α C)] [DecidableEq ↥(reachableSet α C)],
        Matrix.perronRoot (Matrix.submatrixClass C (reachableSet α C)) = 1 ∧
          z₀⁻¹ ∈ spectrum ℂ ((Matrix.submatrixClass C (reachableSet α C)).map Complex.ofReal) ∧
          ∃ N : ℕ, 1 ≤ N ∧ (z₀⁻¹) ^ N = 1 := by
    intro _ _
    let αS : ↥(reachableSet α C) → ℝ := fun x ↦ α x.1
    let CS : Matrix ↥(reachableSet α C) ↥(reachableSet α C) ℝ :=
      Matrix.submatrixClass C (reachableSet α C)
    have hmom_eq : ∀ k : ℕ, Matrix.momentSeq αS CS k = Matrix.momentSeq α C k :=
      matrixMoment_submatrixClass_reachableSet hC hα
    have hCS_nonneg : ∀ x y : ↥(reachableSet α C), 0 ≤ CS x y := fun x y ↦ hC x.1 y.1
    have hαS_nonneg : ∀ x : ↥(reachableSet α C), 0 ≤ αS x := fun x ↦ hα x.1
    have hreachS : ∀ x : ↥(reachableSet α C), IsReachableFrom αS CS x :=
      isReachableFrom_submatrixClass_reachableSet hC hα
    have hbddS : ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq αS CS k| ≤ M := by
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨M, fun k hk ↦ by rw [hmom_eq k]; exact hM k hk⟩
    have hseriesS : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
        HasSum (fun k : ℕ ↦ (Matrix.momentSeq αS CS (k + 1) : ℂ) * z ^ (k + 1)) (B z) := by
      obtain ⟨r, hr0, hr⟩ := hB_series
      refine ⟨r, hr0, fun z hz ↦ ?_⟩
      simpa [hmom_eq] using hr z hz
    have hobs := matrixObstruction_of_reachable hCS_nonneg hαS_nonneg hreachS hbddS
      hU_conn h0 hB_ana hseriesS hz₀_norm hz₀_punct hz₀_pole
    exact ⟨hobs.2.1.1, hobs.2.1.2.1, hobs.2.2 _ hobs.2.1.2.1 hobs.2.1.2.2⟩
  classical
  obtain ⟨_, _, hroot⟩ := hsub
  refine ⟨hi, fun [Fintype ↥(reachableSet α C)] [DecidableEq ↥(reachableSet α C)] ↦ ?_,
    ⟨hz₀_spec, hroot⟩⟩
  obtain ⟨h1, h2, _⟩ := hsub
  exact ⟨h1, h2⟩

/-! ### 3. Counterexamples without reachability and non-vacuity witness -/

private theorem geometric_gf_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {C : Matrix ι ι ℝ} (hmom : ∀ k : ℕ, Matrix.momentSeq α C k = 1) :
    IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) ∧
      IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) ∧
      (0 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) ∧
      AnalyticOnNhd ℂ (fun z : ℂ ↦ z / (1 - z)) {(1 : ℂ)}ᶜ ∧
      (∀ z : ℂ, ‖z‖ < 1 →
        HasSum (fun k : ℕ ↦ (Matrix.momentSeq α C (k + 1) : ℂ) * z ^ (k + 1))
          (z / (1 - z))) ∧
      ‖(1 : ℂ)‖ = 1 ∧
      Metric.ball (1 : ℂ) 1 \ {(1 : ℂ)} ⊆ {(1 : ℂ)}ᶜ ∧
      Tendsto (fun z : ℂ ↦ ‖z / (1 - z)‖) (𝓝[≠] (1 : ℂ)) atTop := by
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  let B : ℂ → ℂ := fun z ↦ z / (1 - z)
  let z₀ : ℂ := 1
  have hconn : IsPreconnected U := by
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      norm_num
    exact ((Set.finite_singleton (1 : ℂ)).countable.isPathConnected_compl_of_one_lt_rank
      hrank).isConnected.isPreconnected
  have hana : AnalyticOnNhd ℂ B U :=
    fun _ hz ↦ analyticAt_id.div (analyticAt_const.sub analyticAt_id)
      (sub_ne_zero.mpr (Ne.symm hz))
  have hseries : ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun k : ℕ ↦ (Matrix.momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (B z) := by
    intro z hz
    have hs : HasSum (fun k : ℕ ↦ z * z ^ k) (z * (1 - z)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hz).mul_left z
    have hfn : (fun k : ℕ ↦ (Matrix.momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) =
        fun k : ℕ ↦ z * z ^ k := by
      ext k
      rw [hmom (k + 1)]
      simp [pow_succ']
    rw [hfn, show B z = z * (1 - z)⁻¹ by simp [B, div_eq_mul_inv]]
    exact hs
  have hpole : Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] z₀) atTop := by
    have hnum : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] z₀) (𝓝 1) := by
      simpa [z₀] using ((continuous_id.norm).continuousAt (x := z₀)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hden_lim : Tendsto (fun z : ℂ ↦ ‖1 - z‖) (𝓝[≠] z₀) (𝓝 0) := by
      have h0 : ‖(1 : ℂ) - z₀‖ = 0 := by simp [z₀]
      rw [← h0]
      exact (((continuous_const.sub continuous_id).norm).continuousAt (x := z₀)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hden_pos : ∀ᶠ z in 𝓝[≠] z₀, 0 < ‖1 - z‖ := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
    have hinv : Tendsto (fun z : ℂ ↦ (‖1 - z‖)⁻¹) (𝓝[≠] z₀) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hden_lim hden_pos)
    refine (Tendsto.pos_mul_atTop one_pos hnum hinv).congr fun z ↦ ?_
    simp [B, div_eq_mul_inv]
  exact ⟨isClosed_singleton.isOpen_compl, hconn, by simp, hana, hseries, by simp,
    fun _ hz ↦ hz.2, hpole⟩

/-- `B` is analytic on a preconnected set `U ∋ 0` and agrees with the matrix moment generating
function `∑_{k=1}^∞ (α C^k 1) z^k` on a disk around `0`. -/
def IsAnalyticMomentGf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (C : Matrix ι ι ℝ) (U : Set ℂ) (B : ℂ → ℂ) : Prop :=
  IsPreconnected U ∧ (0 : ℂ) ∈ U ∧ AnalyticOnNhd ℂ B U ∧
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun k : ℕ ↦ (Matrix.momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (B z)

@[simp, grind =]
theorem isAnalyticMomentGf_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (C : Matrix ι ι ℝ) (U : Set ℂ) (B : ℂ → ℂ) :
    IsAnalyticMomentGf α C U B ↔
      IsPreconnected U ∧ (0 : ℂ) ∈ U ∧ AnalyticOnNhd ℂ B U ∧
        ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
          HasSum (fun k : ℕ ↦ (Matrix.momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (B z) :=
  Iff.rfl

/-- `z₀` is a pole of `B` approached from a punctured neighborhood contained in `U`. -/
def IsPuncturedPoleOn (U : Set ℂ) (B : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ Metric.ball z₀ δ \ {z₀} ⊆ U) ∧
    Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] z₀) atTop

@[simp, grind =]
theorem isPuncturedPoleOn_iff (U : Set ℂ) (B : ℂ → ℂ) (z₀ : ℂ) :
    IsPuncturedPoleOn U B z₀ ↔
      (∃ δ : ℝ, 0 < δ ∧ Metric.ball z₀ δ \ {z₀} ⊆ U) ∧
        Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] z₀) atTop := Iff.rfl

/-- Counterexample showing that the literal statement of Proposition 8
fails in part (ii) without assuming reachability of all
states from `supp(α)`: taking `α = (1, 0)` and `C = diag(1, 2)` yields `b_k = 1`, generating
function `B(z) = z / (1 - z)` with pole `z₀ = 1`, and yet `ρ(C) = 2 ≠ 1`. -/
theorem counterexample_matrixObstruction_without_reachability :
    ∃ (α : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 ≤ α i) ∧
      (∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq α C k| ≤ 1) ∧
      IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) ∧
      IsAnalyticMomentGf α C {(1 : ℂ)}ᶜ (fun z : ℂ ↦ z / (1 - z)) ∧
      ‖(1 : ℂ)‖ = 1 ∧ IsPuncturedPoleOn {(1 : ℂ)}ᶜ (fun z : ℂ ↦ z / (1 - z)) 1 ∧
      Matrix.perronRoot C = 2 ∧ Matrix.perronRoot C ≠ 1 := by
  let α : Fin 2 → ℝ := ![1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hC : ∀ i j, 0 ≤ C i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C]
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> simp [α]
  have hmom : ∀ k : ℕ, Matrix.momentSeq α C k = 1 := by
    intro k
    have hpow : C ^ k = Matrix.diagonal ![(1 : ℝ) ^ k, (2 : ℝ) ^ k] := by
      simp [C, Matrix.diagonal_pow]
    simp [Matrix.momentSeq_def, hpow, dotProduct, Matrix.mulVec, Fin.sum_univ_two, α]
  obtain ⟨hU_open, hU_conn, h0, hana, hseries, hz₀_norm, hz₀_punct, hpole⟩ :=
    geometric_gf_witness hmom
  have hchar : (C.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) := by
    have hmap : C.map Complex.ofReal = Matrix.diagonal ![(1 : ℂ), 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C]
    rw [hmap, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  have h2_spec : (2 : ℂ) ∈ spectrum ℂ (C.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
    simp [Polynomial.IsRoot]
  have hρ_ge : 2 ≤ Matrix.perronRoot C := by
    have h := norm_le_perronRoot_of_mem_spectrum_aux C h2_spec
    simpa using h
  have hρ_le : Matrix.perronRoot C ≤ 2 := by
    have hspec_le : ∀ μ ∈ spectrum ℂ (C.map Complex.ofReal), (‖μ‖₊ : ℝ≥0∞) ≤ 2 := by
      intro μ hμ
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar] at hμ
      simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hμ
      rcases hμ with rfl | rfl <;> norm_num
    have hrad : spectralRadius ℂ (C.map Complex.ofReal) ≤ 2 := by
      rw [spectralRadius_eq_of_unital]
      exact iSup₂_le hspec_le
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hrad
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hrad
    exact hrad
  have hρ : Matrix.perronRoot C = 2 := le_antisymm hρ_le hρ_ge
  have hCne : Matrix.perronRoot C ≠ 1 := by rw [hρ]; norm_num
  exact ⟨α, C, hC, hα, fun k _ ↦ by rw [hmom k]; norm_num, hU_open,
    (isAnalyticMomentGf_iff ..).mpr ⟨hU_conn, h0, hana, 1, zero_lt_one, hseries⟩, hz₀_norm,
    (isPuncturedPoleOn_iff ..).mpr ⟨⟨1, zero_lt_one, hz₀_punct⟩, hpole⟩, hρ, hCne⟩

/-- Disproof of the unguarded Perron-root conclusion `ρ(C) = 1` when reachability is omitted. -/
theorem not_matrixObstruction_without_reachability :
    ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (C : Matrix ι ι ℝ),
      (∀ i j, 0 ≤ C i j) → (∀ i, 0 ≤ α i) →
      (∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq α C k| ≤ M) →
      ∀ (U : Set ℂ) (B : ℂ → ℂ) (z₀ : ℂ), IsOpen U → IsAnalyticMomentGf α C U B →
      ‖z₀‖ = 1 → IsPuncturedPoleOn U B z₀ → Matrix.perronRoot C = 1) := by
  intro h
  obtain ⟨α, C, hC, hα, hbd, hopen, hgf, hnorm, hpole, _, hne⟩ :=
    counterexample_matrixObstruction_without_reachability
  exact hne (h α C hC hα ⟨1, hbd⟩ {(1 : ℂ)}ᶜ (fun z : ℂ ↦ z / (1 - z)) 1
    hopen hgf hnorm hpole)

private def eisenPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := eisenPow n
    (13 * p.1 - 9 * p.2, 3 * p.1 + 13 * p.2)

private theorem eisenPow_eq (n : ℕ) :
    ((13 : ℂ) + ((3 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I) ^ n =
      ((eisenPow n).1 : ℂ) + ((eisenPow n).2 : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by
  induction n with
  | zero => simp [eisenPow]
  | succ n ih =>
    rw [pow_succ, ih]
    have hs2 : ((Real.sqrt 3 : ℂ) * Complex.I) ^ 2 = -3 := by
      have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      calc ((Real.sqrt 3 : ℂ) * Complex.I) ^ 2
          = (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = 3 * (-1) := by rw [h3, Complex.I_sq]
        _ = -3 := by norm_num
    simp only [eisenPow]
    push_cast
    linear_combination 3 * ((eisenPow n).2 : ℂ) * hs2

private theorem eisenPow_mod_seven {N : ℕ} (hN : 1 ≤ N) :
    7 ∣ ((eisenPow N).1 - 2 * (eisenPow N).2) ∧ ¬ (7 ∣ (eisenPow N).2) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [eisenPow]
  | succ n _ ih =>
    rcases ih with ⟨⟨k, hk⟩, hndvd⟩
    refine ⟨⟨(eisenPow n).1 - 5 * (eisenPow n).2, ?_⟩, ?_⟩
    · simp only [eisenPow]
      ring
    · rintro ⟨m, hm⟩
      simp only [eisenPow] at hm
      apply hndvd
      refine ⟨12 * k + 11 * (eisenPow n).2 - 4 * m, ?_⟩
      linarith

/-- Counterexample refuting part (iii) of Proposition 8 when
"every such eigenvalue `λ`" is read as any unit-modulus eigenvalue `‖λ‖ = 1` of `C`, as well as
part (ii), without reachability: taking `α = (1, 0, 0, 0)` and
`C = diag(1, [[8/7, 3/7, 0], [0, 8/7, 3/7], [3/7, 0, 8/7]])` yields `b_k = 1` and
`B(z) = z / (1 - z)` with pole `z₀ = 1`, yet `ρ(C) ≥ 11 / 7 ≠ 1` and
`λ = 13 / 14 + (3 √3 / 14) i` is a unit-modulus eigenvalue of `C` that is not a root of unity. -/
theorem counterexample_matrixObstruction_unit_eigenvalue_not_root_of_unity :
    ∃ (α : Fin 4 → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) (U : Set ℂ) (B : ℂ → ℂ) (z₀ : ℂ),
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 ≤ α i) ∧
      (∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq α C k| ≤ M) ∧
      IsOpen U ∧ IsAnalyticMomentGf α C U B ∧ ‖z₀‖ = 1 ∧ IsPuncturedPoleOn U B z₀ ∧
      Matrix.perronRoot C ≠ 1 ∧
      ∃ μ ∈ spectrum ℂ (C.map Complex.ofReal), ‖μ‖ = 1 ∧ ∀ N : ℕ, 1 ≤ N → μ ^ N ≠ 1 := by
  let α : Fin 4 → ℝ := ![1, 0, 0, 0]
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 8 / 7, 3 / 7, 0], ![0, 0, 8 / 7, 3 / 7],
      ![0, 3 / 7, 0, 8 / 7]]
  have hC : ∀ i j, 0 ≤ C i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [C]
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hαC : α ᵥ* C = α := by
    ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, α, C]
  have hαCpow : ∀ k : ℕ, α ᵥ* (C ^ k) = α := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hαC]
  have hmom : ∀ k : ℕ, Matrix.momentSeq α C k = 1 := by
    intro k
    rw [Matrix.momentSeq_def, Matrix.dotProduct_mulVec, hαCpow k]
    simp [dotProduct, Fin.sum_univ_four, α]
  obtain ⟨hU_open, hU_conn, h0, hana, hseries, hz₀_norm, hz₀_punct, hpole⟩ :=
    geometric_gf_witness hmom
  have h11_spec : ((11 / 7 : ℝ) : ℂ) ∈ spectrum ℂ (C.map Complex.ofReal) := by
    let v : Fin 4 → ℂ := ![0, 1, 1, 1]
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, ?_, ?_⟩
    · intro hv
      have h1 := congrFun hv 1
      simp [v] at h1
    · ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, C, v] <;>
        norm_num
  have hCne : Matrix.perronRoot C ≠ 1 := by
    have hle := norm_le_perronRoot_of_mem_spectrum_aux C h11_spec
    have hnorm11 : ‖((11 / 7 : ℝ) : ℂ)‖ = 11 / 7 := by norm_num
    linarith
  let ω : ℂ := (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  let lam : ℂ := (13 : ℂ) / 14 + ((3 * Real.sqrt 3 / 14 : ℝ) : ℂ) * Complex.I
  have hsqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hω2 : ω ^ 2 = (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [ω]
    push_cast
    ring_nf
    simp only [Complex.I_sq, hsqrt3_sq]
    ring
  have hlam_spec : lam ∈ spectrum ℂ (C.map Complex.ofReal) := by
    let v : Fin 4 → ℂ := ![0, 1, ω, ω ^ 2]
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, ?_, ?_⟩
    · intro hv
      have h1 := congrFun hv 1
      simp [v] at h1
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, C, v]
      · have hL : ((C.map Complex.ofReal) *ᵥ v) 1 = 8 / 7 + 3 / 7 * ω := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, C, v]
        have hR : (lam • v) 1 = lam := by simp [v]
        change ((C.map Complex.ofReal) *ᵥ v) 1 = (lam • v) 1
        rw [hL, hR]; dsimp only [lam, ω]; push_cast; ring
      · have hL : ((C.map Complex.ofReal) *ᵥ v) 2 = 8 / 7 * ω + 3 / 7 * ω ^ 2 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, C, v]
        have hR : (lam • v) 2 = lam * ω := by simp [v]
        change ((C.map Complex.ofReal) *ᵥ v) 2 = (lam • v) 2
        rw [hL, hR, hω2]; dsimp only [lam, ω]; push_cast; ring_nf
        simp only [Complex.I_sq, hsqrt3_sq]; ring
      · have hL : ((C.map Complex.ofReal) *ᵥ v) 3 = 3 / 7 + 8 / 7 * ω ^ 2 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, C, v]
        have hR : (lam • v) 3 = lam * ω ^ 2 := by simp [v]
        change ((C.map Complex.ofReal) *ᵥ v) 3 = (lam • v) 3
        rw [hL, hR, hω2]; dsimp only [lam, ω]; push_cast; ring_nf
        simp only [Complex.I_sq, hsqrt3_sq]; ring
  have hlam_norm : ‖lam‖ = 1 := by
    have hlam_eq :
        lam = ((13 / 14 : ℝ) : ℂ) + ((3 * Real.sqrt 3 / 14 : ℝ) : ℂ) * Complex.I := by
      simp only [lam]
      push_cast
      ring
    have hsq : ‖lam‖ ^ 2 = 1 := by
      rw [hlam_eq, Complex.sq_norm, Complex.normSq_add_mul_I]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (13 / 14 : ℝ) ^ 2 + (3 * Real.sqrt 3 / 14) ^ 2
          = 169 / 196 + 9 * (Real.sqrt 3) ^ 2 / 196 := by ring
        _ = 1 := by rw [h3]; norm_num
    nlinarith [norm_nonneg lam]
  have hlam_not_root : ∀ N : ℕ, 1 ≤ N → lam ^ N ≠ 1 := by
    intro N hN hlamN
    have h14 : (14 : ℂ) * lam = (13 : ℂ) + ((3 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
      simp only [lam]
      push_cast
      ring
    have hpow14 : ((14 : ℂ) * lam) ^ N = (((14 : ℝ) ^ N : ℝ) : ℂ) := by
      rw [mul_pow, hlamN, mul_one]
      norm_cast
    rw [h14, eisenPow_eq N] at hpow14
    have hsnd0 : (eisenPow N).2 = 0 := by
      have him : (((eisenPow N).1 : ℂ) +
          ((eisenPow N).2 : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I)).im = 0 := by
        rw [hpow14, Complex.ofReal_im]
      simpa using him
    exact (eisenPow_mod_seven hN).2 ⟨0, by rw [hsnd0, mul_zero]⟩
  exact ⟨α, C, {(1 : ℂ)}ᶜ, fun z ↦ z / (1 - z), 1, hC, hα,
    ⟨1, fun k _ ↦ by rw [hmom k]; norm_num⟩, hU_open,
    (isAnalyticMomentGf_iff ..).mpr ⟨hU_conn, h0, hana, 1, zero_lt_one, hseries⟩, hz₀_norm,
    (isPuncturedPoleOn_iff ..).mpr ⟨⟨1, zero_lt_one, hz₀_punct⟩, hpole⟩,
    hCne, lam, hlam_spec, hlam_norm, hlam_not_root⟩

/-- Disproof showing that without reachability, unit-modulus eigenvalues of `C` need not be
roots of unity. -/
theorem not_matrixObstruction_unit_eigenvalue_without_reachability :
    ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (C : Matrix ι ι ℝ),
      (∀ i j, 0 ≤ C i j) → (∀ i, 0 ≤ α i) →
      (∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq α C k| ≤ M) →
      ∀ (U : Set ℂ) (B : ℂ → ℂ) (z₀ : ℂ), IsOpen U → IsAnalyticMomentGf α C U B →
      ‖z₀‖ = 1 → IsPuncturedPoleOn U B z₀ →
      ∀ μ ∈ spectrum ℂ (C.map Complex.ofReal), ‖μ‖ = 1 → ∃ N : ℕ, 1 ≤ N ∧ μ ^ N = 1) := by
  intro h
  obtain ⟨α, C, U, B, z₀, hC, hα, hbd, hopen, hgf, hnorm, hpole, _, μ, hμ, hμ1, hnot⟩ :=
    counterexample_matrixObstruction_unit_eigenvalue_not_root_of_unity
  obtain ⟨N, hN1, hμN⟩ := h α C hC hα hbd U B z₀ hopen hgf hnorm hpole μ hμ hμ1
  exact hnot N hN1 hμN

/-- Non-vacuity witness for `matrixObstruction_of_reachable` on an irreducible `2 × 2` system:
taking `α = (1, 0)` and the swap matrix `C = [[0, 1], [1, 0]]`, every state is reachable from
`supp(α)`, all moments equal `1`, `B(z) = z / (1 - z)` has a pole at `z₀ = 1`, and
`Matrix.perronRoot C = 1`. -/
theorem nonvacuity_matrixObstruction_of_reachable :
    ∃ (α : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) (U : Set ℂ) (B : ℂ → ℂ) (z₀ : ℂ),
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 ≤ α i) ∧ (∀ j : Fin 2, IsReachableFrom α C j) ∧
      (∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq α C k| ≤ M) ∧ IsPreconnected U ∧
      (0 : ℂ) ∈ U ∧ AnalyticOnNhd ℂ B U ∧
      (∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
        HasSum (fun k : ℕ ↦ (Matrix.momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (B z)) ∧
      ‖z₀‖ = 1 ∧ (∃ δ : ℝ, 0 < δ ∧ Metric.ball z₀ δ \ {z₀} ⊆ U) ∧
      Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] z₀) atTop ∧ Matrix.perronRoot C = 1 := by
  let α : Fin 2 → ℝ := ![1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hC : ∀ i j, 0 ≤ C i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C]
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i <;> simp [α]
  have hreach : ∀ j : Fin 2, IsReachableFrom α C j := by
    intro j
    fin_cases j
    · exact ⟨0, by simp [α]⟩
    · exact ⟨1, by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, α, C]⟩
  have hC1 : C *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C]
  have hCpow1 : ∀ k : ℕ, (C ^ k) *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hC1]
  have hmom : ∀ k : ℕ, Matrix.momentSeq α C k = 1 := fun k ↦ by
    rw [Matrix.momentSeq_def, hCpow1 k]
    simp [dotProduct, Fin.sum_univ_two, α]
  obtain ⟨_, hU_conn, h0, hana, hseries, hz₀_norm, hz₀_punct, hpole⟩ :=
    geometric_gf_witness hmom
  have hbdd : ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |Matrix.momentSeq α C k| ≤ M :=
    ⟨1, fun k _ ↦ by rw [hmom k]; norm_num⟩
  have hser : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun k : ℕ ↦ (Matrix.momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (z / (1 - z)) :=
    ⟨1, zero_lt_one, hseries⟩
  have hpunct : ∃ δ : ℝ, 0 < δ ∧
      Metric.ball (1 : ℂ) δ \ {(1 : ℂ)} ⊆ ({(1 : ℂ)}ᶜ : Set ℂ) :=
    ⟨1, zero_lt_one, hz₀_punct⟩
  have hρ : Matrix.perronRoot C = 1 :=
    (matrixObstruction_of_reachable hC hα hreach hbdd hU_conn h0 hana hser hz₀_norm hpunct
      hpole).2.1.1
  exact ⟨α, C, {(1 : ℂ)}ᶜ, fun z ↦ z / (1 - z), 1, hC, hα, hreach, hbdd, hU_conn, h0, hana,
    hser, hz₀_norm, hpunct, hpole, hρ⟩

end

end Papers.arxiv_2603_28047
