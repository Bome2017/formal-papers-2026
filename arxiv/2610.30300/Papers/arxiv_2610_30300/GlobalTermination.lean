module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2610_30300.AsymptoticDirection
public import Papers.arxiv_2610_30300.DirectionFlow
public import Papers.arxiv_2610_30300.NoFiniteAccumulation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite Termination of the Slow System and Global Asymptotic Classification

Formalization of late-time piece dynamics, exclusion of infinite
breakpoint accumulation, finite termination of the slow system
with projection formula for `d^s`, pseudoinverse optimal-limit formula, and unboundedness
certificate, plus the symmetric positive definite corollary from Section 4.2 and
Appendix B.2.5–B.2.6 of
Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon, *"Continuous-time analysis and algorithms for
linear and convex quadratic programs via exactly solvable differential inclusions"*
(`arXiv:2610.30300`).

## Main declarations

- Late-time deviation dynamics: `lem_late_flow`.
- Exclusion of infinite breakpoint accumulation:
  `prop_no_infinite_accum`.
- Finite termination and asymptotic classification:
  `thm_finite_general`.
- Symmetric positive definite case: `rem_finite_general_spd`.

## Source correspondence

Read against `sections/3_main-results_II.tex` (lines 35–55) and
`sections/B_appendix_proofs.tex` (lines 432–577, `arXiv:2610.30300`):
- `\label{lem:late_flow}`: `lem_late_flow`.
- `\label{prop:no_infinite_accum}`, `\label{eq:expansion_flow}`: `prop_no_infinite_accum`.
- `\label{thm:finite_general}`: `thm_finite_general`.
- `\label{rem:finite_general_spd}`: `rem_finite_general_spd`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Pointwise
open scoped RealInnerProductSpace Topology

/-! ### Private Trajectory, Spectral, and Expansion Helpers -/

section PrivateHelpers

private lemma cont_toLp_fun {α : Type*} : Continuous (fun v : α → ℝ ↦ WithLp.toLp 2 v) := by
  simpa using PiLp.continuous_toLp 2 (fun _ : α ↦ ℝ)

private noncomputable def mulVecMatCLM {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun := fun M ↦ M.toEuclideanLin v
      map_add' := fun M N ↦ by apply WithLp.ofLp_injective 2; simp
      map_smul' := fun r M ↦ by apply WithLp.ofLp_injective 2; simp }
  cont := by
    refine cont_toLp_fun.comp (continuous_pi fun i ↦ ?_)
    change Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j : Fin n, M i j * v.ofLp j
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const

private lemma mulVecMatCLM_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    mulVecMatCLM v M = M.toEuclideanLin v := rfl

private lemma prod_Iic_cons {r : ℕ} (a : ℝ) (f : Fin r → ℝ) (k : Fin r) :
    (∏ l ∈ Finset.Iic k.succ, Fin.cons a f l) = a * ∏ m ∈ Finset.Iic k, f m := by
  have hset : Finset.Iic k.succ =
      insert (0 : Fin (r + 1)) ((Finset.Iic k).map ⟨Fin.succ, Fin.succ_injective r⟩) := by
    ext x
    refine Fin.cases ?_ (fun m ↦ ?_) x
    · simp
    · simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
        Fin.succ_ne_zero, Fin.succ_le_succ_iff, Fin.succ_inj, exists_eq_right, false_or]
  have hnot : (0 : Fin (r + 1)) ∉ (Finset.Iic k).map ⟨Fin.succ, Fin.succ_injective r⟩ := by
    simp
  rw [hset, Finset.prod_insert hnot, Fin.cons_zero, Finset.prod_map]
  simp

private lemma isOpen_pieceInterior {τk : ℝ} {τNext : ℝ≥0∞} :
    IsOpen {s : ℝ | τk < s ∧ ENNReal.ofReal s < τNext} := by
  change IsOpen (Ioi τk ∩ {s : ℝ | ENNReal.ofReal s < τNext})
  exact isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)

private lemma expNegNullProjQ_eq_exp_compressedHessian {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ i ∈ J, (A *ᵥ v.ofLp) i = 0) (t : ℝ) :
    (expNegNullProjQ Q A J t).toEuclideanLin v =
      (NormedSpace.exp (-t • compressedHessian Q A J)).toEuclideanLin v := by
  let S := compressedHessian Q A J
  have hpow : ∀ k : ℕ,
      ((-t • (nullProj A J * Q)) ^ k).toEuclideanLin v =
        ((-t • S) ^ k).toEuclideanLin v ∧
      ∀ i ∈ J, (A *ᵥ (((-t • S) ^ k).toEuclideanLin v).ofLp) i = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, fun i hi ↦ ?_⟩
      rw [pow_zero]
      change (A *ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v).ofLp) i = 0
      rw [toEuclideanLin_apply_coord, Matrix.one_mulVec]
      exact hv i hi
    | succ k ih =>
      obtain ⟨ih_eq, ih_ker⟩ := ih
      have hcomm1 : ((-t • (nullProj A J * Q)) ^ (k + 1)).toEuclideanLin v =
          (-t) • ((nullProj A J * Q).toEuclideanLin
            (((-t • (nullProj A J * Q)) ^ k).toEuclideanLin v)) := by
        apply WithLp.ofLp_injective 2
        rw [pow_succ', neg_smul, neg_mul, Matrix.smul_mul, WithLp.ofLp_smul,
          toEuclideanLin_apply_coord, Matrix.neg_mulVec, Matrix.smul_mulVec,
          toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, ← Matrix.mulVec_mulVec, neg_smul]
      have hcomm2 : ((-t • S) ^ (k + 1)).toEuclideanLin v =
          (-t) • S.toEuclideanLin (((-t • S) ^ k).toEuclideanLin v) := by
        apply WithLp.ofLp_injective 2
        rw [pow_succ', neg_smul, neg_mul, Matrix.smul_mul, WithLp.ofLp_smul,
          toEuclideanLin_apply_coord, Matrix.neg_mulVec, Matrix.smul_mulVec,
          toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, ← Matrix.mulVec_mulVec, neg_smul]
      have hPQ_eq_S : (nullProj A J * Q).toEuclideanLin (((-t • S) ^ k).toEuclideanLin v) =
          S.toEuclideanLin (((-t • S) ^ k).toEuclideanLin v) := by
        rw [compressedHessian_apply_of_mem_ker ih_ker]
        apply WithLp.ofLp_injective 2
        simp only [toEuclideanLin_apply_coord, ← Matrix.mulVec_mulVec]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rw [hcomm1, hcomm2, ih_eq, hPQ_eq_S]
      · rw [hcomm2, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          mulVec_compressedHessian_of_mem hi, mul_zero]
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((-t • S) ^ k).toEuclideanLin v)
      ((expNegNullProjQ Q A J t).toEuclideanLin v) := by
    have hsum := (hasSum_expNegNullProjQ Q A J t).map (mulVecMatCLM v).toAddMonoidHom
      (mulVecMatCLM v).continuous
    refine hsum.congr_fun fun k ↦ ?_
    change ((k.factorial : ℝ)⁻¹ • ((-t • S) ^ k).toEuclideanLin v) =
      mulVecMatCLM v ((k.factorial : ℝ)⁻¹ • (-t • (nullProj A J * Q)) ^ k)
    rw [mulVecMatCLM_apply]
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_smul, ← (hpow k).1, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
      Matrix.smul_mulVec]
  have h2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((-t • S) ^ k).toEuclideanLin v)
      ((NormedSpace.exp (-t • S)).toEuclideanLin v) := by
    have hsum_raw : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (-t • S) ^ k)
        (NormedSpace.exp (-t • S)) := by
      open scoped Matrix.Norms.Operator in
      exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-t • S)
    have hsum := hsum_raw.map (mulVecMatCLM v).toAddMonoidHom (mulVecMatCLM v).continuous
    refine hsum.congr_fun fun k ↦ ?_
    change _ = mulVecMatCLM v ((k.factorial : ℝ)⁻¹ • (-t • S) ^ k)
    rw [mulVecMatCLM_apply]
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_smul, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
      Matrix.smul_mulVec]
  exact h1.unique h2

private lemma exp_isSymmetric_eigenvectorBasis {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    let hSym : LinearMap.IsSymmetric S.toEuclideanLin :=
      fun x y ↦ (isSymm_toEuclideanLin hS x y).symm
    let hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    let B := hSym.eigenvectorBasis hfin
    let μ := hSym.eigenvalues hfin
    (NormedSpace.exp (-t • S)).toEuclideanLin v =
      ∑ i : Fin n, (Real.exp (-t * μ i) * ⟪B i, v⟫_ℝ) • B i := by
  intro hSym hfin B μ
  have happly : ∀ i : Fin n, S.toEuclideanLin (B i) = μ i • B i := fun i ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hSym.apply_eigenvectorBasis hfin i
  have heig : ∀ i : Fin n, (NormedSpace.exp (-t • S)).toEuclideanLin (B i) =
      Real.exp (-t * μ i) • B i := fun i ↦ by
    have hpow : ∀ k : ℕ, ((-t • S) ^ k).toEuclideanLin (B i) = (-t * μ i) ^ k • B i := fun k ↦ by
      induction k with
      | zero =>
        apply WithLp.ofLp_injective 2; simp
      | succ k ih =>
        have hstep : ((-t • S) ^ (k + 1)).toEuclideanLin (B i) =
            (-t) • S.toEuclideanLin (((-t • S) ^ k).toEuclideanLin (B i)) := by
          apply WithLp.ofLp_injective 2
          rw [pow_succ', neg_smul, neg_mul, Matrix.smul_mul, WithLp.ofLp_smul,
            toEuclideanLin_apply_coord, Matrix.neg_mulVec, Matrix.smul_mulVec,
            toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, ← Matrix.mulVec_mulVec,
            neg_smul]
        rw [hstep, ih, map_smul, happly i, smul_smul, smul_smul, pow_succ']
        congr 1; ring
    have hsum1 : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * (-t * μ i) ^ k) • B i)
        ((NormedSpace.exp (-t • S)).toEuclideanLin (B i)) := by
      have hraw : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (-t • S) ^ k)
          (NormedSpace.exp (-t • S)) := by
        open scoped Matrix.Norms.Operator in
        exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-t • S)
      have hmap := hraw.map (mulVecMatCLM (B i)).toAddMonoidHom (mulVecMatCLM (B i)).continuous
      refine hmap.congr_fun fun k ↦ ?_
      change _ = mulVecMatCLM (B i) ((k.factorial : ℝ)⁻¹ • (-t • S) ^ k)
      rw [mulVecMatCLM_apply]
      have hsm : ((k.factorial : ℝ)⁻¹ • (-t • S) ^ k).toEuclideanLin (B i) =
          (k.factorial : ℝ)⁻¹ • ((-t • S) ^ k).toEuclideanLin (B i) := by
        apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_smul, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
          Matrix.smul_mulVec]
      rw [hsm, hpow k, smul_smul]
    have hsum2 : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * (-t * μ i) ^ k) • B i)
        (Real.exp (-t * μ i) • B i) := by
      have hreal : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (-t * μ i) ^ k)
          (Real.exp (-t * μ i)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-t * μ i)
      let f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toLinearMap :=
            { toFun := fun c ↦ c • B i
              map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ (B i)
              map_smul' := fun r c ↦ by simp [smul_smul] }
          cont := continuous_id.smul continuous_const }
      exact hreal.map f.toAddMonoidHom f.continuous
    exact hsum1.unique hsum2
  conv_lhs => rw [← B.sum_repr' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, heig i, smul_smul, mul_comm]

end PrivateHelpers

/-! ### Late-Time Dynamics -/

section LateFlow
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)}

/-- Late-time piece dynamics: if the `J`-pieces of the slow trajectory
contain arbitrarily large times, then `[A d^s]_J = 0`, `[A yBar]_J = b_J`,
`d^s = -P^⊥_J ∇f(yBar)`, and on every `J`-piece `k`, `e(τ) = x(τ) - τ d^s - yBar ∈ ker(A_J)` and
`d(x(τ)) - d^s = -P^⊥_J Q e(τ) = -S_J e(τ)` with matching right derivative on `[τ^{(k)}, τ^{(k+1)})`
and two-sided derivative on `(τ^{(k)}, τ^{(k+1)})`. -/
theorem lem_late_flow (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    {yBar : EuclideanSpace ℝ (Fin n)}
    (hy_lim : Tendsto (fun τ ↦ slowSolution Q A b c x₀ τ - τ • limitDir Q A c) atTop (𝓝 yBar))
    {J : Finset (Fin m)}
    (hJ_large : ∀ T : ℝ, ∃ j : ℕ,
      globalTau Q A b c pSel x₀ j ≠ ⊤ ∧ globalJ Q A b c pSel x₀ j = J ∧
      ∃ τ : ℝ, (globalTau Q A b c pSel x₀ j).toReal ≤ τ ∧
        ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (j + 1) ∧ T ≤ τ) :
    let x := slowSolution Q A b c x₀
    let ds := limitDir Q A c
    let e : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ (x τ - τ • ds) - yBar
    (∀ i ∈ J, (A *ᵥ ds.ofLp) i = 0) ∧
    (∀ i ∈ J, (A *ᵥ yBar.ofLp) i = b i) ∧
    ds = -(nullProj A J).toEuclideanLin (quadGrad Q c yBar) ∧
    ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤ → globalJ Q A b c pSel x₀ k = J →
      (∀ τ : ℝ, (globalTau Q A b c pSel x₀ k).toReal ≤ τ →
        ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) →
        e τ ∈ kerSub A J ∧
        slowDirection Q A b c (x τ) - ds = -(projWKer A ⊤ J (Q.toEuclideanLin (e τ))) ∧
        slowDirection Q A b c (x τ) - ds = -(compressedHessian Q A J).toEuclideanLin (e τ) ∧
        HasDerivWithinAt e (-(projWKer A ⊤ J (Q.toEuclideanLin (e τ)))) (Ici τ) τ) ∧
      (∀ τ : ℝ, (globalTau Q A b c pSel x₀ k).toReal < τ →
        ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (k + 1) →
        HasDerivAt e (-(projWKer A ⊤ J (Q.toEuclideanLin (e τ)))) τ) := by
  classical
  intro x ds e
  obtain ⟨hd_lim, τ₀, _, hE_sub, _⟩ := prop_limit_direction hQ c hx₀
  have hQds : Q.toEuclideanLin ds = 0 :=
    (mem_recessionCone_iff.mp (limitDir_mem_recessionCone Q A c)).2
  have hds_ker : ∀ i ∈ J, (A *ᵥ ds.ofLp) i = 0 := by
    obtain ⟨j, hj_fin, hj_J, τ₁, hτ₁_ge, hτ₁_lt, hτ₀_le⟩ := hJ_large τ₀
    have hact := ((lem_pieces_flow hQ hx₀ hpSel hj_fin).1.1 τ₁ hτ₁_ge hτ₁_lt).1
    intro i hi
    have hi_E : i ∈ equicorrelationSet A b (x τ₁) :=
      mem_equicorrelationSet_iff.mpr (hact i (hj_J ▸ hi))
    exact mem_nullSlacks_iff.mp (hE_sub τ₁ hτ₀_le hi_E)
  choose jSeq hj_fin hj_J τSeq hτSeq_ge hτSeq_lt hτSeq_lb using fun N : ℕ ↦ hJ_large (N : ℝ)
  have hτSeq_lim : Tendsto τSeq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil B, fun N hN ↦ ?_⟩
    exact (Nat.le_ceil B).trans ((by exact_mod_cast hN : (Nat.ceil B : ℝ) ≤ N).trans (hτSeq_lb N))
  have hy_seq_lim : Tendsto (fun N : ℕ ↦ x (τSeq N) - τSeq N • ds) atTop (𝓝 yBar) :=
    hy_lim.comp hτSeq_lim
  have hyBar_act : ∀ i ∈ J, (A *ᵥ yBar.ofLp) i = b i := fun i hi ↦ by
    have hconst : ∀ N : ℕ, (A *ᵥ (x (τSeq N) - τSeq N • ds).ofLp) i = b i := fun N ↦ by
      have hact := ((lem_pieces_flow hQ hx₀ hpSel (hj_fin N)).1.1
        (τSeq N) (hτSeq_ge N) (hτSeq_lt N)).1
      rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hds_ker i hi, mul_zero, sub_zero]
      exact hact i (hj_J N ▸ hi)
    have hlim_row : Tendsto (fun N : ℕ ↦ (A *ᵥ (x (τSeq N) - τSeq N • ds).ofLp) i)
        atTop (𝓝 ((A *ᵥ yBar.ofLp) i)) := by
      have heq : (fun N ↦ (A *ᵥ (x (τSeq N) - τSeq N • ds).ofLp) i) =
          fun N ↦ ⟪rowVec A i, x (τSeq N) - τSeq N • ds⟫_ℝ := funext fun N ↦ by simp
      rw [heq, ← inner_rowVec_left]
      exact (innerSL ℝ (rowVec A i)).continuous.tendsto yBar |>.comp hy_seq_lim
    exact tendsto_nhds_unique hlim_row (tendsto_const_nhds.congr fun N ↦ (hconst N).symm)
  have hquad_xy : ∀ τ : ℝ, quadGrad Q c (x τ) = quadGrad Q c (x τ - τ • ds) := fun τ ↦ by
    rw [quadGrad_def, quadGrad_def, map_sub, map_smul, hQds, smul_zero, sub_zero]
  have hds_eq : ds = -(nullProj A J).toEuclideanLin (quadGrad Q c yBar) := by
    have h1 : Tendsto (fun N : ℕ ↦ slowDirection Q A b c (x (τSeq N))) atTop (𝓝 ds) :=
      hd_lim.comp hτSeq_lim
    have h2_eq : (fun N : ℕ ↦ slowDirection Q A b c (x (τSeq N))) =
        fun N ↦ -(nullProj A J).toEuclideanLin (quadGrad Q c (x (τSeq N) - τSeq N • ds)) := by
      funext N
      have hpiece := ((lem_pieces_flow hQ hx₀ hpSel (hj_fin N)).1.1
        (τSeq N) (hτSeq_ge N) (hτSeq_lt N)).2.1
      rw [hj_J N, hquad_xy] at hpiece
      exact hpiece
    have h2 : Tendsto (fun N : ℕ ↦ slowDirection Q A b c (x (τSeq N))) atTop
        (𝓝 (-(nullProj A J).toEuclideanLin (quadGrad Q c yBar))) := by
      rw [h2_eq]
      have hqg : Continuous (quadGrad Q c) := by
        have h : quadGrad Q c = fun z ↦ Q.toEuclideanLin z + c := funext (quadGrad_def Q c)
        rw [h]; exact Q.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const
      exact ((nullProj A J).toEuclideanLin.continuous_of_finiteDimensional.neg.comp
        hqg).continuousAt.tendsto.comp hy_seq_lim
    exact tendsto_nhds_unique h1 h2
  refine ⟨hds_ker, hyBar_act, hds_eq, fun k hk hkJ ↦ ⟨fun τ hτ1 hτ2 ↦ ?_, fun τ hτ1 hτ2 ↦ ?_⟩⟩
  · have hpiece := (lem_pieces_flow hQ hx₀ hpSel hk).1.1 τ hτ1 hτ2
    have hker : e τ ∈ kerSub A J := by
      rw [mem_kerSub_iff]
      intro i hi
      dsimp only [e]
      rw [WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hpiece.1 i (hkJ ▸ hi), hds_ker i hi, mul_zero, sub_zero, hyBar_act i hi, sub_self]
    have hdiff_S : slowDirection Q A b c (x τ) - ds =
        -(compressedHessian Q A J).toEuclideanLin (e τ) := by
      have heq_P : slowDirection Q A b c (x τ) - ds =
          -(nullProj A J).toEuclideanLin (Q.toEuclideanLin (e τ)) := by
        rw [hpiece.2.1, hkJ, hds_eq, hquad_xy]
        have hlin : quadGrad Q c (x τ - τ • ds) - quadGrad Q c yBar = Q.toEuclideanLin (e τ) := by
          dsimp only [e]; exact quadGrad_sub Q c _ _
        rw [show ∀ u v : EuclideanSpace ℝ (Fin n), -u - -v = -(u - v) from fun _ _ ↦ by abel,
          ← map_sub, hlin]
      rw [heq_P, compressedHessian_apply_of_mem_ker (mem_kerSub_iff.mp hker)]
    have hdiff_PW : slowDirection Q A b c (x τ) - ds =
        -(projWKer A ⊤ J (Q.toEuclideanLin (e τ))) := by
      rw [projWKer_top_apply, hdiff_S, compressedHessian_apply_of_mem_ker (mem_kerSub_iff.mp hker)]
    have hderiv_within :
        HasDerivWithinAt e (-(projWKer A ⊤ J (Q.toEuclideanLin (e τ)))) (Ici τ) τ := by
      have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg.trans hτ1
      have hx_d := hasDerivWithinAt_slowSolution hQ c hx₀ hτ_nn
      have hlin_d : HasDerivWithinAt (fun s : ℝ ↦ s • ds) ds (Ici τ) τ := by
        simpa using (hasDerivWithinAt_id τ (Ici τ)).smul_const ds
      have he_d := (hx_d.sub hlin_d).sub_const yBar
      rwa [← hdiff_PW]
    exact ⟨hker, hdiff_PW, hdiff_S, hderiv_within⟩
  · have hdiff_PW : slowDirection Q A b c (x τ) - ds =
        -(projWKer A ⊤ J (Q.toEuclideanLin (e τ))) := by
      have hpiece := (lem_pieces_flow hQ hx₀ hpSel hk).1.1 τ hτ1.le hτ2
      have hker : ∀ i ∈ J, (A *ᵥ (e τ).ofLp) i = 0 := fun i hi ↦ by
        dsimp only [e]
        rw [WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub,
          Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hpiece.1 i (hkJ ▸ hi), hds_ker i hi, mul_zero, sub_zero,
          hyBar_act i hi, sub_self]
      rw [hpiece.2.1, hkJ, hds_eq, hquad_xy, projWKer_top_apply]
      have hlin : quadGrad Q c (x τ - τ • ds) - quadGrad Q c yBar = Q.toEuclideanLin (e τ) := by
        dsimp only [e]; exact quadGrad_sub Q c _ _
      rw [show ∀ u v : EuclideanSpace ℝ (Fin n), -u - -v = -(u - v) from fun _ _ ↦ by abel,
        ← map_sub, hlin]
    let xk := globalX Q A b c pSel x₀ k
    let τk := (globalTau Q A b c pSel x₀ k).toReal
    let cand : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ candidateCurve Q A b c xk J (s - τk)
    have hx_ev : x =ᶠ[𝓝 τ] cand := by
      filter_upwards [isOpen_pieceInterior.mem_nhds ⟨hτ1, hτ2⟩] with s hs
      have hsol := ((eq_global_solution hQ hx₀ hpSel k hk).2.2.2 s hs.1.le hs.2).1
      rw [hkJ] at hsol
      exact hsol
    have hcand_d : HasDerivAt cand (slowDirection Q A b c (x τ)) τ := by
      have h1 := hasDerivAt_candidateCurve Q A b c xk J (τ - τk)
      have hsub : HasDerivAt (fun s : ℝ ↦ s - τk) (1 : ℝ) τ := by
        simpa using (hasDerivAt_id' τ).sub_const τk
      have hcomp := h1.scomp τ hsub
      rw [one_smul] at hcomp
      have hτk_lt : ENNReal.ofReal τk < globalTau Q A b c pSel x₀ (k + 1) :=
        (ENNReal.ofReal_le_ofReal hτ1.le).trans_lt hτ2
      have hvel0 := slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel hk le_rfl hτk_lt
      rw [sub_self, expNegNullProjQ_zero] at hvel0
      have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
          (globalDir Q A b c pSel x₀ k) = globalDir Q A b c pSel x₀ k := by
        apply WithLp.ofLp_injective 2
        rw [toEuclideanLin_apply_coord, Matrix.one_mulVec]
      have hxk_eq : xk = x τk := (eq_global_solution hQ hx₀ hpSel k hk).2.1
      have hdk_eq : slowDirection Q A b c xk = globalDir Q A b c pSel x₀ k := by
        rw [hxk_eq, hvel0, hone]
      have hvel := slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel hk hτ1.le hτ2
      rw [hkJ] at hvel
      rw [hdk_eq] at hcomp
      rwa [← hvel] at hcomp
    have hx_d : HasDerivAt x (slowDirection Q A b c (x τ)) τ :=
      hcand_d.congr_of_eventuallyEq hx_ev
    have hlin_d : HasDerivAt (fun s : ℝ ↦ s • ds) ds τ := by
      simpa using (hasDerivAt_id' τ).smul_const ds
    have he_d := (hx_d.sub hlin_d).sub_const yBar
    rwa [← hdiff_PW]

end LateFlow

/-! ### Exclusion of Infinite Breakpoint Accumulation -/

section NoInfiniteAccum
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)}

private lemma exists_direction_expansion (A : Matrix (Fin m) (Fin n) ℝ) (d : ℕ) :
    ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ W ≤ d →
      ∀ (H : Matrix (Fin n) (Fin n) ℝ), H.IsSymm →
      ∀ (τSeq : ℕ → ℝ), StrictMono τSeq → Tendsto τSeq atTop atTop →
      ∀ (JSeq : ℕ → Finset (Fin m)), (∀ k : ℕ, ∃ᶠ j in atTop, JSeq j = JSeq k) →
      ∀ (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      ContinuousOn ξ (Ici (τSeq 0)) →
      Tendsto ξ atTop (𝓝 0) →
      (∀ k : ℕ, ∀ τ ∈ Ico (τSeq k) (τSeq (k + 1)), ξ τ ∈ subWKer A W (JSeq k)) →
      (∀ k : ℕ, ∀ τ ∈ Ioo (τSeq k) (τSeq (k + 1)),
        HasDerivAt ξ (-(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)))) τ) →
      (∀ k : ℕ,
        ‖projWKer A W (JSeq (k + 1)) (H.toEuclideanLin (ξ (τSeq (k + 1))))‖ ≤
          ‖projWKer A W (JSeq k) (H.toEuclideanLin (ξ (τSeq (k + 1))))‖) →
    ∃ (r : ℕ) (τ' : ℝ) (θBar : Fin r → EuclideanSpace ℝ (Fin n)) (γ : Fin r → ℝ → ℝ),
      τSeq 0 ≤ τ' ∧
      (∀ j : Fin r, ∀ τ ≥ τ', 0 < γ j τ) ∧
      (∀ j : Fin r, Tendsto (γ j) atTop (𝓝 0)) ∧
      (∀ τ ≥ τ', ξ τ = ∑ j : Fin r, (∏ l ≤ j, γ l τ) • θBar j) := by
  induction d with
  | zero =>
    intro W hd H _ τSeq hmono hlim JSeq _ ξ hcont _ hmem hderiv _
    have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd)
    have h0_mem : ξ (τSeq 0) ∈ subWKer A W (JSeq 0) :=
      hmem 0 (τSeq 0) ⟨le_rfl, hmono (Nat.lt_succ_self 0)⟩
    have h0_eq : ξ (τSeq 0) = 0 := by
      have hW_mem := (mem_subWKer_iff.mp h0_mem).1
      rwa [hW_bot, Submodule.mem_bot] at hW_mem
    have hall := eq_zero_of_piecewise_ode_vanishes W H A hmono hlim hcont hmem hderiv le_rfl h0_eq
    exact ⟨0, τSeq 0, Fin.elim0, Fin.elim0, le_rfl, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun τ hτ ↦ by simp [hall τ hτ]⟩
  | succ d ih =>
    intro W hd H hH τSeq hmono hlim JSeq hrec ξ hcont hξ_lim hmem hderiv hjump
    by_cases hex0 : ∃ τ₁ ≥ τSeq 0, ξ τ₁ = 0
    · obtain ⟨τ₁, hτ₁, hzero⟩ := hex0
      have hall := eq_zero_of_piecewise_ode_vanishes W H A hmono hlim hcont hmem hderiv hτ₁ hzero
      exact ⟨0, τ₁, Fin.elim0, Fin.elim0, hτ₁, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j, fun τ hτ ↦ by simp [hall τ hτ]⟩
    · push Not at hex0
      obtain ⟨θBar, μ, hθBar_norm, _, hθBar_rec, K₁, hγ_pos, hξPlus_cont, hξPlus_lim,
          hξPlus_mem, hξPlus_deriv, _, hξPlus_jump⟩ :=
        lem_direction_flow W hH A hmono hlim hrec hcont hex0 hmem hderiv hjump
      let γ₀ : ℝ → ℝ := fun τ ↦ ⟪ξ τ, θBar⟫_ℝ
      let ξPlus : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ (γ₀ τ)⁻¹ • ξ τ - θBar
      let WPlus : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W ⊓ (ℝ ∙ θBar)ᗮ
      let HMinus : Matrix (Fin n) (Fin n) ℝ := H - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
      have hθ_mem_W : θBar ∈ W := (mem_subWKer_iff.mp (hθBar_rec (JSeq 0) (hrec 0)).1).1
      have hθ_not_mem_WPlus : θBar ∉ WPlus := fun h ↦ by
        have h1 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
          (Submodule.mem_inf.mp h).2
        rw [real_inner_self_eq_norm_sq, hθBar_norm, one_pow] at h1
        norm_num at h1
      have hlt_W : WPlus < W :=
        lt_of_le_of_ne inf_le_left fun heq ↦ hθ_not_mem_WPlus (heq ▸ hθ_mem_W)
      have hfin_lt : Module.finrank ℝ WPlus < Module.finrank ℝ W :=
        Submodule.finrank_strictMono hlt_W
      have hfin_le : Module.finrank ℝ WPlus ≤ d := by omega
      have hHMinus : HMinus.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hH.eq, Matrix.transpose_one]
      let τSeq' : ℕ → ℝ := fun k ↦ τSeq (K₁ + k)
      let JSeq' : ℕ → Finset (Fin m) := fun k ↦ JSeq (K₁ + k)
      have hmono' : StrictMono τSeq' := fun a b hab ↦ hmono (Nat.add_lt_add_left hab K₁)
      have hlim' : Tendsto τSeq' atTop atTop :=
        hlim.comp ((tendsto_add_atTop_nat K₁).congr fun k ↦ Nat.add_comm k K₁)
      have hrec' : ∀ k : ℕ, ∃ᶠ j in atTop, JSeq' j = JSeq' k := fun k ↦ by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨j, hj_ge, hj_eq⟩ := Filter.frequently_atTop.mp (hrec (K₁ + k)) (K₁ + N)
        exact ⟨j - K₁, by omega, by dsimp only [JSeq']; rwa [Nat.add_sub_cancel' (by omega)]⟩
      have hmem' : ∀ k : ℕ, ∀ τ ∈ Ico (τSeq' k) (τSeq' (k + 1)),
          ξPlus τ ∈ subWKer A WPlus (JSeq' k) := fun k τ hτ ↦ by
        simpa only [τSeq', JSeq', Nat.add_assoc] using hξPlus_mem k τ hτ
      have hderiv' : ∀ k : ℕ, ∀ τ ∈ Ioo (τSeq' k) (τSeq' (k + 1)),
          HasDerivAt ξPlus (-(projWKer A WPlus (JSeq' k) (HMinus.toEuclideanLin (ξPlus τ)))) τ :=
        fun k τ hτ ↦ by
          simpa only [τSeq', JSeq', Nat.add_assoc] using hξPlus_deriv k τ hτ
      have hjump' : ∀ k : ℕ,
          ‖projWKer A WPlus (JSeq' (k + 1)) (HMinus.toEuclideanLin (ξPlus (τSeq' (k + 1))))‖ ≤
            ‖projWKer A WPlus (JSeq' k) (HMinus.toEuclideanLin (ξPlus (τSeq' (k + 1))))‖ :=
        fun k ↦ by
          simpa only [τSeq', JSeq', Nat.add_assoc] using hξPlus_jump k
      obtain ⟨r, τ', θBar', γ', hτ', hγ'_pos, hγ'_lim, hξPlus_exp⟩ :=
        ih WPlus hfin_le HMinus hHMinus τSeq' hmono' hlim' JSeq' hrec' ξPlus hξPlus_cont
          hξPlus_lim hmem' hderiv' hjump'
      have hτ0_le : τSeq 0 ≤ τ' := (hmono.monotone (Nat.zero_le K₁)).trans hτ'
      have hγ₀_pos : ∀ τ ≥ τ', 0 < γ₀ τ := fun τ hτ ↦ hγ_pos τ (hτ'.trans hτ)
      have hγ₀_lim : Tendsto γ₀ atTop (𝓝 0) := by
        have hlim0 : Tendsto γ₀ atTop (𝓝 ⟪(0 : EuclideanSpace ℝ (Fin n)), θBar⟫_ℝ) :=
          ((continuous_id.inner continuous_const).continuousAt.tendsto).comp hξ_lim
        simpa using hlim0
      let θAll : Fin (r + 1) → EuclideanSpace ℝ (Fin n) := Fin.cons θBar θBar'
      let γAll : Fin (r + 1) → ℝ → ℝ := Fin.cons γ₀ γ'
      refine ⟨r + 1, τ', θAll, γAll, hτ0_le, ?_, ?_, ?_⟩
      · intro j τ hτ
        exact Fin.cases (hγ₀_pos τ hτ) (fun k ↦ hγ'_pos k τ hτ) j
      · intro j
        exact Fin.cases hγ₀_lim hγ'_lim j
      · intro τ hτ
        rw [Fin.sum_univ_succ]
        have hIic0 : Finset.Iic (0 : Fin (r + 1)) = {0} := by
          ext l; simp
        have h0_term : (∏ l ∈ Finset.Iic (0 : Fin (r + 1)), γAll l τ) • θAll 0 =
            γ₀ τ • θBar := by
          rw [hIic0, Finset.prod_singleton]
          rfl
        have htail_term : (∑ k : Fin r,
            (∏ l ∈ Finset.Iic k.succ, γAll l τ) • θAll k.succ) =
            γ₀ τ • ξPlus τ := by
          rw [hξPlus_exp τ hτ, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [γAll, θAll]
          have hcons_app : ∀ l : Fin (r + 1),
              Fin.cons (α := fun _ ↦ ℝ → ℝ) γ₀ γ' l τ =
                Fin.cons (α := fun _ ↦ ℝ) (γ₀ τ) (fun m ↦ γ' m τ) l := by
            intro l; cases l using Fin.cases <;> rfl
          simp_rw [hcons_app]
          rw [prod_Iic_cons (γ₀ τ) (fun m ↦ γ' m τ) k, Fin.cons_succ, smul_smul]
        rw [h0_term, htail_term]
        dsimp only [ξPlus]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (hγ₀_pos τ hτ).ne', one_smul]
        abel

private lemma false_of_forall_globalTau_ne_top {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c x₀ : EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x))
    (hinf : ∀ k : ℕ, globalTau Q A b c pSel x₀ k ≠ ⊤) : False := by
  classical
  have hlim_inf := prop_no_finite_accum hQ hx₀ hpSel hinf
  obtain ⟨K₀, ev, hev, hrec_ev⟩ := exists_tail_event_selection hQ hx₀ hpSel hinf
  obtain ⟨hd_lim, τ₀, _, hE_sub, _, _, _, hanti_d, yBar, _, _, hy_lim, _⟩ :=
    prop_limit_direction hQ c hx₀
  let x := slowSolution Q A b c x₀
  let ds := limitDir Q A c
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ x τ - τ • ds
  let e : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ y τ - yBar
  let τSeq : ℕ → ℝ := fun k ↦ (globalTau Q A b c pSel x₀ k).toReal
  let JSeq : ℕ → Finset (Fin m) := fun k ↦ globalJ Q A b c pSel x₀ k
  have hmono : StrictMono τSeq := strictMono_globalTau hQ hx₀ hpSel hinf
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hlim_inf.eventually (Filter.eventually_ge_atTop τ₀))
  let K_tail : ℕ := max K₀ N₀
  have hK₀_tail : K₀ ≤ K_tail := le_max_left _ _
  have hτ₀_tail : τ₀ ≤ τSeq K_tail := hN₀ K_tail (le_max_right _ _)
  let τTail : ℕ → ℝ := fun l ↦ τSeq (K_tail + l)
  let JTail : ℕ → Finset (Fin m) := fun l ↦ JSeq (K_tail + l)
  have hmono_tail : StrictMono τTail := fun a b hab ↦ hmono (Nat.add_lt_add_left hab K_tail)
  have hlim_tail : Tendsto τTail atTop atTop :=
    hlim_inf.comp ((tendsto_add_atTop_nat K_tail).congr fun l ↦ Nat.add_comm l K_tail)
  have hrec_tail : ∀ l : ℕ, ∃ᶠ j in atTop, JTail j = JTail l := fun l ↦ by
    rw [Filter.frequently_atTop]
    intro M
    have hrec_l : ∃ᶠ j in atTop, JSeq j = JSeq (K_tail + l) :=
      (hrec_ev (K_tail + l) (hK₀_tail.trans (Nat.le_add_right _ _))).mono fun _ hj ↦ hj.1
    obtain ⟨j, hj_ge, hj_eq⟩ := Filter.frequently_atTop.mp hrec_l (K_tail + M)
    exact ⟨j - K_tail, by omega, by dsimp only [JTail]; rwa [Nat.add_sub_cancel' (by omega)]⟩
  have hlarge_tail : ∀ J : Finset (Fin m), (∃ᶠ l in atTop, JTail l = J) →
      ∀ T : ℝ, ∃ j : ℕ, globalTau Q A b c pSel x₀ j ≠ ⊤ ∧ JSeq j = J ∧
        ∃ τ : ℝ, τSeq j ≤ τ ∧ ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (j + 1) ∧ T ≤ τ := by
    intro J hJ T
    obtain ⟨M, hM⟩ :=
      Filter.eventually_atTop.mp (hlim_tail.eventually (Filter.eventually_ge_atTop T))
    obtain ⟨l, hl_eq, hl_ge⟩ := (hJ.and_eventually (Filter.eventually_ge_atTop M)).exists
    refine ⟨K_tail + l, hinf _, by dsimp only [JTail] at hl_eq; exact hl_eq, τTail l, le_rfl, ?_,
      hM l hl_ge⟩
    have hlt := hmono_tail (Nat.lt_succ_self l)
    exact (ENNReal.ofReal_lt_iff_lt_toReal ENNReal.toReal_nonneg (hinf _)).mpr hlt
  have he_lim : Tendsto e atTop (𝓝 0) := by
    simpa [e, y] using hy_lim.sub_const yBar
  have he_cont : ContinuousOn e (Ici (τTail 0)) := by
    have hx_cont : ContinuousOn x (Ici 0) := (lipschitzOnWith_slowSolution hQ c hx₀).continuousOn
    have hsub : Ici (τTail 0) ⊆ Ici 0 := Ici_subset_Ici.mpr ENNReal.toReal_nonneg
    exact ((hx_cont.mono hsub).sub (continuousOn_id.smul continuousOn_const)).sub continuousOn_const
  have he_mem : ∀ l : ℕ, ∀ τ ∈ Ico (τTail l) (τTail (l + 1)),
      e τ ∈ subWKer A ⊤ (JTail l) := fun l τ hτ ↦ by
    have hlate := (lem_late_flow hQ hx₀ hpSel hy_lim
      (hlarge_tail (JTail l) (hrec_tail l))).2.2.2 (K_tail + l) (hinf _) rfl
    have hτ2 : ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (K_tail + l + 1) :=
      (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hτ.1) (hinf _)).mpr hτ.2
    have h1 := (hlate.1 τ hτ.1 hτ2).1
    rw [mem_subWKer_iff]
    exact ⟨Submodule.mem_top, mem_kerSub_iff.mp h1⟩
  have he_deriv : ∀ l : ℕ, ∀ τ ∈ Ioo (τTail l) (τTail (l + 1)),
      HasDerivAt e (-(projWKer A ⊤ (JTail l) (Q.toEuclideanLin (e τ)))) τ := fun l τ hτ ↦ by
    have hlate := (lem_late_flow hQ hx₀ hpSel hy_lim
      (hlarge_tail (JTail l) (hrec_tail l))).2.2.2 (K_tail + l) (hinf _) rfl
    have hτ2 : ENNReal.ofReal τ < globalTau Q A b c pSel x₀ (K_tail + l + 1) :=
      (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hτ.1.le) (hinf _)).mpr hτ.2
    exact hlate.2 τ hτ.1 hτ2
  have he_jump : ∀ l : ℕ,
      ‖projWKer A ⊤ (JTail (l + 1)) (Q.toEuclideanLin (e (τTail (l + 1))))‖ ≤
        ‖projWKer A ⊤ (JTail l) (Q.toEuclideanLin (e (τTail (l + 1))))‖ := fun l ↦ by
    have hlate0 := (lem_late_flow hQ hx₀ hpSel hy_lim
      (hlarge_tail (JTail l) (hrec_tail l))).2.2.2 (K_tail + l) (hinf _) rfl
    have hlate1 := (lem_late_flow hQ hx₀ hpSel hy_lim
      (hlarge_tail (JTail (l + 1)) (hrec_tail (l + 1)))).2.2.2 (K_tail + (l + 1)) (hinf _) rfl
    have hτ1_lt :
        ENNReal.ofReal (τTail (l + 1)) < globalTau Q A b c pSel x₀ (K_tail + (l + 1) + 1) :=
      (ENNReal.ofReal_lt_iff_lt_toReal ENNReal.toReal_nonneg (hinf _)).mpr
        (hmono_tail (Nat.lt_succ_self (l + 1)))
    have h1_eq : slowDirection Q A b c (x (τTail (l + 1))) - ds =
        -(projWKer A ⊤ (JTail (l + 1)) (Q.toEuclideanLin (e (τTail (l + 1))))) :=
      (hlate1.1 (τTail (l + 1)) le_rfl hτ1_lt).2.1
    have hlhs : ‖projWKer A ⊤ (JTail (l + 1)) (Q.toEuclideanLin (e (τTail (l + 1))))‖ =
        ‖slowDirection Q A b c (x (τTail (l + 1))) - ds‖ := by
      rw [← norm_neg, ← h1_eq]
    have hnorm_lim : Tendsto (fun s ↦ ‖projWKer A ⊤ (JTail l) (Q.toEuclideanLin (e s))‖)
        (𝓝[<] τTail (l + 1))
        (𝓝 ‖projWKer A ⊤ (JTail l) (Q.toEuclideanLin (e (τTail (l + 1))))‖) := by
      have he_cont_at : ContinuousWithinAt e (𝓝[<] τTail (l + 1) |>.sets |> fun _ ↦
          Ici (τTail 0)) (τTail (l + 1)) :=
        he_cont (τTail (l + 1)) (hmono_tail.monotone (Nat.zero_le (l + 1)))
      have he_tend : Tendsto e (𝓝[<] τTail (l + 1)) (𝓝 (e (τTail (l + 1)))) := by
        refine he_cont_at.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
        filter_upwards [Ico_mem_nhdsLT (hmono_tail (Nat.zero_lt_succ l))] with s hs
        exact hs.1
      let T := (projWKer A ⊤ (JTail l)).comp Q.toEuclideanLin.toContinuousLinearMap
      exact (continuous_norm.comp T.continuous).continuousAt.tendsto.comp he_tend
    have hev_le : ∀ᶠ s in 𝓝[<] τTail (l + 1),
        ‖slowDirection Q A b c (x (τTail (l + 1))) - ds‖ ≤
          ‖projWKer A ⊤ (JTail l) (Q.toEuclideanLin (e s))‖ := by
      filter_upwards [Ico_mem_nhdsLT (hmono_tail (Nat.lt_succ_self l))] with s hs
      have hs_ge_τ₀ : τ₀ ≤ s :=
        hτ₀_tail.trans ((hmono_tail.monotone (Nat.zero_le l)).trans hs.1)
      have hnext_ge_τ₀ : τ₀ ≤ τTail (l + 1) :=
        hτ₀_tail.trans (hmono_tail.monotone (Nat.zero_le (l + 1)))
      have hanti := hanti_d hs_ge_τ₀ hnext_ge_τ₀ hs.2.le
      have hs_lt : ENNReal.ofReal s < globalTau Q A b c pSel x₀ (K_tail + l + 1) :=
        (ENNReal.ofReal_lt_iff_lt_toReal (ENNReal.toReal_nonneg.trans hs.1) (hinf _)).mpr hs.2
      have hs_eq := (hlate0.1 s hs.1 hs_lt).2.1
      dsimp only [x, ds] at hanti
      rw [hs_eq, norm_neg] at hanti
      exact hanti
    rw [hlhs]
    exact ge_of_tendsto (f := fun s ↦ ‖projWKer A ⊤ (JTail l) (Q.toEuclideanLin (e s))‖)
      hnorm_lim hev_le
  obtain ⟨r, τ', θBar, γ, hτ'_ge, hγ_pos, hγ_lim, he_exp⟩ :=
    exists_direction_expansion A (Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))))
      ⊤ le_rfl Q (isSymm_of_posSemidef hQ) τTail hmono_tail hlim_tail JTail hrec_tail e he_cont
      he_lim he_mem he_deriv he_jump
  obtain ⟨K', hK'_ge⟩ :=
    Filter.eventually_atTop.mp (hlim_tail.eventually (Filter.eventually_ge_atTop τ'))
  let K_final : ℕ := K_tail + K'
  have hK₀_le_final : K₀ ≤ K_final := hK₀_tail.trans (Nat.le_add_right K_tail K')
  have hU : ∀ k ≥ K_final, ∀ τ : ℝ, τSeq k ≤ τ →
      ENNReal.ofReal τ ≤ globalTau Q A b c pSel x₀ (k + 1) → τ ∈ Ici τ' := fun k hk τ hτ _ ↦ by
    have hτ'_le : τ' ≤ τSeq K_final := hK'_ge K' le_rfl
    exact hτ'_le.trans ((hmono.monotone hk).trans hτ)
  have hQds : Q.toEuclideanLin ds = 0 :=
    (mem_recessionCone_iff.mp (limitDir_mem_recessionCone Q A c)).2
  have hevent_xy : ∀ k ≥ K_final, ∀ s : ℝ,
      eventValue Q A b c (ev k) (x s) = eventValue Q A b c (ev k) (y s) := fun k hk s ↦ by
    have hk_ge_K₀ : K₀ ≤ k := hK₀_le_final.trans hk
    cases hevk : ev k with
    | enter i =>
      have hev_eq : ∃ᶠ j in atTop, ev j = EventTag.enter i :=
        (hrec_ev k hk_ge_K₀).mono fun j hj ↦ hj.2.trans hevk
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        (hlim_inf.eventually (Filter.eventually_ge_atTop τ₀))
      obtain ⟨j, hj_ge, hj_eq⟩ := Filter.frequently_atTop.mp hev_eq (N₁ + 1)
      have hev_j := hev j
      rw [hj_eq] at hev_j
      have hzero_j := eventValue_eq_zero_of_isPieceEvent hev_j
      rw [eventValue_enter, sub_eq_zero] at hzero_j
      have hx_eq := (eq_global_solution hQ hx₀ hpSel (j + 1) (hinf (j + 1))).2.1
      have hi_E : i ∈ equicorrelationSet A b (x (τSeq (j + 1))) := by
        dsimp only [x, τSeq]
        rw [mem_equicorrelationSet_iff, ← hx_eq]
        exact hzero_j
      have hi_I₀ : i ∈ nullSlacks Q A c := hE_sub _ (hN₁ (j + 1) (by omega)) hi_E
      rw [eventValue_enter, eventValue_enter]
      dsimp only [y]
      rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, mem_nullSlacks_iff.mp hi_I₀, mul_zero, sub_zero]
    | leave B i =>
      obtain ⟨j, _, hj_eq⟩ := Filter.frequently_atTop.mp
        ((hrec_ev k hk_ge_K₀).mono fun j hj ↦ hj.2.trans hevk) 0
      have hev_j := hev j
      rw [hj_eq] at hev_j
      have hi := isPieceEvent_leave_mem hev_j
      rw [eventValue_leave Q A b c hi, eventValue_leave Q A b c hi]
      have hgrad_eq : quadGrad Q c (x s) = quadGrad Q c (y s) := by
        dsimp only [y]
        rw [quadGrad_def, quadGrad_def, map_sub, map_smul, hQds, smul_zero, sub_zero]
      rw [lsMultiplier_def, lsMultiplier_def, hgrad_eq]
  have hevent_yBar : ∀ k ≥ K_final, eventValue Q A b c (ev k) yBar = 0 := fun k hk ↦ by
    have hk_ge_K₀ : K₀ ≤ k := hK₀_le_final.trans hk
    have hfreq_j : ∃ᶠ j in atTop, ev j = ev k := (hrec_ev k hk_ge_K₀).mono fun _ hj ↦ hj.2
    have hev_lim : Tendsto (fun j : ℕ ↦ eventValue Q A b c (ev k) (y (τSeq (j + 1))))
        atTop (𝓝 (eventValue Q A b c (ev k) yBar)) := by
      have hfn : (fun z ↦ eventValue Q A b c (ev k) z) =
          fun z ↦ eventValue Q A b c (ev k) yBar + ⟪eventGrad Q A (ev k), z - yBar⟫_ℝ := by
        ext z
        linarith [eventValue_sub_eq_inner Q A b c (ev k) z yBar]
      have hcont_ev : Continuous (fun z ↦ eventValue Q A b c (ev k) z) := by
        rw [hfn]
        exact continuous_const.add ((innerSL ℝ (eventGrad Q A (ev k))).continuous.comp
          (continuous_id.sub continuous_const))
      have hy_next_lim : Tendsto (fun j : ℕ ↦ y (τSeq (j + 1))) atTop (𝓝 yBar) :=
        hy_lim.comp (hlim_inf.comp (tendsto_add_atTop_nat 1))
      exact hcont_ev.continuousAt.tendsto.comp hy_next_lim
    have hfreq_zero : ∃ᶠ j in atTop, eventValue Q A b c (ev k) (y (τSeq (j + 1))) = 0 :=
      hfreq_j.mono fun j hj ↦ by
        have hx_eq := (eq_global_solution hQ hx₀ hpSel (j + 1) (hinf (j + 1))).2.1
        rw [← hevent_xy k hk (τSeq (j + 1))]
        dsimp only [x, τSeq]
        rw [← hx_eq, ← hj]
        exact eventValue_eq_zero_of_isPieceEvent (hev j)
    exact tendsto_nhds_unique_of_frequently_eq hev_lim tendsto_const_nhds hfreq_zero
  have hrepr : ∀ k ≥ K_final, ∀ τ ∈ Ici τ',
      eventValue Q A b c (ev k) (x τ) = ⟪eventGrad Q A (ev k), e τ⟫_ℝ := fun k hk τ _ ↦ by
    calc eventValue Q A b c (ev k) (x τ)
        = eventValue Q A b c (ev k) (y τ) - eventValue Q A b c (ev k) yBar := by
            rw [hevent_xy k hk τ, hevent_yBar k hk, sub_zero]
      _ = ⟪eventGrad Q A (ev k), e τ⟫_ℝ := eventValue_sub_eq_inner Q A b c (ev k) (y τ) yBar
  have hdich : ∀ a : EuclideanSpace ℝ (Fin n), (∃ k ≥ K_final, eventGrad Q A (ev k) = a) →
      ∃ τ_a ∈ Ici τ',
        (∀ τ ∈ Ici τ', τ_a ≤ τ → ⟪a, e τ⟫_ℝ = 0) ∨
        (∀ τ ∈ Ici τ', τ_a ≤ τ → ⟪a, e τ⟫_ℝ ≠ 0) := fun a _ ↦ by
    let α : Fin r → ℝ := fun j ↦ ⟪a, θBar j⟫_ℝ
    by_cases hall0 : ∀ j : Fin r, α j = 0
    · refine ⟨τ', le_rfl, Or.inl fun τ hτ _ ↦ ?_⟩
      rw [he_exp τ hτ, inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right]
      change (∏ l ∈ Finset.Iic j, γ l τ) * α j = 0
      rw [hall0 j, mul_zero]
    · push Not at hall0
      have hex_nat : ∃ m : ℕ, ∃ hm : m < r, α ⟨m, hm⟩ ≠ 0 :=
        let ⟨j, hj⟩ := hall0; ⟨j.1, j.2, hj⟩
      let m₀ : ℕ := Nat.find hex_nat
      have hm₀_spec := Nat.find_spec hex_nat
      let j₀ : Fin r := ⟨m₀, hm₀_spec.1⟩
      have hj₀_ne : α j₀ ≠ 0 := hm₀_spec.2
      have hj₀_min : ∀ l : Fin r, l < j₀ → α l = 0 := fun l hl ↦ by
        by_contra hne
        exact (Nat.find_min hex_nat hl ⟨l.2, hne⟩)
      let tailSum : ℝ → ℝ := fun τ ↦
        ∑ l ∈ Finset.univ.filter (j₀ < ·), (∏ k ∈ Finset.Ioc j₀ l, γ k τ) * α l
      have htail_lim : Tendsto tailSum atTop (𝓝 0) := by
        have h0 : (∑ _ ∈ Finset.univ.filter (j₀ < ·), (0 : ℝ)) = 0 := Finset.sum_const_zero
        rw [← h0]
        refine tendsto_finsetSum _ fun l hl ↦ ?_
        have hl_gt : j₀ < l := (Finset.mem_filter.mp hl).2
        have hl_mem : l ∈ Finset.Ioc j₀ l := Finset.mem_Ioc.mpr ⟨hl_gt, le_rfl⟩
        have hprod_lim : Tendsto (fun τ ↦ ∏ k ∈ Finset.Ioc j₀ l, γ k τ) atTop (𝓝 0) := by
          have h0 : ∏ _ ∈ Finset.Ioc j₀ l, (0 : ℝ) = 0 :=
            Finset.prod_eq_zero hl_mem rfl
          rw [← h0]
          exact tendsto_finsetProd _ fun k _ ↦ hγ_lim k
        simpa using hprod_lim.mul_const (α l)
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp htail_lim
        (|α j₀| / 2) (half_pos (abs_pos.mpr hj₀_ne))
      let τ_a : ℝ := max τ' T₁
      refine ⟨τ_a, le_max_left _ _, Or.inr fun τ _ hτ_ge ↦ ?_⟩
      have hτ_ge' : τ' ≤ τ := (le_max_left τ' T₁).trans hτ_ge
      have hτ_T₁ : T₁ ≤ τ := (le_max_right τ' T₁).trans hτ_ge
      have hfact_eq : ⟪a, e τ⟫_ℝ = (∏ k ∈ Finset.Iic j₀, γ k τ) * (α j₀ + tailSum τ) := by
        rw [he_exp τ hτ_ge', inner_sum]
        have hsplit : (∑ l : Fin r, ⟪a, (∏ k ∈ Finset.Iic l, γ k τ) • θBar l⟫_ℝ) =
            (∑ l ∈ Finset.univ.filter (j₀ ≤ ·), (∏ k ∈ Finset.Iic l, γ k τ) * α l) := by
          rw [← Finset.sum_filter_of_ne (p := fun l : Fin r ↦ j₀ ≤ l) fun l _ hne ↦ by
            by_contra hlt
            rw [real_inner_smul_right] at hne
            change (∏ k ∈ Finset.Iic l, γ k τ) * α l ≠ 0 at hne
            rw [hj₀_min l (not_le.mp hlt), mul_zero] at hne
            exact hne rfl]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [real_inner_smul_right]
        rw [hsplit]
        have hj₀_mem : j₀ ∈ Finset.univ.filter (j₀ ≤ ·) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hj₀_mem]
        have herase : (Finset.univ.filter (j₀ ≤ ·)).erase j₀ = Finset.univ.filter (j₀ < ·) := by
          ext l; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ lt_of_le_of_ne h.2 (Ne.symm h.1), fun h ↦ ⟨h.ne', h.le⟩⟩
        rw [herase, mul_add, add_right_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_gt : j₀ < l := (Finset.mem_filter.mp hl).2
        have hpart : Finset.Iic l = Finset.Iic j₀ ∪ Finset.Ioc j₀ l := by
          ext k; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]
          exact ⟨fun hk ↦ le_or_gt k j₀ |>.imp_right fun hgt ↦ ⟨hgt, hk⟩,
            fun h ↦ h.elim (fun h1 ↦ h1.trans hl_gt.le) fun h2 ↦ h2.2⟩
        have hdisj : Disjoint (Finset.Iic j₀) (Finset.Ioc j₀ l) :=
          Finset.disjoint_left.mpr fun k hk1 hk2 ↦
            (Finset.mem_Ioc.mp hk2).1.not_ge (Finset.mem_Iic.mp hk1)
        rw [hpart, Finset.prod_union hdisj, mul_assoc]
      have hpref_pos : 0 < ∏ k ∈ Finset.Iic j₀, γ k τ :=
        Finset.prod_pos fun k _ ↦ hγ_pos k τ hτ_ge'
      have htail_lt : |tailSum τ| < |α j₀| / 2 := by
        simpa [Real.dist_eq] using hT₁ τ hτ_T₁
      have hsum_ne : α j₀ + tailSum τ ≠ 0 := fun h0 ↦ by
        have heq : tailSum τ = -α j₀ := eq_neg_of_add_eq_zero_right h0
        rw [heq, abs_neg] at htail_lt
        linarith [abs_pos.mpr hj₀_ne]
      rw [hfact_eq]
      exact mul_ne_zero hpref_pos.ne' hsum_ne
  obtain ⟨τMax, _, hbd_tail⟩ := lem_events_flow hQ hx₀ hpSel hinf hev hU hrepr hdich
  obtain ⟨k, hk_gt, hk_ge⟩ :=
    ((hlim_inf.eventually (Filter.eventually_gt_atTop τMax)).frequently.and_eventually
      (Filter.eventually_ge_atTop K_final)).exists
  exact (hbd_tail k hk_ge).not_gt hk_gt

/-- Exclusion of infinite breakpoint accumulation: the global
slow trajectory has finitely many breakpoints; there exists `K : ℕ` with `globalTau ... K ≠ ⊤`,
`globalTauStar ... K = ⊤`, and `globalTau ... (K + 1) = ⊤`. -/
theorem prop_no_infinite_accum (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x)) :
    ∃ K : ℕ, globalTau Q A b c pSel x₀ K ≠ ⊤ ∧
      globalTauStar Q A b c pSel x₀ K = ⊤ ∧
      globalTau Q A b c pSel x₀ (K + 1) = ⊤ := by
  classical
  have hnot_inf : ∃ k : ℕ, globalTau Q A b c pSel x₀ k = ⊤ := by
    by_contra hno
    push Not at hno
    exact false_of_forall_globalTau_ne_top hQ hx₀ hpSel hno
  let N : ℕ := Nat.find hnot_inf
  have hN_spec : globalTau Q A b c pSel x₀ N = ⊤ := Nat.find_spec hnot_inf
  have hN_pos : 0 < N := by
    by_contra hle
    have h0 : N = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
    rw [h0, globalTau_zero] at hN_spec
    exact ENNReal.zero_ne_top hN_spec
  let K : ℕ := N - 1
  have hK_succ : K + 1 = N := Nat.sub_add_cancel hN_pos
  have hK_ne_top : globalTau Q A b c pSel x₀ K ≠ ⊤ :=
    Nat.find_min hnot_inf (Nat.sub_lt hN_pos zero_lt_one)
  have hK1_top : globalTau Q A b c pSel x₀ (K + 1) = ⊤ := hK_succ ▸ hN_spec
  have hstar_top : globalTauStar Q A b c pSel x₀ K = ⊤ := by
    by_contra hne
    have hsucc := globalTau_succ_of_ne_top (Q := Q) (A := A) (b := b) (c := c) (x₀ := x₀)
      hK_ne_top
    rw [hK1_top] at hsucc
    exact (ENNReal.add_ne_top.mpr ⟨hK_ne_top, hne⟩) hsucc.symm
  exact ⟨K, hK_ne_top, hstar_top, hK1_top⟩

end NoInfiniteAccum

/-! ### Finite Termination and Global Asymptotic Classification -/

section FiniteGeneral
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {c x₀ : EuclideanSpace ℝ (Fin n)}

/-- Finite termination and global asymptotic classification: starting
from any `x₀ ∈ C`, the global slow system stops at some finite index `K`
(`globalTauStar ... K = ⊤`), its velocity converges to
`d^s = proj_{ker Q ∩ ker A_{J_*^{(K)}}}(d^{(K)})`, and:
`(i)` if `d^s = 0`, then `x(τ) → x^{(K)} + (P^⊥_{J_*^{(K)}} Q P^⊥_{J_*^{(K)}})^\dagger d^{(K)}`,
which is an optimal solution of the QP;
`(ii)` if `d^s ≠ 0`, then `A d^s ≤ 0`, `Q d^s = 0`, `⟪c, d^s⟫_ℝ = -‖d^s‖^2 < 0`, and the QP is
unbounded below along `d^s`. -/
theorem thm_finite_general (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x)) :
    let x := slowSolution Q A b c x₀
    let ds := limitDir Q A c
    ∃ K : ℕ,
      let τK := (globalTau Q A b c pSel x₀ K).toReal
      let xK := globalX Q A b c pSel x₀ K
      let dK := globalDir Q A b c pSel x₀ K
      let JK := globalJ Q A b c pSel x₀ K
      let SK := compressedHessian Q A JK
      globalTau Q A b c pSel x₀ K ≠ ⊤ ∧
      globalTauStar Q A b c pSel x₀ K = ⊤ ∧
      globalTau Q A b c pSel x₀ (K + 1) = ⊤ ∧
      (∀ τ ≥ τK, x τ = candidateCurve Q A b c xK JK (τ - τK)) ∧
      Tendsto (fun τ ↦ slowDirection Q A b c (x τ)) atTop (𝓝 ds) ∧
      ds = (LinearMap.ker Q.toEuclideanLin ⊓ kerSub A JK).starProjection dK ∧
      (ds = 0 →
        Tendsto x atTop (𝓝 (xK + SK.pinv.toEuclideanLin dK)) ∧
        IsQPOptimal Q A b c (xK + SK.pinv.toEuclideanLin dK)) ∧
      (ds ≠ 0 →
        (∀ i : Fin m, (A *ᵥ ds.ofLp) i ≤ 0) ∧
        Q.toEuclideanLin ds = 0 ∧
        ⟪c, ds⟫_ℝ = -‖ds‖ ^ 2 ∧
        -‖ds‖ ^ 2 < 0 ∧
        (∀ z ∈ qpPolyhedron A b,
          (∀ Δ : ℝ, 0 ≤ Δ →
            z + Δ • ds ∈ qpPolyhedron A b ∧
            quadFun Q c (z + Δ • ds) = quadFun Q c z - Δ * ‖ds‖ ^ 2) ∧
          Tendsto (fun Δ : ℝ ↦ quadFun Q c (z + Δ • ds)) atTop atBot ∧
          Tendsto (fun Δ : ℝ ↦ qpPotential Q A b c (z + Δ • ds)) atTop (𝓝 ⊥)) ∧
        ¬ ∃ xSol, IsQPOptimal Q A b c xSol) := by
  classical
  intro x ds
  obtain ⟨K, hK_ne_top, hstar_top, hK1_top⟩ := prop_no_infinite_accum hQ hx₀ hpSel
  let τK := (globalTau Q A b c pSel x₀ K).toReal
  let xK := globalX Q A b c pSel x₀ K
  let dK := globalDir Q A b c pSel x₀ K
  let JK := globalJ Q A b c pSel x₀ K
  let SK := compressedHessian Q A JK
  have hsol_K := eq_global_solution hQ hx₀ hpSel K hK_ne_top
  have hfinal : ∀ τ ≥ τK, x τ = candidateCurve Q A b c xK JK (τ - τK) := fun τ hτ ↦
    (hsol_K.2.2.2 τ hτ (hK1_top ▸ ENNReal.ofReal_lt_top)).1
  have hvel_final : ∀ τ ≥ τK, slowDirection Q A b c (x τ) =
      (expNegNullProjQ Q A JK (τ - τK)).toEuclideanLin dK := fun τ hτ ↦
    slowDirection_eq_expNegNullProjQ_on_piece hQ hx₀ hpSel hK_ne_top hτ
      (hK1_top ▸ ENNReal.ofReal_lt_top)
  have hdK_eq : slowDirection Q A b c xK = dK := by
    have h0 := hvel_final τK le_rfl
    rw [sub_self, expNegNullProjQ_zero] at h0
    have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin dK = dK := by
      apply WithLp.ofLp_injective 2
      rw [toEuclideanLin_apply_coord, Matrix.one_mulVec]
    have hxτK : x τK = xK := hsol_K.2.1.symm
    dsimp only [x] at hxτK
    rw [← hxτK, h0, hone]
  have hdK_ker : ∀ i ∈ JK, (A *ᵥ dK.ofLp) i = 0 := by
    have hpiece0 := ((lem_pieces_flow hQ hx₀ hpSel hK_ne_top).1.1
      τK le_rfl (hK1_top ▸ ENNReal.ofReal_lt_top)).2.2
    have hxτK : x τK = xK := hsol_K.2.1.symm
    intro i hi
    have h1 := hpiece0 i hi
    dsimp only [x] at hxτK
    rw [hxτK, hdK_eq] at h1
    exact h1
  have hSK_symm : SK.IsSymm := isSymm_compressedHessian (isSymm_of_posSemidef hQ) A JK
  have hSK_psd : SK.PosSemidef := posSemidef_compressedHessian hQ A JK
  let hSym : LinearMap.IsSymmetric SK.toEuclideanLin :=
    fun u v ↦ (isSymm_toEuclideanLin hSK_symm u v).symm
  let hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let B := hSym.eigenvectorBasis hfin
  let μ := hSym.eigenvalues hfin
  have happly : ∀ i : Fin n, SK.toEuclideanLin (B i) = μ i • B i := fun i ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hSym.apply_eigenvectorBasis hfin i
  have hμ_nonneg : ∀ i : Fin n, 0 ≤ μ i := fun i ↦ by
    have hnn := inner_toEuclideanLin_nonneg hSK_psd (B i)
    rw [happly i, real_inner_smul_right, real_inner_self_eq_norm_sq,
      B.norm_eq_one i, one_pow, mul_one] at hnn
    exact hnn
  have hexp_dK : ∀ t : ℝ, (expNegNullProjQ Q A JK t).toEuclideanLin dK =
      ∑ i : Fin n, (Real.exp (-t * μ i) * ⟪B i, dK⟫_ℝ) • B i := fun t ↦ by
    rw [expNegNullProjQ_eq_exp_compressedHessian Q A JK hdK_ker t]
    exact exp_isSymmetric_eigenvectorBasis hSK_symm t dK
  let p₀ : EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin n, (if μ i = 0 then ⟪B i, dK⟫_ℝ else 0) • B i
  have hexp_lim : Tendsto (fun τ ↦ (expNegNullProjQ Q A JK (τ - τK)).toEuclideanLin dK)
      atTop (𝓝 p₀) := by
    have heq : (fun τ ↦ (expNegNullProjQ Q A JK (τ - τK)).toEuclideanLin dK) =
        fun τ ↦ ∑ i : Fin n, (Real.exp (-(τ - τK) * μ i) * ⟪B i, dK⟫_ℝ) • B i :=
      funext fun τ ↦ hexp_dK (τ - τK)
    rw [heq]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    by_cases hμ0 : μ i = 0
    · simp [hμ0]
    · have hμ_pos : 0 < μ i := lt_of_le_of_ne (hμ_nonneg i) (Ne.symm hμ0)
      have harg : Tendsto (fun τ : ℝ ↦ -(τ - τK) * μ i) atTop atBot := by
        have hsub : Tendsto (fun τ : ℝ ↦ τ - τK) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-τK) tendsto_id
        exact (tendsto_neg_atTop_atBot.comp hsub).atBot_mul_const hμ_pos
      have hrexp : Tendsto (fun τ ↦ Real.exp (-(τ - τK) * μ i)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      simp only [hμ0, ↓reduceIte]
      rw [← zero_mul ⟪B i, dK⟫_ℝ]
      exact (hrexp.mul_const ⟪B i, dK⟫_ℝ).smul (tendsto_const_nhds (x := B i))
  obtain ⟨hd_lim, _, _, _, _, _, _, _, yBar, _, _, _, hzero_dir⟩ :=
    prop_limit_direction hQ c hx₀
  have hds_eq_p₀ : ds = p₀ := by
    have h1 : Tendsto (fun τ ↦ (expNegNullProjQ Q A JK (τ - τK)).toEuclideanLin dK)
        atTop (𝓝 ds) := by
      refine hd_lim.congr' (eventually_atTop.mpr ⟨τK, fun τ hτ ↦ hvel_final τ hτ⟩)
    exact tendsto_nhds_unique h1 hexp_lim
  have hp₀_kerJ : p₀ ∈ kerSub A JK := by
    have hcl : IsClosed (kerSub A JK : Set (EuclideanSpace ℝ (Fin n))) :=
      (kerSub A JK).isClosed_of_finiteDimensional
    have hev : ∀ᶠ τ in atTop,
        (expNegNullProjQ Q A JK (τ - τK)).toEuclideanLin dK ∈
          (kerSub A JK : Set (EuclideanSpace ℝ (Fin n))) :=
      Eventually.of_forall fun τ ↦
        mem_kerSub_iff.mpr (mulVec_expNegNullProjQ_eq_zero Q A JK hdK_ker _)
    exact hcl.mem_of_tendsto hexp_lim hev
  have hp₀_SK : SK.toEuclideanLin p₀ = 0 := by
    dsimp only [p₀]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, happly i]
    by_cases hμ0 : μ i = 0
    · simp only [hμ0, ↓reduceIte, zero_smul, smul_zero]
    · simp only [hμ0, ↓reduceIte, zero_smul]
  have hp₀_kerQ : p₀ ∈ LinearMap.ker Q.toEuclideanLin := by
    rw [LinearMap.mem_ker, toEuclideanLin_eq_zero_iff_inner_eq_zero hQ p₀]
    have hP : (nullProj A JK).toEuclideanLin p₀ = p₀ :=
      nullProj_apply_eq_self (mem_kerSub_iff.mp hp₀_kerJ)
    have hinner : ⟪p₀, Q.toEuclideanLin p₀⟫_ℝ = ⟪p₀, SK.toEuclideanLin p₀⟫_ℝ := by
      rw [compressedHessian_apply_of_mem_ker (mem_kerSub_iff.mp hp₀_kerJ),
        isSymm_toEuclideanLin (isSymm_nullProj A JK), hP]
    rw [hinner, hp₀_SK, inner_zero_right]
  have hds_proj : ds = (LinearMap.ker Q.toEuclideanLin ⊓ kerSub A JK).starProjection dK := by
    rw [hds_eq_p₀]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_inf.mpr ⟨hp₀_kerQ, hp₀_kerJ⟩) fun w hw ↦ ?_).symm
    have hw_kerQ : Q.toEuclideanLin w = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).1
    have hw_kerJ : ∀ i ∈ JK, (A *ᵥ w.ofLp) i = 0 := mem_kerSub_iff.mp (Submodule.mem_inf.mp hw).2
    have hw_SK : SK.toEuclideanLin w = 0 := by
      rw [compressedHessian_apply_of_mem_ker hw_kerJ, hw_kerQ, map_zero]
    have hw_orth_i : ∀ i : Fin n, μ i ≠ 0 → ⟪B i, w⟫_ℝ = 0 := fun i hi ↦ by
      have h1 : ⟪B i, SK.toEuclideanLin w⟫_ℝ = 0 := by rw [hw_SK, inner_zero_right]
      have h2 : ⟪B i, SK.toEuclideanLin w⟫_ℝ = μ i * ⟪B i, w⟫_ℝ := by
        have hr := hSym.eigenvectorBasis_apply_self_apply hfin w i
        simpa [B, μ, OrthonormalBasis.repr_apply_apply] using hr
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left hi
    have hrepr : dK - p₀ = ∑ i : Fin n, (if μ i = 0 then 0 else ⟪B i, dK⟫_ℝ) • B i := by
      conv_lhs => rw [← B.sum_repr' dK]
      dsimp only [p₀]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      split_ifs <;> simp
    rw [hrepr, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial]
    by_cases hμ0 : μ i = 0
    · simp [hμ0]
    · simp only [hμ0, ↓reduceIte]
      have hw0 : ⟪B i, w⟫_ℝ = 0 := hw_orth_i i hμ0
      rw [hw0, mul_zero]
  refine ⟨K, hK_ne_top, hstar_top, hK1_top, hfinal, hd_lim, hds_proj,
    fun hds0 ↦ ?_, fun hds_ne ↦ ?_⟩
  · have hp₀_zero : p₀ = 0 := hds_eq_p₀ ▸ hds0
    have hcoeff0 : ∀ j : Fin n, μ j = 0 → ⟪B j, dK⟫_ℝ = 0 := fun j hj ↦ by
      have hj_inner : ⟪B j, p₀⟫_ℝ = 0 := by rw [hp₀_zero, inner_zero_right]
      dsimp only [p₀] at hj_inner
      rw [inner_sum] at hj_inner
      have hsingle : (∑ i : Fin n, ⟪B j, (if μ i = 0 then ⟪B i, dK⟫_ℝ else 0) • B i⟫_ℝ) =
          if μ j = 0 then ⟪B j, dK⟫_ℝ else 0 := by
        rw [Finset.sum_eq_single j]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, B.norm_eq_one j, one_pow, mul_one]
        · intro i _ hij
          rw [real_inner_smul_right, B.inner_eq_zero hij.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsingle] at hj_inner
      simp only [hj, ↓reduceIte] at hj_inner
      exact hj_inner
    let f₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (expNegNullProjQ Q A JK t).toEuclideanLin dK
    let uFun : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
      ∑ i : Fin n, (if μ i = 0 then 0 else Real.exp (-t * μ i) * ⟪B i, dK⟫_ℝ / μ i) • B i
    have hSK_u : ∀ t : ℝ, SK.toEuclideanLin (uFun t) = f₁ t := fun t ↦ by
      dsimp only [uFun, f₁]
      rw [hexp_dK t, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, happly i, smul_smul]
      by_cases hμ0 : μ i = 0
      · simp [hμ0, hcoeff0 i hμ0]
      · simp only [hμ0, ↓reduceIte]
        congr 1; field_simp [hμ0]
    have hSK_pinv_comm : SK.pinv * SK = SK * SK.pinv := by
      have hSK_herm : SKᴴ = SK := (Matrix.isHermitian_iff_isSymm.mpr hSK_symm).eq
      have hpinv_herm : SK.pinvᴴ = SK.pinv := by rw [← Matrix.pinv_conjTranspose, hSK_herm]
      calc SK.pinv * SK = (SK.pinv * SK)ᴴ := (Matrix.isHermitian_pinv_mul SK).eq.symm
        _ = SKᴴ * SK.pinvᴴ := Matrix.conjTranspose_mul _ _
        _ = SK * SK.pinv := by rw [hSK_herm, hpinv_herm]
    have hSK_pinv_SK_SK : (SK.pinv * SK) * SK = SK := by
      rw [hSK_pinv_comm, Matrix.mul_pinv_mul_self]
    have hpinv_SK_f₁ : ∀ t : ℝ, SK.pinv.toEuclideanLin (SK.toEuclideanLin (f₁ t)) = f₁ t :=
      fun t ↦ by
        rw [← hSK_u t]
        have hcomp : SK.pinv.toEuclideanLin (SK.toEuclideanLin (SK.toEuclideanLin (uFun t))) =
            ((SK.pinv * SK) * SK).toEuclideanLin (uFun t) := by
          apply WithLp.ofLp_injective 2
          simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        rw [hcomp, hSK_pinv_SK_SK]
    have hf₁_deriv : ∀ t : ℝ, HasDerivAt f₁ (-SK.toEuclideanLin (f₁ t)) t := fun t ↦ by
      have hf₁_eq : f₁ = fun s ↦ ∑ i : Fin n, (Real.exp (-s * μ i) * ⟪B i, dK⟫_ℝ) • B i :=
        funext hexp_dK
      have hterm : ∀ i : Fin n, HasDerivAt
          (fun s : ℝ ↦ (Real.exp (-s * μ i) * ⟪B i, dK⟫_ℝ) • B i)
          ((-μ i * Real.exp (-t * μ i) * ⟪B i, dK⟫_ℝ) • B i) t := fun i ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -s * μ i) (-μ i) t := by
          simpa using ((hasDerivAt_id' t).neg).mul_const (μ i)
        have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * μ i))
            (Real.exp (-t * μ i) * (-μ i)) t := hlin.exp
        exact ((hexp_d.mul_const ⟪B i, dK⟫_ℝ).smul_const (B i)).congr_deriv (by
          congr 1; ring)
      have hsum_d := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [← hf₁_eq] at hsum_d
      refine hsum_d.congr_deriv ?_
      dsimp only [f₁]
      rw [hexp_dK t, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, happly i, smul_smul, ← neg_smul]
      congr 1; ring
    let gFun : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ (intExpNegNullProjQ Q A JK t).toEuclideanLin dK
    let hFun : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ SK.pinv.toEuclideanLin (dK - f₁ t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt gFun (f₁ t) t := fun t ↦ by
      have hc := (hasDerivAt_candidateCurve Q A b c xK JK t).sub_const xK
      have heq_g : (fun s ↦ candidateCurve Q A b c xK JK s - xK) = gFun := funext fun s ↦ by
        rw [candidateCurve_def, add_sub_cancel_left, hdK_eq]
      rw [heq_g] at hc
      have hderiv_eq : (expNegNullProjQ Q A JK t).toEuclideanLin (slowDirection Q A b c xK) =
          f₁ t := by
        rw [hdK_eq]
      rwa [hderiv_eq] at hc
    have hh_deriv : ∀ t : ℝ, HasDerivAt hFun (f₁ t) t := fun t ↦ by
      have hlin := SK.pinv.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t dK).sub (hf₁_deriv t))
      refine hlin.congr_deriv ?_
      change SK.pinv.toEuclideanLin (0 - -SK.toEuclideanLin (f₁ t)) = f₁ t
      rw [zero_sub, neg_neg, hpinv_SK_f₁ t]
    have hdiff_const : ∀ t : ℝ, gFun t - hFun t = gFun 0 - hFun 0 := fun t ↦
      is_const_of_deriv_eq_zero
        (fun s ↦ ((hg_deriv s).sub (hh_deriv s)).differentiableAt)
        (fun s ↦ by rw [((hg_deriv s).sub (hh_deriv s)).deriv, sub_self]) t 0
    have h0_eq : gFun 0 - hFun 0 = 0 := by
      have hf₁0 : f₁ 0 = dK := by
        dsimp only [f₁]; rw [expNegNullProjQ_zero]
        apply WithLp.ofLp_injective 2; simp
      dsimp only [gFun, hFun]
      simp only [intExpNegNullProjQ_zero, hf₁0, sub_self, map_zero, LinearMap.zero_apply]
    have hgh : ∀ t : ℝ, gFun t = hFun t := fun t ↦ sub_eq_zero.mp ((hdiff_const t).trans h0_eq)
    have hx_lim_eq : Tendsto x atTop (𝓝 (xK + SK.pinv.toEuclideanLin dK)) := by
      have hev : x =ᶠ[atTop] fun τ ↦ xK + SK.pinv.toEuclideanLin (dK - f₁ (τ - τK)) := by
        refine eventually_atTop.mpr ⟨τK, fun τ hτ ↦ ?_⟩
        rw [hfinal τ hτ, candidateCurve_def, hdK_eq]
        exact congrArg (xK + ·) (hgh (τ - τK))
      have hf₁_lim : Tendsto (fun τ : ℝ ↦ f₁ (τ - τK)) atTop (𝓝 0) := by
        rw [← show ds = 0 from hds0]
        exact hd_lim.congr' (eventually_atTop.mpr ⟨τK, fun τ hτ ↦ hvel_final τ hτ⟩)
      have hcont_lim : Tendsto (fun τ : ℝ ↦ xK + SK.pinv.toEuclideanLin (dK - f₁ (τ - τK)))
          atTop (𝓝 (xK + SK.pinv.toEuclideanLin (dK - 0))) :=
        tendsto_const_nhds.add
          (SK.pinv.toEuclideanLin.continuous_of_finiteDimensional.continuousAt.tendsto.comp
            (tendsto_const_nhds.sub hf₁_lim))
      rw [sub_zero] at hcont_lim
      exact hcont_lim.congr' hev.symm
    obtain ⟨hyBar_opt, hyBar_lim⟩ := hzero_dir hds0
    have hxy_eq : xK + SK.pinv.toEuclideanLin dK = yBar := tendsto_nhds_unique hx_lim_eq hyBar_lim
    exact ⟨hx_lim_eq, hxy_eq ▸ hyBar_opt⟩
  · obtain ⟨hrec_prop, _, _, _⟩ := lem_ds hQ ⟨x₀, hx₀⟩
    obtain ⟨hAd, hQd, hcd, hray⟩ := hrec_prop
    refine ⟨hAd, hQd, hcd, neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hds_ne)),
      fun z hz ↦ ⟨fun Δ hΔ ↦ ⟨((hray hds_ne z hz).1 Δ hΔ).1, ((hray hds_ne z hz).1 Δ hΔ).2.2⟩,
        (hray hds_ne z hz).2.1, (hray hds_ne z hz).2.2⟩,
      fun ⟨xSol, hxSol⟩ ↦ ?_⟩
    exact (exists_isQPOptimal_iff_no_recession_ray hQ ⟨x₀, hx₀⟩).mp ⟨xSol, hxSol⟩
      ⟨ds, hAd, hQd,
        by rw [hcd]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hds_ne))⟩

/-- Symmetric positive definite specialization: if `Q` is
symmetric positive definite, then `Q d^s = 0` forces `d^s = 0`, so the slow solution converges in
finitely many pieces to the unique optimal solution
`xSol = x^{(K)} + (P^⊥_{J_*^{(K)}} Q P^⊥_{J_*^{(K)}})^\dagger d^{(K)}`. -/
theorem rem_finite_general_spd (hQ : Q.PosDef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    {pSel : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hpSel : ∀ x ∈ qpPolyhedron A b, IsLINNLSSolution Q A b c x (pSel x)) :
    let x := slowSolution Q A b c x₀
    limitDir Q A c = 0 ∧
    ∃ (K : ℕ) (xSol : EuclideanSpace ℝ (Fin n)),
      globalTau Q A b c pSel x₀ K ≠ ⊤ ∧
      globalTauStar Q A b c pSel x₀ K = ⊤ ∧
      xSol = globalX Q A b c pSel x₀ K +
        (compressedHessian Q A (globalJ Q A b c pSel x₀ K)).pinv.toEuclideanLin
          (globalDir Q A b c pSel x₀ K) ∧
      IsQPOptimal Q A b c xSol ∧
      (∀ y, IsQPOptimal Q A b c y → y = xSol) ∧
      Tendsto x atTop (𝓝 xSol) := by
  have hds0 : limitDir Q A c = 0 := by
    have hQd := (mem_recessionCone_iff.mp (limitDir_mem_recessionCone Q A c)).2
    have hinner : Star.star (limitDir Q A c).ofLp ⬝ᵥ (Q *ᵥ (limitDir Q A c).ofLp) = 0 := by
      have h0 : Q *ᵥ (limitDir Q A c).ofLp = 0 := by
        simpa [toEuclideanLin_apply_coord] using congrArg WithLp.ofLp hQd
      simp [h0]
    by_contra hne
    have hof : (limitDir Q A c).ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 h)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hof
    simp only [star_trivial] at hinner
    exact hpos.ne' hinner
  obtain ⟨K, hK_ne_top, hstar_top, _, _, _, _, hi, _⟩ :=
    thm_finite_general hQ.posSemidef hx₀ hpSel
  obtain ⟨hx_lim, hx_opt⟩ := hi hds0
  obtain ⟨xU, _, huniq⟩ := existsUnique_isQPOptimal_of_posDef hQ c ⟨x₀, hx₀⟩
  let xSol := globalX Q A b c pSel x₀ K +
    (compressedHessian Q A (globalJ Q A b c pSel x₀ K)).pinv.toEuclideanLin
      (globalDir Q A b c pSel x₀ K)
  refine ⟨hds0, K, xSol, hK_ne_top, hstar_top, rfl, hx_opt, fun y hy ↦ ?_, hx_lim⟩
  exact (huniq y hy).trans (huniq xSol hx_opt).symm

end FiniteGeneral

end Papers.arxiv_2610_30300
