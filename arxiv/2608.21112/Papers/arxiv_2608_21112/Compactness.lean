module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Friedland, Assaf Naor, Pierre Youssef,
   "On the Banach--Mazur radius of $\ell_\infty^n$", arXiv:2608.21112,
   https://arxiv.org/abs/2608.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Convex.Caratheodory
public import Papers.arxiv_2608_21112.MatrixNorms

/-!
# Compactness, Attainment, and Representations of $\Lambda_{\mathbf{X}}$ and $\Sigma_{\mathbf{X}}$

This module establishes the topological and convex-geometric foundations for Sections 1–3 of
Friedland, Naor, and Youssef (`arXiv:2608.21112`):

* compactness of $B_{\mathbf{X}}$, $\Sigma_{\mathbf{X}}$, $\mathrm{conv}\,\Sigma_{\mathbf{X}}$,
  $\Lambda_{\mathbf{X}}$, and $\Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$,
* attainment of the infimum defining $\tau_{\mathbf{X}}(T)$ (`exists_tauParam_attained`) and the
  explicit rank-one sum characterizations of $\Lambda_{\mathbf{X}}$ and
  $\mathrm{conv}\,\Sigma_{\mathbf{X}}$,
* positive semidefiniteness of feasible matrices and existence of a positive multiple of the
  identity inside $\Lambda_{\mathbf{X}} \cap \mathrm{conv}\,\Sigma_{\mathbf{X}}$,
* the base identity $\gamma_{\mathbf{X}} \sqrt{n} = \kappa_{\mathbf{X}}(0)$
  (`ogParam_mul_sqrt_eq_kappaParam_zero`).
-/

public section

open scoped BigOperators RealInnerProductSpace Matrix
open Set Filter Topology

namespace Papers.arxiv_2608_21112

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem continuous_finset_sum_local {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact continuous_add.comp (hfa.prodMk hfs)

private theorem posSemidef_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section BallAndTau

/-- The coordinate unit ball `coordUnitBall e` is compact. -/
theorem isCompact_coordUnitBall (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    IsCompact (coordUnitBall e) := by
  have hfin : FiniteDimensional ℝ X := e.toLinearEquiv.finiteDimensional
  have hproper : ProperSpace X := FiniteDimensional.proper ℝ X
  have heq : coordUnitBall e =
      (fun y : X ↦ EuclideanSpace.equiv (Fin n) ℝ (e.symm y)) '' Metric.closedBall (0 : X) 1 := by
    ext x
    simp only [mem_coordUnitBall_iff, mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      refine ⟨e (WithLp.toLp 2 x), hx, ?_⟩
      rw [e.symm_apply_apply]
      rfl
    · rintro ⟨y, hy, rfl⟩
      have h1 : WithLp.toLp 2 (EuclideanSpace.equiv (Fin n) ℝ (e.symm y)) = e.symm y := rfl
      rw [h1, e.apply_symm_apply]
      exact hy
  rw [heq]
  have hcont : Continuous (fun y : X ↦ EuclideanSpace.equiv (Fin n) ℝ (e.symm y)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp e.symm.continuous
  exact (isCompact_closedBall (0 : X) 1).image hcont

/-- Zero lies in `coordUnitBall e`. -/
theorem zero_mem_coordUnitBall (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    (0 : Fin n → ℝ) ∈ coordUnitBall e := by
  rw [mem_coordUnitBall_iff]
  have h0 : WithLp.toLp 2 (0 : Fin n → ℝ) = 0 := rfl
  rw [h0, map_zero, norm_zero]
  exact zero_le_one

/-- For $n > 0$, `coordUnitBall e` contains a nonzero vector. -/
theorem exists_nonzero_mem_coordUnitBall (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    ∃ x ∈ coordUnitBall e, x ≠ 0 := by
  let i0 : Fin n := ⟨0, hn⟩
  let u : Fin n → ℝ := Pi.single i0 (1 : ℝ)
  have hu_ne : u ≠ 0 := by
    intro h0
    have := congr_fun h0 i0
    simp [u] at this
  have heu_ne : e (WithLp.toLp 2 u) ≠ 0 := by
    intro h0
    have h1 := e.injective (h0.trans (map_zero e).symm)
    have h2 : u = 0 := congr_arg WithLp.ofLp h1
    exact hu_ne h2
  have hpos : 0 < ‖e (WithLp.toLp 2 u)‖ := norm_pos_iff.2 heu_ne
  refine ⟨‖e (WithLp.toLp 2 u)‖⁻¹ • u, ?_, smul_ne_zero (inv_ne_zero hpos.ne') hu_ne⟩
  rw [mem_coordUnitBall_iff]
  have hsmul : WithLp.toLp 2 (‖e (WithLp.toLp 2 u)‖⁻¹ • u) =
      ‖e (WithLp.toLp 2 u)‖⁻¹ • WithLp.toLp 2 u := rfl
  rw [hsmul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Every matrix $T$ admits an explicit $n$-term rank-one representation of $T T^\top$ using vectors
from `coordUnitBall e`, showing the set in `tauParam` is nonempty. -/
theorem exists_tauParam_rep (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (s : Fin n → ℝ) (x : Fin n → Fin n → ℝ),
      (∀ i, 0 ≤ s i) ∧ (∀ i, x i ∈ coordUnitBall e) ∧
      T * Tᵀ = ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i) := by
  let s : Fin n → ℝ := fun i ↦ ‖e (WithLp.toLp 2 (T.col i))‖ ^ 2
  let x : Fin n → Fin n → ℝ := fun i ↦
    if T.col i = 0 then 0 else ‖e (WithLp.toLp 2 (T.col i))‖⁻¹ • T.col i
  refine ⟨s, x, fun i ↦ sq_nonneg _, fun i ↦ ?_, ?_⟩
  · dsimp [x]
    split_ifs with h0
    · exact zero_mem_coordUnitBall e
    · have hne : e (WithLp.toLp 2 (T.col i)) ≠ 0 := by
        intro he0
        have h1 := e.injective (he0.trans (map_zero e).symm)
        exact h0 (congr_arg WithLp.ofLp h1)
      have hpos : 0 < ‖e (WithLp.toLp 2 (T.col i))‖ := norm_pos_iff.2 hne
      rw [mem_coordUnitBall_iff]
      have hsmul : WithLp.toLp 2 (‖e (WithLp.toLp 2 (T.col i))‖⁻¹ • T.col i) =
          ‖e (WithLp.toLp 2 (T.col i))‖⁻¹ • WithLp.toLp 2 (T.col i) := rfl
      rw [hsmul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
        inv_mul_cancel₀ hpos.ne']
  · rw [mul_transpose_eq_sum_vecMulVec_col]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext a b
    dsimp [s, x]
    split_ifs with h0
    · simp [h0, Matrix.vecMulVec_apply]
    · have hne : e (WithLp.toLp 2 (T.col i)) ≠ 0 := by
        intro he0
        have h1 := e.injective (he0.trans (map_zero e).symm)
        exact h0 (congr_arg WithLp.ofLp h1)
      have hpos : 0 < ‖e (WithLp.toLp 2 (T.col i))‖ := norm_pos_iff.2 hne
      simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hpos.ne']

/-- Any valid rank-one representation of $T T^\top$ bounds `tauParam e T` from above. -/
theorem tauParam_le_of_rep (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (T : Matrix (Fin n) (Fin n) ℝ) {s : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hx : ∀ i, x i ∈ coordUnitBall e)
    (heq : T * Tᵀ = ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i)) :
    tauParam e T ≤ Real.sqrt (∑ i : Fin n, s i) := by
  rw [tauParam_def]
  refine csInf_le ⟨0, ?_⟩ ⟨s, x, hs, hx, heq, rfl⟩
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact Real.sqrt_nonneg _

/-- The infimum defining `tauParam e T` is attained. -/
theorem exists_tauParam_attained (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (s : Fin n → ℝ) (x : Fin n → Fin n → ℝ),
      (∀ i, 0 ≤ s i) ∧ (∀ i, x i ∈ coordUnitBall e) ∧
      T * Tᵀ = ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i) ∧
      tauParam e T = Real.sqrt (∑ i : Fin n, s i) := by
  obtain ⟨s₀, x₀, hs₀, hx₀, heq₀⟩ := exists_tauParam_rep e T
  let M : ℝ := ∑ i : Fin n, s₀ i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hs₀ i
  let K : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
    {p | (∀ i, p.1 i ∈ Icc 0 M) ∧ (∀ i, p.2 i ∈ coordUnitBall e) ∧
      T * Tᵀ = ∑ i : Fin n, p.1 i • Matrix.vecMulVec (p.2 i) (p.2 i)}
  have hbox_comp : IsCompact ((Set.univ.pi fun _ : Fin n ↦ Icc 0 M) ×ˢ
      (Set.univ.pi fun _ : Fin n ↦ coordUnitBall e)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_coordUnitBall e)
  have hcont_sum : Continuous (fun p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦
      ∑ i : Fin n, p.1 i • Matrix.vecMulVec (p.2 i) (p.2 i)) := by
    refine continuous_finset_sum_local _ fun i _ ↦ continuous_smul.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_apply i).comp continuous_fst
    · refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
      exact (((continuous_apply a).comp ((continuous_apply i).comp continuous_snd)).mul
        ((continuous_apply b).comp ((continuous_apply i).comp continuous_snd)))
  have hK_eq : K = ((Set.univ.pi fun _ : Fin n ↦ Icc 0 M) ×ˢ
      (Set.univ.pi fun _ : Fin n ↦ coordUnitBall e)) ∩
      {p | T * Tᵀ = ∑ i : Fin n, p.1 i • Matrix.vecMulVec (p.2 i) (p.2 i)} := by
    ext ⟨s, x⟩
    constructor
    · rintro ⟨hs, hx, heq⟩
      exact ⟨⟨fun i _ ↦ hs i, fun i _ ↦ hx i⟩, heq⟩
    · rintro ⟨⟨hs, hx⟩, heq⟩
      exact ⟨fun i ↦ hs i (mem_univ i), fun i ↦ hx i (mem_univ i), heq⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact hbox_comp.inter_right (isClosed_eq continuous_const hcont_sum)
  have hK_ne : K.Nonempty := by
    refine ⟨(s₀, x₀), fun i ↦ ⟨hs₀ i, ?_⟩, hx₀, heq₀⟩
    exact Finset.single_le_sum (fun j _ ↦ hs₀ j) (Finset.mem_univ i)
  have hcont_obj : Continuous (fun p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦
      Real.sqrt (∑ i : Fin n, p.1 i)) :=
    Real.continuous_sqrt.comp (continuous_finset_sum_local _ fun i _ ↦
      (continuous_apply i).comp continuous_fst)
  obtain ⟨⟨s, x⟩, ⟨hs, hx, heq⟩, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont_obj.continuousOn
  refine ⟨s, x, fun i ↦ (hs i).1, hx, heq, ?_⟩
  refine le_antisymm (tauParam_le_of_rep e T (fun i ↦ (hs i).1) hx heq) ?_
  rw [tauParam_def]
  have hne_set : {r : ℝ | ∃ (s' : Fin n → ℝ) (x' : Fin n → Fin n → ℝ),
      (∀ i, 0 ≤ s' i) ∧ (∀ i, x' i ∈ coordUnitBall e) ∧
      T * Tᵀ = ∑ i : Fin n, s' i • Matrix.vecMulVec (x' i) (x' i) ∧
      r = Real.sqrt (∑ i : Fin n, s' i)}.Nonempty :=
    ⟨_, s₀, x₀, hs₀, hx₀, heq₀, rfl⟩
  refine le_csInf hne_set ?_
  rintro _ ⟨s', x', hs', hx', heq', rfl⟩
  by_cases hsum : ∑ i : Fin n, s' i ≤ M
  · have hmem' : (s', x') ∈ K := ⟨fun i ↦ ⟨hs' i,
      (Finset.single_le_sum (fun j _ ↦ hs' j) (Finset.mem_univ i)).trans hsum⟩, hx', heq'⟩
    exact hmin hmem'
  · have hM_lt : M < ∑ i : Fin n, s' i := lt_of_not_ge hsum
    have h0 : (s₀, x₀) ∈ K := ⟨fun i ↦ ⟨hs₀ i,
      Finset.single_le_sum (fun j _ ↦ hs₀ j) (Finset.mem_univ i)⟩, hx₀, heq₀⟩
    exact (hmin h0).trans (Real.sqrt_le_sqrt hM_lt.le)

/-- Characterization of $\tau_{\mathbf{X}}(T) \le 1$ by existence of a rank-one representation
with $\sum_{i=1}^n s_i \le 1$. -/
theorem tauParam_le_one_iff (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    tauParam e T ≤ 1 ↔
      ∃ (s : Fin n → ℝ) (x : Fin n → Fin n → ℝ),
        (∀ i, 0 ≤ s i) ∧ (∀ i, x i ∈ coordUnitBall e) ∧
        ∑ i : Fin n, s i ≤ 1 ∧
        T * Tᵀ = ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i) := by
  constructor
  · intro hle
    obtain ⟨s, x, hs, hx, heq, htau⟩ := exists_tauParam_attained e T
    refine ⟨s, x, hs, hx, ?_, heq⟩
    have hsq : Real.sqrt (∑ i : Fin n, s i) ≤ 1 := htau ▸ hle
    have hnn : 0 ≤ ∑ i : Fin n, s i := Finset.sum_nonneg fun i _ ↦ hs i
    calc ∑ i : Fin n, s i = (Real.sqrt (∑ i : Fin n, s i)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ 1 ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ i : Fin n, s i)]) hsq
      _ = 1 := one_pow 2
  · rintro ⟨s, x, hs, hx, hsum, heq⟩
    calc tauParam e T ≤ Real.sqrt (∑ i : Fin n, s i) := tauParam_le_of_rep e T hs hx heq
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum
      _ = 1 := Real.sqrt_one

/-- Explicit representation of $\Lambda_{\mathbf{X}}$:
$A \in \Lambda_{\mathbf{X}}$ iff $A = \sum_{i=1}^n s_i x_i \otimes x_i$ with
$s_i \ge 0$, $\sum_i s_i \le 1$, and $x_i \in B_{\mathbf{X}}$. -/
theorem mem_lambdaSet_iff (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ lambdaSet e ↔
      ∃ (s : Fin n → ℝ) (x : Fin n → Fin n → ℝ),
        (∀ i, 0 ≤ s i) ∧ (∀ i, x i ∈ coordUnitBall e) ∧
        ∑ i : Fin n, s i ≤ 1 ∧
        A = ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i) := by
  rw [mem_lambdaSet_iff_exists_mat]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact (tauParam_le_one_iff e T).1 hT
  · rintro ⟨s, x, hs, hx, hsum, rfl⟩
    let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ Real.sqrt (s i) * x i a
    have hTT : T * Tᵀ = ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i) := by
      ext a b
      simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (s i) * Real.sqrt (s i) = s i := Real.mul_self_sqrt (hs i)
      calc Real.sqrt (s i) * x i a * (Real.sqrt (s i) * x i b)
          = (Real.sqrt (s i) * Real.sqrt (s i)) * (x i a * x i b) := by ring
        _ = s i * (x i a * x i b) := by rw [hsq]
    refine ⟨T, (tauParam_le_one_iff e T).2 ⟨s, x, hs, hx, hsum, hTT⟩, hTT.symm⟩

end BallAndTau

section CompactnessAndConvexHull

/-- $\Sigma_{\mathbf{X}}$ is compact. -/
theorem isCompact_sigmaSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) : IsCompact (sigmaSet e) := by
  have heq : sigmaSet e = (fun x : Fin n → ℝ ↦ Matrix.vecMulVec x x) '' coordUnitBall e := by
    ext M
    simp [mem_sigmaSet_iff, eq_comm]
  rw [heq]
  have hcont : Continuous (fun x : Fin n → ℝ ↦ Matrix.vecMulVec x x) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    exact (continuous_apply a).mul (continuous_apply b)
  exact (isCompact_coordUnitBall e).image hcont

/-- $\mathrm{conv}\,\Sigma_{\mathbf{X}}$ is compact. -/
theorem isCompact_convexHull_sigmaSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    IsCompact (convexHull ℝ (sigmaSet e)) :=
  IsCompact.convexHull (isCompact_sigmaSet e)

/-- $\Lambda_{\mathbf{X}}$ is compact. -/
theorem isCompact_lambdaSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) : IsCompact (lambdaSet e) := by
  let D : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
    ((Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin n ↦ coordUnitBall e)) ∩
      {p | ∑ i : Fin n, p.1 i ≤ 1}
  have hD_comp : IsCompact D := by
    refine ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_coordUnitBall e)).inter_right ?_
    exact isClosed_le
      (continuous_finset_sum_local _ fun i _ ↦ (continuous_apply i).comp continuous_fst)
      continuous_const
  let φ : (Fin n → ℝ) × (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ ∑ i : Fin n, p.1 i • Matrix.vecMulVec (p.2 i) (p.2 i)
  have hφ_cont : Continuous φ := by
    refine continuous_finset_sum_local _ fun i _ ↦ continuous_smul.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_apply i).comp continuous_fst
    · refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
      exact (((continuous_apply a).comp ((continuous_apply i).comp continuous_snd)).mul
        ((continuous_apply b).comp ((continuous_apply i).comp continuous_snd)))
  have heq : lambdaSet e = φ '' D := by
    ext A
    rw [mem_lambdaSet_iff]
    constructor
    · rintro ⟨s, x, hs, hx, hsum, rfl⟩
      refine ⟨(s, x), ⟨⟨fun i _ ↦ ⟨hs i, ?_⟩, fun i _ ↦ hx i⟩, hsum⟩, rfl⟩
      exact (Finset.single_le_sum (fun j _ ↦ hs j) (Finset.mem_univ i)).trans hsum
    · rintro ⟨⟨s, x⟩, ⟨⟨hs, hx⟩, hsum⟩, rfl⟩
      exact ⟨s, x, fun i ↦ (hs i (mem_univ i)).1, fun i ↦ hx i (mem_univ i), hsum, rfl⟩
  rw [heq]
  exact hD_comp.image hφ_cont

/-- For every $t \in \mathbb{R}$, the feasible set
$\Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$ is compact. -/
theorem isCompact_feasibleSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (t : ℝ) :
    IsCompact (feasibleSet e t) := by
  have heq : feasibleSet e t =
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 + t • p.2) ''
        (lambdaSet e ×ˢ convexHull ℝ (sigmaSet e)) := by
    ext A
    simp only [mem_feasibleSet_iff, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨B, hB, C, hC, rfl⟩
      exact ⟨B, C, ⟨hB, hC⟩, rfl⟩
    · rintro ⟨B, C, ⟨hB, hC⟩, rfl⟩
      exact ⟨B, hB, C, hC, rfl⟩
  rw [heq]
  have hcont : Continuous
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 + t • p.2) :=
    continuous_fst.add (continuous_snd.const_smul t)
  exact ((isCompact_lambdaSet e).prod (isCompact_convexHull_sigmaSet e)).image hcont

/-- Explicit positive-weight finite convex combination characterization of
$\mathrm{conv}\,\Sigma_{\mathbf{X}}$. -/
theorem mem_convexHull_sigmaSet_iff (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    C ∈ convexHull ℝ (sigmaSet e) ↔
      ∃ (m : ℕ) (lam : Fin m → ℝ) (y : Fin m → Fin n → ℝ),
        (∀ j, 0 < lam j) ∧ (∑ j : Fin m, lam j = 1) ∧
        (∀ j, y j ∈ coordUnitBall e) ∧
        C = ∑ j : Fin m, lam j • Matrix.vecMulVec (y j) (y j) := by
  constructor
  · intro hC
    rw [convexHull_eq] at hC
    rcases hC with ⟨ι, t, w, z, hw0, hwsum, hz, rfl⟩
    classical
    let t' : Finset ι := t.filter fun i ↦ 0 < w i
    have hsum' : ∑ i ∈ t', w i = 1 := by
      rw [← hwsum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
      simp only [t', Finset.mem_filter, not_and, not_lt] at hni
      exact le_antisymm (hni hi) (hw0 i hi)
    have hcm : t.centerMass w z = ∑ i ∈ t', w i • z i := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
      simp only [t', Finset.mem_filter, not_and, not_lt] at hni
      have hwz : w i = 0 := le_antisymm (hni hi) (hw0 i hi)
      simp [hwz]
    let eqv : t' ≃ Fin t'.card := t'.equivFin
    have hy_ex : ∀ j : Fin t'.card,
        ∃ x ∈ coordUnitBall e, z (eqv.symm j).1 = Matrix.vecMulVec x x := by
      intro j
      have hmem : (eqv.symm j).1 ∈ t := Finset.mem_of_mem_filter _ (eqv.symm j).2
      exact (mem_sigmaSet_iff e _).1 (hz _ hmem)
    choose y hy_ball hy_eq using hy_ex
    refine ⟨t'.card, fun j ↦ w (eqv.symm j).1, y, fun j ↦ ?_, ?_, hy_ball, ?_⟩
    · exact (Finset.mem_filter.1 (eqv.symm j).2).2
    · rw [← hsum']
      have h1 : ∑ j : Fin t'.card, w (eqv.symm j).1 = ∑ a : t', w a.1 :=
        Equiv.sum_comp eqv.symm (fun a : t' ↦ w a.1)
      rw [h1, Finset.sum_coe_sort t' w]
    · rw [hcm]
      have h1 : ∑ j : Fin t'.card, w (eqv.symm j).1 • Matrix.vecMulVec (y j) (y j) =
          ∑ a : t', w a.1 • z a.1 := by
        have hcongr : ∀ j : Fin t'.card,
            w (eqv.symm j).1 • Matrix.vecMulVec (y j) (y j) =
              w (eqv.symm j).1 • z (eqv.symm j).1 := fun j ↦ by rw [hy_eq j]
        simp_rw [hcongr]
        exact Equiv.sum_comp eqv.symm (fun a : t' ↦ w a.1 • z a.1)
      rw [h1, Finset.sum_coe_sort t' (fun i ↦ w i • z i)]
  · rintro ⟨m, lam, y, hlam, hsum, hy, rfl⟩
    rw [convexHull_eq]
    refine ⟨Fin m, Finset.univ, lam, fun j ↦ Matrix.vecMulVec (y j) (y j),
      fun j _ ↦ (hlam j).le, hsum, fun j _ ↦ (mem_sigmaSet_iff e _).2 ⟨y j, hy j, rfl⟩, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]

/-- Every matrix in $\Lambda_{\mathbf{X}}$ is positive semidefinite. -/
theorem posSemidef_of_mem_lambdaSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ lambdaSet e) : B.PosSemidef := by
  obtain ⟨s, x, hs, _, _, rfl⟩ := (mem_lambdaSet_iff e B).1 hB
  refine posSemidef_finset_sum Finset.univ fun i _ ↦ ?_
  exact (posSemidef_vecMulVec_self (x i)).smul (hs i)

/-- Every matrix in $\mathrm{conv}\,\Sigma_{\mathbf{X}}$ is positive semidefinite. -/
theorem posSemidef_of_mem_convexHull_sigmaSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ convexHull ℝ (sigmaSet e)) : C.PosSemidef := by
  obtain ⟨m, lam, y, hlam, _, _, rfl⟩ := (mem_convexHull_sigmaSet_iff e C).1 hC
  refine posSemidef_finset_sum Finset.univ fun j _ ↦ ?_
  exact (posSemidef_vecMulVec_self (y j)).smul (hlam j).le

/-- For $t \ge 0$, every matrix in $\Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$
is positive semidefinite. -/
theorem posSemidef_of_mem_feasibleSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) {t : ℝ} (ht : 0 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ feasibleSet e t) : A.PosSemidef := by
  obtain ⟨B, hB, C, hC, rfl⟩ := (mem_feasibleSet_iff e t A).1 hA
  exact (posSemidef_of_mem_lambdaSet e hB).add
    ((posSemidef_of_mem_convexHull_sigmaSet e hC).smul ht)

/-- For $n > 0$, there exists $c > 0$ such that $c I_n$ belongs to both $\Lambda_{\mathbf{X}}$ and
$\mathrm{conv}\,\Sigma_{\mathbf{X}}$. -/
theorem exists_pos_smul_one_mem_lambdaSet_and_convexHull (hn : 0 < n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    ∃ c : ℝ, 0 < c ∧
      c • (1 : Matrix (Fin n) (Fin n) ℝ) ∈ lambdaSet e ∧
      c • (1 : Matrix (Fin n) (Fin n) ℝ) ∈ convexHull ℝ (sigmaSet e) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  let R : ℝ := ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] X)‖ + 1
  have hRpos : 0 < R := by positivity
  let r : ℝ := R⁻¹
  have hrpos : 0 < r := inv_pos.2 hRpos
  let x : Fin n → Fin n → ℝ := fun i ↦ Pi.single i r
  have hx : ∀ i : Fin n, x i ∈ coordUnitBall e := by
    intro i
    rw [mem_coordUnitBall_iff]
    have hnorm2 : ‖WithLp.toLp 2 (x i)‖ = r := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin n, ‖(WithLp.toLp 2 (x i)) j‖ ^ 2 = r ^ 2 := by
        simp [x, Pi.single_apply, Real.norm_eq_abs, sq_abs]
      rw [hsum, Real.sqrt_sq hrpos.le]
    calc ‖e (WithLp.toLp 2 (x i))‖
        ≤ ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] X)‖ * ‖WithLp.toLp 2 (x i)‖ :=
          ContinuousLinearMap.le_opNorm (e : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (WithLp.toLp 2 (x i))
      _ = ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] X)‖ * r := by rw [hnorm2]
      _ ≤ R * r := by
          refine mul_le_mul_of_nonneg_right ?_ hrpos.le
          dsimp [R]
          linarith
      _ = 1 := mul_inv_cancel₀ hRpos.ne'
  let c : ℝ := r ^ 2 / (n : ℝ)
  have hcpos : 0 < c := by positivity
  have hsum_mat : c • (1 : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i : Fin n, (n : ℝ)⁻¹ • Matrix.vecMulVec (x i) (x i) := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, x, Pi.single_apply]
    by_cases hab : a = b
    · subst hab
      have hterm : ∀ i : Fin n,
          (n : ℝ)⁻¹ * ((if a = i then r else 0) * (if a = i then r else 0)) =
            if i = a then (n : ℝ)⁻¹ * r ^ 2 else 0 := fun i ↦ by
        by_cases hia : i = a
        · subst hia; simp [sq]
        · have hai : a ≠ i := Ne.symm hia
          simp [hia, hai]
      simp_rw [hterm]
      simp [c, div_eq_inv_mul]
    · have hterm : ∀ i : Fin n,
          (n : ℝ)⁻¹ * ((if a = i then r else 0) * (if b = i then r else 0)) = 0 := fun i ↦ by
        by_cases hai : a = i
        · subst hai
          have hba : b ≠ a := Ne.symm hab
          simp [hba]
        · simp [hai]
      simp_rw [hterm]
      simp [hab]
  have hsum_w : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hnpos.ne']
  refine ⟨c, hcpos, ?_, ?_⟩
  · rw [mem_lambdaSet_iff]
    exact ⟨fun _ ↦ (n : ℝ)⁻¹, x, fun _ ↦ by positivity, hx, hsum_w.le, hsum_mat⟩
  · rw [mem_convexHull_sigmaSet_iff]
    exact ⟨n, fun _ ↦ (n : ℝ)⁻¹, x, fun _ ↦ by positivity, hsum_w, hx, hsum_mat⟩

end CompactnessAndConvexHull

section KappaBasic

/-- Every positive definite matrix in `feasibleSet e t` bounds `kappaParam e t` from above. -/
theorem kappaParam_le (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) {t : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hmem : A ∈ feasibleSet e t) :
    kappaParam e t ≤ invSqrtOpNorm e hA := by
  rw [kappaParam_def]
  refine csInf_le ⟨0, ?_⟩ ⟨A, hA, hmem, rfl⟩
  rintro r ⟨_, hB, _, rfl⟩
  exact invSqrtOpNorm_nonneg e hB

/-- For $n > 0$ and $t \ge 0$, the feasible set contains a positive definite matrix. -/
theorem exists_posDef_mem_feasibleSet (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧ A ∈ feasibleSet e t := by
  obtain ⟨c, hc, hL, hC⟩ := exists_pos_smul_one_mem_lambdaSet_and_convexHull hn e
  refine ⟨(c + t * c) • (1 : Matrix (Fin n) (Fin n) ℝ), ?_, ?_⟩
  · exact Matrix.PosDef.one.smul (by positivity)
  · rw [mem_feasibleSet_iff]
    refine ⟨c • (1 : Matrix (Fin n) (Fin n) ℝ), hL, c • (1 : Matrix (Fin n) (Fin n) ℝ), hC, ?_⟩
    rw [smul_smul, ← add_smul]

/-- The base identity from Section 1 (line 331):
$\gamma_{\mathbf{X}} \sqrt{n} = \kappa_{\mathbf{X}}(0)$. -/
theorem ogParam_mul_sqrt_eq_kappaParam_zero (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    ogParam e * Real.sqrt (n : ℝ) = kappaParam e 0 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  obtain ⟨c₀, hc₀, _, hC₀⟩ := exists_pos_smul_one_mem_lambdaSet_and_convexHull hn e
  refine le_antisymm ?_ ?_
  · rw [kappaParam_def]
    obtain ⟨A₀, hA₀, hA₀_mem⟩ := exists_posDef_mem_feasibleSet hn e le_rfl
    refine le_csInf ⟨_, A₀, hA₀, hA₀_mem, rfl⟩ ?_
    rintro _ ⟨A, hA, hmem, rfl⟩
    obtain ⟨B, hB, C, _, hAB⟩ := (mem_feasibleSet_iff e 0 A).1 hmem
    simp only [zero_smul, add_zero] at hAB
    subst hAB
    obtain ⟨s, x, hs, hx, hsum, hAeq⟩ := (mem_lambdaSet_iff e A).1 hB
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ Real.sqrt (s i) * x i a
    have hSS : S * Sᵀ = A := by
      rw [hAeq]
      ext a b
      simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (s i) * Real.sqrt (s i) = s i := Real.mul_self_sqrt (hs i)
      calc Real.sqrt (s i) * x i a * (Real.sqrt (s i) * x i b)
          = (Real.sqrt (s i) * Real.sqrt (s i)) * (x i a * x i b) := by ring
        _ = s i * (x i a * x i b) := by rw [hsq]
    have hSdet : S.det ≠ 0 := by
      intro h0
      have hdetA : A.det = 0 := by
        rw [← hSS, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
      exact hA.det_pos.ne' hdetA
    let Sgl : Matrix.GeneralLinearGroup (Fin n) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero S hSdet
    have hSgl_coe : (Sgl : Matrix (Fin n) (Fin n) ℝ) = S := rfl
    have hS_norm_sum : ∑ i : Fin n,
        ‖e (WithLp.toLp 2 ((Sgl : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2 ≤ 1 := by
      calc ∑ i : Fin n, ‖e (WithLp.toLp 2 ((Sgl : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2
          = ∑ i : Fin n, s i * ‖e (WithLp.toLp 2 (x i))‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hcol : WithLp.toLp 2 ((Sgl : Matrix (Fin n) (Fin n) ℝ).col i) =
                  Real.sqrt (s i) • WithLp.toLp 2 (x i) := by
                ext a
                simp [hSgl_coe, S, Matrix.col_apply]
              rw [hcol, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
                mul_pow, Real.sq_sqrt (hs i)]
        _ ≤ ∑ i : Fin n, s i * 1 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (hs i)
              have hxi : ‖e (WithLp.toLp 2 (x i))‖ ≤ 1 := (mem_coordUnitBall_iff e (x i)).1 (hx i)
              nlinarith [norm_nonneg (e (WithLp.toLp 2 (x i)))]
        _ = ∑ i : Fin n, s i := by simp
        _ ≤ 1 := hsum
    have hS_op : opNormToL2 e ((Sgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) = invSqrtOpNorm e hA := by
      have hPD := posDef_mul_transpose_of_gl Sgl
      rw [opNormToL2_inv_eq_invSqrtOpNorm e Sgl hPD]
      congr 1
    calc ogParam e * Real.sqrt (n : ℝ)
        ≤ Real.sqrt (∑ i : Fin n,
              ‖e (WithLp.toLp 2 ((Sgl : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) *
            opNormToL2 e ((Sgl⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) := ogParam_mul_sqrt_le hn e Sgl
      _ ≤ Real.sqrt 1 * invSqrtOpNorm e hA := by
            rw [hS_op]
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hS_norm_sum)
              (invSqrtOpNorm_nonneg e hA)
      _ = invSqrtOpNorm e hA := by rw [Real.sqrt_one, one_mul]
  · rw [ogParam_def, Real.iInf_mul_of_nonneg (Real.sqrt_nonneg _)]
    refine le_ciInf fun T ↦ ?_
    let ssum : ℝ := ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2
    have hssum_pos : 0 < ssum := by
      let i0 : Fin n := ⟨0, hn⟩
      have hne : e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i0)) ≠ 0 := by
        intro h0
        have h1 : WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i0) = 0 :=
          e.injective (h0.trans (map_zero e).symm)
        have h2 : (T : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i0 (1 : ℝ) = 0 := by
          ext j
          have h3 := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w j) h1
          simpa [Matrix.mulVec_single, Matrix.col_apply] using h3
        have h3 := congr_arg (fun w ↦
          ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) h2
        have hTA : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            (T : Matrix (Fin n) (Fin n) ℝ) = 1 := by
          change ((T⁻¹ * T : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
          simp
        rw [Matrix.mulVec_mulVec, hTA, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
        have h4 := congr_fun h3 i0
        simp at h4
      have hpos_i0 : 0 < ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i0))‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.2 hne)
      have hle_sum : ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i0))‖ ^ 2 ≤ ssum :=
        Finset.single_le_sum
          (f := fun j : Fin n ↦ ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col j))‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i0)
      exact lt_of_lt_of_le hpos_i0 hle_sum
    let r : ℝ := Real.sqrt ssum
    have hrpos : 0 < r := Real.sqrt_pos.2 hssum_pos
    let u : ℝˣ := Units.mk0 r⁻¹ (inv_ne_zero hrpos.ne')
    let T' : Matrix.GeneralLinearGroup (Fin n) ℝ :=
      Matrix.GeneralLinearGroup.scalar (Fin n) u * T
    have hT'_coe : (T' : Matrix (Fin n) (Fin n) ℝ) = r⁻¹ • (T : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [T', u, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Matrix.diagonal_apply]
    have hT'_inv : ((T'⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        r • ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      have hmul : (r⁻¹ • (T : Matrix (Fin n) (Fin n) ℝ)) *
          (r • ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
        change ((T * T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
        simp
      have hT'mul : (T' : Matrix (Fin n) (Fin n) ℝ) *
          ((T'⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        change ((T' * T'⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
        simp
      rw [hT'_coe] at hT'mul
      exact (Matrix.inv_eq_right_inv hT'mul).symm.trans (Matrix.inv_eq_right_inv hmul)
    let A : Matrix (Fin n) (Fin n) ℝ :=
      (T' : Matrix (Fin n) (Fin n) ℝ) * (T' : Matrix (Fin n) (Fin n) ℝ)ᵀ
    have hA_pd : A.PosDef := posDef_mul_transpose_of_gl T'
    have hA_lam : A ∈ lambdaSet e := by
      rw [mem_lambdaSet_iff]
      let s : Fin n → ℝ := fun i ↦ ‖e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2
      let x : Fin n → Fin n → ℝ := fun i ↦
        if (T' : Matrix (Fin n) (Fin n) ℝ).col i = 0 then 0
        else ‖e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i))‖⁻¹ •
          (T' : Matrix (Fin n) (Fin n) ℝ).col i
      have hcol_norm : ∀ i : Fin n,
          s i = r⁻¹ ^ 2 * ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2 := by
        intro i
        have hc : WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i) =
            r⁻¹ • WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i) := by
          ext j; simp [hT'_coe, Matrix.col_apply]
        dsimp [s]
        rw [hc, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrpos), mul_pow]
      have hsum_s : ∑ i : Fin n, s i ≤ 1 := by
        simp_rw [hcol_norm, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ssum := Real.sq_sqrt hssum_pos.le
        rw [inv_pow, hr2, inv_mul_cancel₀ hssum_pos.ne']
      refine ⟨s, x, fun i ↦ sq_nonneg _, fun i ↦ ?_, hsum_s, ?_⟩
      · dsimp [x]
        split_ifs with h0
        · exact zero_mem_coordUnitBall e
        · have hne : e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i)) ≠ 0 := by
            intro he0
            exact h0 (congr_arg WithLp.ofLp (e.injective (he0.trans (map_zero e).symm)))
          have hpos : 0 < ‖e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i))‖ :=
            norm_pos_iff.2 hne
          rw [mem_coordUnitBall_iff]
          have hsmul : WithLp.toLp 2
              (‖e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i))‖⁻¹ •
                (T' : Matrix (Fin n) (Fin n) ℝ).col i) =
              ‖e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i))‖⁻¹ •
                WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i) := rfl
          rw [hsmul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
            inv_mul_cancel₀ hpos.ne']
      · dsimp [A]
        rw [mul_transpose_eq_sum_vecMulVec_col]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext a b
        dsimp [s, x]
        split_ifs with h0
        · simp [h0, Matrix.vecMulVec_apply]
        · have hne : e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i)) ≠ 0 := by
            intro he0
            exact h0 (congr_arg WithLp.ofLp (e.injective (he0.trans (map_zero e).symm)))
          have hpos : 0 < ‖e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i))‖ :=
            norm_pos_iff.2 hne
          simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hpos.ne']
    have hA_mem : A ∈ feasibleSet e 0 := by
      rw [mem_feasibleSet_iff]
      exact ⟨A, hA_lam, c₀ • (1 : Matrix (Fin n) (Fin n) ℝ), hC₀, by simp⟩
    have hop_eq : invSqrtOpNorm e hA_pd =
        r * opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) := by
      rw [← opNormToL2_inv_eq_invSqrtOpNorm e T' hA_pd, hT'_inv, opNormToL2_def, map_smul,
        ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos,
        ← opNormToL2_def]
    calc kappaParam e 0 ≤ invSqrtOpNorm e hA_pd := kappaParam_le e hA_pd hA_mem
      _ = r * opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) := hop_eq
      _ = Real.sqrt ((1 / (n : ℝ)) * ssum) *
            opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by positivity)]
          have h1 : Real.sqrt (1 / (n : ℝ)) * Real.sqrt (n : ℝ) = 1 := by
            rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel hnpos.ne', Real.sqrt_one]
          calc r * opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
                  Matrix (Fin n) (Fin n) ℝ)
              = (Real.sqrt (1 / (n : ℝ)) * Real.sqrt (n : ℝ)) *
                  r * opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
                    Matrix (Fin n) (Fin n) ℝ) := by rw [h1, one_mul]
            _ = _ := by dsimp [r]; ring

end KappaBasic

end Papers.arxiv_2608_21112
