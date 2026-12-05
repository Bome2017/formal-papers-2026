module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht and Mathieu Laurière,
   "Inverse Problems for Costs and Controls in LQG MFGs via Mean Field Trajectories",
   arXiv:2606.09302 (v2), https://arxiv.org/abs/2606.09302. Original paper copyright (c) 2026
   Grégoire Lambrecht and Mathieu Laurière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2606_09302.Invariance
public import Papers.arxiv_2606_09302.Kronecker
public import Papers.arxiv_2606_09302.SDP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Normed

/-!
# Local and Global Identifiability of Controls and Constructive Cost Recovery

Formalizes Section 4.2 and Section 4.3 (Definitions 8–9, Lemmas 3–5, Theorem 5, Theorem 6,
Corollary 1, and Remarks 3–5) of Grégoire Lambrecht and Mathieu Laurière, *Inverse Problems for
Costs and Controls in LQG MFGs via Mean Field Trajectories* (`arXiv:2606.09302v2`, `body.tex`).

## Main declarations

* `Papers.arxiv_2606_09302.obsCovMatrix`, `hatGamma1`, `two_le_card_of_nonempty_hatGamma1`,
  `one_le_card_of_nonempty_hatGamma1`: covariance excitation class `Γ̂₁(ℐ)` and minimum trajectory
  count `k ≥ min(2, n)` (Definition 8 and Remark 3).
* `Papers.arxiv_2606_09302.recoverTildeP`, `recoverTildeP_eqOn`, `tildeP_identifiable`,
  `recoverTildeR`, `locallyIdentifiableControl_of_mem_hatGamma1`: identification of `P̃ = R⁻¹ Bᵀ P`
  via normal equations and local identifiability of the optimal control over `Γ̂₁(ℐ)` (Lemma 3 and
  Theorem 5).
* `Papers.arxiv_2606_09302.tildePDerivAlg`, `hatGamma2`,
  `mem_hatGamma2_of_isUnit_tildePDerivAlg`, `conjDrift_tildeQ_tildeQT_identifiable`,
  `tildeQBar_tildeQTBar_identifiable`: time-derivative excitation class `Γ̂₂` and identification of
  `(𝒜, Q̃, Q̃_T, Q̃̄, Q̃̄_T)` over `Γ̂₁(ℐ) ∩ Γ̂₂` (Definition 9, Remarks 4–5, and Lemmas 4–5).
* `Papers.arxiv_2606_09302.sdp_consistent_cost_recovery`,
  `globallyIdentifiableControl_of_mem_hatGamma1_inter_hatGamma2`: constructive SDP recovery of
  consistent admissible cost parameters and global identifiability of the optimal control for
  arbitrary initializations (Theorem 6 and Corollary 1).

## Source correspondence

Corresponds to `arXiv:2606.09302v2` (`body.tex`):
* Section 4.2, Definition 8 (`\label{definition:hatGamma1}`):
  `obsCovMatrix`, `hatGamma1`.
* Section 4.2, Lemma 3 (`\label{lemma:tildeP_identifiable}`): `recoverTildeP`,
  `recoverTildeP_eqOn`, `tildeP_identifiable`.
* Section 4.2, Remark 3: `two_le_card_of_nonempty_hatGamma1`,
  `one_le_card_of_nonempty_hatGamma1`.
* Section 4.2, Theorem 5 (`\label{theorem:locally-identifiable}`): `recoverTildeR`,
  `locallyIdentifiableControl_of_mem_hatGamma1`.
* Section 4.3, Definition 9 (`\label{definition:hatGamma2}`) & Remark 4: `tildePDerivAlg`,
  `hatGamma2`, `mem_hatGamma2_of_isUnit_tildePDerivAlg`.
* Section 4.3, Lemma 4 (`\label{lemma:(A,B,Sigma)_to_cA}`) & Remark 5:
  `conjDrift_tildeQ_tildeQT_identifiable`.
* Section 4.3, Lemma 5 (`\label{lemma:tildebarQQ_T_indetifiable}`):
  `tildeQBar_tildeQTBar_identifiable`.
* Section 4.3, Theorem 6 (`\label{theorem:sdp}`) & Corollary 1:
  `sdp_consistent_cost_recovery`,
  `globallyIdentifiableControl_of_mem_hatGamma1_inter_hatGamma2`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2606_09302

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Kronecker Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma limUnder_Ioo_eq_of_eqOn_of_continuousOn {E : Type*} [TopologicalSpace E] [T2Space E]
    [Nonempty E] {T : ℝ} (hT : 0 < T) {f g : ℝ → E} (heq : EqOn f g (Ioo 0 T))
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    limUnder (𝓝[Ioo 0 T] t) f = g t := by
  have hcl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
  have : (𝓝[Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto f (𝓝[Ioo 0 T] t) (𝓝 (g t)) :=
    ((hg t ht).mono Ioo_subset_Icc_self).congr'
      (eventuallyEq_nhdsWithin_of_eqOn heq.symm)
  exact htend.limUnder_eq

private lemma deriv_eq_of_hasDerivWithinAt_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hf : HasDerivWithinAt f f' (Icc 0 T) t) : deriv f t = f' :=
  (hf.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv

private lemma deriv_eqOn_Ioo_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f g : ℝ → E} (heq : EqOn f g (Ioo 0 T)) : EqOn (deriv f) (deriv g) (Ioo 0 T) :=
  fun _ hs ↦ Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) heq)

private lemma isUnit_of_linearIndependent_cols {n : ℕ} {x : Fin n → (Fin n → ℝ)}
    (hx : LinearIndependent ℝ x) :
    IsUnit (Matrix.of fun r i : Fin n ↦ x i r) := by
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r i ↦ x i r
  refine mulVec_injective_iff_isUnit.mp fun v w hvw ↦ ?_
  rw [← sub_eq_zero]
  have hv0 : X *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hsum : ∑ i : Fin n, (v - w) i • x i = 0 := by
    ext r
    have hr := congr_fun hv0 r
    simpa [X, mulVec, dotProduct, mul_comm] using hr
  have hzero := (Fintype.linearIndependent_iff.mp hx) (v - w) hsum
  exact funext hzero

/-! ### 1. Covariance excitation class `Γ̂₁(ℐ)` and local control identifiability -/

/-- Stacked Lyapunov-Kronecker matrix `κ_t` formed from the `k` observed covariance trajectories
`(obsOperator T γ I i).2 t` (Definition 8). -/
def obsCovMatrix {n k : ℕ} (T : ℝ) (γ : LQGCoefficients n)
    (I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin k × (Fin n × Fin n)) (Fin n × Fin n) ℝ :=
  stackedLyapunovKron fun i ↦ (obsOperator T γ I i).2 t

/-- Excitation parameter set `Γ̂₁(ℐ) ⊆ Γ` where `κ_t` has full column rank `n²` for all
`t ∈ [0, T]` (Definition 8). -/
def hatGamma1 {n k : ℕ} (T : ℝ) (I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    Set (LQGCoefficients n) :=
  {γ | γ ∈ admissibleParamSet n ∧ ∀ t ∈ Icc 0 T, (obsCovMatrix T γ I t).rank = n ^ 2}

/-- Definitional expansion of `hatGamma1`. -/
theorem hatGamma1_def {n k : ℕ} (T : ℝ) (I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    hatGamma1 T I =
      {γ | γ ∈ admissibleParamSet n ∧ ∀ t ∈ Icc 0 T, (obsCovMatrix T γ I t).rank = n ^ 2} := rfl

@[simp, grind =]
theorem mem_hatGamma1_iff {n k : ℕ} {T : ℝ}
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} {γ : LQGCoefficients n} :
    γ ∈ hatGamma1 T I ↔
      γ ∈ admissibleParamSet n ∧ ∀ t ∈ Icc 0 T, (obsCovMatrix T γ I t).rank = n ^ 2 := Iff.rfl

/-- **Remark 3 (dimension `n > 1`)**: if `1 < n` and every initial covariance `(I i).2` is
symmetric, then `hatGamma1 T I` can be nonempty only when `2 ≤ k`. -/
theorem two_le_card_of_nonempty_hatGamma1 {n k : ℕ} (hn : 1 < n) {T : ℝ} (hT : 0 ≤ T)
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hI_symm : ∀ i : Fin k, (I i).2.IsSymm)
    (hne : (hatGamma1 T I).Nonempty) : 2 ≤ k := by
  obtain ⟨γ, hγ, hrank⟩ := hne
  by_contra hlt
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · have h0 := hrank 0 ⟨le_rfl, hT⟩
    have hzero : (obsCovMatrix T γ I 0).rank = 0 := by
      have hM : obsCovMatrix T γ I 0 = 0 := by ext ⟨i, _⟩ _; exact Fin.elim0 i
      rw [hM, Matrix.rank_zero]
    rw [hzero] at h0
    nlinarith
  · have h0 := hrank 0 ⟨le_rfl, hT⟩
    have hsymm0 : (sigmaTraj T γ (I 0).2 0).IsSymm := by
      rw [(isSigmaLyapunovSol_sigmaTraj hT hγ (I 0).2).2]; exact hI_symm 0
    have hlt_sq := rank_stackedLyapunovKron_fin_one_lt_sq hn
      (S := fun i : Fin 1 ↦ (obsOperator T γ I i).2 0) hsymm0
    change (obsCovMatrix T γ I 0).rank < n ^ 2 at hlt_sq
    omega

/-- **Remark 3 (dimension `n = 1`)**: for `n = 1`, `hatGamma1 T I` can be nonempty only when
`1 ≤ k`. -/
theorem one_le_card_of_nonempty_hatGamma1 {k : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {I : Fin k → (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ}
    (hne : (hatGamma1 T I).Nonempty) : 1 ≤ k := by
  obtain ⟨γ, _, hrank⟩ := hne
  by_contra hlt
  obtain rfl : k = 0 := by omega
  have h0 := hrank 0 ⟨le_rfl, hT⟩
  have hM : obsCovMatrix T γ I 0 = 0 := by ext ⟨i, _⟩ _; exact Fin.elim0 i
  rw [hM, Matrix.rank_zero] at h0
  norm_num at h0

/-- Normal-equation reconstruction of `P̃(t) = R⁻¹ Bᵀ P(t)` from `γ₁` and observed trajectories
`y` along `𝓝[Ioo 0 T] t`. -/
def recoverTildeP {n k : ℕ} (T : ℝ) (γ₁ : LQGDynamics n)
    (y : Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  limUnder (𝓝[Ioo 0 T] t) fun s ↦
    let κ := stackedLyapunovKron fun i ↦ (y i).2 s
    let rhs : Fin k × (Fin n × Fin n) → ℝ := fun p ↦
      (-(deriv (y p.1).2 s) + γ₁.A * (y p.1).2 s + (y p.1).2 s * γ₁.Aᵀ +
        (2 : ℝ) • γ₁.noiseDiff).vec p.2
    γ₁.B⁻¹ * ((vecLinearEquiv ℝ (Fin n) (Fin n)).symm ((κᵀ * κ)⁻¹ *ᵥ (κᵀ *ᵥ rhs)))

/-- Exact pointwise recovery of `γ.tildeOp * riccatiP T γ t` on `[0, T]` over `hatGamma1 T I`. -/
theorem recoverTildeP_eqOn {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) {γ : LQGCoefficients n}
    (hγ : γ ∈ hatGamma1 T I) :
    EqOn (recoverTildeP T γ.dyn (obsOperator T γ I))
      (fun t ↦ γ.tildeOp * riccatiP T γ t) (Icc 0 T) := by
  intro t ht
  refine limUnder_Ioo_eq_of_eqOn_of_continuousOn hT ?_
    (continuousOn_const.mul (contDiffOn_riccatiP hT.le hγ.1).continuousOn) ht
  intro s hs
  have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have hB_det : IsUnit γ.dyn.B.det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B hγ.1.1)
  have hP_symm : (riccatiP T γ s).IsSymm :=
    isHermitian_iff_isSymm.mp (posSemidef_riccatiP hT.le hγ.1 hs_cc).isHermitian
  have hRinv_symm : γ.cost.R⁻¹ᵀ = γ.cost.R⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isHermitian_iff_isSymm.mp hγ.1.2.1.isHermitian).eq]
  have hSig_symm : ∀ i : Fin k, ((obsOperator T γ I i).2 s).IsSymm := fun i ↦ by
    have hsol := isSigmaLyapunovSol_sigmaTraj hT.le hγ.1 (I i).2
    exact isSymm_of_lyapunov_ode (contDiffOn_closedLoopDrift hT.le hγ.1).continuousOn
      (fun _ _ ↦ isHermitian_iff_isSymm.mp γ.dyn.posSemidef_two_smul_noiseDiff.isHermitian)
      (hI_symm i) hsol.2 hsol.1 s hs_cc
  let H : Matrix (Fin n) (Fin n) ℝ := γ.dyn.B * (γ.tildeOp * riccatiP T γ s)
  have hH_eq : H = γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * riccatiP T γ s := by
    simp only [H, LQGCoefficients.tildeOp_def, Matrix.mul_assoc]
  have hH_tr : Hᵀ = riccatiP T γ s * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ := by
    rw [hH_eq]
    simp only [transpose_mul, transpose_transpose, hP_symm.eq, hRinv_symm, Matrix.mul_assoc]
  have hlin : stackedLyapunovKron (fun i ↦ (obsOperator T γ I i).2 s) *ᵥ H.vec =
      fun p : Fin k × (Fin n × Fin n) ↦
        (-(deriv (obsOperator T γ I p.1).2 s) + γ.dyn.A * (obsOperator T γ I p.1).2 s +
          (obsOperator T γ I p.1).2 s * γ.dyn.Aᵀ + (2 : ℝ) • γ.dyn.noiseDiff).vec p.2 := by
    rw [stackedLyapunovKron_mulVec_vec hSig_symm H]
    ext ⟨i, q⟩
    have hderiv := deriv_eq_of_hasDerivWithinAt_Ioo hs
      ((isSigmaLyapunovSol_sigmaTraj hT.le hγ.1 (I i).2).1 s hs_cc)
    have hmat : H * (obsOperator T γ I i).2 s + (obsOperator T γ I i).2 s * Hᵀ =
        -(deriv (obsOperator T γ I i).2 s) + γ.dyn.A * (obsOperator T γ I i).2 s +
          (obsOperator T γ I i).2 s * γ.dyn.Aᵀ + (2 : ℝ) • γ.dyn.noiseDiff := by
      change H * sigmaTraj T γ (I i).2 s + sigmaTraj T γ (I i).2 s * Hᵀ =
        -(deriv (sigmaTraj T γ (I i).2) s) + γ.dyn.A * sigmaTraj T γ (I i).2 s +
          sigmaTraj T γ (I i).2 s * γ.dyn.Aᵀ + (2 : ℝ) • γ.dyn.noiseDiff
      rw [hderiv, hH_tr, hH_eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, transpose_sub,
        transpose_mul, transpose_transpose, hP_symm.eq, hRinv_symm, Matrix.mul_assoc]
      abel
    exact congr_fun (congr_arg Matrix.vec hmat) q
  have hrank : (stackedLyapunovKron fun i ↦ (obsOperator T γ I i).2 s).rank =
      Fintype.card (Fin n × Fin n) := by
    have h0 := hγ.2 s hs_cc
    change (stackedLyapunovKron fun i ↦ (obsOperator T γ I i).2 s).rank = n ^ 2 at h0
    simpa [sq] using h0
  have hls := inv_transpose_mul_self_mulVec_transpose_mulVec hrank H.vec
  rw [hlin] at hls
  have hstep : γ.dyn.B⁻¹ * (vecLinearEquiv ℝ (Fin n) (Fin n)).symm
      (((stackedLyapunovKron fun i ↦ (obsOperator T γ I i).2 s)ᵀ *
        stackedLyapunovKron fun i ↦ (obsOperator T γ I i).2 s)⁻¹ *ᵥ
      ((stackedLyapunovKron fun i ↦ (obsOperator T γ I i).2 s)ᵀ *ᵥ
        fun p : Fin k × (Fin n × Fin n) ↦
          (-(deriv (obsOperator T γ I p.1).2 s) + γ.dyn.A * (obsOperator T γ I p.1).2 s +
            (obsOperator T γ I p.1).2 s * γ.dyn.Aᵀ + (2 : ℝ) • γ.dyn.noiseDiff).vec p.2)) =
      γ.dyn.B⁻¹ * (vecLinearEquiv ℝ (Fin n) (Fin n)).symm H.vec := by
    rw [hls]
  refine hstep.trans ?_
  rw [vecLinearEquiv_symm_vec]
  calc
    γ.dyn.B⁻¹ * H = (γ.dyn.B⁻¹ * γ.dyn.B) * (γ.tildeOp * riccatiP T γ s) := by
          simp only [H, Matrix.mul_assoc]
    _ = γ.tildeOp * riccatiP T γ s := by rw [Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mul]

/-- **Lemma 3** (`\label{lemma:tildeP_identifiable}`): for `0 < T` and `min 2 n ≤ k`, the
transformed Riccati trajectory `t ↦ R⁻¹ Bᵀ P(t)` on `[0, T]` is identifiable from `(A, B, σ)` and
`ψ(ℐ)` over `Γ̂₁(ℐ)`. -/
theorem tildeP_identifiable {n k : ℕ} {T : ℝ} (hT : 0 < T) (_hmin : min 2 n ≤ k)
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) :
    IdentifiableQuantity T (hatGamma1 T I) I
      (fun γ t ↦ if t ∈ Icc 0 T then γ.tildeOp * riccatiP T γ t else 0) :=
  ⟨fun γ₁ y t ↦ if t ∈ Icc 0 T then recoverTildeP T γ₁ y t else 0, fun γ hγ ↦ by
    ext t
    by_cases ht : t ∈ Icc 0 T
    · simp only [ht, ↓reduceIte, recoverTildeP_eqOn hT hI_symm hγ ht]
    · simp [ht]⟩

/-- Algebraic reconstruction of `r̃^i(t) = R⁻¹ Bᵀ r^i(t)` for the `i`-th observed trajectory. -/
def recoverTildeR {n k : ℕ} (T : ℝ) (γ₁ : LQGDynamics n)
    (y : Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ))
    (i : Fin k) (t : ℝ) : Fin n → ℝ :=
  limUnder (𝓝[Ioo 0 T] t) fun s ↦
    γ₁.B⁻¹ *ᵥ ((γ₁.A - γ₁.B * recoverTildeP T γ₁ y s) *ᵥ (y i).1 s - deriv (y i).1 s)

/-- Exact pointwise recovery of `γ.tildeOp *ᵥ costateTraj T γ (I i).1 t` on `[0, T]` over
`hatGamma1 T I`. -/
theorem recoverTildeR_eqOn {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) {γ : LQGCoefficients n}
    (hγ : γ ∈ hatGamma1 T I) (i : Fin k) :
    EqOn (recoverTildeR T γ.dyn (obsOperator T γ I) i)
      (fun t ↦ γ.tildeOp *ᵥ costateTraj T γ (I i).1 t) (Icc 0 T) := by
  intro t ht
  have hB_det : IsUnit γ.dyn.B.det := (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B hγ.1.1)
  have hcont : ContinuousOn (fun s ↦ γ.tildeOp *ᵥ costateTraj T γ (I i).1 s) (Icc 0 T) :=
    continuousOn_mulVec continuousOn_const (contDiffOn_costateTraj hT.le hγ.1 (I i).1).continuousOn
  refine limUnder_Ioo_eq_of_eqOn_of_continuousOn hT ?_ hcont ht
  intro s hs
  have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have hderiv := deriv_eq_of_hasDerivWithinAt_Ioo hs
    ((isMeanCostateBVPSol_meanTraj_costateTraj hT.le hγ.1 (I i).1).1 s hs_cc)
  have htP := recoverTildeP_eqOn hT hI_symm hγ hs_cc
  dsimp only
  rw [htP]
  change γ.dyn.B⁻¹ *ᵥ ((γ.dyn.A - γ.dyn.B * (γ.tildeOp * riccatiP T γ s)) *ᵥ
    meanTraj T γ (I i).1 s - deriv (meanTraj T γ (I i).1) s) = _
  rw [hderiv]
  have hsub : (γ.dyn.A - γ.dyn.B * (γ.tildeOp * riccatiP T γ s)) *ᵥ meanTraj T γ (I i).1 s -
      ((γ.dyn.A - γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ * riccatiP T γ s) *ᵥ meanTraj T γ (I i).1 s -
        (γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) *ᵥ costateTraj T γ (I i).1 s) =
      γ.dyn.B *ᵥ (γ.tildeOp *ᵥ costateTraj T γ (I i).1 s) := by
    simp only [LQGCoefficients.tildeOp_def, mulVec_mulVec, Matrix.mul_assoc]
    abel
  rw [hsub, mulVec_mulVec, nonsing_inv_mul _ hB_det, one_mulVec]

/-- **Theorem 5** (`\label{theorem:locally-identifiable}`): for `0 < T` and `min 2 n ≤ k`, the
optimal control is locally identifiable over `Γ̂₁(ℐ)` with respect to `(A, B, σ)` and `ψ(ℐ)`. -/
theorem locallyIdentifiableControl_of_mem_hatGamma1 {n k : ℕ} {T : ℝ} (hT : 0 < T)
    (_hmin : min 2 n ≤ k) {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) :
    LocallyIdentifiableControl T (hatGamma1 T I) I := by
  classical
  refine ⟨fun γ₁ y ic ↦
    (if h : ∃ i : Fin k, I i = ic then recoverTildeR T γ₁ y (Classical.choose h) else 0,
     recoverTildeP T γ₁ y), fun γ hγ i ↦ ?_⟩
  have hex : ∃ j : Fin k, I j = I i := ⟨i, rfl⟩
  let j := Classical.choose hex
  have hj : (I j).1 = (I i).1 := congr_arg Prod.fst (Classical.choose_spec hex)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ (recoverTildeP_eqOn hT hI_symm hγ ht).symm⟩
  rw [controlMap_def]
  simp only [hex, ↓reduceDIte]
  rw [← hj]
  exact (recoverTildeR_eqOn hT hI_symm hγ j ht).symm

/-! ### 2. Curvature excitation class `Γ̂₂` and identification of `(𝒜, Q̃, Q̃_T, Q̃̄, Q̃̄_T)` -/

/-- Algebraic time derivative `P̃'(t)` along the transformed Riccati equation (Section 4.1). -/
def tildePDerivAlg {n : ℕ} (T : ℝ) (γ : LQGCoefficients n) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(γ.tildeOp * riccatiP T γ t * γ.dyn.A + γ.conjDrift * (γ.tildeOp * riccatiP T γ t) -
    (γ.tildeOp * riccatiP T γ t) * γ.dyn.B * (γ.tildeOp * riccatiP T γ t) + γ.tildeQ)

/-- Definitional equation for `tildePDerivAlg`. -/
theorem tildePDerivAlg_def {n : ℕ} (T : ℝ) (γ : LQGCoefficients n) (t : ℝ) :
    tildePDerivAlg T γ t =
      -(γ.tildeOp * riccatiP T γ t * γ.dyn.A + γ.conjDrift * (γ.tildeOp * riccatiP T γ t) -
        (γ.tildeOp * riccatiP T γ t) * γ.dyn.B * (γ.tildeOp * riccatiP T γ t) + γ.tildeQ) := rfl

/-- Algebraic second time derivative `P̃''(t)` along the differentiated transformed Riccati
equation. -/
def tildePSecondDerivAlg {n : ℕ} (T : ℝ) (γ : LQGCoefficients n) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(tildePDerivAlg T γ t * γ.dyn.A + γ.conjDrift * tildePDerivAlg T γ t -
    tildePDerivAlg T γ t * γ.dyn.B * (γ.tildeOp * riccatiP T γ t) -
    (γ.tildeOp * riccatiP T γ t) * γ.dyn.B * tildePDerivAlg T γ t)

/-- Excitation set `Γ̂₂ ⊆ Γ` of parameters for which there exists a finite subdivision
`0 ≤ t₀ < t₁ < ... < t_{m-1} ≤ T` where `(P̃'(t₀)ᵀ | ... | P̃'(t_{m-1})ᵀ)` has rank `n`
(Definition 9). -/
def hatGamma2 {n : ℕ} (T : ℝ) : Set (LQGCoefficients n) :=
  {γ | γ ∈ admissibleParamSet n ∧
    ∃ (m : ℕ) (ts : Fin m → ℝ), StrictMono ts ∧ (∀ j, ts j ∈ Icc 0 T) ∧
      (stackedTranspose fun j ↦ tildePDerivAlg T γ (ts j)).rank = n}

/-- Definitional expansion of `hatGamma2`. -/
theorem hatGamma2_def {n : ℕ} (T : ℝ) :
    hatGamma2 T = {γ | γ ∈ admissibleParamSet n ∧
      ∃ (m : ℕ) (ts : Fin m → ℝ), StrictMono ts ∧ (∀ j, ts j ∈ Icc 0 T) ∧
        (stackedTranspose fun j ↦ tildePDerivAlg T γ (ts j)).rank = n} := rfl

@[simp, grind =]
theorem mem_hatGamma2_iff {n : ℕ} {T : ℝ} {γ : LQGCoefficients n} :
    γ ∈ hatGamma2 T ↔ γ ∈ admissibleParamSet n ∧
      ∃ (m : ℕ) (ts : Fin m → ℝ), StrictMono ts ∧ (∀ j, ts j ∈ Icc 0 T) ∧
        (stackedTranspose fun j ↦ tildePDerivAlg T γ (ts j)).rank = n := Iff.rfl

/-- **Remark 4**: if `γ ∈ admissibleParamSet n` and `tildePDerivAlg T γ t` is invertible at some
`t ∈ [0, T]`, then `γ ∈ hatGamma2 T`. -/
theorem mem_hatGamma2_of_isUnit_tildePDerivAlg {n : ℕ} {T : ℝ} {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hunit : IsUnit (tildePDerivAlg T γ t)) : γ ∈ hatGamma2 T :=
  ⟨hγ, 1, fun _ ↦ t, fun i j hij ↦ absurd hij (by omega), fun _ ↦ ht,
    rank_stackedTranspose_eq_of_isUnit (i₀ := 0) hunit⟩

/-- Recovered first time derivative `P̃'(t)` from `(γ₁, y)`. -/
def recoverDtP {n k : ℕ} (T : ℝ) (γ₁ : LQGDynamics n)
    (y : Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  limUnder (𝓝[Ioo 0 T] t) (deriv (recoverTildeP T γ₁ y))

/-- Recovered second time derivative `P̃''(t)` from `(γ₁, y)`. -/
def recoverDdtP {n k : ℕ} (T : ℝ) (γ₁ : LQGDynamics n)
    (y : Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  limUnder (𝓝[Ioo 0 T] t) (deriv (recoverDtP T γ₁ y))

private theorem recoverDtP_eqOn {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) {γ : LQGCoefficients n}
    (hγ : γ ∈ hatGamma1 T I) :
    EqOn (recoverDtP T γ.dyn (obsOperator T γ I)) (tildePDerivAlg T γ) (Icc 0 T) := by
  have htP_cont : ContinuousOn (fun s ↦ γ.tildeOp * riccatiP T γ s) (Icc 0 T) :=
    continuousOn_const.mul (contDiffOn_riccatiP hT.le hγ.1).continuousOn
  have hdtP_cont : ContinuousOn (tildePDerivAlg T γ) (Icc 0 T) :=
    ((((htP_cont.mul continuousOn_const).add (continuousOn_const.mul htP_cont)).sub
      ((htP_cont.mul continuousOn_const).mul htP_cont)).add continuousOn_const).neg
  intro t ht
  refine limUnder_Ioo_eq_of_eqOn_of_continuousOn hT ?_ hdtP_cont ht
  intro s hs
  have hd := deriv_eqOn_Ioo_of_eqOn
    (fun _ hu ↦ recoverTildeP_eqOn hT hI_symm hγ (Ioo_subset_Icc_self hu)) hs
  refine hd.trans ((deriv_eq_of_hasDerivWithinAt_Ioo hs
    (tildeRiccati_hasDerivWithinAt hT.le hγ.1 (Ioo_subset_Icc_self hs))).trans ?_)
  simp only [tildePDerivAlg, neg_mul, Matrix.mul_assoc]
  abel

private theorem recoverDdtP_eqOn {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) {γ : LQGCoefficients n}
    (hγ : γ ∈ hatGamma1 T I) :
    EqOn (recoverDdtP T γ.dyn (obsOperator T γ I)) (tildePSecondDerivAlg T γ) (Icc 0 T) := by
  have htP_cont : ContinuousOn (fun s ↦ γ.tildeOp * riccatiP T γ s) (Icc 0 T) :=
    continuousOn_const.mul (contDiffOn_riccatiP hT.le hγ.1).continuousOn
  have hdtP_cont : ContinuousOn (tildePDerivAlg T γ) (Icc 0 T) :=
    ((((htP_cont.mul continuousOn_const).add (continuousOn_const.mul htP_cont)).sub
      ((htP_cont.mul continuousOn_const).mul htP_cont)).add continuousOn_const).neg
  have hddtP_cont : ContinuousOn (tildePSecondDerivAlg T γ) (Icc 0 T) :=
    ((((hdtP_cont.mul continuousOn_const).add (continuousOn_const.mul hdtP_cont)).sub
      ((hdtP_cont.mul continuousOn_const).mul htP_cont)).sub
      ((htP_cont.mul continuousOn_const).mul hdtP_cont)).neg
  have hdtP_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (tildePDerivAlg T γ) (tildePSecondDerivAlg T γ s) (Icc 0 T) s := by
    intro s hs
    have hP : HasDerivWithinAt (fun s ↦ γ.tildeOp * riccatiP T γ s)
        (tildePDerivAlg T γ s) (Icc 0 T) s := by
      refine (tildeRiccati_hasDerivWithinAt hT.le hγ.1 hs).congr_deriv ?_
      simp only [tildePDerivAlg, neg_mul, Matrix.mul_assoc]
      abel
    have h1 := hP.mul (hasDerivWithinAt_const s (Icc 0 T) γ.dyn.A)
    have h2 := (hasDerivWithinAt_const s (Icc 0 T) γ.conjDrift).mul hP
    have h3 := (hP.mul (hasDerivWithinAt_const s (Icc 0 T) γ.dyn.B)).mul hP
    refine (((h1.add h2).sub h3).add
      (hasDerivWithinAt_const s (Icc 0 T) γ.tildeQ)).neg.congr_deriv ?_
    dsimp only [Pi.mul_apply]
    simp only [tildePSecondDerivAlg, mul_zero, zero_mul, add_zero, zero_add,
      Matrix.mul_assoc, sub_add_eq_sub_sub]
  intro t ht
  refine limUnder_Ioo_eq_of_eqOn_of_continuousOn hT ?_ hddtP_cont ht
  intro s hs
  have hd := deriv_eqOn_Ioo_of_eqOn
    (fun _ hu ↦ recoverDtP_eqOn hT hI_symm hγ (Ioo_subset_Icc_self hu)) hs
  exact hd.trans (deriv_eq_of_hasDerivWithinAt_Ioo hs (hdtP_deriv s (Ioo_subset_Icc_self hs)))

/-- Normal-equation reconstruction of `𝒜` from `(γ₁, y)` over `Γ̂₁(ℐ) ∩ Γ̂₂`. -/
def recoverConjDrift {n k : ℕ} (T : ℝ) (γ₁ : LQGDynamics n)
    (y : Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  let D := recoverDtP T γ₁ y
  let DD := recoverDdtP T γ₁ y
  let P_ex : Prop := ∃ (m : ℕ) (ts : Fin m → ℝ),
    (∀ j, ts j ∈ Icc 0 T) ∧ (stackedLeftKron fun j ↦ D (ts j)).rank = n ^ 2
  exact if h : P_ex then
    let m := Classical.choose h
    let ts := Classical.choose (Classical.choose_spec h)
    let ξ := stackedLeftKron fun j ↦ D (ts j)
    let rhs : Fin m × (Fin n × Fin n) → ℝ := fun p ↦
      (-(DD (ts p.1) + D (ts p.1) * γ₁.A - D (ts p.1) * γ₁.B * recoverTildeP T γ₁ y (ts p.1) -
        recoverTildeP T γ₁ y (ts p.1) * γ₁.B * D (ts p.1))).vec p.2
    (vecLinearEquiv ℝ (Fin n) (Fin n)).symm ((ξᵀ * ξ)⁻¹ *ᵥ (ξᵀ *ᵥ rhs))
  else 0

/-- Recovered transformed running cost `Q̃`. -/
def recoverTildeQ {n k : ℕ} (T : ℝ) (γ₁ : LQGDynamics n)
    (y : Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let tP0 := recoverTildeP T γ₁ y 0;
  let dtP0 := recoverDtP T γ₁ y 0;
  let cA := recoverConjDrift T γ₁ y;
  -(dtP0 + tP0 * γ₁.A + cA * tP0 - tP0 * γ₁.B * tP0)

/-- Recovered transformed terminal cost `Q̃_T`. -/
def recoverTildeQT {n k : ℕ} (T : ℝ) (γ₁ : LQGDynamics n)
    (y : Fin k → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  recoverTildeP T γ₁ y T

private theorem recoverConjDrift_eq {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) {γ : LQGCoefficients n}
    (hγ : γ ∈ hatGamma1 T I ∩ hatGamma2 T) :
    recoverConjDrift T γ.dyn (obsOperator T γ I) = γ.conjDrift := by
  let D := recoverDtP T γ.dyn (obsOperator T γ I)
  let DD := recoverDdtP T γ.dyn (obsOperator T γ I)
  have hD_eq : EqOn D (tildePDerivAlg T γ) (Icc 0 T) := recoverDtP_eqOn hT hI_symm hγ.1
  have hDD_eq : EqOn DD (tildePSecondDerivAlg T γ) (Icc 0 T) := recoverDdtP_eqOn hT hI_symm hγ.1
  have htP_eq : EqOn (recoverTildeP T γ.dyn (obsOperator T γ I))
      (fun t ↦ γ.tildeOp * riccatiP T γ t) (Icc 0 T) := recoverTildeP_eqOn hT hI_symm hγ.1
  obtain ⟨-, m₀, ts₀, _, hts₀_mem, hrank₀⟩ := hγ.2
  have hex : ∃ (m : ℕ) (ts : Fin m → ℝ),
      (∀ j, ts j ∈ Icc 0 T) ∧ (stackedLeftKron fun j ↦ D (ts j)).rank = n ^ 2 := by
    refine ⟨m₀, ts₀, hts₀_mem, ?_⟩
    have hfun : (fun j ↦ D (ts₀ j)) = (fun j ↦ tildePDerivAlg T γ (ts₀ j)) :=
      funext fun j ↦ hD_eq (hts₀_mem j)
    rw [hfun, ← rank_stackedTranspose_eq_iff_rank_stackedLeftKron_eq]
    exact hrank₀
  dsimp only [recoverConjDrift]
  split_ifs with h'
  swap
  · exact absurd hex h'
  let m := Classical.choose hex
  let ts := Classical.choose (Classical.choose_spec hex)
  have hts_mem : ∀ j, ts j ∈ Icc 0 T := (Classical.choose_spec (Classical.choose_spec hex)).1
  have hrank : (stackedLeftKron fun j ↦ D (ts j)).rank = Fintype.card (Fin n × Fin n) := by
    simpa [sq] using (Classical.choose_spec (Classical.choose_spec hex)).2
  have hlin : (stackedLeftKron fun j ↦ D (ts j)) *ᵥ γ.conjDrift.vec =
      fun p : Fin m × (Fin n × Fin n) ↦
        (-(DD (ts p.1) + D (ts p.1) * γ.dyn.A -
          D (ts p.1) * γ.dyn.B * recoverTildeP T γ.dyn (obsOperator T γ I) (ts p.1) -
          recoverTildeP T γ.dyn (obsOperator T γ I) (ts p.1) * γ.dyn.B * D (ts p.1))).vec p.2 := by
    rw [stackedLeftKron_mulVec_vec]
    ext ⟨j, q⟩
    have hj := hts_mem j
    rw [hD_eq hj, hDD_eq hj, htP_eq hj]
    have hmat : γ.conjDrift * tildePDerivAlg T γ (ts j) =
        -(tildePSecondDerivAlg T γ (ts j) + tildePDerivAlg T γ (ts j) * γ.dyn.A -
          tildePDerivAlg T γ (ts j) * γ.dyn.B * (γ.tildeOp * riccatiP T γ (ts j)) -
          (γ.tildeOp * riccatiP T γ (ts j)) * γ.dyn.B * tildePDerivAlg T γ (ts j)) := by
      simp only [tildePSecondDerivAlg]
      abel
    exact congr_fun (congr_arg Matrix.vec hmat) q
  have hls := inv_transpose_mul_self_mulVec_transpose_mulVec hrank γ.conjDrift.vec
  rw [hlin] at hls
  rw [hls, vecLinearEquiv_symm_vec]

private theorem recoverTildeQ_eq {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) {γ : LQGCoefficients n}
    (hγ : γ ∈ hatGamma1 T I ∩ hatGamma2 T) :
    recoverTildeQ T γ.dyn (obsOperator T γ I) = γ.tildeQ := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  simp only [recoverTildeQ, recoverTildeP_eqOn hT hI_symm hγ.1 h0,
    recoverDtP_eqOn hT hI_symm hγ.1 h0, recoverConjDrift_eq hT hI_symm hγ, tildePDerivAlg]
  abel

private theorem recoverTildeQT_eq {n k : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) {γ : LQGCoefficients n}
    (hγ : γ ∈ hatGamma1 T I ∩ hatGamma2 T) :
    recoverTildeQT T γ.dyn (obsOperator T γ I) = γ.tildeQT := by
  have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  refine (recoverTildeP_eqOn hT hI_symm hγ.1 hT_mem).trans ?_
  dsimp only
  rw [(isRiccatiPSol_riccatiP hT.le hγ.1.1).2, ← LQGCoefficients.tildeQT_def]

/-- **Lemma 4** (`\label{lemma:(A,B,Sigma)_to_cA}`): for `0 < T` and `min 2 n ≤ k`, the triple
`(𝒜, Q̃, Q̃_T)` is identifiable from `(A, B, σ)` and `ψ(ℐ)` over `Γ̂₁(ℐ) ∩ Γ̂₂`. -/
theorem conjDrift_tildeQ_tildeQT_identifiable {n k : ℕ} {T : ℝ} (hT : 0 < T)
    (_hmin : min 2 n ≤ k) {I : Fin k → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hI_symm : ∀ i : Fin k, (I i).2.IsSymm) :
    IdentifiableQuantity T (hatGamma1 T I ∩ hatGamma2 T) I
      (fun γ ↦ (γ.conjDrift, γ.tildeQ, γ.tildeQT)) :=
  ⟨fun γ₁ y ↦ (recoverConjDrift T γ₁ y, recoverTildeQ T γ₁ y, recoverTildeQT T γ₁ y),
    fun _ hγ ↦ Prod.ext (recoverConjDrift_eq hT hI_symm hγ).symm
      (Prod.ext (recoverTildeQ_eq hT hI_symm hγ).symm (recoverTildeQT_eq hT hI_symm hγ).symm)⟩

/-- Recovered transformed running mean-field cost `Q̃̄` from `n` observed trajectories. -/
def recoverTildeQBar {n : ℕ} (T : ℝ) (γ₁ : LQGDynamics n)
    (y : Fin n → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let tP0 := recoverTildeP T γ₁ y 0;
  let cA := recoverConjDrift T γ₁ y;
  let dtR0 : Fin n → (Fin n → ℝ) := fun i ↦
    limUnder (𝓝[Ioo 0 T] 0) (deriv (recoverTildeR T γ₁ y i));
  let R0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r i ↦
    (-(2 : ℝ) • (dtR0 i + (cA - tP0 * γ₁.B) *ᵥ recoverTildeR T γ₁ y i 0)) r;
  let X0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r i ↦ (y i).1 0 r;
  R0 * X0⁻¹

/-- Recovered transformed terminal mean-field cost `Q̃̄_T` from `n` observed trajectories. -/
def recoverTildeQTBar {n : ℕ} (T : ℝ) (γ₁ : LQGDynamics n)
    (y : Fin n → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let RT : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r i ↦
    ((2 : ℝ) • recoverTildeR T γ₁ y i T) r;
  let XT : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r i ↦ (y i).1 T r;
  RT * XT⁻¹

private theorem recoverTildeQBar_eq {n : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin n → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : LinearIndependent ℝ (fun i ↦ (I i).1))
    (hI_symm : ∀ i : Fin n, (I i).2.IsSymm) {γ : LQGCoefficients n}
    (hγ : γ ∈ hatGamma1 T I ∩ hatGamma2 T) :
    recoverTildeQBar T γ.dyn (obsOperator T γ I) = γ.tildeQBar := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hB_det : IsUnit γ.dyn.Bᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (γ.dyn.isUnit_B_transpose hγ.1.1.1)
  have hR_det : IsUnit γ.cost.R.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (γ.cost.isUnit_R hγ.1.1.2)
  let tL : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin γ.tildeOp)
  have hdtR0 : ∀ i : Fin n,
      limUnder (𝓝[Ioo 0 T] 0) (deriv (recoverTildeR T γ.dyn (obsOperator T γ I) i)) =
        -((γ.conjDrift - (γ.tildeOp * riccatiP T γ 0) * γ.dyn.B) *ᵥ
          (γ.tildeOp *ᵥ costateTraj T γ (I i).1 0) +
          (1 / 2 : ℝ) • (γ.tildeQBar *ᵥ meanTraj T γ (I i).1 0)) := by
    intro i
    let rhs : ℝ → (Fin n → ℝ) := fun s ↦
      -((γ.conjDrift - (γ.tildeOp * riccatiP T γ s) * γ.dyn.B) *ᵥ
        (γ.tildeOp *ᵥ costateTraj T γ (I i).1 s) +
        (1 / 2 : ℝ) • (γ.tildeQBar *ᵥ meanTraj T γ (I i).1 s))
    have hrhs_cont : ContinuousOn rhs (Icc 0 T) := by
      have hM : ContinuousOn
          (fun s ↦ γ.conjDrift - (γ.tildeOp * riccatiP T γ s) * γ.dyn.B) (Icc 0 T) :=
        continuousOn_const.sub
          ((continuousOn_const.mul (contDiffOn_riccatiP hT.le hγ.1.1).continuousOn).mul
            continuousOn_const)
      exact ((continuousOn_mulVec hM (continuousOn_mulVec continuousOn_const
        (contDiffOn_costateTraj hT.le hγ.1.1 (I i).1).continuousOn)).add
        ((continuousOn_mulVec continuousOn_const
          (contDiffOn_meanTraj hT.le hγ.1.1 (I i).1).continuousOn).const_smul (1 / 2 : ℝ))).neg
    refine limUnder_Ioo_eq_of_eqOn_of_continuousOn hT ?_ hrhs_cont h0
    intro s hs
    have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hd := deriv_eqOn_Ioo_of_eqOn
      (fun _ hu ↦ recoverTildeR_eqOn hT hI_symm hγ.1 i (Ioo_subset_Icc_self hu)) hs
    dsimp only at hd
    rw [hd]
    have hcomp := tL.hasFDerivAt.comp_hasDerivWithinAt s
      ((isMeanCostateBVPSol_meanTraj_costateTraj hT.le hγ.1.1 (I i).1).2.1 s hs_cc)
    change deriv (⇑tL ∘ costateTraj T γ (I i).1) s = rhs s
    rw [deriv_eq_of_hasDerivWithinAt_Ioo hs hcomp]
    change γ.tildeOp *ᵥ (-((γ.dyn.Aᵀ - riccatiP T γ s * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ) *ᵥ
      costateTraj T γ (I i).1 s + (1 / 2 : ℝ) • (γ.cost.QBar *ᵥ meanTraj T γ (I i).1 s))) = _
    simp only [rhs, LQGCoefficients.tildeOp_def, LQGCoefficients.conjDrift_def,
      LQGCoefficients.tildeQBar_def, mulVec_neg, mulVec_add, mulVec_sub, mulVec_smul,
      mulVec_mulVec, sub_mulVec]
    congr 1
    have h1 : (γ.cost.R⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ) *ᵥ costateTraj T γ (I i).1 s =
        ((γ.cost.R⁻¹ * γ.dyn.Bᵀ * γ.dyn.Aᵀ * (γ.dyn.Bᵀ)⁻¹ * γ.cost.R) *
          (γ.cost.R⁻¹ * γ.dyn.Bᵀ)) *ᵥ costateTraj T γ (I i).1 s := by
      congr 1; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc γ.cost.R, Matrix.mul_nonsing_inv _ hR_det, Matrix.one_mul,
        ← Matrix.mul_assoc γ.dyn.Bᵀ, Matrix.nonsing_inv_mul _ hB_det, Matrix.mul_one]
    have h2 : (γ.cost.R⁻¹ * γ.dyn.Bᵀ * (riccatiP T γ s * γ.dyn.B * γ.cost.R⁻¹ * γ.dyn.Bᵀ)) *ᵥ
        costateTraj T γ (I i).1 s =
        ((γ.cost.R⁻¹ * γ.dyn.Bᵀ * riccatiP T γ s * γ.dyn.B) * (γ.cost.R⁻¹ * γ.dyn.Bᵀ)) *ᵥ
          costateTraj T γ (I i).1 s := by simp only [Matrix.mul_assoc]
    rw [h1, h2]
    simp only [Matrix.sub_mul, sub_mulVec]
  let X0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r i ↦ (obsOperator T γ I i).1 0 r
  have hX0_eq : X0 = Matrix.of fun r i ↦ (I i).1 r := by
    ext r i
    change meanTraj T γ (I i).1 0 r = (I i).1 r
    rw [(isMeanCostateBVPSol_meanTraj_costateTraj hT.le hγ.1.1 (I i).1).2.2.1]
  have hX0_det : IsUnit X0.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hX0_eq ▸ isUnit_of_linearIndependent_cols hx₀)
  have hmul_eq :
      (Matrix.of fun r i : Fin n ↦
        (-(2 : ℝ) • (limUnder (𝓝[Ioo 0 T] 0) (deriv (recoverTildeR T γ.dyn (obsOperator T γ I) i)) +
          (recoverConjDrift T γ.dyn (obsOperator T γ I) -
            recoverTildeP T γ.dyn (obsOperator T γ I) 0 * γ.dyn.B) *ᵥ
            recoverTildeR T γ.dyn (obsOperator T γ I) i 0)) r) = γ.tildeQBar * X0 := by
    ext r i
    simp only [Matrix.of_apply]
    rw [hdtR0 i, recoverConjDrift_eq hT hI_symm hγ, recoverTildeP_eqOn hT hI_symm hγ.1 h0,
      recoverTildeR_eqOn hT hI_symm hγ.1 i h0]
    have hvec : -(2 : ℝ) •
        (-((γ.conjDrift - (γ.tildeOp * riccatiP T γ 0) * γ.dyn.B) *ᵥ
            (γ.tildeOp *ᵥ costateTraj T γ (I i).1 0) +
          (1 / 2 : ℝ) • (γ.tildeQBar *ᵥ meanTraj T γ (I i).1 0)) +
          (γ.conjDrift - (γ.tildeOp * riccatiP T γ 0) * γ.dyn.B) *ᵥ
            (γ.tildeOp *ᵥ costateTraj T γ (I i).1 0)) =
        γ.tildeQBar *ᵥ meanTraj T γ (I i).1 0 := by
      rw [neg_add, add_right_comm, neg_add_cancel, zero_add, smul_neg, smul_smul]
      norm_num
    have hcol : (γ.tildeQBar * X0) r i = (γ.tildeQBar *ᵥ meanTraj T γ (I i).1 0) r := by
      simp [X0, obsOperator_def, trajectoryMap_def, Matrix.mul_apply, mulVec, dotProduct]
    rw [hcol]
    exact congr_fun hvec r
  dsimp only [recoverTildeQBar]
  rw [hmul_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX0_det, Matrix.mul_one]

private theorem recoverTildeQTBar_eq {n : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin n → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : LinearIndependent ℝ (fun i ↦ (I i).1))
    (hI_symm : ∀ i : Fin n, (I i).2.IsSymm) {γ : LQGCoefficients n}
    (hγ : γ ∈ hatGamma1 T I ∩ hatGamma2 T) :
    recoverTildeQTBar T γ.dyn (obsOperator T γ I) = γ.tildeQTBar := by
  have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  let XT : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r i : Fin n ↦ (obsOperator T γ I i).1 T r
  have hXT_lin : LinearIndependent ℝ (fun i : Fin n ↦ (obsOperator T γ I i).1 T) :=
    linearIndependent_terminalMean_of_linearIndependent hT.le hγ.1.1 hx₀ (fun i ↦ (I i).2)
  have hXT_det : IsUnit XT.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_linearIndependent_cols hXT_lin)
  have hmul_eq :
      (Matrix.of fun r i : Fin n ↦
        ((2 : ℝ) • recoverTildeR T γ.dyn (obsOperator T γ I) i T) r) = γ.tildeQTBar * XT := by
    ext r i
    simp only [Matrix.of_apply]
    rw [recoverTildeR_eqOn hT hI_symm hγ.1 i hT_mem]
    have hterm := (isMeanCostateBVPSol_meanTraj_costateTraj hT.le hγ.1.1 (I i).1).2.2.2
    have hvec : (2 : ℝ) • (γ.tildeOp *ᵥ costateTraj T γ (I i).1 T) =
        γ.tildeQTBar *ᵥ meanTraj T γ (I i).1 T := by
      rw [hterm, mulVec_smul, smul_smul, mulVec_mulVec, ← LQGCoefficients.tildeQTBar_def]
      norm_num
    have hcol : (γ.tildeQTBar * XT) r i = (γ.tildeQTBar *ᵥ meanTraj T γ (I i).1 T) r := by
      simp [XT, obsOperator_def, trajectoryMap_def, Matrix.mul_apply, mulVec, dotProduct]
    rw [hcol]
    exact congr_fun hvec r
  dsimp only [recoverTildeQTBar]
  rw [hmul_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hXT_det, Matrix.mul_one]

/-- **Lemma 5** (`\label{lemma:tildebarQQ_T_indetifiable}`): for `0 < T` and `n` trajectories
whose initial means `(x̄₀¹, ..., x̄₀ⁿ)` are linearly independent in `ℝⁿ` (with symmetric initial
covariances), `(Q̃̄, Q̃̄_T)` is identifiable from `(A, B, σ)` and `ψ(ℐ)` over `Γ̂₁(ℐ) ∩ Γ̂₂`. -/
theorem tildeQBar_tildeQTBar_identifiable {n : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin n → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : LinearIndependent ℝ (fun i ↦ (I i).1))
    (hI_symm : ∀ i : Fin n, (I i).2.IsSymm) :
    IdentifiableQuantity T (hatGamma1 T I ∩ hatGamma2 T) I
      (fun γ ↦ (γ.tildeQBar, γ.tildeQTBar)) :=
  ⟨fun γ₁ y ↦ (recoverTildeQBar T γ₁ y, recoverTildeQTBar T γ₁ y),
    fun _ hγ ↦ Prod.ext (recoverTildeQBar_eq hT hx₀ hI_symm hγ).symm
      (recoverTildeQTBar_eq hT hx₀ hI_symm hγ).symm⟩

/-! ### 3. Constructive SDP cost recovery and global control identifiability -/

/-- **Theorem 6** (`\label{theorem:sdp}`): for `0 ≤ T`, `γ ∈ admissibleParamSet n`, `0 < ε`, and
any basis `G` of `ker(𝒦)`, the minimum-norm semidefinite program admits a unique solution `α*`,
and the reconstructed cost tuple `γ₂' = sdpRecoveredCost ... (sdpMatrixOf G α*)` belongs to
`admissibleCostSet n` and is consistent with `γ.cost` with respect to `γ.dyn`. -/
theorem sdp_consistent_cost_recovery {n k : ℕ} {T : ℝ} (hT : 0 ≤ T) {γ : LQGCoefficients n}
    (hγ : γ ∈ admissibleParamSet n) {ε : ℝ} (hε : 0 < ε)
    (G : Module.Basis (Fin k) ℝ (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix γ.dyn.B
      γ.dyn.A γ.conjDrift γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar)))) :
    (∃! α : Fin k → ℝ,
      α ∈ sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε ∧
      ∀ β ∈ sdpFeasibleSet γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar G ε,
        ∑ i : Fin k, (α i) ^ 2 ≤ ∑ i : Fin k, (β i) ^ 2) ∧
    let γ₂' := sdpRecoveredCost γ.dyn.B γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar
      (sdpMatrixOf G (sdpMinimizer hγ hε G))
    γ₂' ∈ admissibleCostSet n ∧ ConsistentCost T γ.dyn γ.cost γ₂' := by
  have hrec := sdpRecoveredCost_sdpMinimizer_mem_and_tilde_eq hγ hε G
  refine ⟨existsUnique_sdpMinimizer hγ hε G, hrec.1, ?_⟩
  exact consistentCost_of_tilde_and_conjDrift_eq hT hγ.1 hγ.2 hrec.1
    hrec.2.1.symm hrec.2.2.1.symm hrec.2.2.2.1.symm hrec.2.2.2.2.1.symm hrec.2.2.2.2.2.symm

/-- **Corollary 1**: for `0 < T` and `n` observed trajectories whose initial means
`(x̄₀¹, ..., x̄₀ⁿ)` are linearly independent in `ℝⁿ` (with symmetric initial covariances), the
optimal control is globally identifiable over `Γ̂₁(ℐ) ∩ Γ̂₂` for arbitrary initializations in
`ℝⁿ × 𝕊^n_+`. -/
theorem globallyIdentifiableControl_of_mem_hatGamma1_inter_hatGamma2 {n : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Fin n → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : LinearIndependent ℝ (fun i ↦ (I i).1))
    (hI_symm : ∀ i : Fin n, (I i).2.IsSymm) :
    GloballyIdentifiableControl T (hatGamma1 T I ∩ hatGamma2 T) I := by
  classical
  let recCost : LQGDynamics n → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
      LQGCost n := fun γ₁ cA tQ tQT tQBar tQTBar ↦
    let KSub := LinearMap.ker
      (Matrix.mulVecLin (sdpConstraintMatrix γ₁.B γ₁.A cA tQ tQT tQBar tQTBar));
    let G := Module.finBasis ℝ KSub;
    let S := sdpFeasibleSet γ₁.B tQ tQT tQBar tQTBar G 1;
    let α : Fin (Module.finrank ℝ KSub) → ℝ :=
      if h : ∃ α : Fin (Module.finrank ℝ KSub) → ℝ,
          α ∈ S ∧ ∀ β ∈ S, ∑ i, (α i) ^ 2 ≤ ∑ i, (β i) ^ 2 then
        Classical.choose h
      else 0;
    sdpRecoveredCost γ₁.B tQ tQT tQBar tQTBar (sdpMatrixOf G α)
  let F : LQGDynamics n →
      (Fin n → (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ)) →
      (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ →
      (ℝ → Fin n → ℝ) × (ℝ → Matrix (Fin n) (Fin n) ℝ) := fun γ₁ y ic ↦
    controlMap T ⟨γ₁, recCost γ₁ (recoverConjDrift T γ₁ y) (recoverTildeQ T γ₁ y)
      (recoverTildeQT T γ₁ y) (recoverTildeQBar T γ₁ y) (recoverTildeQTBar T γ₁ y)⟩ ic
  refine ⟨F, fun γ hγ x₀ Sig₀ _ ↦ ?_⟩
  let G₀ := Module.finBasis ℝ (LinearMap.ker (Matrix.mulVecLin (sdpConstraintMatrix γ.dyn.B γ.dyn.A
    γ.conjDrift γ.tildeQ γ.tildeQT γ.tildeQBar γ.tildeQTBar)))
  have hcA : recoverConjDrift T γ.dyn (obsOperator T γ I) = γ.conjDrift :=
    recoverConjDrift_eq hT hI_symm hγ
  have htQ : recoverTildeQ T γ.dyn (obsOperator T γ I) = γ.tildeQ :=
    recoverTildeQ_eq hT hI_symm hγ
  have htQT : recoverTildeQT T γ.dyn (obsOperator T γ I) = γ.tildeQT :=
    recoverTildeQT_eq hT hI_symm hγ
  have htQBar : recoverTildeQBar T γ.dyn (obsOperator T γ I) = γ.tildeQBar :=
    recoverTildeQBar_eq hT hx₀ hI_symm hγ
  have htQTBar : recoverTildeQTBar T γ.dyn (obsOperator T γ I) = γ.tildeQTBar :=
    recoverTildeQTBar_eq hT hx₀ hI_symm hγ
  dsimp only [F]
  rw [hcA, htQ, htQT, htQBar, htQTBar]
  dsimp only [recCost]
  split_ifs with hex
  · have hrec :=
      sdpRecoveredCost_mem_and_tilde_eq hγ.1.1 zero_lt_one G₀ (Classical.choose_spec hex).1
    exact controlMap_eqOn_of_tilde_and_conjDrift_eq hT.le hγ.1.1.1 hγ.1.1.2 hrec.1
      hrec.2.1.symm hrec.2.2.1.symm hrec.2.2.2.1.symm hrec.2.2.2.2.1.symm hrec.2.2.2.2.2.symm
      x₀ Sig₀
  · exact absurd (existsUnique_sdpMinimizer hγ.1.1 zero_lt_one G₀).exists hex

end Papers.arxiv_2606_09302
