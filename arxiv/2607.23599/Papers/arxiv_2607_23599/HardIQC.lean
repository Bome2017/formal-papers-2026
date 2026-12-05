module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, "Existence of stable
   Lur'e systems for which the O'Shea-Zames-Falb stability test fails", arXiv:2607.23599,
   https://arxiv.org/abs/2607.23599. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23599/README.md.
-/

public import Papers.arxiv_2607_23599.Signals
public import Papers.arxiv_2607_23599.FiniteHorizon
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Hard IQCs, Delay-Line Multipliers, and Stability Theorem

Formalization of discrete-time state-space filters, causal $\ell^2$-bounded SISO linear
systems, hard integral quadratic constraints (IQCs), product-system dissipation LMIs, delay-line
filters for finite-horizon full-block multipliers, and the copositivity-based robust stability
criterion.

## Main declarations

* `Papers.arxiv_2607_23599.FilterSS`, `Papers.arxiv_2607_23599.pairVec`,
  `Papers.arxiv_2607_23599.FilterSS.filterState`,
  `Papers.arxiv_2607_23599.FilterSS.filterOut`: state-space IQC filter realization with zero
  initial state.
* `Papers.arxiv_2607_23599.SisoSS`, `Papers.arxiv_2607_23599.SisoSS.stateSeq`,
  `Papers.arxiv_2607_23599.SisoSS.outSeq`,
  `Papers.arxiv_2607_23599.SisoSS.toCausalL2System`: discrete-time SISO state-space plants and
  their causal $\ell^2$ operator realizations under Schur stability.
* `Papers.arxiv_2607_23599.RelLureSolution`, `Papers.arxiv_2607_23599.IsWellPosedForRel`,
  `Papers.arxiv_2607_23599.SatisfiesHardIQC`, `Papers.arxiv_2607_23599.prodA`,
  `Papers.arxiv_2607_23599.prodB`, `Papers.arxiv_2607_23599.prodC`,
  `Papers.arxiv_2607_23599.prodD`, `Papers.arxiv_2607_23599.hardIQCLMI`: relation-level
  Lur'e interconnections, hard IQCs, product state-space realization, and the dissipation LMI.
* `Papers.arxiv_2607_23599.stabilityHard_gain`, `Papers.arxiv_2607_23599.stabilityHard`,
  `Papers.arxiv_2607_23599.isWellPosedForRel_gain`,
  `Papers.arxiv_2607_23599.stabilityHard_rel`: uniform finite-gain and robust stability
  theorems from hard IQC certificates.
* `Papers.arxiv_2607_23599.delayFilterSS`, `Papers.arxiv_2607_23599.reindexBlockMat`,
  `Papers.arxiv_2607_23599.delayFilterSS_out`,
  `Papers.arxiv_2607_23599.delayFilterSS_satisfiesHardIQC`,
  `Papers.arxiv_2607_23599.stabilityTestConcrete_subset`,
  `Papers.arxiv_2607_23599.stabilityTestConcrete`,
  `Papers.arxiv_2607_23599.isCopositive_add_of_posSemidef_of_nonneg`: delay-line IQC filter,
  hard IQC property of full-block multipliers on monotone relations, copositive stability test,
  and PSD-plus-nonnegative relaxation.

## Source correspondence

Corresponds to Section 4 of
`counterexample.tex` (`arXiv:2607.23599`):
* Eq. `\label{eq:filter}`: `FilterSS`, `pairVec`, `FilterSS.filterState`, `FilterSS.filterOut`.
* Eq. `\label{eq:hardIQC}`: `SatisfiesHardIQC`.
* Product realization and Eq. `\label{eq:stabilityHard}` / Theorem `\label{thm:stabilityHard}`:
  `prodA`, `prodB`, `prodC`, `prodD`, `hardIQCLMI`, `hardIQCLMI_quadForm`,
  `stabilityHard_gain`, `stabilityHard`, `isWellPosedForRel_gain`, `stabilityHard_rel`.
* Lemma `\label{lem:hardIQC}`: `delayFilterSS`, `delayFilterSS_out`, `reindexBlockMat`,
  `delayFilterSS_satisfiesHardIQC`.
* Corollary `\label{cor:stabilityTestConcrete}` and Eq. `\label{eq:hardSOConstraintExplicit}`:
  `stabilityTestConcrete_subset`, `stabilityTestConcrete`.
* Eq. `\label{eq:hardSOConstraintRelaxed}`: `isCopositive_add_of_posSemidef_of_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Matrix InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2607_23599

/-! ### Section 1: State-space IQC filters and causal `L2` SISO plants -/

section StateSpace

/-- A discrete-time linear state-space filter $\Psi$ with 2 scalar inputs, state dimension
`nPsi`, and output dimension `p`. -/
@[ext]
structure FilterSS (nPsi p : ℕ) where
  /-- State transition matrix $A_\Psi$. -/
  A : Matrix (Fin nPsi) (Fin nPsi) ℝ
  /-- Input matrix $B_\Psi$. -/
  B : Matrix (Fin nPsi) (Fin 2) ℝ
  /-- Output matrix $C_\Psi$. -/
  C : Matrix (Fin p) (Fin nPsi) ℝ
  /-- Feedthrough matrix $D_\Psi$. -/
  D : Matrix (Fin p) (Fin 2) ℝ

/-- Two-channel input vector `(x t, y t)` in `Fin 2 → ℝ`. -/
def pairVec (x y : Seq) (t : ℕ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x t else y t

/-- Definitional unfolding of `pairVec`. -/
theorem pairVec_def (x y : Seq) (t : ℕ) :
    pairVec x y t = fun i ↦ if i = 0 then x t else y t := rfl

/-- Entrywise evaluation of `pairVec`. -/
@[simp, grind =]
theorem pairVec_apply (x y : Seq) (t : ℕ) (i : Fin 2) :
    pairVec x y t i = if i = 0 then x t else y t := rfl

/-- State trajectory $\xi^\Psi_t$ of `Ψ` driven by `w` starting from $\xi^\Psi_0 = 0$. -/
def FilterSS.filterState {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (w : ℕ → Fin 2 → ℝ) : ℕ → Fin nPsi → ℝ
  | 0 => 0
  | t + 1 => Ψ.A *ᵥ Ψ.filterState w t + Ψ.B *ᵥ w t

/-- Initial state of `FilterSS.filterState` at `t = 0`. -/
@[simp, grind =]
theorem FilterSS.filterState_zero {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (w : ℕ → Fin 2 → ℝ) : Ψ.filterState w 0 = 0 := rfl

/-- One-step recursion for `FilterSS.filterState`. -/
@[simp, grind =]
theorem FilterSS.filterState_succ {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (w : ℕ → Fin 2 → ℝ) (t : ℕ) :
    Ψ.filterState w (t + 1) = Ψ.A *ᵥ Ψ.filterState w t + Ψ.B *ᵥ w t := rfl

/-- Output trajectory $z_t = C_\Psi \xi^\Psi_t + D_\Psi w_t$ of `Ψ` driven by `w`. -/
def FilterSS.filterOut {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (w : ℕ → Fin 2 → ℝ) (t : ℕ) : Fin p → ℝ :=
  Ψ.C *ᵥ Ψ.filterState w t + Ψ.D *ᵥ w t

/-- Definitional unfolding of `FilterSS.filterOut`. -/
theorem FilterSS.filterOut_def {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (w : ℕ → Fin 2 → ℝ) :
    Ψ.filterOut w = fun t ↦ Ψ.C *ᵥ Ψ.filterState w t + Ψ.D *ᵥ w t := rfl

/-- Evaluation formula for `FilterSS.filterOut`. -/
@[simp, grind =]
theorem FilterSS.filterOut_apply {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (w : ℕ → Fin 2 → ℝ) (t : ℕ) :
    Ψ.filterOut w t = Ψ.C *ᵥ Ψ.filterState w t + Ψ.D *ᵥ w t := rfl

/-- A discrete-time SISO linear state-space realization `(A, B, C, D)` of order `n`. -/
@[ext]
structure SisoSS (n : ℕ) where
  /-- State matrix $A$. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input column vector $B$. -/
  B : Fin n → ℝ
  /-- Output row vector $C$. -/
  C : Fin n → ℝ
  /-- Direct feedthrough scalar $D$. -/
  D : ℝ

/-- State trajectory $x_t$ of `G` driven by scalar input `u` starting from $x_0 = 0$. -/
def SisoSS.stateSeq {n : ℕ} (G : SisoSS n) (u : Seq) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => G.A *ᵥ G.stateSeq u t + u t • G.B

/-- Initial state of `SisoSS.stateSeq` at `t = 0`. -/
@[simp, grind =]
theorem SisoSS.stateSeq_zero {n : ℕ} (G : SisoSS n) (u : Seq) : G.stateSeq u 0 = 0 := rfl

/-- One-step recursion for `SisoSS.stateSeq`. -/
@[simp, grind =]
theorem SisoSS.stateSeq_succ {n : ℕ} (G : SisoSS n) (u : Seq) (t : ℕ) :
    G.stateSeq u (t + 1) = G.A *ᵥ G.stateSeq u t + u t • G.B := rfl

/-- Output sequence $y_t = C^\top x_t + D u_t$ of `G` driven by `u`. -/
def SisoSS.outSeq {n : ℕ} (G : SisoSS n) (u : Seq) (t : ℕ) : ℝ :=
  G.C ⬝ᵥ G.stateSeq u t + G.D * u t

/-- Definitional unfolding of `SisoSS.outSeq`. -/
theorem SisoSS.outSeq_def {n : ℕ} (G : SisoSS n) (u : Seq) :
    G.outSeq u = fun t ↦ G.C ⬝ᵥ G.stateSeq u t + G.D * u t := rfl

/-- Evaluation formula for `SisoSS.outSeq`. -/
@[simp, grind =]
theorem SisoSS.outSeq_apply {n : ℕ} (G : SisoSS n) (u : Seq) (t : ℕ) :
    G.outSeq u t = G.C ⬝ᵥ G.stateSeq u t + G.D * u t := rfl

lemma SisoSS.stateSeq_add {n : ℕ} (G : SisoSS n) (u v : Seq) (t : ℕ) :
    G.stateSeq (u + v) t = G.stateSeq u t + G.stateSeq v t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [stateSeq_succ, ih, Matrix.mulVec_add, Pi.add_apply, add_smul]
    abel

lemma SisoSS.stateSeq_smul {n : ℕ} (G : SisoSS n) (c : ℝ) (u : Seq) (t : ℕ) :
    G.stateSeq (c • u) t = c • G.stateSeq u t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [stateSeq_succ, ih, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      smul_add]

lemma SisoSS.outSeq_add {n : ℕ} (G : SisoSS n) (u v : Seq) (t : ℕ) :
    G.outSeq (u + v) t = G.outSeq u t + G.outSeq v t := by
  simp only [outSeq_apply, stateSeq_add, dotProduct_add, Pi.add_apply]
  ring

lemma SisoSS.outSeq_smul {n : ℕ} (G : SisoSS n) (c : ℝ) (u : Seq) (t : ℕ) :
    G.outSeq (c • u) t = c * G.outSeq u t := by
  simp only [outSeq_apply, stateSeq_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Causality of `SisoSS.stateSeq`: agreement of inputs on `[0, T)` implies state agreement on
`[0, T]`. -/
lemma SisoSS.stateSeq_eq_of_forall_lt {n : ℕ} (G : SisoSS n) {T : ℕ} {u v : Seq}
    (h : ∀ s < T, u s = v s) : ∀ t ≤ T, G.stateSeq u t = G.stateSeq v t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stateSeq_succ, stateSeq_succ, ih (Nat.le_of_succ_le ht), h t ht]

/-- Causality of `SisoSS.outSeq`: agreement of inputs on `[0, T)` implies output agreement on
`[0, T)`. -/
lemma SisoSS.outSeq_eq_of_forall_lt {n : ℕ} (G : SisoSS n) {T : ℕ} {u v : Seq}
    (h : ∀ s < T, u s = v s) : ∀ t < T, G.outSeq u t = G.outSeq v t := by
  intro t ht
  simp only [outSeq_apply, G.stateSeq_eq_of_forall_lt h t ht.le, h t ht]

/-- Impulse response sequence $g_0 = D$, $g_{m+1} = C^\top A^m B$ of `G`. -/
def SisoSS.impulse {n : ℕ} (G : SisoSS n) : ℕ → ℝ
  | 0 => G.D
  | m + 1 => G.C ⬝ᵥ ((G.A ^ m) *ᵥ G.B)

@[simp]
lemma SisoSS.impulse_zero {n : ℕ} (G : SisoSS n) : G.impulse 0 = G.D := rfl

@[simp]
lemma SisoSS.impulse_succ {n : ℕ} (G : SisoSS n) (m : ℕ) :
    G.impulse (m + 1) = G.C ⬝ᵥ ((G.A ^ m) *ᵥ G.B) := rfl

/-- Convolution formula for `SisoSS.stateSeq`. -/
lemma SisoSS.stateSeq_eq_sum {n : ℕ} (G : SisoSS n) (u : Seq) (t : ℕ) :
    G.stateSeq u t = ∑ k ∈ Finset.range t, u k • ((G.A ^ (t - 1 - k)) *ᵥ G.B) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [stateSeq_succ, ih, Finset.sum_range_succ, Matrix.mulVec_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      have hexp : t + 1 - 1 - k = (t - 1 - k) + 1 := by omega
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', ← hexp]
    · simp

private lemma dotProduct_sum_right {ι κ : Type*} [Fintype ι] (c : ι → ℝ) (s : Finset κ)
    (f : κ → ι → ℝ) : c ⬝ᵥ (∑ k ∈ s, f k) = ∑ k ∈ s, c ⬝ᵥ f k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, dotProduct_add, ih]

/-- Convolution formula for `SisoSS.outSeq` in terms of `SisoSS.impulse`. -/
lemma SisoSS.outSeq_eq_sum_impulse {n : ℕ} (G : SisoSS n) (u : Seq) (t : ℕ) :
    G.outSeq u t = ∑ j ∈ Finset.range (t + 1), G.impulse j * u (t - j) := by
  have h1 : G.outSeq u t = ∑ k ∈ Finset.range (t + 1), G.impulse (t - k) * u k := by
    rw [outSeq_apply, G.stateSeq_eq_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, impulse_zero]
    congr 1
    rw [dotProduct_sum_right]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    have hsub : t - k = (t - 1 - k) + 1 := by omega
    rw [dotProduct_smul, smul_eq_mul, hsub, impulse_succ, mul_comm]
  rw [h1, ← Finset.sum_range_reflect (fun j ↦ G.impulse j * u (t - j)) (t + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k < t + 1 := Finset.mem_range.mp hk
  have hk_sub : t + 1 - 1 - k = t - k := by omega
  have hk_refl : t - (t - k) = k := by omega
  rw [hk_sub, hk_refl]

/-- Summability of the absolute impulse response for a Schur-stable SISO state-space system. -/
lemma SisoSS.summable_abs_impulse {n : ℕ} (G : SisoSS n) (hA : G.A.IsSchurStable) :
    Summable (fun k : ℕ ↦ |G.impulse k|) := by
  obtain ⟨M, _, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  let cVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 G.C
  let bVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 G.B
  let K : ℝ := M * ‖cVec‖ * ‖bVec‖
  have hgeom : Summable (fun m : ℕ ↦ K * γ ^ m) :=
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left K
  have htail : Summable (fun m : ℕ ↦ |G.impulse (m + 1)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hgeom
    rw [impulse_succ]
    have hinner : G.C ⬝ᵥ ((G.A ^ m) *ᵥ G.B) =
        ⟪cVec, WithLp.toLp 2 ((G.A ^ m) *ᵥ G.B)⟫_ℝ := by
      simp [cVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner, ← Real.norm_eq_abs]
    calc ‖⟪cVec, WithLp.toLp 2 ((G.A ^ m) *ᵥ G.B)⟫_ℝ‖
        ≤ ‖cVec‖ * ‖WithLp.toLp 2 ((G.A ^ m) *ᵥ G.B)‖ := norm_inner_le_norm _ _
      _ ≤ ‖cVec‖ * (M * γ ^ m * ‖bVec‖) :=
          mul_le_mul_of_nonneg_left (hbound m G.B) (norm_nonneg _)
      _ = K * γ ^ m := by dsimp [K]; ring
  exact (summable_nat_add_iff 1).mp htail

/-- Finite-horizon $\ell^2$-gain bound for `G.outSeq` via Young's convolution inequality. -/
lemma SisoSS.sum_sq_outSeq_le {n : ℕ} (G : SisoSS n) (hA : G.A.IsSchurStable)
    (u : Seq) (T : ℕ) :
    ∑ t ∈ Finset.range T, (G.outSeq u t) ^ 2 ≤
      (∑' k : ℕ, |G.impulse k|) ^ 2 * ∑ s ∈ Finset.range T, (u s) ^ 2 := by
  have hsum : Summable (fun k : ℕ ↦ |G.impulse k|) := G.summable_abs_impulse hA
  set H : ℝ := ∑' k : ℕ, |G.impulse k|
  have hH_nn : 0 ≤ H := tsum_nonneg fun _ ↦ abs_nonneg _
  have hpt : ∀ t : ℕ, (G.outSeq u t) ^ 2 ≤
      H * ∑ j ∈ Finset.range (t + 1), |G.impulse j| * (u (t - j)) ^ 2 := by
    intro t
    rw [G.outSeq_eq_sum_impulse]
    have habs : |∑ j ∈ Finset.range (t + 1), G.impulse j * u (t - j)| ≤
        ∑ j ∈ Finset.range (t + 1), √|G.impulse j| * (√|G.impulse j| * |u (t - j)|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (t + 1))
      (fun j ↦ √|G.impulse j|) (fun j ↦ √|G.impulse j| * |u (t - j)|)
    have hsq1 : (∑ j ∈ Finset.range (t + 1), (√|G.impulse j|) ^ 2) ≤ H := by
      calc (∑ j ∈ Finset.range (t + 1), (√|G.impulse j|) ^ 2)
          = ∑ j ∈ Finset.range (t + 1), |G.impulse j| :=
            Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
        _ ≤ H := hsum.sum_le_tsum (Finset.range (t + 1)) fun j _ ↦ abs_nonneg _
    have hsq2 : (∑ j ∈ Finset.range (t + 1), (√|G.impulse j| * |u (t - j)|) ^ 2) =
        ∑ j ∈ Finset.range (t + 1), |G.impulse j| * (u (t - j)) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [← sq_abs]
    calc |∑ j ∈ Finset.range (t + 1), G.impulse j * u (t - j)| ^ 2
        ≤ (∑ j ∈ Finset.range (t + 1), √|G.impulse j| * (√|G.impulse j| * |u (t - j)|)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ j ∈ Finset.range (t + 1), (√|G.impulse j|) ^ 2) *
            (∑ j ∈ Finset.range (t + 1), (√|G.impulse j| * |u (t - j)|) ^ 2) := hcs
      _ ≤ H * ∑ j ∈ Finset.range (t + 1), |G.impulse j| * (u (t - j)) ^ 2 := by
          rw [hsq2]
          exact mul_le_mul_of_nonneg_right hsq1
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hdbl :
      (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range (t + 1), |G.impulse j| * (u (t - j)) ^ 2) ≤
        (∑ j ∈ Finset.range T, |G.impulse j|) * (∑ s ∈ Finset.range T, (u s) ^ 2) := by
    have hpad :
        (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range (t + 1), |G.impulse j| * (u (t - j)) ^ 2) =
          ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range T,
            if j ≤ t then |G.impulse j| * (u (t - j)) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htT : t + 1 ≤ T := Finset.mem_range.mp ht
      rw [← Finset.sum_filter]
      have hfil : Finset.range (t + 1) = (Finset.range T).filter (fun j ↦ j ≤ t) := by
        ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [hfil]
    rw [hpad, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjT : j < T := Finset.mem_range.mp hj
    have hsplit : T = j + (T - j) := by omega
    have hsumj : (∑ t ∈ Finset.range T,
        if j ≤ t then |G.impulse j| * (u (t - j)) ^ 2 else 0) =
        ∑ s ∈ Finset.range (T - j), |G.impulse j| * (u s) ^ 2 := by
      conv_lhs => rw [hsplit, Finset.sum_range_add]
      have hpre : (∑ t ∈ Finset.range j,
          if j ≤ t then |G.impulse j| * (u (t - j)) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦
          ite_eq_right (by simp only [Finset.mem_range] at ht; omega)
      rw [hpre, zero_add]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ite_eq_left (Nat.le_add_right j s), Nat.add_sub_cancel_left]
    rw [hsumj, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T j))
        fun s _ _ ↦ sq_nonneg (u s))
      (abs_nonneg _)
  have hJT : ∑ j ∈ Finset.range T, |G.impulse j| ≤ H :=
    hsum.sum_le_tsum (Finset.range T) fun j _ ↦ abs_nonneg _
  calc ∑ t ∈ Finset.range T, (G.outSeq u t) ^ 2
      ≤ ∑ t ∈ Finset.range T,
          H * ∑ j ∈ Finset.range (t + 1), |G.impulse j| * (u (t - j)) ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ hpt t
    _ = H * ∑ t ∈ Finset.range T,
          ∑ j ∈ Finset.range (t + 1), |G.impulse j| * (u (t - j)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ H * ((∑ j ∈ Finset.range T, |G.impulse j|) * ∑ s ∈ Finset.range T, (u s) ^ 2) :=
        mul_le_mul_of_nonneg_left hdbl hH_nn
    _ ≤ H * (H * ∑ s ∈ Finset.range T, (u s) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hH_nn
        exact mul_le_mul_of_nonneg_right hJT (Finset.sum_nonneg fun s _ ↦ sq_nonneg (u s))
    _ = H ^ 2 * ∑ s ∈ Finset.range T, (u s) ^ 2 := by ring

/-- Square-summability of `G.outSeq` on $\ell^2$ inputs when `G.A` is Schur stable. -/
lemma SisoSS.memℓp_outSeq {n : ℕ} (G : SisoSS n) (hA : G.A.IsSchurStable) (x : L2) :
    Memℓp (G.outSeq ⇑x) 2 := by
  refine memℓp_gen ?_
  set H : ℝ := ∑' k : ℕ, |G.impulse k|
  have hbd : ∀ T : ℕ, ∑ t ∈ Finset.range T, ‖G.outSeq ⇑x t‖ ^ (2 : ℝ≥0∞).toReal ≤
      (H * ‖x‖) ^ 2 := by
    intro T
    have hnorm : ∑ s ∈ Finset.range T, (x s) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← norm_sq_truncL2]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncL2_le_norm T x) 2
    have hle := (G.sum_sq_outSeq_le hA ⇑x T).trans
      (mul_le_mul_of_nonneg_left hnorm (sq_nonneg H))
    simpa [Real.norm_eq_abs, sq_abs, mul_pow] using hle
  exact summable_of_sum_range_le (fun _ ↦ by positivity) hbd

/-- Construct the causal $\ell^2$-bounded system `CausalL2System` from a Schur-stable SISO
state-space realization `G`. -/
noncomputable def SisoSS.toCausalL2System {n : ℕ} (G : SisoSS n)
    (hA : G.A.IsSchurStable) : CausalL2System where
  op := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨G.outSeq ⇑x, G.memℓp_outSeq hA x⟩
      map_add' := fun x y ↦ by
        ext t
        exact G.outSeq_add ⇑x ⇑y t
      map_smul' := fun c x ↦ by
        ext t
        exact G.outSeq_smul c ⇑x t }
    (∑' k : ℕ, |G.impulse k|)
    (fun x ↦ by
      set H : ℝ := ∑' k : ℕ, |G.impulse k|
      have hH_nn : 0 ≤ H := tsum_nonneg fun _ ↦ abs_nonneg _
      refine lp.norm_le_of_tsum_le (by simp) (mul_nonneg hH_nn (norm_nonneg x)) ?_
      have hsumm : Summable (fun t : ℕ ↦ ‖G.outSeq ⇑x t‖ ^ (2 : ℝ≥0∞).toReal) :=
        (G.memℓp_outSeq hA x).summable (by simp)
      refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
      obtain ⟨T, hTs⟩ := Finset.exists_nat_subset_range s
      have hsub : ∑ t ∈ s, ‖G.outSeq ⇑x t‖ ^ (2 : ℝ≥0∞).toReal ≤
          ∑ t ∈ Finset.range T, ‖G.outSeq ⇑x t‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hTs fun _ _ _ ↦ by positivity
      have hnorm : ∑ s ∈ Finset.range T, (x s) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← norm_sq_truncL2]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncL2_le_norm T x) 2
      have hle := (G.sum_sq_outSeq_le hA ⇑x T).trans
        (mul_le_mul_of_nonneg_left hnorm (sq_nonneg H))
      exact hsub.trans (by simpa [Real.norm_eq_abs, sq_abs, mul_pow] using hle))
  causal := fun T x y h t ht ↦ G.outSeq_eq_of_forall_lt h t ht

/-- Pointwise action of `(G.toCausalL2System hA).op` on `L2`. -/
@[simp]
theorem SisoSS.toCausalL2System_op_apply {n : ℕ} (G : SisoSS n) (hA : G.A.IsSchurStable)
    (x : L2) (t : ℕ) :
    (G.toCausalL2System hA).op x t = G.outSeq ⇑x t := rfl

/-- The causal extension of `G.toCausalL2System hA` on `Seq` coincides everywhere with
`G.outSeq`. -/
theorem SisoSS.toCausalL2System_ext_eq {n : ℕ} (G : SisoSS n) (hA : G.A.IsSchurStable)
    (v : Seq) :
    (G.toCausalL2System hA).ext v = G.outSeq v := by
  funext t
  rw [CausalL2System.ext_apply, SisoSS.toCausalL2System_op_apply]
  exact G.outSeq_eq_of_forall_lt (fun s hs ↦ truncL2_apply_of_lt hs) t (Nat.lt_succ_self t)

end StateSpace

/-! ### Section 2: Relation interconnections, hard IQCs, and Theorem 3 -/

section HardIQCTheory

/-- Feedback solution predicate for the Lur'e interconnection of `G` and a general signal
relation `Δ : Seq → Seq → Prop`: $e_2 = G e_1 + u_2$ and $(e_2, e_1 - u_1) \in \Delta$. -/
def RelLureSolution (G : CausalL2System) (Δ : Seq → Seq → Prop) (u₁ u₂ e₁ e₂ : Seq) : Prop :=
  e₂ = G.ext e₁ + u₂ ∧ Δ e₂ (e₁ - u₁)

/-- Definitional unfolding of `RelLureSolution`. -/
theorem relLureSolution_def (G : CausalL2System) (Δ : Seq → Seq → Prop) (u₁ u₂ e₁ e₂ : Seq) :
    RelLureSolution G Δ u₁ u₂ e₁ e₂ = (e₂ = G.ext e₁ + u₂ ∧ Δ e₂ (e₁ - u₁)) := rfl

/-- Characterization of `RelLureSolution`. -/
theorem relLureSolution_iff {G : CausalL2System} {Δ : Seq → Seq → Prop}
    {u₁ u₂ e₁ e₂ : Seq} :
    RelLureSolution G Δ u₁ u₂ e₁ e₂ ↔ e₂ = G.ext e₁ + u₂ ∧ Δ e₂ (e₁ - u₁) := Iff.rfl

/-- For static relations `staticRel φ`, `RelLureSolution` coincides with `LureSolution`. -/
theorem relLureSolution_staticRel_iff (G : CausalL2System) (φ : ℝ → Set ℝ)
    (u₁ u₂ e₁ e₂ : Seq) :
    RelLureSolution G (staticRel φ) u₁ u₂ e₁ e₂ ↔ LureSolution G φ u₁ u₂ e₁ e₂ :=
  Iff.rfl

/-- Well-posedness of the Lur'e interconnection `(G, Δ)` for a general signal relation `Δ`:
existence, uniqueness, and causality of solutions `(e₁, e₂)` for every input `(u₁, u₂)`. -/
def IsWellPosedForRel (G : CausalL2System) (Δ : Seq → Seq → Prop) : Prop :=
  (∀ u₁ u₂ : Seq, ∃! p : Seq × Seq, RelLureSolution G Δ u₁ u₂ p.1 p.2) ∧
    (∀ (T : ℕ) (u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' : Seq),
      (∀ t < T, u₁ t = u₁' t) → (∀ t < T, u₂ t = u₂' t) →
      RelLureSolution G Δ u₁ u₂ e₁ e₂ → RelLureSolution G Δ u₁' u₂' e₁' e₂' →
      (∀ t < T, e₁ t = e₁' t) ∧ (∀ t < T, e₂ t = e₂' t))

/-- Definitional unfolding of `IsWellPosedForRel`. -/
theorem isWellPosedForRel_def (G : CausalL2System) (Δ : Seq → Seq → Prop) :
    IsWellPosedForRel G Δ =
      ((∀ u₁ u₂ : Seq, ∃! p : Seq × Seq, RelLureSolution G Δ u₁ u₂ p.1 p.2) ∧
        (∀ (T : ℕ) (u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' : Seq),
          (∀ t < T, u₁ t = u₁' t) → (∀ t < T, u₂ t = u₂' t) →
          RelLureSolution G Δ u₁ u₂ e₁ e₂ → RelLureSolution G Δ u₁' u₂' e₁' e₂' →
          (∀ t < T, e₁ t = e₁' t) ∧ (∀ t < T, e₂ t = e₂' t))) := rfl

/-- Characterization of `IsWellPosedForRel`. -/
theorem isWellPosedForRel_iff {G : CausalL2System} {Δ : Seq → Seq → Prop} :
    IsWellPosedForRel G Δ ↔
      (∀ u₁ u₂ : Seq, ∃! p : Seq × Seq, RelLureSolution G Δ u₁ u₂ p.1 p.2) ∧
        (∀ (T : ℕ) (u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' : Seq),
          (∀ t < T, u₁ t = u₁' t) → (∀ t < T, u₂ t = u₂' t) →
          RelLureSolution G Δ u₁ u₂ e₁ e₂ → RelLureSolution G Δ u₁' u₂' e₁' e₂' →
          (∀ t < T, e₁ t = e₁' t) ∧ (∀ t < T, e₂ t = e₂' t)) := Iff.rfl

/-- For static relations `staticRel φ`, `IsWellPosedForRel` coincides with `IsWellPosedFor`. -/
theorem isWellPosedForRel_staticRel_iff (G : CausalL2System) (φ : ℝ → Set ℝ) :
    IsWellPosedForRel G (staticRel φ) ↔ IsWellPosedFor G φ :=
  Iff.rfl

/-- Hard IQC predicate: every signal pair `(x, y)` in `Δ` produces filter outputs `z_t` satisfying
`0 ≤ ∑ t ∈ Finset.range T, z_t ⬝ᵥ (P *ᵥ z_t)` for all finite horizons `T`. -/
def SatisfiesHardIQC {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (P : Matrix (Fin p) (Fin p) ℝ) (Δ : Seq → Seq → Prop) : Prop :=
  ∀ x y : Seq, Δ x y → ∀ T : ℕ,
    0 ≤ ∑ t ∈ Finset.range T,
      Ψ.filterOut (pairVec x y) t ⬝ᵥ (P *ᵥ Ψ.filterOut (pairVec x y) t)

/-- Definitional unfolding of `SatisfiesHardIQC`. -/
theorem satisfiesHardIQC_def {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (P : Matrix (Fin p) (Fin p) ℝ) (Δ : Seq → Seq → Prop) :
    SatisfiesHardIQC Ψ P Δ =
      (∀ x y : Seq, Δ x y → ∀ T : ℕ,
        0 ≤ ∑ t ∈ Finset.range T,
          Ψ.filterOut (pairVec x y) t ⬝ᵥ (P *ᵥ Ψ.filterOut (pairVec x y) t)) := rfl

/-- Characterization of `SatisfiesHardIQC`. -/
theorem satisfiesHardIQC_iff {nPsi p : ℕ} {Ψ : FilterSS nPsi p}
    {P : Matrix (Fin p) (Fin p) ℝ} {Δ : Seq → Seq → Prop} :
    SatisfiesHardIQC Ψ P Δ ↔
      ∀ x y : Seq, Δ x y → ∀ T : ℕ,
        0 ≤ ∑ t ∈ Finset.range T,
          Ψ.filterOut (pairVec x y) t ⬝ᵥ (P *ᵥ Ψ.filterOut (pairVec x y) t) := Iff.rfl

/-- Lifting matrix $\begin{pmatrix} C \\ 0 \end{pmatrix}$ feeding SISO plant states into the
two-channel IQC filter. -/
def cLift {n : ℕ} (G : SisoSS n) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun a j ↦ if a = 0 then G.C j else 0

/-- Definitional unfolding of `cLift`. -/
theorem cLift_def {n : ℕ} (G : SisoSS n) :
    cLift G = Matrix.of fun a j ↦ if a = 0 then G.C j else 0 := rfl

@[simp, grind =]
theorem cLift_apply {n : ℕ} (G : SisoSS n) (a : Fin 2) (j : Fin n) :
    cLift G a j = if a = 0 then G.C j else 0 := rfl

/-- Lifting vector $\begin{pmatrix} D \\ 1 \end{pmatrix}$ feeding the feedback input into the
two-channel IQC filter. -/
def dLift {n : ℕ} (G : SisoSS n) : Fin 2 → ℝ :=
  fun a ↦ if a = 0 then G.D else 1

/-- Definitional unfolding of `dLift`. -/
theorem dLift_def {n : ℕ} (G : SisoSS n) :
    dLift G = fun a ↦ if a = 0 then G.D else 1 := rfl

@[simp, grind =]
theorem dLift_apply {n : ℕ} (G : SisoSS n) (a : Fin 2) :
    dLift G a = if a = 0 then G.D else 1 := rfl

/-- State transition matrix $\mathcal{A}$ of the product realization $\Psi \begin{pmatrix} G \\
1 \end{pmatrix}$. -/
def prodA {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) :
    Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ :=
  Matrix.fromBlocks Ψ.A (Ψ.B * cLift G) 0 G.A

/-- Input vector $\mathcal{B}$ of the product realization $\Psi \begin{pmatrix} G \\
1 \end{pmatrix}$. -/
def prodB {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) :
    Fin nPsi ⊕ Fin n → ℝ :=
  Sum.elim (Ψ.B *ᵥ dLift G) G.B

/-- Output matrix $\mathcal{C}$ of the product realization $\Psi \begin{pmatrix} G \\
1 \end{pmatrix}$. -/
def prodC {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) :
    Matrix (Fin p) (Fin nPsi ⊕ Fin n) ℝ :=
  Matrix.of fun k ↦ Sum.elim (Ψ.C k) ((Ψ.D * cLift G) k)

/-- Feedthrough vector $\mathcal{D}$ of the product realization $\Psi \begin{pmatrix} G \\
1 \end{pmatrix}$. -/
def prodD {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) : Fin p → ℝ :=
  Ψ.D *ᵥ dLift G

/-- Definitional unfolding of `prodA`. -/
theorem prodA_def {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) :
    prodA Ψ G = Matrix.fromBlocks Ψ.A (Ψ.B * cLift G) 0 G.A := rfl

/-- Definitional unfolding of `prodB`. -/
theorem prodB_def {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) :
    prodB Ψ G = Sum.elim (Ψ.B *ᵥ dLift G) G.B := rfl

/-- Definitional unfolding of `prodC`. -/
theorem prodC_def {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) :
    prodC Ψ G = Matrix.of fun k ↦ Sum.elim (Ψ.C k) ((Ψ.D * cLift G) k) := rfl

/-- Definitional unfolding of `prodD`. -/
theorem prodD_def {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) :
    prodD Ψ G = Ψ.D *ᵥ dLift G := rfl

/-- Left factor $\begin{pmatrix} I & 0 \\ \mathcal{A} & \mathcal{B} \\
\mathcal{C} & \mathcal{D} \end{pmatrix}$ of the hard IQC dissipation LMI. -/
def hardIQCLMILeft {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) :
    Matrix (((Fin nPsi ⊕ Fin n) ⊕ (Fin nPsi ⊕ Fin n)) ⊕ Fin p)
      ((Fin nPsi ⊕ Fin n) ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun r j ↦ match r with
      | Sum.inl i => (1 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ) i j
      | Sum.inr i => prodA Ψ G i j)
    (Matrix.of fun r _ ↦ match r with
      | Sum.inl _ => 0
      | Sum.inr i => prodB Ψ G i)
    (prodC Ψ G)
    (Matrix.replicateCol Unit (prodD Ψ G))

/-- Definitional unfolding of `hardIQCLMILeft`. -/
theorem hardIQCLMILeft_def {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n) :
    hardIQCLMILeft Ψ G =
      Matrix.fromBlocks
        (Matrix.of fun r j ↦ match r with
          | Sum.inl i => (1 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ) i j
          | Sum.inr i => prodA Ψ G i j)
        (Matrix.of fun r _ ↦ match r with
          | Sum.inl _ => 0
          | Sum.inr i => prodB Ψ G i)
        (prodC Ψ G)
        (Matrix.replicateCol Unit (prodD Ψ G)) := rfl

/-- Middle block-diagonal matrix $\mathrm{diag}(-\mathcal{X}, \mathcal{X}, \Pi)$
of the hard IQC dissipation LMI. -/
def hardIQCLMIOuter {nPsi p n : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ) :
    Matrix (((Fin nPsi ⊕ Fin n) ⊕ (Fin nPsi ⊕ Fin n)) ⊕ Fin p)
      (((Fin nPsi ⊕ Fin n) ⊕ (Fin nPsi ⊕ Fin n)) ⊕ Fin p) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks (-𝒳) 0 0 𝒳) 0 0 P

/-- Definitional unfolding of `hardIQCLMIOuter`. -/
theorem hardIQCLMIOuter_def {nPsi p n : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ) :
    hardIQCLMIOuter P 𝒳 =
      Matrix.fromBlocks (Matrix.fromBlocks (-𝒳) 0 0 𝒳) 0 0 P := rfl

/-- Factored hard IQC dissipation LMI matrix $L^\top \mathrm{diag}(-\mathcal{X}, \mathcal{X},
\Pi) L$. -/
def hardIQCLMI {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (P : Matrix (Fin p) (Fin p) ℝ) (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ) :
    Matrix ((Fin nPsi ⊕ Fin n) ⊕ Unit) ((Fin nPsi ⊕ Fin n) ⊕ Unit) ℝ :=
  (hardIQCLMILeft Ψ G)ᵀ * hardIQCLMIOuter P 𝒳 * hardIQCLMILeft Ψ G

/-- Definitional unfolding of `hardIQCLMI`. -/
theorem hardIQCLMI_def {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (P : Matrix (Fin p) (Fin p) ℝ) (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ) :
    hardIQCLMI Ψ G P 𝒳 =
      (hardIQCLMILeft Ψ G)ᵀ * hardIQCLMIOuter P 𝒳 * hardIQCLMILeft Ψ G := rfl

private lemma hardIQCLMILeft_mulVec {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (η : Fin nPsi ⊕ Fin n → ℝ) (v : ℝ) :
    hardIQCLMILeft Ψ G *ᵥ Sum.elim η (fun _ ↦ v) =
      Sum.elim (Sum.elim η (prodA Ψ G *ᵥ η + v • prodB Ψ G))
        (prodC Ψ G *ᵥ η + v • prodD Ψ G) := by
  rw [hardIQCLMILeft, Matrix.fromBlocks_mulVec]
  ext r
  rcases r with (r | r) | r
  · simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [Matrix.mulVec, dotProduct, mul_comm v]
  · simp [Matrix.mulVec, dotProduct, mul_comm v]

/-- Expanded quadratic form identity for `hardIQCLMI Ψ G P 𝒳` at `Sum.elim η (fun _ ↦ v)`. -/
theorem hardIQCLMI_quadForm {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (P : Matrix (Fin p) (Fin p) ℝ) (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ)
    (η : Fin nPsi ⊕ Fin n → ℝ) (v : ℝ) :
    Sum.elim η (fun _ ↦ v) ⬝ᵥ (hardIQCLMI Ψ G P 𝒳 *ᵥ Sum.elim η (fun _ ↦ v)) =
      -(η ⬝ᵥ (𝒳 *ᵥ η)) +
        (prodA Ψ G *ᵥ η + v • prodB Ψ G) ⬝ᵥ (𝒳 *ᵥ (prodA Ψ G *ᵥ η + v • prodB Ψ G)) +
        (prodC Ψ G *ᵥ η + v • prodD Ψ G) ⬝ᵥ (P *ᵥ (prodC Ψ G *ᵥ η + v • prodD Ψ G)) := by
  have hmul :
      Sum.elim η (fun _ ↦ v) ⬝ᵥ (hardIQCLMI Ψ G P 𝒳 *ᵥ Sum.elim η (fun _ ↦ v)) =
        (hardIQCLMILeft Ψ G *ᵥ Sum.elim η (fun _ ↦ v)) ⬝ᵥ
          (hardIQCLMIOuter P 𝒳 *ᵥ (hardIQCLMILeft Ψ G *ᵥ Sum.elim η (fun _ ↦ v))) := by
    rw [hardIQCLMI_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hmul, hardIQCLMILeft_mulVec, hardIQCLMIOuter]
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block,
    Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, dotProduct_neg, zero_add, add_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Block action of the product output matrix `prodC Ψ G` on `Sum.elim ξPsi ξG`. -/
theorem prodC_mulVec {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (ξPsi : Fin nPsi → ℝ) (ξG : Fin n → ℝ) :
    prodC Ψ G *ᵥ Sum.elim ξPsi ξG = Ψ.C *ᵥ ξPsi + (Ψ.D * cLift G) *ᵥ ξG := by
  ext k
  simp [prodC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_le_young {ι : Type*} [Fintype ι] (ε : ℝ) (hε : 0 < ε) (a b : ι → ℝ) :
    2 * (a ⬝ᵥ b) ≤ ε * (a ⬝ᵥ a) + ε⁻¹ * (b ⬝ᵥ b) := by
  have hnn : 0 ≤ (√ε • a - (√ε)⁻¹ • b) ⬝ᵥ (√ε • a - (√ε)⁻¹ • b) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm b a] at hnn
  have h1 : √ε * (√ε * (a ⬝ᵥ a)) = ε * (a ⬝ᵥ a) := by
    rw [← mul_assoc, Real.mul_self_sqrt hε.le]
  have h2 : (√ε)⁻¹ * ((√ε)⁻¹ * (b ⬝ᵥ b)) = ε⁻¹ * (b ⬝ᵥ b) := by
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hε.le]
  have h3 : √ε * ((√ε)⁻¹ * (a ⬝ᵥ b)) = a ⬝ᵥ b := by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul]
  have h4 : (√ε)⁻¹ * (√ε * (a ⬝ᵥ b)) = a ⬝ᵥ b := by
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul]
  linarith [h1, h2, h3, h4, hnn]

private lemma mulVec_dotProduct_self_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (∑ i : ι, ∑ j : κ, (M i j) ^ 2) * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (M i) x

private lemma add_dotProduct_self_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  have hnn : 0 ≤ (a - b) ⬝ᵥ (a - b) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm b a] at hnn ⊢
  linarith

private lemma quadForm_perturb_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : M.IsSymm)
    (a δ : ι → ℝ) :
    (a + δ) ⬝ᵥ (M *ᵥ (a + δ)) = a ⬝ᵥ (M *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ δ)) + δ ⬝ᵥ (M *ᵥ δ) := by
  have hcross : δ ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ δ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcross]; ring

private lemma isSymm_of_posSemidef {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian i) j

private lemma sum_sq_le_one_of_posSemidef_of_trace_eq_one {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (htr : M.trace = 1) :
    ∑ i : ι, ∑ j : ι, (M i j) ^ 2 ≤ 1 := by
  classical
  have hdiag : ∀ i j : ι, (M i j) ^ 2 ≤ M i i * M j j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [sq]
    · have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * M i i + 2 * a * b * M i j + b ^ 2 * M j j := fun a b ↦ by
        let u : ι → ℝ := a • Pi.single i 1 + b • Pi.single j 1
        have h0 : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
          simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg u
        have hdot_u : ∀ v : ι → ℝ, u ⬝ᵥ v = a * v i + b * v j := fun v ↦ by
          simp [u, dotProduct, Pi.single_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
        have hmv_u : ∀ k : ι, (M *ᵥ u) k = a * M k i + b * M k j := fun k ↦ by
          rw [Matrix.mulVec, dotProduct_comm]; exact hdot_u (M k)
        rw [hdot_u (M *ᵥ u), hmv_u i, hmv_u j, (isSymm_of_posSemidef hM).apply i j] at h0
        linarith only [h0]
      have hii : 0 ≤ M i i := by simpa using hquad 1 0
      have hjj : 0 ≤ M j j := by simpa using hquad 0 1
      by_cases hjj0 : M j j = 0
      · have h0 := hquad (2 * M i j) (-(M i i + 1))
        rw [hjj0] at h0
        have hij0 : M i j = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith only [h0]) (sq_nonneg _))
        rw [hij0, hjj0]; simp
      · have hjj_pos : 0 < M j j := lt_of_le_of_ne hjj (Ne.symm hjj0)
        have h0 := hquad (M j j) (-M i j)
        have hfac : M j j * (M i i * M j j - (M i j) ^ 2) =
            (M j j) ^ 2 * M i i + 2 * M j j * (-M i j) * M i j + (-M i j) ^ 2 * M j j := by ring
        rw [← hfac] at h0
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 hjj_pos)
  calc ∑ i : ι, ∑ j : ι, (M i j) ^ 2
      ≤ ∑ i : ι, ∑ j : ι, M i i * M j j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hdiag i j
    _ = M.trace * M.trace := (Finset.sum_mul_sum _ _ _ _).symm
    _ = 1 := by rw [htr, one_mul]

private lemma mulVec_add_smul_dotProduct_self_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (b : ι → ℝ) (η : κ → ℝ) (v : ℝ) :
    (M *ᵥ η + v • b) ⬝ᵥ (M *ᵥ η + v • b) ≤
      (2 * (∑ i : ι, ∑ j : κ, (M i j) ^ 2) + 2 * (b ⬝ᵥ b) + 1) * (η ⬝ᵥ η + v ^ 2) := by
  have h1 := add_dotProduct_self_le (M *ᵥ η) (v • b)
  have h2 := mulVec_dotProduct_self_le M η
  have h3 : (v • b) ⬝ᵥ (v • b) = v ^ 2 * (b ⬝ᵥ b) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hM_nn : 0 ≤ ∑ i : ι, ∑ j : κ, (M i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hη_nn : 0 ≤ η ⬝ᵥ η := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  set C := 2 * (∑ i : ι, ∑ j : κ, (M i j) ^ 2) + 2 * (b ⬝ᵥ b) + 1
  nlinarith [h1, h2, h3, mul_le_mul_of_nonneg_right (show 2 * (∑ i, ∑ j, (M i j) ^ 2) ≤ C by
      dsimp [C]; linarith) hη_nn,
    mul_le_mul_of_nonneg_right (show 2 * (b ⬝ᵥ b) ≤ C by dsimp [C]; linarith) (sq_nonneg v)]

private lemma smul_add_smul_dotProduct_self_le {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (a b : ℝ) :
    (a • u + b • v) ⬝ᵥ (a • u + b • v) ≤
      (2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v)) * (a ^ 2 + b ^ 2) := by
  have h1 := add_dotProduct_self_le (a • u) (b • v)
  have h2 : (a • u) ⬝ᵥ (a • u) = a ^ 2 * (u ⬝ᵥ u) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have h3 : (b • v) ⬝ᵥ (b • v) = b ^ 2 * (v ⬝ᵥ v) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  nlinarith [h1, h2, h3, sq_nonneg a, sq_nonneg b]

/-- Uniform finite-horizon $\ell^2$-gain bound over all relations satisfying a hard IQC:
from a strict LMI certificate `hlmi`, there exists one gain `γ ≥ 0` independent of `Δ` valid
for every `Δ` with `SatisfiesHardIQC Ψ P Δ` and every solution of
`RelLureSolution (G.toCausalL2System hA) Δ u₁ u₂ e₁ e₂`. -/
theorem stabilityHard_gain {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (hA : G.A.IsSchurStable) (P : Matrix (Fin p) (Fin p) ℝ) (hP : P.IsSymm)
    (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ)
    (hlmi : (-hardIQCLMI Ψ G P 𝒳).PosDef) (h𝒳 : 𝒳.PosSemidef) (htr : 𝒳.trace = 1) :
    ∃ γ ≥ 0, ∀ (Δ : Seq → Seq → Prop), SatisfiesHardIQC Ψ P Δ →
      ∀ u₁ u₂ e₁ e₂ : Seq, RelLureSolution (G.toCausalL2System hA) Δ u₁ u₂ e₁ e₂ →
        ∀ T : ℕ,
          √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
            γ * √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) := by
  have hnorm_sq :
      ∀ x : ((Fin nPsi ⊕ Fin n) ⊕ Unit) → ℝ,
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ((Fin nPsi ⊕ Fin n) ⊕ Unit))‖ ^ 2 = x ⬝ᵥ x :=
    fun x ↦ by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  obtain ⟨μ, _, hμ_pos, _, hLMI_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds
      (X := Unit) (fun _ ↦ -hardIQCLMI Ψ G P 𝒳) continuous_const fun _ ↦ hlmi
  have hμ_vec : ∀ ζ : ((Fin nPsi ⊕ Fin n) ⊕ Unit) → ℝ,
      μ * (ζ ⬝ᵥ ζ) ≤ ζ ⬝ᵥ ((-hardIQCLMI Ψ G P 𝒳) *ᵥ ζ) := fun ζ ↦ by
    have h := (hLMI_bds () (WithLp.toLp 2 ζ)).1
    rwa [hnorm_sq, Matrix.toQuadraticForm'_apply] at h
  have hμ : ∀ η (v : ℝ),
      (prodA Ψ G *ᵥ η + v • prodB Ψ G) ⬝ᵥ (𝒳 *ᵥ (prodA Ψ G *ᵥ η + v • prodB Ψ G)) -
          η ⬝ᵥ (𝒳 *ᵥ η) +
          (prodC Ψ G *ᵥ η + v • prodD Ψ G) ⬝ᵥ (P *ᵥ (prodC Ψ G *ᵥ η + v • prodD Ψ G)) ≤
        -μ * (η ⬝ᵥ η + v ^ 2) := by
    intro η v
    have hbd := hμ_vec (Sum.elim η (fun _ ↦ v))
    rw [Matrix.neg_mulVec, dotProduct_neg, hardIQCLMI_quadForm] at hbd
    have hdot : Sum.elim η (fun _ : Unit ↦ v) ⬝ᵥ Sum.elim η (fun _ : Unit ↦ v) =
        η ⬝ᵥ η + v ^ 2 := by
      simp [dotProduct, sq]
    rw [hdot] at hbd
    linarith only [hbd]
  let C_AB : ℝ :=
    2 * (∑ i, ∑ j, (prodA Ψ G i j) ^ 2) + 2 * (prodB Ψ G ⬝ᵥ prodB Ψ G) + 1
  let C_CD : ℝ :=
    2 * (∑ i, ∑ j, (prodC Ψ G i j) ^ 2) + 2 * (prodD Ψ G ⬝ᵥ prodD Ψ G) + 1
  have hCAB_pos : 0 < C_AB := by
    have h1 : 0 ≤ ∑ i, ∑ j, (prodA Ψ G i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ prodB Ψ G ⬝ᵥ prodB Ψ G := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    dsimp [C_AB]; linarith only [h1, h2]
  have hCCD_pos : 0 < C_CD := by
    have h1 : 0 ≤ ∑ i, ∑ j, (prodC Ψ G i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ prodD Ψ G ⬝ᵥ prodD Ψ G := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    dsimp [C_CD]; linarith only [h1, h2]
  let ε₁ : ℝ := μ / (4 * C_AB)
  let ε₂ : ℝ := μ / (4 * C_CD)
  have hε₁_pos : 0 < ε₁ := div_pos hμ_pos (mul_pos (by norm_num) hCAB_pos)
  have hε₂_pos : 0 < ε₂ := div_pos hμ_pos (mul_pos (by norm_num) hCCD_pos)
  have hCX2_le : ∑ i, ∑ j, (𝒳 i j) ^ 2 ≤ 1 :=
    sum_sq_le_one_of_posSemidef_of_trace_eq_one h𝒳 htr
  let C_P2 : ℝ := ∑ i, ∑ j, (P i j) ^ 2
  have hCP2_nn : 0 ≤ C_P2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let δ₁ : Fin nPsi ⊕ Fin n → ℝ := Sum.elim (G.D • fun i ↦ Ψ.B i 0) G.B
  let δ₂ : Fin nPsi ⊕ Fin n → ℝ := Sum.elim (fun i ↦ Ψ.B i 0) 0
  let r₁ : Fin p → ℝ := G.D • fun k ↦ Ψ.D k 0
  let r₂ : Fin p → ℝ := fun k ↦ Ψ.D k 0
  let C_δ : ℝ := 2 * (δ₁ ⬝ᵥ δ₁) + 2 * (δ₂ ⬝ᵥ δ₂)
  let C_r : ℝ := 2 * (r₁ ⬝ᵥ r₁) + 2 * (r₂ ⬝ᵥ r₂)
  have hCδ_nn : 0 ≤ C_δ := by
    have h1 : 0 ≤ δ₁ ⬝ᵥ δ₁ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ δ₂ ⬝ᵥ δ₂ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    dsimp [C_δ]; linarith only [h1, h2]
  have hCr_nn : 0 ≤ C_r := by
    have h1 : 0 ≤ r₁ ⬝ᵥ r₁ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ r₂ ⬝ᵥ r₂ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    dsimp [C_r]; linarith only [h1, h2]
  let C_u : ℝ := (ε₁⁻¹ + 1) * C_δ + (ε₂⁻¹ * C_P2 + (1 + C_P2) / 2) * C_r
  have hCu_nn : 0 ≤ C_u := by positivity
  let Cy : ℝ := √(2 * C_u / μ)
  have hCy_nn : 0 ≤ Cy := Real.sqrt_nonneg _
  let γ1 : ℝ := Cy + 1
  let γ2 : ℝ := ‖(G.toCausalL2System hA).op‖ * γ1 + 1
  let γ : ℝ := γ1 + γ2
  have hγ1_nn : 0 ≤ γ1 := by positivity
  have hγ2_nn : 0 ≤ γ2 := by positivity
  have hγ_nn : 0 ≤ γ := by positivity
  refine ⟨γ, hγ_nn, fun Δ hΔ u₁ u₂ e₁ e₂ hsol T ↦ ?_⟩
  rcases hsol with ⟨he₂_ext, hrel⟩
  have he₂ : e₂ = G.outSeq e₁ + u₂ := by
    rwa [G.toCausalL2System_ext_eq hA] at he₂_ext
  let y : Seq := e₁ - u₁
  let ξG := G.stateSeq e₁
  let ξPsi := Ψ.filterState (pairVec e₂ y)
  let η : ℕ → Fin nPsi ⊕ Fin n → ℝ := fun t ↦ Sum.elim (ξPsi t) (ξG t)
  let z := Ψ.filterOut (pairVec e₂ y)
  have hstep_ineq : ∀ t : ℕ,
      η (t + 1) ⬝ᵥ (𝒳 *ᵥ η (t + 1)) - η t ⬝ᵥ (𝒳 *ᵥ η t) + z t ⬝ᵥ (P *ᵥ z t) ≤
        -(μ / 2) * (η t ⬝ᵥ η t + (y t) ^ 2) + C_u * ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by
    intro t
    let ηt := prodA Ψ G *ᵥ η t + y t • prodB Ψ G
    let zt := prodC Ψ G *ᵥ η t + y t • prodD Ψ G
    let δη : Fin nPsi ⊕ Fin n → ℝ := u₁ t • δ₁ + u₂ t • δ₂
    let δz : Fin p → ℝ := u₁ t • r₁ + u₂ t • r₂
    have he2_t : e₂ t = G.C ⬝ᵥ ξG t + G.D * y t + (G.D * u₁ t + u₂ t) := by
      have hy_t : e₁ t = y t + u₁ t := by simp [y]
      rw [he₂, Pi.add_apply, SisoSS.outSeq_apply]
      change G.C ⬝ᵥ ξG t + G.D * e₁ t + u₂ t = _
      rw [hy_t]; ring
    have hw_t : pairVec e₂ y t =
        (cLift G *ᵥ ξG t + y t • dLift G) +
          (G.D * u₁ t + u₂ t) • (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0) := by
      ext a; fin_cases a <;> simp [cLift, dLift, Matrix.mulVec, dotProduct, he2_t]; ring
    have hη_succ : η (t + 1) = ηt + δη := by
      ext s
      have he1_t : e₁ t = y t + u₁ t := by simp [y]
      have hBcol : Ψ.B *ᵥ (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0) = fun i ↦ Ψ.B i 0 := by
        ext i; simp [Matrix.mulVec, dotProduct]
      cases s with
      | inl i =>
        have hA_inl : (prodA Ψ G *ᵥ η t) (Sum.inl i) =
            (Ψ.A *ᵥ ξPsi t) i + (Ψ.B *ᵥ (cLift G *ᵥ ξG t)) i := by
          simp only [η, prodA, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
            Sum.elim_comp_inr, Pi.add_apply, Matrix.mulVec_mulVec]
        simp only [η, Sum.elim_inl, ξPsi, FilterSS.filterState_succ, hw_t, Matrix.mulVec_add,
          Matrix.mulVec_smul, hBcol, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ηt, prodB, δη,
          δ₁, δ₂, hA_inl]
        ring
      | inr j =>
        simp only [η, Sum.elim_inr, ξG, SisoSS.stateSeq_succ, he1_t, ηt, prodA,
          Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inr, prodB,
          Sum.elim_inr, δη, δ₁, δ₂, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        ring
    have hz_t : z t = zt + δz := by
      have hDcol : Ψ.D *ᵥ (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0) = fun k ↦ Ψ.D k 0 := by
        ext k; simp [Matrix.mulVec, dotProduct]
      have hC_eval : prodC Ψ G *ᵥ η t = Ψ.C *ᵥ ξPsi t + Ψ.D *ᵥ (cLift G *ᵥ ξG t) := by
        simpa [η, Matrix.mulVec_mulVec] using prodC_mulVec Ψ G (ξPsi t) (ξG t)
      ext k
      simp only [z, FilterSS.filterOut_apply, hw_t, Matrix.mulVec_add, Matrix.mulVec_smul, hDcol,
        zt, hC_eval, prodD, δz, r₁, r₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hηt_norm : ηt ⬝ᵥ ηt ≤ C_AB * (η t ⬝ᵥ η t + (y t) ^ 2) :=
      mulVec_add_smul_dotProduct_self_le (prodA Ψ G) (prodB Ψ G) (η t) (y t)
    have hzt_norm : zt ⬝ᵥ zt ≤ C_CD * (η t ⬝ᵥ η t + (y t) ^ 2) :=
      mulVec_add_smul_dotProduct_self_le (prodC Ψ G) (prodD Ψ G) (η t) (y t)
    have hδη_norm : δη ⬝ᵥ δη ≤ C_δ * ((u₁ t) ^ 2 + (u₂ t) ^ 2) :=
      smul_add_smul_dotProduct_self_le δ₁ δ₂ (u₁ t) (u₂ t)
    have hδz_norm : δz ⬝ᵥ δz ≤ C_r * ((u₁ t) ^ 2 + (u₂ t) ^ 2) :=
      smul_add_smul_dotProduct_self_le r₁ r₂ (u₁ t) (u₂ t)
    have hXmv : (𝒳 *ᵥ δη) ⬝ᵥ (𝒳 *ᵥ δη) ≤ δη ⬝ᵥ δη := by
      have h1 := mulVec_dotProduct_self_le 𝒳 δη
      have hδη_nn : 0 ≤ δη ⬝ᵥ δη := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hCX2_le hδη_nn)
    have hc1 : 2 * (ηt ⬝ᵥ (𝒳 *ᵥ δη)) ≤
        (μ / 4) * (η t ⬝ᵥ η t + (y t) ^ 2) + ε₁⁻¹ * (δη ⬝ᵥ δη) := by
      have hy := (dotProduct_le_young ε₁ hε₁_pos ηt (𝒳 *ᵥ δη)).trans
        (add_le_add
          (mul_le_mul_of_nonneg_left hηt_norm hε₁_pos.le)
          (mul_le_mul_of_nonneg_left hXmv (inv_nonneg.mpr hε₁_pos.le)))
      have hε1_eq : ε₁ * C_AB = μ / 4 := by
        dsimp [ε₁]; field_simp [hCAB_pos.ne']
      rwa [← mul_assoc, hε1_eq] at hy
    have hc2 : 2 * (zt ⬝ᵥ (P *ᵥ δz)) ≤
        (μ / 4) * (η t ⬝ᵥ η t + (y t) ^ 2) + ε₂⁻¹ * C_P2 * (δz ⬝ᵥ δz) := by
      have hy := (dotProduct_le_young ε₂ hε₂_pos zt (P *ᵥ δz)).trans
        (add_le_add
          (mul_le_mul_of_nonneg_left hzt_norm hε₂_pos.le)
          (mul_le_mul_of_nonneg_left (mulVec_dotProduct_self_le P δz) (inv_nonneg.mpr hε₂_pos.le)))
      have hε2_eq : ε₂ * C_CD = μ / 4 := by
        dsimp [ε₂]; field_simp [hCCD_pos.ne']
      rwa [← mul_assoc, hε2_eq, ← mul_assoc] at hy
    have hq1 : δη ⬝ᵥ (𝒳 *ᵥ δη) ≤ 1 * (δη ⬝ᵥ δη) := by
      have hy := dotProduct_le_young 1 zero_lt_one δη (𝒳 *ᵥ δη)
      linarith only [hy, hXmv]
    have hq2 : δz ⬝ᵥ (P *ᵥ δz) ≤ ((1 + C_P2) / 2) * (δz ⬝ᵥ δz) := by
      have hy := dotProduct_le_young 1 zero_lt_one δz (P *ᵥ δz)
      have hmv : (P *ᵥ δz) ⬝ᵥ (P *ᵥ δz) ≤ C_P2 * (δz ⬝ᵥ δz) := mulVec_dotProduct_self_le P δz
      linarith only [hy, hmv]
    rw [hη_succ, hz_t, quadForm_perturb_le 𝒳 (isSymm_of_posSemidef h𝒳) ηt δη,
      quadForm_perturb_le P hP zt δz]
    have hbase : ηt ⬝ᵥ (𝒳 *ᵥ ηt) - η t ⬝ᵥ (𝒳 *ᵥ η t) + zt ⬝ᵥ (P *ᵥ zt) ≤
        -μ * (η t ⬝ᵥ η t + (y t) ^ 2) := hμ (η t) (y t)
    have hδη_tot : ε₁⁻¹ * (δη ⬝ᵥ δη) + 1 * (δη ⬝ᵥ δη) ≤
        (ε₁⁻¹ + 1) * (C_δ * ((u₁ t) ^ 2 + (u₂ t) ^ 2)) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left hδη_norm (by positivity)
    have hδz_tot : ε₂⁻¹ * C_P2 * (δz ⬝ᵥ δz) + ((1 + C_P2) / 2) * (δz ⬝ᵥ δz) ≤
        (ε₂⁻¹ * C_P2 + (1 + C_P2) / 2) * (C_r * ((u₁ t) ^ 2 + (u₂ t) ^ 2)) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left hδz_norm (by positivity)
    calc ηt ⬝ᵥ (𝒳 *ᵥ ηt) + 2 * (ηt ⬝ᵥ (𝒳 *ᵥ δη)) + δη ⬝ᵥ (𝒳 *ᵥ δη) - η t ⬝ᵥ (𝒳 *ᵥ η t) +
          (zt ⬝ᵥ (P *ᵥ zt) + 2 * (zt ⬝ᵥ (P *ᵥ δz)) + δz ⬝ᵥ (P *ᵥ δz))
        = (ηt ⬝ᵥ (𝒳 *ᵥ ηt) - η t ⬝ᵥ (𝒳 *ᵥ η t) + zt ⬝ᵥ (P *ᵥ zt)) +
            (2 * (ηt ⬝ᵥ (𝒳 *ᵥ δη)) + δη ⬝ᵥ (𝒳 *ᵥ δη)) +
            (2 * (zt ⬝ᵥ (P *ᵥ δz)) + δz ⬝ᵥ (P *ᵥ δz)) := by ring
      _ ≤ -μ * (η t ⬝ᵥ η t + (y t) ^ 2) +
            ((μ / 4) * (η t ⬝ᵥ η t + (y t) ^ 2) +
              (ε₁⁻¹ * (δη ⬝ᵥ δη) + 1 * (δη ⬝ᵥ δη))) +
            ((μ / 4) * (η t ⬝ᵥ η t + (y t) ^ 2) +
              (ε₂⁻¹ * C_P2 * (δz ⬝ᵥ δz) + ((1 + C_P2) / 2) * (δz ⬝ᵥ δz))) := by
          linarith only [hbase, hc1, hc2, hq1, hq2]
      _ ≤ -(μ / 2) * (η t ⬝ᵥ η t + (y t) ^ 2) +
            ((ε₁⁻¹ + 1) * (C_δ * ((u₁ t) ^ 2 + (u₂ t) ^ 2)) +
              (ε₂⁻¹ * C_P2 + (1 + C_P2) / 2) * (C_r * ((u₁ t) ^ 2 + (u₂ t) ^ 2))) := by
          linarith only [hδη_tot, hδz_tot]
      _ = -(μ / 2) * (η t ⬝ᵥ η t + (y t) ^ 2) + C_u * ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by
          dsimp [C_u]; ring
  have hsum_ineq :
      (∑ t ∈ Finset.range T, (η (t + 1) ⬝ᵥ (𝒳 *ᵥ η (t + 1)) - η t ⬝ᵥ (𝒳 *ᵥ η t))) +
          ∑ t ∈ Finset.range T, z t ⬝ᵥ (P *ᵥ z t) ≤
        -(μ / 2) * ∑ t ∈ Finset.range T, (η t ⬝ᵥ η t + (y t) ^ 2) +
          C_u * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simpa [mul_add] using hstep_ineq t
  have htele : (∑ t ∈ Finset.range T, (η (t + 1) ⬝ᵥ (𝒳 *ᵥ η (t + 1)) - η t ⬝ᵥ (𝒳 *ᵥ η t))) =
      η T ⬝ᵥ (𝒳 *ᵥ η T) := by
    rw [Finset.sum_range_sub (fun t ↦ η t ⬝ᵥ (𝒳 *ᵥ η t)) T]
    have hη0 : η 0 = 0 := by ext s; cases s <;> rfl
    simp [hη0]
  have hterm_nonneg : 0 ≤ η T ⬝ᵥ (𝒳 *ᵥ η T) := by
    simpa only [star_trivial] using h𝒳.dotProduct_mulVec_nonneg (η T)
  have hiqc_nonneg : 0 ≤ ∑ t ∈ Finset.range T, z t ⬝ᵥ (P *ᵥ z t) := hΔ e₂ y hrel T
  have hy_sum_le : ∑ t ∈ Finset.range T, (y t) ^ 2 ≤
      (2 * C_u / μ) * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by
    have hpos : (μ / 2) * ∑ t ∈ Finset.range T, (y t) ^ 2 ≤
        (μ / 2) * ∑ t ∈ Finset.range T, (η t ⬝ᵥ η t + (y t) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    rw [htele] at hsum_ineq
    have hmul : (μ / 2) * ∑ t ∈ Finset.range T, (y t) ^ 2 ≤
        C_u * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / μ)
    have hleft : (2 / μ) * ((μ / 2) * ∑ t ∈ Finset.range T, (y t) ^ 2) =
        ∑ t ∈ Finset.range T, (y t) ^ 2 := by field_simp [hμ_pos.ne']
    have hright : (2 / μ) * (C_u * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2)) =
        (2 * C_u / μ) * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by ring
    rwa [hleft, hright] at hdiv
  rw [← norm_sq_truncL2 T y, Finset.sum_add_distrib, ← norm_sq_truncL2 T u₁,
    ← norm_sq_truncL2 T u₂] at hy_sum_le
  set uNorm : ℝ := √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2)
  have huNorm_nn : 0 ≤ uNorm := Real.sqrt_nonneg _
  have hu1_le : ‖truncL2 T u₁‖ ≤ uNorm :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hu2_le : ‖truncL2 T u₂‖ ≤ uNorm :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hy_le : ‖truncL2 T y‖ ≤ Cy * uNorm := by
    have hsq : ‖truncL2 T y‖ ^ 2 ≤ (Cy * uNorm) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      exact hy_sum_le
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hCy_nn huNorm_nn)]
    exact Real.sqrt_le_sqrt hsq
  have he1_le : ‖truncL2 T e₁‖ ≤ γ1 * uNorm := by
    have hdecomp : truncL2 T e₁ = truncL2 T y + truncL2 T u₁ := by
      ext t; by_cases ht : t < T <;> simp [ht, y]
    calc ‖truncL2 T e₁‖ = ‖truncL2 T y + truncL2 T u₁‖ := by rw [hdecomp]
      _ ≤ ‖truncL2 T y‖ + ‖truncL2 T u₁‖ := norm_add_le _ _
      _ ≤ Cy * uNorm + uNorm := add_le_add hy_le hu1_le
      _ = γ1 * uNorm := by dsimp [γ1]; ring
  have he2_le : ‖truncL2 T e₂‖ ≤ γ2 * uNorm := by
    have hdecomp : truncL2 T e₂ = truncL2 T ((G.toCausalL2System hA).ext e₁) + truncL2 T u₂ := by
      rw [← truncL2_add, ← he₂_ext]
    calc ‖truncL2 T e₂‖
        = ‖truncL2 T ((G.toCausalL2System hA).ext e₁) + truncL2 T u₂‖ := by rw [hdecomp]
      _ ≤ ‖truncL2 T ((G.toCausalL2System hA).ext e₁)‖ + ‖truncL2 T u₂‖ := norm_add_le _ _
      _ ≤ ‖(G.toCausalL2System hA).op‖ * ‖truncL2 T e₁‖ + ‖truncL2 T u₂‖ :=
          add_le_add ((G.toCausalL2System hA).norm_truncL2_ext_le T e₁) le_rfl
      _ ≤ ‖(G.toCausalL2System hA).op‖ * (γ1 * uNorm) + uNorm :=
          add_le_add (mul_le_mul_of_nonneg_left he1_le (norm_nonneg _)) hu2_le
      _ = γ2 * uNorm := by dsimp [γ2]; ring
  have hsum_sqrt : √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
      ‖truncL2 T e₁‖ + ‖truncL2 T e₂‖ := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
    nlinarith [norm_nonneg (truncL2 T e₁), norm_nonneg (truncL2 T e₂)]
  exact hsum_sqrt.trans ((add_le_add he1_le he2_le).trans_eq (by dsimp [γ]; ring))

/-- Robust stability theorem for static nonlinearity classes `ΔClass` via hard IQCs:
if every `φ ∈ ΔClass` is well-posed and `staticRel φ` satisfies the hard IQC defined by `(Ψ, P)`
and the dissipation LMI holds, then `(G, ΔClass)` is robustly stable. -/
theorem stabilityHard {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (hA : G.A.IsSchurStable) (P : Matrix (Fin p) (Fin p) ℝ) (hP : P.IsSymm)
    {ΔClass : Set (ℝ → Set ℝ)}
    (hwp : ∀ φ ∈ ΔClass, IsWellPosedFor (G.toCausalL2System hA) φ)
    (hIQC : ∀ φ ∈ ΔClass, SatisfiesHardIQC Ψ P (staticRel φ))
    (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ)
    (hlmi : (-hardIQCLMI Ψ G P 𝒳).PosDef) (h𝒳 : 𝒳.PosSemidef) (htr : 𝒳.trace = 1) :
    IsRobustlyStable (G.toCausalL2System hA) ΔClass := by
  obtain ⟨γ, hγ, hbound⟩ := stabilityHard_gain Ψ G hA P hP 𝒳 hlmi h𝒳 htr
  refine ⟨hwp, γ, hγ, 0, le_rfl, fun φ hφ u₁ u₂ e₁ e₂ hsol T ↦ ?_⟩
  simpa using hbound (staticRel φ) (hIQC φ hφ) u₁ u₂ e₁ e₂ hsol T

/-- Single-relation existence and finite-gain bound under well-posedness and a hard IQC
certificate. -/
theorem isWellPosedForRel_gain {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (hA : G.A.IsSchurStable) (P : Matrix (Fin p) (Fin p) ℝ) (hP : P.IsSymm)
    {Δ : Seq → Seq → Prop} (hΔ : SatisfiesHardIQC Ψ P Δ)
    (hwp : IsWellPosedForRel (G.toCausalL2System hA) Δ)
    (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ)
    (hlmi : (-hardIQCLMI Ψ G P 𝒳).PosDef) (h𝒳 : 𝒳.PosSemidef) (htr : 𝒳.trace = 1) :
    ∃ γ ≥ 0, ∀ u₁ u₂ : Seq, ∃ e₁ e₂ : Seq,
      RelLureSolution (G.toCausalL2System hA) Δ u₁ u₂ e₁ e₂ ∧
        ∀ T : ℕ,
          √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
            γ * √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) := by
  obtain ⟨γ, hγ, hbound⟩ := stabilityHard_gain Ψ G hA P hP 𝒳 hlmi h𝒳 htr
  refine ⟨γ, hγ, fun u₁ u₂ ↦ ?_⟩
  obtain ⟨⟨e₁, e₂⟩, hsol, _⟩ := hwp.1 u₁ u₂
  exact ⟨e₁, e₂, hsol, fun T ↦ hbound Δ hΔ u₁ u₂ e₁ e₂ hsol T⟩

/-- Single-relation stability theorem via hard IQCs: if `Δ` satisfies the hard IQC `(Ψ, P)`,
the dissipation LMI holds, and the feedback interconnection is well-posed, then it is well-posed
and $\ell^2$-gain stable. -/
theorem stabilityHard_rel {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (hA : G.A.IsSchurStable) (P : Matrix (Fin p) (Fin p) ℝ) (hP : P.IsSymm)
    {Δ : Seq → Seq → Prop} (hΔ : SatisfiesHardIQC Ψ P Δ)
    (hwp : IsWellPosedForRel (G.toCausalL2System hA) Δ)
    (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ)
    (hlmi : (-hardIQCLMI Ψ G P 𝒳).PosDef) (h𝒳 : 𝒳.PosSemidef) (htr : 𝒳.trace = 1) :
    IsWellPosedForRel (G.toCausalL2System hA) Δ ∧
      ∃ γ ≥ 0, ∀ u₁ u₂ e₁ e₂ : Seq,
        RelLureSolution (G.toCausalL2System hA) Δ u₁ u₂ e₁ e₂ →
          ∀ T : ℕ,
            √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
              γ * √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) := by
  obtain ⟨γ, hγ, hbound⟩ := stabilityHard_gain Ψ G hA P hP 𝒳 hlmi h𝒳 htr
  exact ⟨hwp, γ, hγ, fun u₁ u₂ e₁ e₂ hsol T ↦ hbound Δ hΔ u₁ u₂ e₁ e₂ hsol T⟩

end HardIQCTheory

/-! ### Section 3: Delay-line filter `Ψ_N`, Lemma 4, and Corollary 1 -/

section DelayFilter

/-- State-space realization of the `N`-tap delay-line filter $\Psi_N$ stacking the current and
`N - 1` delayed values of both input channels `(x, y)`. -/
def delayFilterSS (N : ℕ) : FilterSS (2 * (N - 1)) (2 * N) where
  A := Matrix.of fun i j ↦
    let m := N - 1
    if (i.val < m ∧ j.val < m ∧ i.val = j.val + 1) ∨
        (m ≤ i.val ∧ m ≤ j.val ∧ i.val = j.val + 1) then 1 else 0
  B := Matrix.of fun i a ↦
    let m := N - 1
    if (a = 0 ∧ i.val = 0) ∨ (a = 1 ∧ i.val = m) then 1 else 0
  C := Matrix.of fun i j ↦
    let m := N - 1
    if (i.val < N ∧ j.val < m ∧ i.val = j.val + 1) ∨
        (N ≤ i.val ∧ m ≤ j.val ∧ i.val - N = j.val - m + 1) then 1 else 0
  D := Matrix.of fun i a ↦
    if (a = 0 ∧ i.val = 0) ∨ (a = 1 ∧ i.val = N) then 1 else 0

/-- Definitional unfolding of `delayFilterSS`. -/
theorem delayFilterSS_def (N : ℕ) :
    delayFilterSS N =
      { A := Matrix.of fun i j ↦
          let m := N - 1
          if (i.val < m ∧ j.val < m ∧ i.val = j.val + 1) ∨
              (m ≤ i.val ∧ m ≤ j.val ∧ i.val = j.val + 1) then 1 else 0
        B := Matrix.of fun i a ↦
          let m := N - 1
          if (a = 0 ∧ i.val = 0) ∨ (a = 1 ∧ i.val = m) then 1 else 0
        C := Matrix.of fun i j ↦
          let m := N - 1
          if (i.val < N ∧ j.val < m ∧ i.val = j.val + 1) ∨
              (N ≤ i.val ∧ m ≤ j.val ∧ i.val - N = j.val - m + 1) then 1 else 0
        D := Matrix.of fun i a ↦
          if (a = 0 ∧ i.val = 0) ∨ (a = 1 ∧ i.val = N) then 1 else 0 } := rfl

/-- Entrywise state-matrix formula for `delayFilterSS`. -/
@[simp]
theorem delayFilterSS_A_apply (N : ℕ) (i j : Fin (2 * (N - 1))) :
    (delayFilterSS N).A i j =
      let m := N - 1
      if (i.val < m ∧ j.val < m ∧ i.val = j.val + 1) ∨
          (m ≤ i.val ∧ m ≤ j.val ∧ i.val = j.val + 1) then 1 else 0 := rfl

/-- Entrywise input-matrix formula for `delayFilterSS`. -/
@[simp]
theorem delayFilterSS_B_apply (N : ℕ) (i : Fin (2 * (N - 1))) (a : Fin 2) :
    (delayFilterSS N).B i a =
      let m := N - 1
      if (a = 0 ∧ i.val = 0) ∨ (a = 1 ∧ i.val = m) then 1 else 0 := rfl

/-- Entrywise output-matrix formula for `delayFilterSS`. -/
@[simp]
theorem delayFilterSS_C_apply (N : ℕ) (i : Fin (2 * N)) (j : Fin (2 * (N - 1))) :
    (delayFilterSS N).C i j =
      let m := N - 1
      if (i.val < N ∧ j.val < m ∧ i.val = j.val + 1) ∨
          (N ≤ i.val ∧ m ≤ j.val ∧ i.val - N = j.val - m + 1) then 1 else 0 := rfl

/-- Entrywise feedthrough-matrix formula for `delayFilterSS`. -/
@[simp]
theorem delayFilterSS_D_apply (N : ℕ) (i : Fin (2 * N)) (a : Fin 2) :
    (delayFilterSS N).D i a =
      if (a = 0 ∧ i.val = 0) ∨ (a = 1 ∧ i.val = N) then 1 else 0 := rfl

/-- Zero-padded finite-horizon lag window `(x_t, x_{t-1}, ..., x_{t-N+1})`. -/
def lagWindow (N : ℕ) (x : Seq) (t : ℕ) : Fin N → ℝ :=
  fun k ↦ if k.val ≤ t then x (t - k.val) else 0

/-- Definitional unfolding of `lagWindow`. -/
theorem lagWindow_def (N : ℕ) (x : Seq) (t : ℕ) :
    lagWindow N x t = fun k ↦ if k.val ≤ t then x (t - k.val) else 0 := rfl

/-- Entrywise evaluation of `lagWindow`. -/
@[simp, grind =]
theorem lagWindow_apply (N : ℕ) (x : Seq) (t : ℕ) (k : Fin N) :
    lagWindow N x t k = if k.val ≤ t then x (t - k.val) else 0 := rfl

/-- Canonical equivalence identifying `Fin N ⊕ Fin N` with `Fin (2 * N)`. -/
def blockEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Index calculation for `blockEquiv N (Sum.inl i)`. -/
@[simp]
theorem blockEquiv_inl {N : ℕ} (i : Fin N) :
    (blockEquiv N (Sum.inl i)).val = i.val := by
  simp [blockEquiv]

/-- Index calculation for `blockEquiv N (Sum.inr i)`. -/
@[simp]
theorem blockEquiv_inr {N : ℕ} (i : Fin N) :
    (blockEquiv N (Sum.inr i)).val = N + i.val := by
  simp [blockEquiv, Nat.add_comm]

/-- Inverse of `blockEquiv` on the lower block `j.val < N`. -/
theorem blockEquiv_symm_of_lt {N : ℕ} {j : Fin (2 * N)} (hj : j.val < N) :
    (blockEquiv N).symm j = Sum.inl ⟨j.val, hj⟩ :=
  (blockEquiv N).symm_apply_eq.mpr (Fin.ext (by simp))

/-- Inverse of `blockEquiv` on the upper block `N ≤ j.val`. -/
theorem blockEquiv_symm_of_le {N : ℕ} {j : Fin (2 * N)} (hj : N ≤ j.val) :
    (blockEquiv N).symm j = Sum.inr ⟨j.val - N, by omega⟩ :=
  (blockEquiv N).symm_apply_eq.mpr (Fin.ext (by simp; omega))

/-- Reindexing a `Fin N ⊕ Fin N` block matrix to `Fin (2 * N)` via `blockEquiv N`. -/
def reindexBlockMat {N : ℕ} (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.reindex (blockEquiv N) (blockEquiv N) P

/-- Definitional unfolding of `reindexBlockMat`. -/
theorem reindexBlockMat_def {N : ℕ} (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    reindexBlockMat P = Matrix.reindex (blockEquiv N) (blockEquiv N) P := rfl

/-- Entrywise evaluation of `reindexBlockMat`. -/
@[simp]
theorem reindexBlockMat_apply {N : ℕ} (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (i j : Fin (2 * N)) :
    reindexBlockMat P i j = P ((blockEquiv N).symm i) ((blockEquiv N).symm j) := rfl

/-- Reindexing preserves matrix symmetry. -/
theorem reindexBlockMat_isSymm {N : ℕ} {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hP : P.IsSymm) : (reindexBlockMat P).IsSymm := by
  ext i j
  exact hP.apply ((blockEquiv N).symm i) ((blockEquiv N).symm j)

/-- Quadratic form identity for `reindexBlockMat P`. -/
theorem reindexBlockMat_quadForm {N : ℕ} (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (z : Fin N ⊕ Fin N → ℝ) :
    (z ∘ (blockEquiv N).symm) ⬝ᵥ (reindexBlockMat P *ᵥ (z ∘ (blockEquiv N).symm)) =
      z ⬝ᵥ (P *ᵥ z) := by
  simp only [dotProduct, Matrix.mulVec, reindexBlockMat_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Function.comp_apply]
  rw [← (blockEquiv N).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [← (blockEquiv N).symm.sum_comp]

private lemma delayFilterSS_B_mulVec (N : ℕ) (x y : Seq) (t : ℕ) (i : Fin (2 * (N - 1))) :
    ((delayFilterSS N).B *ᵥ pairVec x y t) i =
      (if i.val = 0 then x t else 0) + (if i.val = N - 1 then y t else 0) := by
  have hiLt := i.isLt
  have h0 : (delayFilterSS N).B i 0 = if i.val = 0 then 1 else 0 := by
    by_cases h : i.val = 0 <;> simp [delayFilterSS, h]
  have h1 : (delayFilterSS N).B i 1 = if i.val = N - 1 then 1 else 0 := by
    by_cases h : i.val = N - 1 <;> simp [delayFilterSS, h]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, pairVec_apply, pairVec_apply]
  split_ifs <;> first | omega | ring

private lemma delayFilterSS_D_mulVec (N : ℕ) (x y : Seq) (t : ℕ) (i : Fin (2 * N)) :
    ((delayFilterSS N).D *ᵥ pairVec x y t) i =
      (if i.val = 0 then x t else 0) + (if i.val = N then y t else 0) := by
  have hiLt := i.isLt
  have h0 : (delayFilterSS N).D i 0 = if i.val = 0 then 1 else 0 := by
    by_cases h : i.val = 0 <;> simp [delayFilterSS, h]
  have h1 : (delayFilterSS N).D i 1 = if i.val = N then 1 else 0 := by
    by_cases h : i.val = N <;> simp [delayFilterSS, h]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, pairVec_apply, pairVec_apply]
  split_ifs <;> first | omega | ring

private lemma delayFilterSS_A_mulVec_zero {N : ℕ} (v : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi : i.val = 0 ∨ i.val = N - 1) :
    ((delayFilterSS N).A *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [delayFilterSS, Matrix.of_apply]
  rw [ite_eq_right (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega), zero_mul]

private lemma delayFilterSS_A_mulVec_succ {N : ℕ} (v : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * (N - 1))} (hi0 : i.val ≠ 0) (him : i.val ≠ N - 1) :
    ((delayFilterSS N).A *ᵥ v) i = v ⟨i.val - 1, by omega⟩ := by
  let k : Fin (2 * (N - 1)) := ⟨i.val - 1, by omega⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · simp only [delayFilterSS_A_apply]; dsimp only [k]
    by_cases hlt : i.val < N - 1
    · rw [ite_eq_left (Or.inl ⟨hlt, by omega, by omega⟩), one_mul]
    · rw [ite_eq_left (Or.inr ⟨by omega, by omega, by omega⟩), one_mul]
  · intro j _ hjk
    have h0 : (delayFilterSS N).A i j = 0 := by
      simp only [delayFilterSS_A_apply]
      exact ite_eq_right (by
        rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> exact hjk (Fin.ext (by dsimp [k]; omega)))
    rw [h0, zero_mul]
  · intro hnk; exact absurd (Finset.mem_univ k) hnk

private lemma delayFilterSS_C_mulVec_zero {N : ℕ} (v : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * N)} (hi : i.val = 0 ∨ i.val = N) :
    ((delayFilterSS N).C *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [delayFilterSS, Matrix.of_apply]
  rw [ite_eq_right (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega), zero_mul]

private lemma delayFilterSS_C_mulVec_lt {N : ℕ} (v : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * N)} (hiN : i.val < N) (hi0 : i.val ≠ 0) :
    ((delayFilterSS N).C *ᵥ v) i = v ⟨i.val - 1, by omega⟩ := by
  let k : Fin (2 * (N - 1)) := ⟨i.val - 1, by omega⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · simp only [delayFilterSS_C_apply]; dsimp only [k]
    rw [ite_eq_left (Or.inl ⟨hiN, by omega, by omega⟩), one_mul]
  · intro j _ hjk
    have h0 : (delayFilterSS N).C i j = 0 := by
      simp only [delayFilterSS_C_apply]
      exact ite_eq_right (by
        rintro (⟨_, _, _⟩ | ⟨_, _⟩) <;> [exact hjk (Fin.ext (by dsimp [k]; omega)); omega])
    rw [h0, zero_mul]
  · intro hnk; exact absurd (Finset.mem_univ k) hnk

private lemma delayFilterSS_C_mulVec_gt {N : ℕ} (v : Fin (2 * (N - 1)) → ℝ)
    {i : Fin (2 * N)} (hiN : N < i.val) :
    ((delayFilterSS N).C *ᵥ v) i = v ⟨(N - 1) + (i.val - N - 1), by omega⟩ := by
  let k : Fin (2 * (N - 1)) := ⟨(N - 1) + (i.val - N - 1), by omega⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · simp only [delayFilterSS_C_apply]; dsimp only [k]
    rw [ite_eq_left (Or.inr ⟨by omega, by omega, by omega⟩), one_mul]
  · intro j _ hjk
    have h0 : (delayFilterSS N).C i j = 0 := by
      simp only [delayFilterSS_C_apply]
      exact ite_eq_right (by
        rintro (⟨_, _⟩ | ⟨_, _, _⟩) <;> [omega; exact hjk (Fin.ext (by dsimp [k]; omega))])
    rw [h0, zero_mul]
  · intro hnk; exact absurd (Finset.mem_univ k) hnk

private lemma delayFilterSS_state (N : ℕ) (x y : Seq) (t : ℕ) (i : Fin (2 * (N - 1))) :
    (delayFilterSS N).filterState (pairVec x y) t i =
      if i.val < N - 1 then
        if i.val < t then x (t - 1 - i.val) else 0
      else
        if i.val - (N - 1) < t then y (t - 1 - (i.val - (N - 1))) else 0 := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [FilterSS.filterState_succ, Pi.add_apply, delayFilterSS_B_mulVec]
    have hNm : 0 < N - 1 := by have := i.isLt; omega
    by_cases hi0 : i.val = 0
    · rw [delayFilterSS_A_mulVec_zero _ (Or.inl hi0), zero_add, ite_eq_left hi0,
        ite_eq_right (by omega), add_zero, ite_eq_left (by omega), ite_eq_left (by omega)]
      simp [hi0]
    · by_cases him : i.val = N - 1
      · rw [delayFilterSS_A_mulVec_zero _ (Or.inr him), zero_add, ite_eq_right hi0,
          ite_eq_left him, zero_add, ite_eq_right (by omega), ite_eq_left (by omega)]
        simp [him]
      · rw [delayFilterSS_A_mulVec_succ _ hi0 him, ite_eq_right hi0, ite_eq_right him,
          add_zero, add_zero, ih ⟨i.val - 1, by omega⟩]
        dsimp only
        by_cases hlt : i.val < N - 1
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          by_cases hkt : i.val - 1 < t
          · rw [ite_eq_left hkt, ite_eq_left (by omega),
              show t + 1 - 1 - i.val = t - 1 - (i.val - 1) by omega]
          · rw [ite_eq_right hkt, ite_eq_right (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
          by_cases hkt : i.val - 1 - (N - 1) < t
          · rw [ite_eq_left hkt, ite_eq_left (by omega),
              show t + 1 - 1 - (i.val - (N - 1)) = t - 1 - (i.val - 1 - (N - 1)) by omega]
          · rw [ite_eq_right hkt, ite_eq_right (by omega)]

/-- Output of the delay-line filter `(delayFilterSS N).filterOut (pairVec x y) t` equals the
zero-padded lag windows `(lagWindow N x t, lagWindow N y t)` reindexed along `blockEquiv N`. -/
theorem delayFilterSS_out {N : ℕ} (hN : 0 < N) (x y : Seq) (t : ℕ) :
    (delayFilterSS N).filterOut (pairVec x y) t =
      Sum.elim (lagWindow N x t) (lagWindow N y t) ∘ (blockEquiv N).symm := by
  ext i
  rw [FilterSS.filterOut_apply, Pi.add_apply, Function.comp_apply, delayFilterSS_D_mulVec]
  by_cases hiN : i.val < N
  · rw [blockEquiv_symm_of_lt hiN, Sum.elim_inl, lagWindow_apply]
    dsimp only
    by_cases hi0 : i.val = 0
    · rw [delayFilterSS_C_mulVec_zero _ (Or.inl hi0), zero_add, ite_eq_left hi0,
        ite_eq_right (by omega), add_zero, ite_eq_left (by omega)]; simp [hi0]
    · rw [delayFilterSS_C_mulVec_lt _ hiN hi0, ite_eq_right hi0, ite_eq_right (by omega),
        add_zero, add_zero, delayFilterSS_state]
      dsimp only; rw [ite_eq_left (by omega)]
      by_cases hit : i.val ≤ t
      · rw [ite_eq_left (by omega), ite_eq_left hit, show t - 1 - (i.val - 1) = t - i.val by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hit]
  · have hiN_ge : N ≤ i.val := not_lt.mp hiN
    rw [blockEquiv_symm_of_le hiN_ge, Sum.elim_inr, lagWindow_apply]
    dsimp only
    by_cases hiN_eq : i.val = N
    · rw [delayFilterSS_C_mulVec_zero _ (Or.inr hiN_eq), zero_add, ite_eq_right (by omega),
        ite_eq_left hiN_eq, zero_add, ite_eq_left (by omega)]; simp [hiN_eq]
    · rw [delayFilterSS_C_mulVec_gt _ (by omega : N < i.val), ite_eq_right (by omega),
        ite_eq_right hiN_eq, add_zero, add_zero, delayFilterSS_state]
      dsimp only; rw [ite_eq_right (by omega)]
      by_cases hit : i.val - N ≤ t
      · rw [ite_eq_left (by omega), ite_eq_left hit,
          show t - 1 - (N - 1 + (i.val - N - 1) - (N - 1)) = t - (i.val - N) by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hit]

/-- Hard IQC property of the delay-line filter `delayFilterSS N` for every monotone relation
`φ` (`InSlopeClass ⊤ φ`) and every full-block multiplier `P ∈ fullBlockMultCone N`. -/
theorem delayFilterSS_satisfiesHardIQC {N : ℕ} (hN : 0 < N)
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hP : P ∈ fullBlockMultCone N)
    {φ : ℝ → Set ℝ} (hφ : InSlopeClass ⊤ φ) :
    SatisfiesHardIQC (delayFilterSS N) (reindexBlockMat P) (staticRel φ) := by
  intro x y hxy T
  refine Finset.sum_nonneg fun t _ ↦ ?_
  rw [delayFilterSS_out hN, reindexBlockMat_quadForm]
  refine hP.2 _ ((sum_elim_mem_simOrderedCone_iff).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩)
  · have hgraph : ∀ k : Fin N, lagWindow N y t k ∈ φ (lagWindow N x t k) := fun k ↦ by
      by_cases hkt : k.val ≤ t <;> simp [hkt, hxy (t - k.val), hφ.zero_mem]
    exact hφ.isMonotoneRel _ _ _ _ (hgraph i) (hgraph j)
  · by_cases hit : i.val ≤ t <;> [exact hφ.nonneg_mul (by simp [hit, hxy (t - i.val)]);
      exact hφ.nonneg_mul (by simp [hit, hφ.zero_mem])]

/-- Copositive stability test generalized to any well-posed subset `ΔClass` of monotone
nonlinearities `{φ | InSlopeClass ⊤ φ}`. -/
theorem stabilityTestConcrete_subset {n : ℕ} (G : SisoSS n) (hA : G.A.IsSchurStable)
    {ΔClass : Set (ℝ → Set ℝ)} (hsub : ΔClass ⊆ {φ | InSlopeClass ⊤ φ})
    (hwp : ∀ φ ∈ ΔClass, IsWellPosedFor (G.toCausalL2System hA) φ)
    {N : ℕ} (hN : 0 < N)
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hP_symm : P.IsSymm)
    (hcop : ∀ σ : Equiv.Perm (Fin (N + 1)),
      ((permBlockMat σ)ᵀ * P * permBlockMat σ).IsCopositive)
    {𝒳 : Matrix (Fin (2 * (N - 1)) ⊕ Fin n) (Fin (2 * (N - 1)) ⊕ Fin n) ℝ}
    (hlmi : (-hardIQCLMI (delayFilterSS N) G (reindexBlockMat P) 𝒳).PosDef)
    (h𝒳 : 𝒳.PosSemidef) (htr : 𝒳.trace = 1) :
    IsRobustlyStable (G.toCausalL2System hA) ΔClass := by
  have hP_mem : P ∈ fullBlockMultCone N :=
    (fullBlockMultCone_eq_copositive P).mpr ⟨hP_symm, hcop⟩
  exact stabilityHard (delayFilterSS N) G hA (reindexBlockMat P)
    (reindexBlockMat_isSymm hP_symm) hwp
    (fun φ hφ ↦ delayFilterSS_satisfiesHardIQC hN hP_mem (hsub hφ))
    𝒳 hlmi h𝒳 htr

/-- Copositive stability test: if `G` is Schur stable, the interconnection with
every monotone relation `φ` (`InSlopeClass ⊤ φ`) is well-posed, `P` satisfies the symmetric
copositivity conditions for all permutations `σ : Equiv.Perm (Fin (N + 1))`, and the hard IQC
dissipation LMI holds, then `G` is robustly stable against `{φ | InSlopeClass ⊤ φ}`. -/
theorem stabilityTestConcrete {n : ℕ} (G : SisoSS n) (hA : G.A.IsSchurStable)
    (hwp : ∀ φ, InSlopeClass ⊤ φ → IsWellPosedFor (G.toCausalL2System hA) φ)
    {N : ℕ} (hN : 0 < N)
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hP_symm : P.IsSymm)
    (hcop : ∀ σ : Equiv.Perm (Fin (N + 1)),
      ((permBlockMat σ)ᵀ * P * permBlockMat σ).IsCopositive)
    {𝒳 : Matrix (Fin (2 * (N - 1)) ⊕ Fin n) (Fin (2 * (N - 1)) ⊕ Fin n) ℝ}
    (hlmi : (-hardIQCLMI (delayFilterSS N) G (reindexBlockMat P) 𝒳).PosDef)
    (h𝒳 : 𝒳.PosSemidef) (htr : 𝒳.trace = 1) :
    IsRobustlyStable (G.toCausalL2System hA) {φ | InSlopeClass ⊤ φ} :=
  stabilityTestConcrete_subset G hA Set.Subset.rfl hwp hN hP_symm hcop hlmi h𝒳 htr

/-- Inner SDP relaxation of copositivity: every sum `S + R` of a positive semidefinite matrix `S`
and an entrywise nonnegative matrix `R` is copositive. -/
theorem isCopositive_add_of_posSemidef_of_nonneg {ι : Type*} [Fintype ι]
    {S R : Matrix ι ι ℝ} (hS : S.PosSemidef) (hR : ∀ i j, 0 ≤ R i j) :
    (S + R).IsCopositive := by
  intro x hx
  rw [Matrix.add_mulVec, dotProduct_add]
  have h1 : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ x ⬝ᵥ (R *ᵥ x) := PaperLib.Matrix.isCopositive_of_nonneg_entries hR x hx
  exact add_nonneg h1 h2

end DelayFilter

end Papers.arxiv_2607_23599
