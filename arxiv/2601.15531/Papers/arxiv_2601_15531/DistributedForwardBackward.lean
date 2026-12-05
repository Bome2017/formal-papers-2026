module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.RelocatedFixedPoint

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Variable Stepsize Distributed Forward-Backward Operators and Fixed Points

Formalization of Section 4 (through Proposition `\label{l:known-e}`) of Atenas, Dao, and Tam
(`arXiv:2601.15531v2`, `final-arxiv.tex`, *Variable Stepsize Distributed Forward-Backward
Splitting Methods as Relocated Fixed-Point Iterations*):

1. **Matrix assumptions (`IsDistFBStand`)** and their
   automatic consequences for $n \ge 2$: positivity of $d_i$, $m > 0$, and $p \le n - 1$.
2. **Distributed forward-backward operator (`fbResolvent`,
   `fbOp`)**: causal resolvent sweep `\eqref{e:FB-resolvent}` and full-matrix form under
   triangularity.
3. **Conical averagedness (`fbOp_isConicallyAveraged`)**
   with modulus $\eta(\theta, \gamma) = \frac{2\theta}{2 - \gamma \mu}$ for $\gamma \mu < 2$
   under full triangularity.
4. **Auxiliary map and fixed-point characterizations (`eMap`)**: nearest-point projection onto
$\mathrm{ran}(\mathbf{M})$,
   pseudoinverse and mean-subtraction identities, fixed-point consensus, explicit
   $\mathbf{e}^\gamma(\mathbf{z})$, nonexpansiveness of the projection, and
   $\mathrm{Fix}(T_{\theta, \gamma}) \neq \emptyset \iff
   \mathrm{zer}(\sum A_i + \sum B_j) \neq \emptyset$.

## Main declarations

- `IsDistFBStand`, `isDistFBStand_def`,
  `isDistFBStand_iff`, `IsDistFBStand.pos_diag`,
  `IsDistFBStand.pos_dim`, `card_le_sub_one_of_P_tri`
- `fbStepP`, `fbResolventStep`,
  `fbResolvent`, `fbOp`, `fbCocoConstant`,
  `fbOp_isConicallyAveraged`, `fbOp_isConicallyAveraged_of_stand`
- `eMapPre`, `eMap`,
  `mem_fixedPoints_fbOp_iff_const`,
  `eMap_eq_of_mem_fixedPoints_fbOp`,
  `fbResolvent_mem_zeroSet_of_mem_fixedPoints_fbOp`,
  `nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet`,
  `norm_eMap_sub_le`

## Source correspondence

- Section 4: `\label{a:stand}` (`IsDistFBStand`),
  `\eqref{e:FB-operator}`–`\eqref{e:FB-resolvent}` (`fbOp`, `fbResolvent`),
  `\label{l:con-ave}` (`fbOp_isConicallyAveraged`),
  `\eqref{eq:def-e}` (`eMap`), `\label{l:known-e}` (`mem_fixedPoints_fbOp_iff_const`,
  `eMap_eq_of_mem_fixedPoints_fbOp`, `nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet`).

## Formalization notes

- Lemma `\label{l:con-ave}` and Proposition `\label{l:known-e}\ref{l:known-e-0}` omit
  Assumption `\ref{a:stand}\ref{a:stand_triangular}` (and `\ref{l:known-e-0}` omits
  maximal monotonicity of $A_i$ and positivity $d_i > 0$); see `Papers/arxiv_2601_15531/README.md`.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2601_15531

open MonotoneOperator

/-! ### Standing Assumptions and Structural Consequences -/

section StandingAssumptions

/-- Standing matrix assumption for distributed forward-backward splitting:
1. $\ker(M^\top) = \mathbb{R}\mathbf{1}$;
2. $P^\top \mathbf{1} = \mathbf{1}$;
3. $R \mathbf{1} = \mathbf{1}$;
4. $2D - N - N^\top - M M^\top \succeq 0$ for $D = \mathrm{diag}(d)$;
5. $\sum_{i,j} N_{ij} = \sum_i d_i$;
6. $N$ and $P$ are strictly lower triangular, and $R$ is lower triangular. -/
@[expose] def IsDistFBStand {n p m : ℕ} (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  (LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)}) ∧
  (Pᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ)) ∧
  (R *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ)) ∧
  ((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ).PosSemidef ∧
  (∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i) ∧
  (IsStrictlyLowerTriangular N ∧
    (∀ (i : Fin n) (j : Fin p), (i : ℕ) ≤ (j : ℕ) → P i j = 0) ∧
    (∀ (j : Fin p) (t : Fin n), (j : ℕ) < (t : ℕ) → R j t = 0))

/-- Definitional equality for `IsDistFBStand`. -/
theorem isDistFBStand_def {n p m : ℕ} (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin n) ℝ) :
    IsDistFBStand d M N P R =
      ((LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)}) ∧
        (Pᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ)) ∧
        (R *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ)) ∧
        ((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ).PosSemidef ∧
        (∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i) ∧
        (IsStrictlyLowerTriangular N ∧
          (∀ (i : Fin n) (j : Fin p), (i : ℕ) ≤ (j : ℕ) → P i j = 0) ∧
          (∀ (j : Fin p) (t : Fin n), (j : ℕ) < (t : ℕ) → R j t = 0))) :=
  rfl

/-- Characterization of `IsDistFBStand`. -/
theorem isDistFBStand_iff {n p m : ℕ} {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin n) ℝ} :
    IsDistFBStand d M N P R ↔
      (LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)}) ∧
      (Pᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ)) ∧
      (R *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ)) ∧
      ((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ).PosSemidef ∧
      (∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i) ∧
      (IsStrictlyLowerTriangular N ∧
        (∀ (i : Fin n) (j : Fin p), (i : ℕ) ≤ (j : ℕ) → P i j = 0) ∧
        (∀ (j : Fin p) (t : Fin n), (j : ℕ) < (t : ℕ) → R j t = 0)) :=
  Iff.rfl

section Projections
variable {n p m : ℕ} {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
  {N : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin p) ℝ}
  {R : Matrix (Fin p) (Fin n) ℝ}

theorem IsDistFBStand.ker_transpose (h : IsDistFBStand d M N P R) :
    LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)} := h.1
theorem IsDistFBStand.transpose_mulVec_P (h : IsDistFBStand d M N P R) :
    Pᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ) := h.2.1
theorem IsDistFBStand.mulVec_R (h : IsDistFBStand d M N P R) :
    R *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ) := h.2.2.1
theorem IsDistFBStand.posSemidef (h : IsDistFBStand d M N P R) :
    ((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ).PosSemidef := h.2.2.2.1
theorem IsDistFBStand.sum_N_eq_sum_d (h : IsDistFBStand d M N P R) :
    ∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i := h.2.2.2.2.1
theorem IsDistFBStand.strictlyLowerTriangular_N (h : IsDistFBStand d M N P R) :
    IsStrictlyLowerTriangular N := h.2.2.2.2.2.1
theorem IsDistFBStand.eq_zero_P_of_le (h : IsDistFBStand d M N P R)
    {i : Fin n} {j : Fin p} (hij : (i : ℕ) ≤ (j : ℕ)) : P i j = 0 :=
  h.2.2.2.2.2.2.1 i j hij
theorem IsDistFBStand.eq_zero_R_of_lt (h : IsDistFBStand d M N P R)
    {j : Fin p} {t : Fin n} (hjt : (j : ℕ) < (t : ℕ)) : R j t = 0 :=
  h.2.2.2.2.2.2.2 j t hjt

theorem IsDistFBStand.sum_col_P (h : IsDistFBStand d M N P R) (j : Fin p) :
    ∑ i : Fin n, P i j = 1 := by
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congr_fun h.transpose_mulVec_P j

theorem IsDistFBStand.sum_row_R (h : IsDistFBStand d M N P R) (j : Fin p) :
    ∑ t : Fin n, R j t = 1 := by
  simpa [Matrix.mulVec, dotProduct] using congr_fun h.mulVec_R j

/-- When `n ≥ 2`, `ker(Mᵀ) = ℝ 1`, `N` has zero diagonal, and `2D - N - Nᵀ - M Mᵀ ≥ 0`,
every row of `M` is nonzero, every diagonal entry `d i` is strictly positive, and `0 < m`. -/
theorem pos_diag_and_pos_dim_of_posSemidef (hn : 2 ≤ n)
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hN_diag : ∀ i : Fin n, N i i = 0)
    (hPSD : ((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ).PosSemidef) :
    (∀ i : Fin n, 0 < d i) ∧ 0 < m := by
  classical
  have hrow_ne : ∀ i : Fin n, ∃ j : Fin m, M i j ≠ 0 := by
    intro i
    by_contra hzero
    push Not at hzero
    let ei : Fin n → ℝ := Pi.single i 1
    have hmei : Mᵀ *ᵥ ei = 0 := by
      ext j
      simp only [ei, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : k = i
        · subst hk; simp [hzero j]
        · simp [Pi.single_eq_of_ne hk]
    have hker_mem : ei ∈ LinearMap.ker Mᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hmei
    rw [hker, Submodule.mem_span_singleton] at hker_mem
    obtain ⟨c, hc⟩ := hker_mem
    obtain ⟨k, hki⟩ : ∃ k : Fin n, k ≠ i := by
      by_cases hi0 : i.1 = 0
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        have hv : (1 : ℕ) = i.1 := congrArg Fin.val h
        omega
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
    have hck : c = 0 := by simpa [ei, Pi.single_eq_of_ne hki] using congr_fun hc k
    have hci : c = 1 := by simpa [ei] using congr_fun hc i
    linarith
  have hdiag : ∀ i : Fin n, 0 < d i := fun i ↦ by
    obtain ⟨j, hj⟩ := hrow_ne i
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 (Pi.single i (1 : ℝ))
    have hcalc : (star (Pi.single i (1 : ℝ) : Fin n → ℝ)) ⬝ᵥ
        (((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ) *ᵥ Pi.single i (1 : ℝ)) =
        2 * d i - ∑ l : Fin m, (M i l) ^ 2 := by
      have hstar : star (Pi.single i (1 : ℝ) : Fin n → ℝ) = Pi.single i (1 : ℝ) := by
        ext k; simp
      rw [hstar, single_dotProduct, one_mul, Matrix.mulVec_single]
      simp [hN_diag i, Matrix.mul_apply, sq]
    rw [hcalc, sub_nonneg] at hquad
    have hsq_pos : 0 < ∑ l : Fin m, (M i l) ^ 2 :=
      Finset.sum_pos' (fun l _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
    linarith
  refine ⟨hdiag, ?_⟩
  obtain ⟨j, _⟩ := hrow_ne ⟨0, by omega⟩
  exact j.pos.trans_le' (Nat.zero_le _)

/-- Under `IsDistFBStand` and `2 ≤ n`, every `d i` is strictly positive. -/
theorem IsDistFBStand.pos_diag (h : IsDistFBStand d M N P R) (hn : 2 ≤ n) (i : Fin n) :
    0 < d i :=
  (pos_diag_and_pos_dim_of_posSemidef hn h.ker_transpose
    (fun k ↦ h.strictlyLowerTriangular_N.diag_eq_zero k) h.posSemidef).1 i

/-- Under `IsDistFBStand` and `2 ≤ n`, the auxiliary column dimension `m` is strictly positive. -/
theorem IsDistFBStand.pos_dim (h : IsDistFBStand d M N P R) (hn : 2 ≤ n) : 0 < m :=
  (pos_diag_and_pos_dim_of_posSemidef hn h.ker_transpose
    (fun k ↦ h.strictlyLowerTriangular_N.diag_eq_zero k) h.posSemidef).2

/-- If `Pᵀ 1 = 1` and `P i j = 0` for `i ≤ j`, then `p ≤ n - 1` whenever `0 < p`. -/
theorem card_le_sub_one_of_P_tri {n p : ℕ} {P : Matrix (Fin n) (Fin p) ℝ}
    (hP : Pᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ))
    (hP_tri : ∀ (i : Fin n) (j : Fin p), (i : ℕ) ≤ (j : ℕ) → P i j = 0)
    (hp : 0 < p) : p ≤ n - 1 := by
  have hj : ∃ i : Fin n, (p - 1 : ℕ) < (i : ℕ) := by
    by_contra hall
    push Not at hall
    let j₀ : Fin p := ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
    have hsum : ∑ i : Fin n, P i j₀ = 0 := Finset.sum_eq_zero fun i _ ↦ hP_tri i j₀ (hall i)
    have h1 : ∑ i : Fin n, P i j₀ = 1 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congr_fun hP j₀
    linarith
  obtain ⟨i, hi⟩ := hj
  have := i.isLt
  omega

end Projections

end StandingAssumptions

/-! ### Distributed Forward-Backward Operator and Conical Averagedness -/

section OperatorAndConical

section CausalDefs
variable {n p m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Causal forward cocoercive term `(P B R x)_i` (`\eqref{e:FB-resolvent}`). -/
@[expose] def fbStepP (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (B : Fin p → X → X) (i : Fin n) (x : Fin n → X) : X :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
    P i j • B j (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)), R j t • x t)

/-- Definitional unfolding of `fbStepP`. -/
theorem fbStepP_def (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (B : Fin p → X → X) (i : Fin n) (x : Fin n → X) :
    fbStepP P R B i x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
        P i j • B j (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)), R j t • x t) :=
  rfl

/-- Coordinatewise causal resolvent update step (`\eqref{e:FB-resolvent}`). -/
@[expose] noncomputable def fbResolventStep
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) (x : Fin n → X) : X :=
  resolvent (A i) (γ / d i)
    ((d i)⁻¹ • (kroneckerActLp M z i + ∑ j ∈ Finset.Iio i, N i j • x j - γ • fbStepP P R B i x))

/-- Definitional unfolding of `fbResolventStep`. -/
theorem fbResolventStep_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) (x : Fin n → X) :
    fbResolventStep d M N P R A B γ z i x =
      resolvent (A i) (γ / d i)
        ((d i)⁻¹ • (kroneckerActLp M z i +
          ∑ j ∈ Finset.Iio i, N i j • x j - γ • fbStepP P R B i x)) :=
  rfl

/-- Causality congruence: `fbStepP P R B i x` depends only on coordinates `x t` for `t < i`. -/
theorem fbStepP_congr_lt
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (B : Fin p → X → X) (i : Fin n) {x y : Fin n → X} (hxy : ∀ t < i, x t = y t) :
    fbStepP P R B i x = fbStepP P R B i y := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : (j : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hj).2
  congr 2
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [hxy t (Fin.lt_def.mpr (Nat.lt_of_le_of_lt (Finset.mem_filter.mp ht).2 hj_lt))]

private lemma fbResolventStep_causal
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) (x y : Fin n → X)
    (hxy : ∀ t < i, x t = y t) :
    fbResolventStep d M N P R A B γ z i x = fbResolventStep d M N P R A B γ z i y := by
  have hN : ∑ j ∈ Finset.Iio i, N i j • x j = ∑ j ∈ Finset.Iio i, N i j • y j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hxy j (Finset.mem_Iio.mp hj)]
  dsimp only [fbResolventStep]
  rw [hN, fbStepP_congr_lt P R B i hxy]

/-- Auxiliary resolvent mapping $\mathbf{x}^\gamma(\mathbf{z}) \in X^n$ defined by causal recursion
over coordinates $i \in \mathrm{Fin}\,n$ (`\eqref{e:FB-resolvent}`). -/
@[expose] noncomputable def fbResolvent
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) : PiLp 2 (fun _ : Fin n ↦ X) :=
  WithLp.toLp 2 (causalFixedPt (fbResolventStep d M N P R A B γ z))

/-- Definitional unfolding of `fbResolvent`. -/
theorem fbResolvent_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbResolvent d M N P R A B γ z =
      WithLp.toLp 2 (causalFixedPt (fbResolventStep d M N P R A B γ z)) :=
  rfl

/-- Coordinatewise fixed-point evaluation of `fbResolvent`. -/
theorem fbResolvent_apply
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    fbResolvent d M N P R A B γ z i =
      fbResolventStep d M N P R A B γ z i (WithLp.ofLp (fbResolvent d M N P R A B γ z)) :=
  causalFixedPt_eq (fbResolventStep_causal d M N P R A B γ z) i

/-- Under lower triangularity of `P` and `R`, `fbStepP` equals the full Kronecker product
`kroneckerActLp P (B (kroneckerActLp R x))`. -/
theorem fbStepP_eq_full
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hP : ∀ (i : Fin n) (j : Fin p), (i : ℕ) ≤ (j : ℕ) → P i j = 0)
    (hR : ∀ (j : Fin p) (t : Fin n), (j : ℕ) < (t : ℕ) → R j t = 0)
    (B : Fin p → X → X) (x : PiLp 2 (fun _ : Fin n ↦ X)) (i : Fin n) :
    fbStepP P R B i (WithLp.ofLp x) =
      kroneckerActLp P (WithLp.toLp 2 fun j ↦ B j (kroneckerActLp R x j)) i := by
  dsimp only [fbStepP]
  rw [kroneckerActLp_apply]
  have hRfull : ∀ j : Fin p,
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) ≤ (j : ℕ)), R j t • x t =
        kroneckerActLp R x j := fun j ↦ by
    rw [kroneckerActLp_apply]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
    rw [Finset.mem_filter, not_and, not_le] at ht
    rw [hR j t (ht (Finset.mem_univ t)), zero_smul]
  simp_rw [hRfull]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  rw [Finset.mem_filter, not_and, not_lt] at hj
  rw [hP i j (hj (Finset.mem_univ j)), zero_smul]

/-- Full-sum resolvent equation under triangularity (`N, P` strictly lower triangular,
`R` lower triangular). -/
theorem fbResolvent_apply_eq_full
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hN : IsStrictlyLowerTriangular N)
    (hP : ∀ (i : Fin n) (j : Fin p), (i : ℕ) ≤ (j : ℕ) → P i j = 0)
    (hR : ∀ (j : Fin p) (t : Fin n), (j : ℕ) < (t : ℕ) → R j t = 0)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    fbResolvent d M N P R A B γ z i =
      resolvent (A i) (γ / d i)
        ((d i)⁻¹ • (kroneckerActLp M z i + kroneckerActLp N (fbResolvent d M N P R A B γ z) i -
          γ • kroneckerActLp P (WithLp.toLp 2 fun j ↦
            B j (kroneckerActLp R (fbResolvent d M N P R A B γ z) j)) i)) := by
  rw [fbResolvent_apply, fbResolventStep]
  have hNs : ∑ j ∈ Finset.Iio i, N i j • fbResolvent d M N P R A B γ z j =
      kroneckerActLp N (fbResolvent d M N P R A B γ z) i := by
    rw [kroneckerActLp_apply]
    exact (hN.sum_eq_sum_lt (WithLp.ofLp (fbResolvent d M N P R A B γ z)) i).symm
  rw [hNs, fbStepP_eq_full hP hR B (fbResolvent d M N P R A B γ z) i]

/-- Distributed forward-backward splitting operator
$T_{\theta, \gamma}(\mathbf{z}) = \mathbf{z} - \theta \mathbf{M}^\top \mathbf{x}^\gamma(\mathbf{z})$
(`\eqref{e:FB-operator}`). -/
@[expose] noncomputable def fbOp
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) : PiLp 2 (fun _ : Fin m ↦ X) :=
  z - θ • kroneckerActLp Mᵀ (fbResolvent d M N P R A B γ z)

/-- Definitional unfolding of `fbOp`. -/
theorem fbOp_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    fbOp d M N P R A B θ γ z = z - θ • kroneckerActLp Mᵀ (fbResolvent d M N P R A B γ z) :=
  rfl

/-- Coordinatewise evaluation of `fbOp`. -/
@[simp, grind =]
theorem fbOp_apply
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (θ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (j : Fin m) :
    fbOp d M N P R A B θ γ z j =
      z j - θ • ∑ i : Fin n, M i j • fbResolvent d M N P R A B γ z i := by
  simp [fbOp_def, kroneckerActLp_apply, Matrix.transpose_apply]

end CausalDefs

/-- Cocoercivity spectral parameter $\mu = \beta \|(P^\top - R)(M^\top)^\dagger\|^2$ in Lemma
`\label{l:con-ave}`. -/
@[expose] noncomputable def fbCocoConstant {n p m : ℕ} (P : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) : ℝ :=
  β * ‖kroneckerActCLM (H := ℝ) ((Pᵀ - R) * Mᵀ.pinv)‖ ^ 2

/-- Definitional unfolding of `fbCocoConstant`. -/
theorem fbCocoConstant_def {n p m : ℕ} (P : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) :
    fbCocoConstant P R M β = β * ‖kroneckerActCLM (H := ℝ) ((Pᵀ - R) * Mᵀ.pinv)‖ ^ 2 :=
  rfl

/-- Nonnegativity of `fbCocoConstant` when `0 ≤ β`. -/
theorem fbCocoConstant_nonneg {n p m : ℕ} (P : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin n) (Fin m) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ fbCocoConstant P R M β :=
  mul_nonneg hβ (sq_nonneg _)

private lemma mul_pinv_transpose_eq_sub_mean {n m : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)}) :
    Mᵀ.pinv * Mᵀ =
      (1 : Matrix (Fin n) (Fin n) ℝ) - ((n : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have h1 := mul_pinv_eq_one_sub_mean_of_ker_transpose_eq_span hker
  have hT := congrArg Matrix.transpose h1
  have hpinvT : M.pinvᵀ = Mᵀ.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.pinv_conjTranspose M).symm
  rw [Matrix.transpose_mul, hpinvT] at hT
  refine hT.trans ?_
  ext i j
  simp [Matrix.sub_apply, Matrix.one_apply, eq_comm]

private lemma sub_mul_pinv_mul_transpose {n p m : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hP : Pᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ))
    (hR : R *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ)) :
    (Pᵀ - R) * Mᵀ.pinv * Mᵀ = Pᵀ - R := by
  have hones : (Pᵀ - R) * Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) = 0 := by
    ext j k
    have hP_j : ∑ i : Fin n, P i j = 1 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congr_fun hP j
    have hR_j : ∑ i : Fin n, R j i = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hR j
    simp [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_sub_distrib, hP_j, hR_j]
  rw [Matrix.mul_assoc, mul_pinv_transpose_eq_sub_mean hker, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, hones, smul_zero, sub_zero]

/-- **Conical averagedness of the distributed forward-backward operator**:
if `2 ≤ n`, $A_1, \dots, A_n$ are maximally monotone, $B_1, \dots, B_p$ are $\beta$-cocoercive
(`IsCocoercive β⁻¹`), and `(d, M, N, P, R)` satisfies `a:stand`(i)–(iv) and (vi) (with
$0 < d_i$ automatic), then for $\theta > 0$, $\gamma > 0$ with $\gamma \mu < 2$,
`fbOp d M N P R A B θ γ` is conically $\frac{2\theta}{2 - \gamma\mu}$-averaged. -/
theorem fbOp_isConicallyAveraged {n p m : ℕ} (hn : 2 ≤ n)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β θ γ : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hP : Pᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ))
    (hR : R *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ))
    (hPSD : ((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ).PosSemidef)
    (hN : IsStrictlyLowerTriangular N)
    (hP_tri : ∀ (i : Fin n) (j : Fin p), (i : ℕ) ≤ (j : ℕ) → P i j = 0)
    (hR_tri : ∀ (j : Fin p) (t : Fin n), (j : ℕ) < (t : ℕ) → R j t = 0)
    (hθ : 0 < θ) (hγ : 0 < γ) (hγμ : γ * fbCocoConstant P R M β < 2) :
    IsConicallyAveraged (2 * θ / (2 - γ * fbCocoConstant P R M β))
      (fbOp d M N P R A B θ γ) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hd_pos : ∀ i, 0 < d i :=
    (pos_diag_and_pos_dim_of_posSemidef hn hker (fun i ↦ hN.diag_eq_zero i) hPSD).1
  set μ : ℝ := fbCocoConstant P R M β
  set η : ℝ := 2 * θ / (2 - γ * μ)
  have hden_pos : 0 < 2 - γ * μ := sub_pos.mpr hγμ
  have hη_pos : 0 < η := div_pos (mul_pos two_pos hθ) hden_pos
  refine ⟨hη_pos, fun z w ↦ ?_⟩
  let x := fbResolvent d M N P R A B γ z
  let y := fbResolvent d M N P R A B γ w
  let dz : PiLp 2 (fun _ : Fin m ↦ X) := z - w
  let dx : PiLp 2 (fun _ : Fin n ↦ X) := x - y
  let bx : PiLp 2 (fun _ : Fin p ↦ X) := WithLp.toLp 2 fun j ↦ B j (kroneckerActLp R x j)
  let by_ : PiLp 2 (fun _ : Fin p ↦ X) := WithLp.toLp 2 fun j ↦ B j (kroneckerActLp R y j)
  let dB : PiLp 2 (fun _ : Fin p ↦ X) := bx - by_
  have hmem : ∀ u : PiLp 2 (fun _ : Fin m ↦ X), ∀ i : Fin n,
      γ⁻¹ • ((kroneckerActLp M u i + kroneckerActLp N (fbResolvent d M N P R A B γ u) i -
          γ • kroneckerActLp P (WithLp.toLp 2 fun j ↦
            B j (kroneckerActLp R (fbResolvent d M N P R A B γ u) j)) i) -
          d i • fbResolvent d M N P R A B γ u i) ∈
        A i (fbResolvent d M N P R A B γ u i) := fun u i ↦ by
    have hspec := (hA i).sub_resolvent_mem (div_pos hγ (hd_pos i))
      ((d i)⁻¹ • (kroneckerActLp M u i + kroneckerActLp N (fbResolvent d M N P R A B γ u) i -
        γ • kroneckerActLp P (WithLp.toLp 2 fun j ↦
          B j (kroneckerActLp R (fbResolvent d M N P R A B γ u) j)) i))
    rw [← fbResolvent_apply_eq_full hN hP_tri hR_tri A B γ u i] at hspec
    have hcoef : (γ / d i)⁻¹ = γ⁻¹ * d i := by field_simp [hγ.ne', (hd_pos i).ne']
    have heq : (γ / d i)⁻¹ • ((d i)⁻¹ • (kroneckerActLp M u i +
          kroneckerActLp N (fbResolvent d M N P R A B γ u) i -
          γ • kroneckerActLp P (WithLp.toLp 2 fun j ↦
            B j (kroneckerActLp R (fbResolvent d M N P R A B γ u) j)) i) -
          fbResolvent d M N P R A B γ u i) =
        γ⁻¹ • ((kroneckerActLp M u i + kroneckerActLp N (fbResolvent d M N P R A B γ u) i -
          γ • kroneckerActLp P (WithLp.toLp 2 fun j ↦
            B j (kroneckerActLp R (fbResolvent d M N P R A B γ u) j)) i) -
          d i • fbResolvent d M N P R A B γ u i) := by
      rw [hcoef, mul_smul, smul_sub, smul_inv_smul₀ (hd_pos i).ne']
    rwa [heq] at hspec
  have hmono_sum : ∑ i : Fin n, d i * ‖dx i‖ ^ 2 -
      ∑ i : Fin n, ⟪kroneckerActLp N dx i, dx i⟫_ℝ ≤
      ⟪kroneckerActLp M dz, dx⟫_ℝ - γ * ⟪kroneckerActLp P dB, dx⟫_ℝ := by
    have hi_nn : ∀ i : Fin n, 0 ≤ ⟪(kroneckerActLp M dz i + kroneckerActLp N dx i -
        γ • kroneckerActLp P dB i) - d i • dx i, dx i⟫_ℝ := fun i ↦ by
      have hm := mul_nonneg hγ.le ((hA i).isSetMonotone (hmem z i) (hmem w i))
      rw [real_inner_comm] at hm
      have hdiff : γ • (γ⁻¹ • ((kroneckerActLp M z i + kroneckerActLp N x i -
            γ • kroneckerActLp P bx i) - d i • x i) -
          γ⁻¹ • ((kroneckerActLp M w i + kroneckerActLp N y i -
            γ • kroneckerActLp P by_ i) - d i • y i)) =
          (kroneckerActLp M dz i + kroneckerActLp N dx i - γ • kroneckerActLp P dB i) -
            d i • dx i := by
        rw [← smul_sub, smul_inv_smul₀ hγ.ne']
        simp only [dz, dx, dB, kroneckerActLp_sub, PiLp.sub_apply, smul_sub]; abel
      rwa [← real_inner_smul_left, hdiff] at hm
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hi_nn i
    have hexp : ∑ i : Fin n, ⟪(kroneckerActLp M dz i + kroneckerActLp N dx i -
        γ • kroneckerActLp P dB i) - d i • dx i, dx i⟫_ℝ =
        (⟪kroneckerActLp M dz, dx⟫_ℝ - γ * ⟪kroneckerActLp P dB, dx⟫_ℝ) -
        (∑ i : Fin n, d i * ‖dx i‖ ^ 2 - ∑ i : Fin n, ⟪kroneckerActLp N dx i, dx i⟫_ℝ) := by
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, PiLp.inner_apply]
      ring
    linarith
  have hpsd_ineq : (1 / 2 : ℝ) * ‖kroneckerActLp Mᵀ dx‖ ^ 2 ≤
      ∑ i : Fin n, d i * ‖dx i‖ ^ 2 - ∑ i : Fin n, ⟪kroneckerActLp N dx i, dx i⟫_ℝ := by
    have hquad := kroneckerQuadForm_nonneg_of_posSemidef (H := X) hPSD (WithLp.ofLp dx)
    have hMMT : M * Mᵀ = Mᵀᵀ * Mᵀ := by rw [Matrix.transpose_transpose]
    have h2 : kroneckerQuadForm ((2 : ℝ) • Matrix.diagonal d - N - Nᵀ - M * Mᵀ) (WithLp.ofLp dx) =
        2 * (∑ i : Fin n, d i * ‖dx i‖ ^ 2 - ∑ i : Fin n, ⟪kroneckerActLp N dx i, dx i⟫_ℝ) -
        ‖kroneckerActLp Mᵀ dx‖ ^ 2 := by
      rw [kroneckerQuadForm_sub_matrix, kroneckerQuadForm_sub_matrix, kroneckerQuadForm_sub_matrix,
        kroneckerQuadForm_smul_matrix, kroneckerQuadForm_diagonal, kroneckerQuadForm_transpose,
        kroneckerQuadForm_def, hMMT, kroneckerQuadForm_transpose_mul_self]
      have hgram : ∑ k : Fin m, ‖kroneckerAct Mᵀ (WithLp.ofLp dx) k‖ ^ 2 =
          ‖kroneckerActLp Mᵀ dx‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; rfl
      rw [hgram]
      simp only [kroneckerActLp_apply, kroneckerAct_apply]
      ring
    linarith
  have hcoc_ineq : β⁻¹ * ‖dB‖ ^ 2 ≤ ⟪dB, kroneckerActLp R dx⟫_ℝ := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, PiLp.inner_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hc := hB j (kroneckerActLp R x j) (kroneckerActLp R y j)
    have hRx : kroneckerActLp R x j - kroneckerActLp R y j = kroneckerActLp R dx j :=
      (congrArg (fun v : PiLp 2 (fun _ : Fin p ↦ X) ↦ v j) (kroneckerActLp_sub R x y)).symm
    change β⁻¹ * ‖dB j‖ ^ 2 ≤ ⟪dB j, kroneckerActLp R dx j⟫_ℝ
    simpa only [dB, bx, by_, PiLp.sub_apply, WithLp.ofLp_toLp, hRx] using hc
  let K : Matrix (Fin p) (Fin m) ℝ := (Pᵀ - R) * Mᵀ.pinv
  have hK_eq : kroneckerActLp (Pᵀ - R) dx = kroneckerActLp K (kroneckerActLp Mᵀ dx) := by
    rw [← kroneckerActLp_mul, show K * Mᵀ = Pᵀ - R from sub_mul_pinv_mul_transpose hker hP hR]
  have hK_norm : ‖kroneckerActLp (Pᵀ - R) dx‖ ≤
      ‖kroneckerActCLM (H := ℝ) K‖ * ‖kroneckerActLp Mᵀ dx‖ := by
    rw [hK_eq, ← kroneckerActCLM_apply]
    exact ((kroneckerActCLM (H := X) K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (opNorm_kroneckerActCLM_le_spectral K) (norm_nonneg _))
  have hB_bound : -(γ * ⟪kroneckerActLp P dB, dx⟫_ℝ) ≤
      (γ * μ / 4) * ‖kroneckerActLp Mᵀ dx‖ ^ 2 := by
    have hsub : kroneckerActLp (Pᵀ - R) dx = kroneckerActLp Pᵀ dx - kroneckerActLp R dx := by
      rw [kroneckerActLp_def, kroneckerAct_sub_matrix]; rfl
    have hsplit : ⟪kroneckerActLp P dB, dx⟫_ℝ =
        ⟪dB, kroneckerActLp (Pᵀ - R) dx⟫_ℝ + ⟪dB, kroneckerActLp R dx⟫_ℝ := by
      rw [inner_kroneckerActLp_left, hsub, inner_sub_right, sub_add_cancel]
    have hcs : -⟪dB, kroneckerActLp (Pᵀ - R) dx⟫_ℝ ≤
        ‖dB‖ * (‖kroneckerActCLM (H := ℝ) K‖ * ‖kroneckerActLp Mᵀ dx‖) :=
      (neg_le_abs _).trans <| (abs_real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_left hK_norm (norm_nonneg _)
    have hsq : ‖dB‖ * (‖kroneckerActCLM (H := ℝ) K‖ * ‖kroneckerActLp Mᵀ dx‖) - β⁻¹ * ‖dB‖ ^ 2 ≤
        (β / 4) * ‖kroneckerActCLM (H := ℝ) K‖ ^ 2 * ‖kroneckerActLp Mᵀ dx‖ ^ 2 := by
      have hcomp : 0 ≤ (Real.sqrt β⁻¹ * ‖dB‖ -
          (Real.sqrt β / 2) * (‖kroneckerActCLM (H := ℝ) K‖ * ‖kroneckerActLp Mᵀ dx‖)) ^ 2 :=
        sq_nonneg _
      rw [sub_sq, mul_pow, mul_pow, div_pow, Real.sq_sqrt (inv_nonneg.mpr hβ.le),
        Real.sq_sqrt hβ.le] at hcomp
      have hsqrt_prod : Real.sqrt β⁻¹ * Real.sqrt β = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr hβ.le), inv_mul_cancel₀ hβ.ne', Real.sqrt_one]
      have hmid : 2 * (Real.sqrt β⁻¹ * ‖dB‖) *
            ((Real.sqrt β / 2) * (‖kroneckerActCLM (H := ℝ) K‖ * ‖kroneckerActLp Mᵀ dx‖)) =
          ‖dB‖ * (‖kroneckerActCLM (H := ℝ) K‖ * ‖kroneckerActLp Mᵀ dx‖) := by
        calc 2 * (Real.sqrt β⁻¹ * ‖dB‖) *
              ((Real.sqrt β / 2) * (‖kroneckerActCLM (H := ℝ) K‖ * ‖kroneckerActLp Mᵀ dx‖))
            = (Real.sqrt β⁻¹ * Real.sqrt β) *
                (‖dB‖ * (‖kroneckerActCLM (H := ℝ) K‖ * ‖kroneckerActLp Mᵀ dx‖)) := by ring
          _ = ‖dB‖ * (‖kroneckerActCLM (H := ℝ) K‖ * ‖kroneckerActLp Mᵀ dx‖) := by
              rw [hsqrt_prod, one_mul]
      linarith [hcomp, hmid]
    have hμ_eq : μ = β * ‖kroneckerActCLM (H := ℝ) K‖ ^ 2 := rfl
    have hsq' : (β / 4) * ‖kroneckerActCLM (H := ℝ) K‖ ^ 2 * ‖kroneckerActLp Mᵀ dx‖ ^ 2 =
        (μ / 4) * ‖kroneckerActLp Mᵀ dx‖ ^ 2 := by
      rw [hμ_eq]; ring
    have hinner1 : -⟪kroneckerActLp P dB, dx⟫_ℝ ≤ (μ / 4) * ‖kroneckerActLp Mᵀ dx‖ ^ 2 := by
      linarith [hsplit, hcoc_ineq, hcs, hsq, hsq']
    have hmul := mul_le_mul_of_nonneg_left hinner1 hγ.le
    linarith
  have hmain : (1 - γ * μ / 2) * ‖kroneckerActLp Mᵀ dx‖ ^ 2 ≤ 2 * ⟪kroneckerActLp M dz, dx⟫_ℝ := by
    linarith
  let Tz := fbOp d M N P R A B θ γ z
  let Tw := fbOp d M N P R A B θ γ w
  have hT_diff : Tz - Tw = dz - θ • kroneckerActLp Mᵀ dx := by
    change (z - θ • kroneckerActLp Mᵀ x) - (w - θ • kroneckerActLp Mᵀ y) =
      (z - w) - θ • kroneckerActLp Mᵀ (x - y)
    rw [kroneckerActLp_sub, smul_sub]; abel
  have hres_diff : (z - Tz) - (w - Tw) = θ • kroneckerActLp Mᵀ dx := by
    change (z - (z - θ • kroneckerActLp Mᵀ x)) - (w - (w - θ • kroneckerActLp Mᵀ y)) =
      θ • kroneckerActLp Mᵀ (x - y)
    rw [kroneckerActLp_sub, smul_sub]; abel
  have hinner_adj : ⟪dz, kroneckerActLp Mᵀ dx⟫_ℝ = ⟪kroneckerActLp M dz, dx⟫_ℝ := by
    rw [real_inner_comm, inner_kroneckerActLp_left, Matrix.transpose_transpose, real_inner_comm]
  have hT_sq : ‖Tz - Tw‖ ^ 2 =
      ‖dz‖ ^ 2 - 2 * θ * ⟪kroneckerActLp M dz, dx⟫_ℝ + θ ^ 2 * ‖kroneckerActLp Mᵀ dx‖ ^ 2 := by
    rw [hT_diff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hθ.le, mul_pow,
      real_inner_smul_right, hinner_adj]
    ring
  have hres_sq : ‖(z - Tz) - (w - Tw)‖ ^ 2 = θ ^ 2 * ‖kroneckerActLp Mᵀ dx‖ ^ 2 := by
    rw [hres_diff, norm_smul, Real.norm_of_nonneg hθ.le, mul_pow]
  have hcoef_eq : θ ^ 2 + ((1 - η) / η) * θ ^ 2 = θ * (1 - γ * μ / 2) := by
    dsimp only [η]; field_simp [hθ.ne', hden_pos.ne']; ring
  change ‖Tz - Tw‖ ^ 2 + ((1 - η) / η) * ‖(z - Tz) - (w - Tw)‖ ^ 2 ≤ ‖dz‖ ^ 2
  rw [hT_sq, hres_sq]
  nlinarith [hcoef_eq, hθ.le]

/-- Specialization of `fbOp_isConicallyAveraged` under the full standing assumption
`IsDistFBStand`. -/
theorem fbOp_isConicallyAveraged_of_stand {n p m : ℕ} (hn : 2 ≤ n)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β θ γ : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hγ : 0 < γ) (hγμ : γ * fbCocoConstant P R M β < 2) :
    IsConicallyAveraged (2 * θ / (2 - γ * fbCocoConstant P R M β))
      (fbOp d M N P R A B θ γ) :=
  fbOp_isConicallyAveraged hn hA hβ hB hStand.ker_transpose hStand.transpose_mulVec_P
    hStand.mulVec_R hStand.posSemidef hStand.strictlyLowerTriangular_N
    (fun _ _ hij ↦ hStand.eq_zero_P_of_le hij) (fun _ _ hjt ↦ hStand.eq_zero_R_of_lt hjt)
    hθ hγ hγμ

end OperatorAndConical

/-! ### Auxiliary Mapping `eMap` and Fixed-Point Characterizations (`l:known-e`) -/

section KnownE

variable {n p m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Pre-projected vector `(d_i x_i^γ(z) - (N x^γ(z))_{≤ i-1})_{i=1}^n` entering
`\eqref{eq:def-e}`. -/
@[expose] noncomputable def eMapPre
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) : PiLp 2 (fun _ : Fin n ↦ X) :=
  WithLp.toLp 2 fun i ↦
    d i • fbResolvent d M N P R A B γ z i -
      ∑ j ∈ Finset.Iio i, N i j • fbResolvent d M N P R A B γ z j

/-- Coordinatewise evaluation of `eMapPre`. -/
@[simp, grind =]
theorem eMapPre_apply
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    eMapPre d M N P R A B γ z i =
      d i • fbResolvent d M N P R A B γ z i -
        ∑ j ∈ Finset.Iio i, N i j • fbResolvent d M N P R A B γ z j :=
  rfl

/-- Canonical auxiliary mapping $\mathbf{e}^\gamma(\mathbf{z}) =
P_{\mathrm{ran}(\mathbf{M})}(d_i \mathbf{x}_i^\gamma(\mathbf{z}) -
(\mathbf{N}\mathbf{x}^\gamma(\mathbf{z}))_{\le i-1})_{i=1}^n$ (`\eqref{eq:def-e}`). -/
@[expose] noncomputable def eMap
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) : PiLp 2 (fun _ : Fin n ↦ X) :=
  Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) M))
    (eMapPre d M N P R A B γ z)

/-- Definitional unfolding of `eMap`. -/
theorem eMap_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    eMap d M N P R A B γ z =
      Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) M))
        (eMapPre d M N P R A B γ z) :=
  rfl

private lemma isClosed_range_kroneckerActLp (M : Matrix (Fin n) (Fin m) ℝ) :
    IsClosed (Set.range (kroneckerActLp (H := X) M)) := by
  have heq : Set.range (kroneckerActLp (H := X) M) =
      {y : PiLp 2 (fun _ : Fin n ↦ X) | kroneckerActCLM (M * M.pinv) y = y} := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨kroneckerActLp M.pinv y, ?_⟩⟩
    · rintro ⟨z, rfl⟩
      simp only [Set.mem_ofPred_eq, kroneckerActCLM_apply]
      rw [← kroneckerActLp_mul, Matrix.mul_pinv_mul_self]
    · simp only [Set.mem_ofPred_eq, kroneckerActCLM_apply] at hy
      exact (kroneckerActLp_mul M M.pinv y).symm.trans hy
  rw [heq]
  exact isClosed_eq (kroneckerActCLM (M * M.pinv)).continuous continuous_id

private lemma convex_range_kroneckerActLp (M : Matrix (Fin n) (Fin m) ℝ) :
    Convex ℝ (Set.range (kroneckerActLp (H := X) M)) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b _ _ _
  exact ⟨a • u + b • v, by rw [kroneckerActLp_add, kroneckerActLp_smul, kroneckerActLp_smul]⟩

private lemma nearestPointProj_range_kroneckerActLp [CompleteSpace X]
    (M : Matrix (Fin n) (Fin m) ℝ) (y : PiLp 2 (fun _ : Fin n ↦ X)) :
    Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) M)) y =
      kroneckerActLp M (kroneckerActLp M.pinv y) := by
  let S : Set (PiLp 2 (fun _ : Fin n ↦ X)) := Set.range (kroneckerActLp (H := X) M)
  have hS_ne : S.Nonempty := ⟨0, 0, kroneckerActLp_zero_vec M⟩
  have hS_closed : IsClosed S := isClosed_range_kroneckerActLp M
  have hS_conv : Convex ℝ S := convex_range_kroneckerActLp M
  let u := kroneckerActLp M (kroneckerActLp M.pinv y)
  have hu_mem : u ∈ S := ⟨kroneckerActLp M.pinv y, rfl⟩
  have horth : ∀ w ∈ S, ⟪y - u, w - u⟫_ℝ ≤ 0 := by
    rintro _ ⟨z, rfl⟩
    have hdiff : kroneckerActLp M z - u = kroneckerActLp M (z - kroneckerActLp M.pinv y) := by
      dsimp only [u]; rw [kroneckerActLp_sub]
    have hyu : y - u = kroneckerActLp ((1 : Matrix (Fin n) (Fin n) ℝ) - M * M.pinv) y := by
      dsimp only [u]; rw [← kroneckerActLp_mul]; ext i
      simp [kroneckerActLp_apply, Matrix.sub_apply, Matrix.one_apply, sub_smul,
        Finset.sum_sub_distrib]
    have hherm : (1 - M * M.pinv)ᵀ * M = 0 := by
      have hs : (M * M.pinv)ᵀ = M * M.pinv := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.isHermitian_mul_pinv M).eq
      rw [Matrix.transpose_sub, Matrix.transpose_one, hs, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_pinv_mul_self, sub_self]
    rw [hdiff, hyu, inner_kroneckerActLp_left, ← kroneckerActLp_mul, hherm, kroneckerActLp_zero,
      inner_zero_right]
  have hunp : y ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp
    ((Metric.mem_metricProjSet_iff_inner_le_zero hS_conv).2 ⟨hu_mem, horth⟩)).symm

/-- Nonexpansiveness of the nearest-point projection defining `eMap`. -/
theorem norm_eMap_sub_le [CompleteSpace X]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z w : PiLp 2 (fun _ : Fin m ↦ X)) :
    ‖eMap d M N P R A B γ z - eMap d M N P R A B γ w‖ ≤
      ‖eMapPre d M N P R A B γ z - eMapPre d M N P R A B γ w‖ := by
  let S : Set (PiLp 2 (fun _ : Fin n ↦ X)) := Set.range (kroneckerActLp (H := X) M)
  have hS_ne : S.Nonempty := ⟨0, 0, kroneckerActLp_zero_vec M⟩
  have hS_closed : IsClosed S := isClosed_range_kroneckerActLp M
  have hS_conv : Convex ℝ S := convex_range_kroneckerActLp M
  have hfirm : IsFirmlyNonexpansive (Metric.nearestPointProj S) := by
    rw [← funext (resolvent_convexNormalCone_eq_nearestPointProj hS_ne hS_closed hS_conv one_pos)]
    exact (isMaximalMonotone_convexNormalCone hS_ne hS_closed
      hS_conv).isFirmlyNonexpansive_resolvent one_pos
  simpa [eMap_def, S, dist_eq_norm] using
    hfirm.lipschitzWith_one.dist_le_mul (eMapPre d M N P R A B γ z) (eMapPre d M N P R A B γ w)

/-- Unconditional matrix pseudoinverse representation
`eMap ... γ z = (M ⊗ Id) (M† ⊗ Id) (eMapPre ... γ z)`. -/
theorem eMap_eq_kroneckerActLp_mul_pinv [CompleteSpace X]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    eMap d M N P R A B γ z = kroneckerActLp M (kroneckerActLp M.pinv (eMapPre d M N P R A B γ z)) :=
  nearestPointProj_range_kroneckerActLp M (eMapPre d M N P R A B γ z)

/-- Explicit mean-subtraction formula for `eMap` (`\eqref{e:range-M}`) when `ker(Mᵀ) = ℝ 1`. -/
theorem eMap_apply_of_ker [NeZero n] [CompleteSpace X]
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (d : Fin n → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    eMap d M N P R A B γ z i =
      eMapPre d M N P R A B γ z i - (n : ℝ)⁻¹ • ∑ t : Fin n, eMapPre d M N P R A B γ z t := by
  rw [eMap_eq_kroneckerActLp_mul_pinv]
  exact kroneckerActLp_mul_pinv_eq_sub_mean hker (eMapPre d M N P R A B γ z) i

/-- `eMap` belongs to `Set.range (kroneckerActLp M)`. -/
theorem eMap_mem_range [CompleteSpace X]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    eMap d M N P R A B γ z ∈ Set.range (kroneckerActLp (H := X) M) := by
  rw [eMap_eq_kroneckerActLp_mul_pinv]
  exact ⟨kroneckerActLp M.pinv _, rfl⟩

private lemma sum_col_eq_zero_of_ker {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (j : Fin m) : ∑ i : Fin n, M i j = 0 := by
  have hmem : (fun _ : Fin n ↦ (1 : ℝ)) ∈ LinearMap.ker Mᵀ.mulVecLin := by
    rw [hker]; exact Submodule.subset_span (Set.mem_singleton _)
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congr_fun hmem j

/-- Coordinatewise zero-sum characterization of `Set.range (kroneckerActLp M)` when
`ker(Mᵀ) = ℝ 1`. -/
theorem mem_range_kroneckerActLp_iff [NeZero n]
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    {y : PiLp 2 (fun _ : Fin n ↦ X)} :
    y ∈ Set.range (kroneckerActLp (H := X) M) ↔ ∑ i : Fin n, y i = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [Finset.sum_congr rfl fun i _ ↦ kroneckerActLp_apply M z i, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_smul, sum_col_eq_zero_of_ker hker j, zero_smul]
  · intro hsum
    refine ⟨kroneckerActLp M.pinv y, ?_⟩
    ext i
    rw [kroneckerActLp_mul_pinv_eq_sub_mean hker y i, hsum, smul_zero, sub_zero]

private lemma eq_const_of_kroneckerActLp_transpose_eq_zero [NeZero n]
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    {x : PiLp 2 (fun _ : Fin n ↦ X)} (hx : kroneckerActLp Mᵀ x = 0) :
    ∃ xBar : X, ∀ i : Fin n, x i = xBar := by
  refine ⟨x 0, fun i ↦ ext_inner_left ℝ fun v ↦ ?_⟩
  let u : Fin n → ℝ := fun k ↦ ⟪v, x k⟫_ℝ
  have hu : u ∈ LinearMap.ker Mᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext j
    have hxj : kroneckerActLp Mᵀ x j = 0 := by rw [hx]; rfl
    calc (Mᵀ *ᵥ u) j = ∑ k : Fin n, Mᵀ j k * ⟪v, x k⟫_ℝ := rfl
      _ = ⟪v, ∑ k : Fin n, Mᵀ j k • x k⟫_ℝ := by simp_rw [← real_inner_smul_right, ← inner_sum]
      _ = ⟪v, kroneckerActLp Mᵀ x j⟫_ℝ := rfl
      _ = 0 := by rw [hxj, inner_zero_right]
  rw [hker, Submodule.mem_span_singleton] at hu
  obtain ⟨c, hc⟩ := hu
  have hi := congr_fun hc i
  have h0 := congr_fun hc 0
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, u] at hi h0
  rw [← hi, ← h0]

/-- **Proposition `\label{l:known-e}` (`\ref{l:known-e-ii}`)**: if
$\ker(M^\top) = \mathbb{R}\mathbf{1}$ and $\theta > 0$, then
$\mathbf{z} \in \mathrm{Fix}(T_{\theta,\gamma})$ if and only if
$\mathbf{x}^\gamma(\mathbf{z})$ has all components equal to a single vector $\bar{x} \in X$. -/
theorem mem_fixedPoints_fbOp_iff_const [NeZero n]
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (d : Fin n → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) {θ γ : ℝ} (hθ : 0 < θ)
    {z : PiLp 2 (fun _ : Fin m ↦ X)} :
    z ∈ Function.fixedPoints (fbOp d M N P R A B θ γ) ↔
      ∃ xBar : X, ∀ i : Fin n, fbResolvent d M N P R A B γ z i = xBar := by
  rw [Function.mem_fixedPoints_iff]
  change z - θ • kroneckerActLp Mᵀ (fbResolvent d M N P R A B γ z) = z ↔ _
  rw [sub_eq_self, smul_eq_zero, or_iff_right hθ.ne']
  constructor
  · exact eq_const_of_kroneckerActLp_transpose_eq_zero hker
  · rintro ⟨xBar, hx⟩
    ext j
    simp only [kroneckerActLp_apply, PiLp.zero_apply, Matrix.transpose_apply]
    simp_rw [hx, ← Finset.sum_smul, sum_col_eq_zero_of_ker hker j, zero_smul]

/-- **Proposition `\label{l:known-e}` (`\ref{l:known-e-iii}`)**: under
`\ref{a:stand}\ref{a:stand_kerM}`, `\ref{a:stand_triangular}` (for $N$), and `\ref{a:stand_N}`,
at any fixed point $\mathbf{z} \in \mathrm{Fix}(T_{\theta,\gamma})$ ($\theta > 0$) with consensus
vector $\bar{x}$,
$\mathbf{e}^\gamma(\mathbf{z})_i = \bigl(d_i - \sum_{j < i} N_{ij}\bigr) \bar{x}$. -/
theorem eMap_eq_of_mem_fixedPoints_fbOp [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hN : IsStrictlyLowerTriangular N)
    (hNsum : ∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {θ γ : ℝ} (hθ : 0 < θ)
    {z : PiLp 2 (fun _ : Fin m ↦ X)}
    (hz : z ∈ Function.fixedPoints (fbOp d M N P R A B θ γ)) :
    ∃ xBar : X, (∀ i : Fin n, fbResolvent d M N P R A B γ z i = xBar) ∧
      ∀ i : Fin n, eMap d M N P R A B γ z i =
        (d i - ∑ j ∈ Finset.Iio i, N i j) • xBar := by
  obtain ⟨xBar, hx⟩ := (mem_fixedPoints_fbOp_iff_const hker d N P R A B hθ).mp hz
  refine ⟨xBar, hx, fun i ↦ ?_⟩
  rw [eMap_apply_of_ker hker]
  have hpre : ∀ k : Fin n, eMapPre d M N P R A B γ z k =
      (d k - ∑ j ∈ Finset.Iio k, N k j) • xBar := fun k ↦ by
    rw [eMapPre_apply]; simp_rw [hx, ← Finset.sum_smul, sub_smul]
  have hsum : ∑ k : Fin n, eMapPre d M N P R A B γ z k = 0 := by
    simp_rw [hpre, ← Finset.sum_smul, Finset.sum_sub_distrib]
    have hNs : ∑ k : Fin n, ∑ j ∈ Finset.Iio k, N k j = ∑ k : Fin n, ∑ j : Fin n, N k j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      exact hN k j (not_lt.mp (Finset.mem_Iio.not.mp hj))
    rw [hNs, hNsum, sub_self, zero_smul]
  rw [hpre i, hsum, smul_zero, sub_zero]

/-- Consensus vector of any fixed point $\mathbf{z} \in \mathrm{Fix}(T_{\theta,\gamma})$ belongs
to $\mathrm{zer}\bigl(\sum_{i=1}^n A_i + \sum_{j=1}^p B_j\bigr)$. -/
theorem fbResolvent_mem_zeroSet_of_mem_fixedPoints_fbOp [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hP : Pᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ))
    (hR : R *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ))
    (hNsum : ∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i)
    (hN : IsStrictlyLowerTriangular N)
    (hP_tri : ∀ (i : Fin n) (j : Fin p), (i : ℕ) ≤ (j : ℕ) → P i j = 0)
    (hR_tri : ∀ (j : Fin p) (t : Fin n), (j : ℕ) < (t : ℕ) → R j t = 0)
    {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {z : PiLp 2 (fun _ : Fin m ↦ X)}
    (hz : z ∈ Function.fixedPoints (fbOp d M N P R A B θ γ)) :
    ∀ i : Fin n, fbResolvent d M N P R A B γ z i ∈
      zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) := by
  obtain ⟨xBar, hx⟩ := (mem_fixedPoints_fbOp_iff_const hker d N P R A B hθ).mp hz
  have hxBar_mem : xBar ∈
      zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x)) := by
    let u : Fin n → X := fun i ↦
      γ⁻¹ • ((kroneckerActLp M z i + ∑ j : Fin n, N i j • xBar -
        γ • ∑ j : Fin p, P i j • B j xBar) - d i • xBar)
    have hu_mem : ∀ i : Fin n, u i ∈ A i xBar := fun i ↦ by
      have hres := fbResolvent_apply_eq_full (M := M) (d := d) hN hP_tri hR_tri A B γ z i
      have hspec := (hA i).sub_resolvent_mem (div_pos hγ (hd_pos i))
        ((d i)⁻¹ • (kroneckerActLp M z i + kroneckerActLp N (fbResolvent d M N P R A B γ z) i -
          γ • kroneckerActLp P (WithLp.toLp 2 fun j ↦
            B j (kroneckerActLp R (fbResolvent d M N P R A B γ z) j)) i))
      rw [← hres, hx i] at hspec
      have hRx : ∀ j : Fin p,
          kroneckerActLp R (fbResolvent d M N P R A B γ z) j = xBar := fun j ↦ by
        rw [kroneckerActLp_apply]; simp_rw [hx, ← Finset.sum_smul]
        have hsumR : ∑ t : Fin n, R j t = 1 := by
          simpa [Matrix.mulVec, dotProduct] using congr_fun hR j
        rw [hsumR, one_smul]
      have hNx : kroneckerActLp N (fbResolvent d M N P R A B γ z) i =
          ∑ j : Fin n, N i j • xBar := by
        rw [kroneckerActLp_apply]; simp_rw [hx]
      have hPx : kroneckerActLp P (WithLp.toLp 2 fun j ↦
          B j (kroneckerActLp R (fbResolvent d M N P R A B γ z) j)) i =
          ∑ j : Fin p, P i j • B j xBar := by
        rw [kroneckerActLp_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          change P i j • B j _ = P i j • B j xBar; rw [hRx j]
      rw [hNx, hPx] at hspec
      have hcoef : (γ / d i)⁻¹ = γ⁻¹ * d i := by field_simp [hγ.ne', (hd_pos i).ne']
      have heq : (γ / d i)⁻¹ • ((d i)⁻¹ • (kroneckerActLp M z i + ∑ j : Fin n, N i j • xBar -
          γ • ∑ j : Fin p, P i j • B j xBar) - xBar) = u i := by
        dsimp only [u]; rw [hcoef, mul_smul, smul_sub, smul_inv_smul₀ (hd_pos i).ne']
      rwa [heq] at hspec
    have hM_sum : ∑ i : Fin n, kroneckerActLp M z i = 0 :=
      (mem_range_kroneckerActLp_iff hker).mp ⟨z, rfl⟩
    have hN_sum : ∑ i : Fin n, ∑ j : Fin n, N i j • xBar = (∑ i : Fin n, d i) • xBar := by
      simp_rw [← Finset.sum_smul, hNsum]
    have hP_sum : ∑ i : Fin n, ∑ j : Fin p, P i j • B j xBar = ∑ j : Fin p, B j xBar := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsumP : ∑ i : Fin n, P i j = 1 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congr_fun hP j
      rw [← Finset.sum_smul, hsumP, one_smul]
    have hsum_u : ∑ i : Fin n, u i = -(∑ j : Fin p, B j xBar) := by
      dsimp only [u]
      rw [← Finset.smul_sum]
      have hinner : ∑ i : Fin n, ((kroneckerActLp M z i + ∑ j : Fin n, N i j • xBar -
          γ • ∑ j : Fin p, P i j • B j xBar) - d i • xBar) =
          -(γ • ∑ j : Fin p, B j xBar) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
          hM_sum, hN_sum, hP_sum]
        have hd_s : ∑ i : Fin n, d i • xBar = (∑ i : Fin n, d i) • xBar := (Finset.sum_smul).symm
        rw [hd_s]; abel
      rw [hinner, smul_neg, inv_smul_smul₀ hγ.ne']
    exact ⟨-(∑ j : Fin p, B j xBar), ⟨u, fun i _ ↦ hu_mem i, hsum_u⟩,
      ∑ j : Fin p, B j xBar, rfl, neg_add_cancel _⟩
  intro i; rwa [hx i]

/-- **Proposition `\label{l:known-e}` (`\ref{l:known-e-0}`)**: under `\ref{a:stand}`
(i)–(iii),(v),(vi) with positive $d_i$ and maximally monotone $A_i$,
$\mathrm{Fix}(T_{\theta,\gamma}) \neq \varnothing \iff
\mathrm{zer}\bigl(\sum_{i=1}^n A_i + \sum_{j=1}^p B_j\bigr) \neq \varnothing$. -/
theorem nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hP : Pᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ))
    (hR : R *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin p ↦ (1 : ℝ))
    (hNsum : ∑ i : Fin n, ∑ j : Fin n, N i j = ∑ i : Fin n, d i)
    (hN : IsStrictlyLowerTriangular N)
    (hP_tri : ∀ (i : Fin n) (j : Fin p), (i : ℕ) ≤ (j : ℕ) → P i j = 0)
    (hR_tri : ∀ (j : Fin p) (t : Fin n), (j : ℕ) < (t : ℕ) → R j t = 0)
    {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) :
    (Function.fixedPoints (fbOp d M N P R A B θ γ)).Nonempty ↔
      (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x))).Nonempty := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, fbResolvent_mem_zeroSet_of_mem_fixedPoints_fbOp
      hA hd_pos hker hP hR hNsum hN hP_tri hR_tri hθ hγ hz 0⟩
  · rintro ⟨xBar, hxBar⟩
    simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_opSum_iff, mem_ofFun_iff] at hxBar
    obtain ⟨_, ⟨u, hu, rfl⟩, _, rfl, hzero⟩ := hxBar
    let y : PiLp 2 (fun _ : Fin n ↦ X) := WithLp.toLp 2 fun i ↦
      d i • xBar + γ • u i - ∑ j : Fin n, N i j • xBar + γ • ∑ j : Fin p, P i j • B j xBar
    have hy_sum : ∑ i : Fin n, y i = 0 := by
      have hN_sum : ∑ i : Fin n, ∑ j : Fin n, N i j • xBar = (∑ i : Fin n, d i) • xBar := by
        simp_rw [← Finset.sum_smul, hNsum]
      have hP_sum : ∑ i : Fin n, ∑ j : Fin p, P i j • B j xBar = ∑ j : Fin p, B j xBar := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsumP : ∑ i : Fin n, P i j = 1 := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congr_fun hP j
        rw [← Finset.sum_smul, hsumP, one_smul]
      change ∑ i : Fin n, (d i • xBar + γ • u i - ∑ j : Fin n, N i j • xBar +
        γ • ∑ j : Fin p, P i j • B j xBar) = 0
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, hN_sum,
        hP_sum]
      have hd_s : ∑ i : Fin n, d i • xBar = (∑ i : Fin n, d i) • xBar := (Finset.sum_smul).symm
      rw [hd_s]
      calc (∑ i : Fin n, d i) • xBar + γ • ∑ i : Fin n, u i - (∑ i : Fin n, d i) • xBar +
            γ • ∑ j : Fin p, B j xBar
          = γ • (∑ i : Fin n, u i + ∑ j : Fin p, B j xBar) := by rw [smul_add]; abel
        _ = 0 := by rw [hzero, smul_zero]
    obtain ⟨z, hz⟩ := (mem_range_kroneckerActLp_iff hker).mpr hy_sum
    have hx_eq : ∀ i : Fin n, fbResolvent d M N P R A B γ z i = xBar := fun i ↦ by
      refine (wellFounded_lt (α := Fin n)).induction (C := fun k ↦
        fbResolvent d M N P R A B γ z k = xBar) i fun k ih ↦ ?_
      rw [fbResolvent_apply, fbResolventStep]
      have hN_ih : ∑ j ∈ Finset.Iio k, N k j • fbResolvent d M N P R A B γ z j =
          ∑ j : Fin n, N k j • xBar := by
        have hc : ∑ j ∈ Finset.Iio k, N k j • fbResolvent d M N P R A B γ z j =
            ∑ j ∈ Finset.Iio k, N k j • xBar :=
          Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_Iio.mp hj)]
        rw [hc]; exact (hN.sum_eq_sum_lt (fun _ ↦ xBar) k).symm
      have hP_ih : fbStepP P R B k (WithLp.ofLp (fbResolvent d M N P R A B γ z)) =
          ∑ j : Fin p, P k j • B j xBar := by
        rw [fbStepP_congr_lt P R B k fun t ht ↦ ih t ht]
        have heq := fbStepP_eq_full hP_tri hR_tri B (WithLp.toLp 2 (fun _ : Fin n ↦ xBar)) k
        have hRx : ∀ j : Fin p,
            kroneckerActLp R (WithLp.toLp 2 (fun _ : Fin n ↦ xBar)) j = xBar := fun j ↦ by
          rw [kroneckerActLp_apply]; simp only [← Finset.sum_smul]
          have hR1 : ∑ t : Fin n, R j t = 1 := by
            simpa [Matrix.mulVec, dotProduct] using congr_fun hR j
          change (∑ t : Fin n, R j t) • xBar = xBar
          rw [hR1, one_smul]
        rw [heq, kroneckerActLp_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          change P k j • B j _ = P k j • B j xBar; rw [hRx j]
      rw [hN_ih, hP_ih, show kroneckerActLp M z k = y k by rw [hz]]
      have harg : (d k)⁻¹ •
          (y k + ∑ j : Fin n, N k j • xBar - γ • ∑ j : Fin p, P k j • B j xBar) =
          xBar + (γ / d k) • u k := by
        have hlin : y k + ∑ j : Fin n, N k j • xBar - γ • ∑ j : Fin p, P k j • B j xBar =
            d k • xBar + γ • u k := by dsimp only [y]; abel
        rw [hlin, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (hd_pos k).ne', one_smul,
          div_eq_inv_mul]
      rw [harg]
      exact ((hA k).eq_resolvent_iff (div_pos hγ (hd_pos k))).mpr
        ⟨u k, hu k (Finset.mem_univ k), rfl⟩ |>.symm
    exact ⟨z, (mem_fixedPoints_fbOp_iff_const hker d N P R A B hθ).mpr ⟨xBar, hx_eq⟩⟩

end KnownE

/-- Specialization of `nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet` under `IsDistFBStand`
(`2 ≤ n`). -/
theorem nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet_of_stand {n p m : ℕ} (hn : 2 ≤ n)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X}
    (hA : ∀ i, IsMaximalMonotone (A i)) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) :
    (Function.fixedPoints (fbOp d M N P R A B θ γ)).Nonempty ↔
      (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x))).Nonempty := by
  have : NeZero n := ⟨by omega⟩
  exact nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet hA (hStand.pos_diag hn)
    hStand.ker_transpose hStand.transpose_mulVec_P hStand.mulVec_R hStand.sum_N_eq_sum_d
    hStand.strictlyLowerTriangular_N (fun _ _ hij ↦ hStand.eq_zero_P_of_le hij)
    (fun _ _ hjt ↦ hStand.eq_zero_R_of_lt hjt) hθ hγ

end Papers.arxiv_2601_15531
