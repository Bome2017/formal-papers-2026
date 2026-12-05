module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Koki Takahashi, Shun Watanabe, "Classical-Quantum Channel Resolvability Using Matrix Multiplicative
Weight Update Algorithm", arXiv:2601.12230 (v1), https://arxiv.org/abs/2601.12230.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12230.TypeMarginalCovering
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Classical-Quantum Channel Resolvability for General Inputs (Theorem 3)

This module formalizes the two-stage product codebook construction and Theorem 3 in Section V-B
of `arXiv:2601.12230v1`:

- `typeMixtureCodebook`: two-stage product codebook combining `typeMarginalCodebook` and
  `fixedTypeResolvabilityCodebook`.
- `exists_typeMixtureCodebook_of_subset`: unified trace-distance bound for any good type subset
  $S \subseteq \mathcal{T}_n$ and target rate $R \ge \sup_{T \in S} I(T, W)$.
- `quantum_channel_resolvability_general`: Theorem 3 (`R = C(W)`).

## Main declarations

- `Papers.arxiv_2601_12230.typeMixtureCodebook`
- `Papers.arxiv_2601_12230.exists_typeMixtureCodebook_of_subset`
- `Papers.arxiv_2601_12230.quantum_channel_resolvability_general`
-/

public section

noncomputable section

open Filter Matrix ProbabilityTheory Set Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2601_12230

/-! ### 3. Two-Stage Product Codebook and Unified Type-Restricted Resolvability -/

section ProductCodebook

/-- Two-stage product codebook of size `L`: generates a type codebook `C' : Fin L' → NType X n`
via `typeMarginalCodebook`, a fixed-type codebook `C_T : Fin L_T → (Fin n → X)` for each type
`T` via `fixedTypeResolvabilityCodebook`, and indexes the `L' * L_T` product codewords cyclically
over `Fin L`. -/
def typeMixtureCodebook {X d : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype d] [DecidableEq d]
    (W : X → Matrix d d ℂ) {n : ℕ} (p : (Fin n → X) → ℝ)
    (ε τ τ₀ ε' τ' : ℝ) (L' L_T L : ℕ) : Fin L → (Fin n → X) :=
  let C' := typeMarginalCodebook ε' τ' (typeMarginal p) L'
  let C_T : NType X n → Fin L_T → (Fin n → X) := fun T ↦
    fixedTypeResolvabilityCodebook W n T.2 (condTypeDist p T) ε τ τ₀ L_T
  if hM : 0 < L' * L_T then
    let hLT_pos : 0 < L_T := Nat.pos_of_mul_pos_left hM
    fun l ↦
      let m := l.val % (L' * L_T)
      let l' : Fin L' := ⟨m / L_T, (Nat.div_lt_iff_lt_mul hLT_pos).mpr (Nat.mod_lt _ hM)⟩
      let l_T : Fin L_T := ⟨m % L_T, Nat.mod_lt _ hLT_pos⟩
      C_T (C' l') l_T
  else
    fun _ ↦ fun _ ↦ Classical.arbitrary X

/-- **Unified two-stage resolvability bound**: if `S : Finset (NType X n)` satisfies
`∀ T ∈ S, holevoInfo T.1 W ≤ R` and tail mass `∑ T ∈ Finset.univ \ S, typeMarginal p T ≤ η_tail`,
then `typeMixtureCodebook` achieves
`Matrix.traceDist (channelOutput (channelTensorState W) p)`
and `codebookOutput (channelTensorState W) C` is at most
`β(ε, τ, τ₀) + (2ε' + τ') + η_tail + (L' * L_T) / L`. -/
theorem exists_typeMixtureCodebook_of_subset {X d : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype d] [DecidableEq d]
    {W : X → Matrix d d ℂ} (hW : IsCQChannel W)
    {n : ℕ} {p : (Fin n → X) → ℝ} (hp : IsProbDist p)
    (S : Finset (NType X n)) {R η_tail : ℝ}
    (hR_S : ∀ T ∈ S, holevoInfo T.1 W ≤ R)
    (htail : ∑ T ∈ Finset.univ \ S, typeMarginal p T ≤ η_tail)
    {ε τ τ₀ ε' τ' : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hτ : τ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hτ₀ : τ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2 - τ))
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2) (hτ'0 : 0 < τ') (hτ'1 : τ' ≤ 1)
    {L' L_T L : ℕ} (hL'0 : 0 < L') (hLT0 : 0 < L_T) (hL_ge : L' * L_T ≤ L)
    (hL' : ((n + 1 : ℝ) ^ Fintype.card X) *
        ((Fintype.card X : ℝ) * Real.log (n + 1)) / (ε' ^ 2 * τ') ≤ L')
    (hLT : Real.exp ((n : ℝ) * R +
        (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
          ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
          ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt n) *
        ((n : ℝ) * Real.log (Fintype.card d) / (ε ^ 2 * τ₀)) ≤ L_T) :
    let C := typeMixtureCodebook W p ε τ τ₀ ε' τ' L' L_T L
    Matrix.traceDist (channelOutput (channelTensorState W) p)
        (codebookOutput (channelTensorState W) C) ≤
      (3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) +
        2 * Real.sqrt τ + Real.sqrt (2 * τ)) + (2 * ε' + τ') + η_tail +
        ((L' * L_T : ℝ) / L) := by
  have hM_pos : 0 < L' * L_T := Nat.mul_pos hL'0 hLT0
  have hL0 : 0 < L := lt_of_lt_of_le hM_pos hL_ge
  have hW_n : IsCQChannel (channelTensorState W (n := n)) := isCQChannel_channelTensorState hW n
  let q := typeMarginal p
  have hq : IsProbDist q := isProbDist_typeMarginal hp
  let C' := typeMarginalCodebook ε' τ' q L'
  let C_T : NType X n → Fin L_T → (Fin n → X) := fun T ↦
    fixedTypeResolvabilityCodebook W n T.2 (condTypeDist p T) ε τ τ₀ L_T
  let C_prod : Fin (L' * L_T) → (Fin n → X) := fun m ↦
    let l' : Fin L' := ⟨m.val / L_T, (Nat.div_lt_iff_lt_mul hLT0).mpr m.isLt⟩
    let l_T : Fin L_T := ⟨m.val % L_T, Nat.mod_lt _ hLT0⟩
    C_T (C' l') l_T
  let C := typeMixtureCodebook W p ε τ τ₀ ε' τ' L' L_T L
  have hC_eq : ∀ l : Fin L, C l = C_prod ⟨l.val % (L' * L_T), Nat.mod_lt _ hM_pos⟩ := fun l ↦ by
    dsimp only [C, typeMixtureCodebook, C_prod, q, C', C_T]
    exact congrFun (dite_eq_left hM_pos) l
  -- Step 1: Cyclic padding bound between `C` (size `L`) and `C_prod` (size `M = L' * L_T`).
  have hpad :
      Matrix.traceDist (codebookOutput (channelTensorState W) C)
        (codebookOutput (channelTensorState W) C_prod) ≤ (L' * L_T : ℝ) / L := by
    let M := L' * L_T
    let k := L / M
    let r := L % M
    have hL_div : M * k + r = L := Nat.div_add_mod L M
    have hr_lt : r < M := Nat.mod_lt L hM_pos
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
    have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    let W_M := codebookOutput (channelTensorState W) C_prod
    have hWM_dm : W_M.IsDensityMatrix := isDensityMatrix_codebookOutput hW_n C_prod hM_pos
    -- Clean block-sum decomposition over `Fin L` via `Finset.range (M * k + r)`:
    have hsum_L :
        ∑ l : Fin L, channelTensorState W (C l) =
          (k : ℝ) • ∑ m : Fin M, channelTensorState W (C_prod m) +
            ∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) := by
      have hfin_range :
          ∑ l : Fin L, channelTensorState W (C l) =
            ∑ i ∈ Finset.range L,
              channelTensorState W (C_prod ⟨i % M, Nat.mod_lt i hM_pos⟩) := by
        have h1 :
            ∑ l : Fin L, channelTensorState W (C l) =
              ∑ l : Fin L,
                channelTensorState W (C_prod ⟨l.val % M, Nat.mod_lt l.val hM_pos⟩) :=
          Finset.sum_congr rfl fun l _ ↦ congrArg (channelTensorState W) (hC_eq l)
        rw [h1, Fin.sum_univ_eq_sum_range (fun i ↦
          channelTensorState W (C_prod ⟨i % M, Nat.mod_lt i hM_pos⟩))]
      rw [hfin_range, ← hL_div, Finset.sum_range_add]
      congr 1
      · induction k with
        | zero => simp
        | succ k' ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_smul, one_smul]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hmod : (M * k' + m.val) % M = m.val := by
            rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt m.isLt]
          simp [hmod]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmod : (M * k + j.val) % M = j.val := by
          rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (lt_trans j.isLt hr_lt)]
        simp [hmod]
    have hWC_eq :
        codebookOutput (channelTensorState W) C =
          (((k * M : ℕ) : ℝ) / L) • W_M +
            (L : ℝ)⁻¹ •
              ∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) := by
      rw [codebookOutput_def, hsum_L, smul_add]
      congr 1
      dsimp only [W_M]
      rw [codebookOutput_def, smul_smul, smul_smul, Nat.cast_mul]
      congr 1
      field_simp [hL_pos.ne']
      ring
    have hdiff_eq :
        codebookOutput (channelTensorState W) C - W_M =
          (L : ℝ)⁻¹ •
            (∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) -
              (r : ℝ) • W_M) := by
      rw [hWC_eq]
      have hL_cast : (L : ℝ) = (k : ℝ) * (M : ℝ) + (r : ℝ) := by
        exact_mod_cast (by linarith : L = k * M + r)
      have hkmr_ne : (k : ℝ) * (M : ℝ) + (r : ℝ) ≠ 0 := by linarith
      have h1 : (((k * M : ℕ) : ℝ) / L) • W_M - W_M = -(((r : ℝ) / L) • W_M) := by
        calc (((k * M : ℕ) : ℝ) / L) • W_M - W_M
            = (((k * M : ℕ) : ℝ) / L) • W_M - (1 : ℝ) • W_M := by rw [one_smul]
          _ = (((k * M : ℕ) : ℝ) / L - 1) • W_M := by rw [sub_smul]
          _ = -(((r : ℝ) / L) • W_M) := by
              rw [Nat.cast_mul, ← neg_smul]
              congr 1
              rw [hL_cast]
              field_simp [hkmr_ne]
              ring
      calc (((k * M : ℕ) : ℝ) / L) • W_M +
              (L : ℝ)⁻¹ •
                ∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) - W_M
          = ((((k * M : ℕ) : ℝ) / L) • W_M - W_M) +
              (L : ℝ)⁻¹ •
                ∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) := by abel
        _ = -(((r : ℝ) / L) • W_M) +
              (L : ℝ)⁻¹ •
                ∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) := by
              rw [h1]
        _ = (L : ℝ)⁻¹ •
              (∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) -
                (r : ℝ) • W_M) := by
              rw [smul_sub, smul_smul, div_eq_inv_mul]
              abel
    rw [traceDist_eq_half_traceNorm, hdiff_eq, RCLike.real_smul_eq_coe_smul (K := ℂ),
      traceNorm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
    have hrem_norm :
        (∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩)).traceNorm ≤
          (r : ℝ) := by
      calc (∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩)).traceNorm
          ≤ ∑ j : Fin r, (channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩)).traceNorm :=
              traceNorm_finset_sum_le Finset.univ _
        _ = ∑ _j : Fin r, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hdm := (isCQChannel_def (channelTensorState W)).mp hW_n
                (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩)
              rw [hdm.posSemidef.traceNorm_eq_re_trace, hdm.re_trace]
        _ = (r : ℝ) := by simp
    have hrWM_norm : ((r : ℝ) • W_M).traceNorm = (r : ℝ) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), traceNorm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (Nat.cast_nonneg r), hWM_dm.posSemidef.traceNorm_eq_re_trace,
        hWM_dm.re_trace, mul_one]
    have hsub_norm :
        (∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) -
          (r : ℝ) • W_M).traceNorm ≤ 2 * (r : ℝ) := by
      rw [sub_eq_add_neg]
      calc (∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) +
              (-((r : ℝ) • W_M))).traceNorm
          ≤ (∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩)).traceNorm +
              (-((r : ℝ) • W_M)).traceNorm := traceNorm_add_le _ _
        _ ≤ (r : ℝ) + (r : ℝ) := by rw [traceNorm_neg, hrWM_norm]; linarith
        _ = 2 * (r : ℝ) := by ring
    have hr_le_M : (r : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hr_lt.le
    calc (1 / 2 : ℝ) * ((L : ℝ)⁻¹ *
            (∑ j : Fin r, channelTensorState W (C_prod ⟨j.val, lt_trans j.isLt hr_lt⟩) -
              (r : ℝ) • W_M).traceNorm)
        ≤ (1 / 2 : ℝ) * ((L : ℝ)⁻¹ * (2 * (r : ℝ))) := by gcongr
      _ = (r : ℝ) / L := by ring
      _ ≤ (M : ℝ) / L := div_le_div_of_nonneg_right hr_le_M hL_pos.le
      _ = (L' * L_T : ℝ) / L := by dsimp only [M]; rw [Nat.cast_mul]
  -- Step 2: Product codebook output equals empirical type average of fixed-type codebook outputs.
  let R_C' : NType X n → ℝ := fun T ↦
    (L' : ℝ)⁻¹ * ((Finset.univ.filter fun l' : Fin L' ↦ C' l' = T).card : ℝ)
  have hprod_eq :
      codebookOutput (channelTensorState W) C_prod =
        ∑ T : NType X n, R_C' T • codebookOutput (channelTensorState W) (C_T T) := by
    have hL'_pos : (0 : ℝ) < L' := Nat.cast_pos.mpr hL'0
    have hLT_pos : (0 : ℝ) < L_T := Nat.cast_pos.mpr hLT0
    rw [codebookOutput_def]
    have hsum_prod :
        ∑ m : Fin (L' * L_T), channelTensorState W (C_prod m) =
          ∑ l' : Fin L', ∑ l_T : Fin L_T, channelTensorState W (C_T (C' l') l_T) := by
      have h1 :
          ∑ m : Fin (L' * L_T), channelTensorState W (C_prod m) =
            ∑ m : Fin (L' * L_T),
              if hm : m.val < L' * L_T then channelTensorState W (C_prod ⟨m.val, hm⟩) else 0 :=
        Finset.sum_congr rfl fun m _ ↦ by rw [dite_eq_left m.isLt]
      have hrange_prod :
          ∀ a : ℕ,
            (∑ i ∈ Finset.range (a * L_T),
              if hi : i < L' * L_T then channelTensorState W (C_prod ⟨i, hi⟩) else 0) =
            ∑ l' ∈ Finset.range a, ∑ l_T ∈ Finset.range L_T,
              if hi : l' * L_T + l_T < L' * L_T then
                channelTensorState W (C_prod ⟨l' * L_T + l_T, hi⟩)
              else 0 := by
        intro a
        induction a with
        | zero => simp
        | succ a ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
      rw [h1, Fin.sum_univ_eq_sum_range (fun i ↦
        if hi : i < L' * L_T then channelTensorState W (C_prod ⟨i, hi⟩) else 0),
        hrange_prod L']
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l_T _ ↦ ?_
      have hlt : l'.val * L_T + l_T.val < L' * L_T := by
        calc l'.val * L_T + l_T.val < l'.val * L_T + L_T := Nat.add_lt_add_left l_T.isLt _
          _ = (l'.val + 1) * L_T := by ring
          _ ≤ L' * L_T := Nat.mul_le_mul_right L_T l'.isLt
      have hdiv : (l'.val * L_T + l_T.val) / L_T = l'.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hLT0, Nat.div_eq_of_lt l_T.isLt, add_zero]
      have hmod : (l'.val * L_T + l_T.val) % L_T = l_T.val := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt l_T.isLt]
      simp [C_prod, hlt, hdiv, hmod]
    rw [hsum_prod, Nat.cast_mul, mul_inv, mul_smul, Finset.smul_sum]
    have hfib := Finset.sum_fiberwise Finset.univ C'
      (fun l' : Fin L' ↦ (L_T : ℝ)⁻¹ • ∑ l_T : Fin L_T, channelTensorState W (C_T (C' l') l_T))
    rw [← hfib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hconst :
        ∑ l' ∈ Finset.univ.filter (fun l' : Fin L' ↦ C' l' = T),
          (L_T : ℝ)⁻¹ • ∑ l_T : Fin L_T, channelTensorState W (C_T (C' l') l_T) =
        ((Finset.univ.filter (fun l' : Fin L' ↦ C' l' = T)).card : ℝ) •
          codebookOutput (channelTensorState W) (C_T T) := by
      have hcong :
          ∑ l' ∈ Finset.univ.filter (fun l' : Fin L' ↦ C' l' = T),
            (L_T : ℝ)⁻¹ • ∑ l_T : Fin L_T, channelTensorState W (C_T (C' l') l_T) =
          ∑ _l' ∈ Finset.univ.filter (fun l' : Fin L' ↦ C' l' = T),
            codebookOutput (channelTensorState W) (C_T T) := by
        refine Finset.sum_congr rfl fun l' hl' ↦ ?_
        have hlT : C' l' = T := (Finset.mem_filter.mp hl').2
        rw [hlT, codebookOutput_def]
      rw [hcong, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [hconst, smul_smul]
  -- Step 3: Decompose `W_p - W_{C_prod}` into type-marginal error, good-type error, and tail error.
  let β : ℝ := 3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) +
    2 * Real.sqrt τ + Real.sqrt (2 * τ)
  have hβ_nn : 0 ≤ β := by
    rcases hε with ⟨hε0, _⟩; rcases hτ with ⟨hτ0, _⟩; rcases hτ₀ with ⟨hτ₀0, _⟩
    dsimp only [β]
    positivity
  have hprod_bound :
      Matrix.traceDist (channelOutput (channelTensorState W) p)
        (codebookOutput (channelTensorState W) C_prod) ≤
      β + (2 * ε' + τ') + η_tail := by
    rw [channelOutput_eq_sum_typeMarginal W hp, hprod_eq, traceDist_eq_half_traceNorm,
      ← Finset.sum_sub_distrib]
    have hsplit :
        ∑ T : NType X n,
          (q T • channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)) -
            R_C' T • codebookOutput (channelTensorState W) (C_T T)) =
        ∑ T : NType X n, (q T - R_C' T) • codebookOutput (channelTensorState W) (C_T T) +
          ∑ T : NType X n,
            q T • (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)) -
              codebookOutput (channelTensorState W) (C_T T)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [sub_smul, smul_sub]
      abel
    rw [hsplit]
    have htri := traceNorm_add_le
      (∑ T : NType X n, (q T - R_C' T) • codebookOutput (channelTensorState W) (C_T T))
      (∑ T : NType X n,
        q T • (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)) -
          codebookOutput (channelTensorState W) (C_T T)))
    -- Part A: Type-marginal TV error ≤ 2ε' + τ'.
    have hpartA :
        (1 / 2 : ℝ) *
          (∑ T : NType X n,
            (q T - R_C' T) • codebookOutput (channelTensorState W) (C_T T)).traceNorm ≤
          2 * ε' + τ' := by
      have hsumA := traceNorm_finset_sum_le Finset.univ
        (fun T : NType X n ↦ (q T - R_C' T) • codebookOutput (channelTensorState W) (C_T T))
      have htermA : ∀ T : NType X n,
          ((q T - R_C' T) • codebookOutput (channelTensorState W) (C_T T)).traceNorm =
            |q T - R_C' T| := fun T ↦ by
        have hdm := isDensityMatrix_codebookOutput hW_n (C_T T) hLT0
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), traceNorm_smul, RCLike.norm_ofReal,
          hdm.posSemidef.traceNorm_eq_re_trace, hdm.re_trace, mul_one]
      simp_rw [htermA] at hsumA
      have htv := classical_mwu_type_soft_covering hq hε'0 hε'1 hτ'0 hτ'1 hL'0 hL'
      dsimp only [R_C', C']
      linarith
    -- Part B: Good-type error + tail error ≤ β + η_tail.
    have hpartB :
        (1 / 2 : ℝ) *
          (∑ T : NType X n,
            q T • (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)) -
              codebookOutput (channelTensorState W) (C_T T))).traceNorm ≤
          β + η_tail := by
      have hsumB := traceNorm_finset_sum_le Finset.univ
        (fun T : NType X n ↦
          q T • (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)) -
            codebookOutput (channelTensorState W) (C_T T)))
      have htermB : ∀ T : NType X n,
          (1 / 2 : ℝ) *
            (q T • (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)) -
              codebookOutput (channelTensorState W) (C_T T))).traceNorm =
          q T * Matrix.traceDist
            (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)))
            (codebookOutput (channelTensorState W) (C_T T)) := fun T ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), traceNorm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (hq.nonneg T), traceDist_eq_half_traceNorm]
        ring
      have hhalf_sum :
          (1 / 2 : ℝ) *
            (∑ T : NType X n,
              q T • (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)) -
                codebookOutput (channelTensorState W) (C_T T))).traceNorm ≤
          ∑ T : NType X n,
            q T * Matrix.traceDist
              (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)))
              (codebookOutput (channelTensorState W) (C_T T)) := by
        calc (1 / 2 : ℝ) *
              (∑ T : NType X n,
                q T • (channelOutput (channelTensorState W)
                  (extendTypeClassDist (condTypeDist p T)) -
                  codebookOutput (channelTensorState W) (C_T T))).traceNorm
            ≤ (1 / 2 : ℝ) *
                ∑ T : NType X n,
                  (q T • (channelOutput (channelTensorState W)
                    (extendTypeClassDist (condTypeDist p T)) -
                    codebookOutput (channelTensorState W) (C_T T))).traceNorm := by gcongr
          _ = ∑ T : NType X n,
                (1 / 2 : ℝ) *
                  (q T • (channelOutput (channelTensorState W)
                    (extendTypeClassDist (condTypeDist p T)) -
                    codebookOutput (channelTensorState W) (C_T T))).traceNorm :=
              Finset.mul_sum _ _ _
          _ = _ := Finset.sum_congr rfl fun T _ ↦ htermB T
      conv_rhs at hhalf_sum => rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hgood :
          ∑ T ∈ S,
            q T * Matrix.traceDist
              (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)))
              (codebookOutput (channelTensorState W) (C_T T)) ≤ β := by
        calc ∑ T ∈ S,
              q T * Matrix.traceDist
                (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)))
                (codebookOutput (channelTensorState W) (C_T T))
            ≤ ∑ T ∈ S, q T * β := by
                refine Finset.sum_le_sum fun T hTS ↦
                  mul_le_mul_of_nonneg_left ?_ (hq.nonneg T)
                have hLT_T :
                    Real.exp ((n : ℝ) * holevoInfo T.1 W +
                      (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
                        ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
                        ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) *
                          Real.sqrt n) *
                      ((n : ℝ) * Real.log (Fintype.card d) / (ε ^ 2 * τ₀)) ≤ (L_T : ℝ) := by
                  have hinfo_le : holevoInfo T.1 W ≤ R := hR_S T hTS
                  have hd_ge1 : (0 : ℝ) ≤ Real.log (Fintype.card d) := by
                    by_cases hd0 : Fintype.card d = 0
                    · simp [hd0]
                    · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0))
                  have hden_pos : 0 < ε ^ 2 * τ₀ := by
                    rcases hε with ⟨hε0, _⟩; rcases hτ₀ with ⟨hτ₀0, _⟩; positivity
                  calc Real.exp ((n : ℝ) * holevoInfo T.1 W +
                          (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
                            ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
                            ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) *
                            Real.sqrt n) *
                          ((n : ℝ) * Real.log (Fintype.card d) / (ε ^ 2 * τ₀))
                      ≤ Real.exp ((n : ℝ) * R +
                          (Real.sqrt 2 / (Real.exp 1 * Real.sqrt τ)) *
                            ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
                            ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2)) *
                            Real.sqrt n) *
                          ((n : ℝ) * Real.log (Fintype.card d) / (ε ^ 2 * τ₀)) := by gcongr
                    _ ≤ (L_T : ℝ) := hLT
                exact quantum_channel_resolvability_for_fixed_type T.2
                  (isProbDist_condTypeDist hp T) hW hε hτ hτ₀ hLT0 hLT_T
          _ ≤ ∑ T : NType X n, q T * β :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  fun T _ _ ↦ mul_nonneg (hq.nonneg T) hβ_nn
          _ = (∑ T : NType X n, q T) * β := by rw [← Finset.sum_mul]
          _ = β := by rw [hq.sum_eq_one, one_mul]
      have hbad :
          ∑ T ∈ Finset.univ \ S,
            q T * Matrix.traceDist
              (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)))
              (codebookOutput (channelTensorState W) (C_T T)) ≤ η_tail := by
        calc ∑ T ∈ Finset.univ \ S,
              q T * Matrix.traceDist
                (channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)))
                (codebookOutput (channelTensorState W) (C_T T))
            ≤ ∑ T ∈ Finset.univ \ S, q T * 1 := by
                refine Finset.sum_le_sum fun T _ ↦
                  mul_le_mul_of_nonneg_left ?_ (hq.nonneg T)
                exact (isDensityMatrix_channelOutput hW_n
                    (isProbDist_extendTypeClassDist
                      (isProbDist_condTypeDist hp T))).traceDist_le_one
                  (isDensityMatrix_codebookOutput hW_n (C_T T) hLT0)
          _ = ∑ T ∈ Finset.univ \ S, q T := by simp
          _ ≤ η_tail := htail
      linarith
    linarith
  have htri_all := Matrix.traceDist_triangle (channelOutput (channelTensorState W) p)
    (codebookOutput (channelTensorState W) C_prod)
    (codebookOutput (channelTensorState W) C)
  rw [Matrix.traceDist_comm (codebookOutput (channelTensorState W) C_prod)] at htri_all
  dsimp only [β] at hprod_bound
  linarith

end ProductCodebook

/-! ### 4. Theorem 3: General Input Distribution -/

section GeneralInput

/-- Polynomial times sub-exponential minus linear exponential decays to `0` as `n → ∞`:
`n ^ k * exp (c * √n - κ * n) → 0` whenever `κ > 0`. -/
theorem tendsto_poly_mul_exp_subexp_sub_linear (k : ℕ) (c : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (c * Real.sqrt n - κ * n)) atTop (nhds 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hscale :
      Tendsto (fun n : ℕ ↦ ((κ / 2) * (n : ℝ)) ^ k * Real.exp (-((κ / 2) * (n : ℝ))))
        atTop (nhds 0) :=
    hbase.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop (half_pos hκ))
  have hdiv :
      Tendsto (fun n : ℕ ↦
          (((κ / 2) * (n : ℝ)) ^ k * Real.exp (-((κ / 2) * (n : ℝ)))) / (κ / 2) ^ k)
        atTop (nhds 0) := by
    simpa using hscale.div_const ((κ / 2) ^ k)
  refine squeeze_zero_norm' ?_ hdiv
  have hN : ∃ N : ℕ, ∀ n ≥ N, |c| ≤ (κ / 2) * Real.sqrt n := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * |c| / κ) ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_gt : (2 * |c| / κ) ^ 2 < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have hsq : 2 * |c| / κ ≤ Real.sqrt n := by
      have h1 := Real.sqrt_le_sqrt hn_gt.le
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hmul := mul_le_mul_of_nonneg_left hsq (half_pos hκ).le
    calc |c| = (κ / 2) * (2 * |c| / κ) := by field_simp [hκ.ne']
      _ ≤ (κ / 2) * Real.sqrt n := hmul
  obtain ⟨N, hN⟩ := hN
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnonneg : 0 ≤ (n : ℝ) ^ k * Real.exp (c * Real.sqrt n - κ * n) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hexp_le : c * Real.sqrt n - κ * n ≤ -((κ / 2) * (n : ℝ)) := by
    have hc_le : c * Real.sqrt n ≤ ((κ / 2) * Real.sqrt n) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right ((le_abs_self c).trans (hN n hn)) (Real.sqrt_nonneg n)
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)] at hc_le
    linarith
  have hκ_pos : 0 < (κ / 2) ^ k := pow_pos (half_pos hκ) k
  calc (n : ℝ) ^ k * Real.exp (c * Real.sqrt n - κ * n)
      ≤ (n : ℝ) ^ k * Real.exp (-((κ / 2) * (n : ℝ))) := by gcongr
    _ = (((κ / 2) * (n : ℝ)) ^ k * Real.exp (-((κ / 2) * (n : ℝ)))) / (κ / 2) ^ k := by
          rw [mul_pow]
          field_simp [hκ_pos.ne']

/-- **Theorem 3 (`\label{the:quantum_channel_resolvability_}`, C-Q channel resolvability for
general input distribution)**: for any stationary memoryless C-Q channel `W` and arbitrary
$\xi, \kappa > 0$, for sufficiently large $n$ and every general $n$-letter input distribution
$p_n$, there exists an MMWU codebook $\mathcal{C}_n$ of size $L_n$ satisfying
$d_{\mathrm{tr}}(W_{p_n}, W_{\mathcal{C}_n}) \le \xi$ whenever $L_n \ge \exp(n(C(W) + \kappa))$. -/
theorem quantum_channel_resolvability_general {X d : Type*} [Fintype X]
    [Fintype d] [DecidableEq d]
    {W : X → Matrix d d ℂ} (hW : IsCQChannel W)
    {ξ κ : ℝ} (hξ : 0 < ξ) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {p : (Fin n → X) → ℝ}, IsProbDist p →
      ∀ {L : ℕ}, Real.exp ((n : ℝ) * (holevoCapacity W + κ)) ≤ L →
        ∃ C : Fin L → (Fin n → X),
          Matrix.traceDist (channelOutput (channelTensorState W) p)
            (codebookOutput (channelTensorState W) C) ≤ ξ := by
  classical
  let u : ℝ := min (1 / 16 : ℝ) (min (ξ / 40) ((ξ / 16) ^ 2))
  have hu_pos : 0 < u := by
    dsimp only [u]
    positivity
  have hu_le16 : u ≤ 1 / 16 := min_le_left _ _
  have hu_le40 : u ≤ ξ / 40 := (min_le_right _ _).trans (min_le_left _ _)
  have hu_lesq : u ≤ (ξ / 16) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_u : Real.sqrt u ≤ ξ / 16 := by
    have h1 := Real.sqrt_le_sqrt hu_lesq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hβ_const :
      (3 * u + 3 * u + (7 / 2 : ℝ) * u + Real.sqrt (2 * u + u + u) +
        2 * Real.sqrt u + Real.sqrt (2 * u)) + (2 * u + u) ≤ (3 / 4 : ℝ) * ξ := by
    have h4u : Real.sqrt (2 * u + u + u) = 2 * Real.sqrt u := by
      have : 2 * u + u + u = 2 ^ 2 * u := by ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have h2u : Real.sqrt (2 * u) ≤ 2 * Real.sqrt u := by
      calc Real.sqrt (2 * u) ≤ Real.sqrt (2 ^ 2 * u) := by gcongr; norm_num
        _ = 2 * Real.sqrt u := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    linarith
  let c_subexp : ℝ :=
    (Real.sqrt 2 / (Real.exp 1 * Real.sqrt u)) *
      ((Fintype.card d : ℝ) ^ ((3 : ℝ) / 2)) *
      ((Fintype.card X : ℝ) + (Fintype.card X : ℝ) ^ ((3 : ℝ) / 2))
  let k_deg : ℕ := Fintype.card X + 2
  let C_const : ℝ :=
    (2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
      ((Fintype.card d : ℝ) / (u ^ 2 * u) + 2)
  have htend := tendsto_poly_mul_exp_subexp_sub_linear k_deg c_subexp hκ
  have hev : ∀ᶠ n : ℕ in atTop,
      C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - κ * n)) ≤
        min (ξ / 4) 1 := by
    have hlim : Tendsto (fun n : ℕ ↦
        C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - κ * n)))
        atTop (nhds 0) := by
      simpa using htend.const_mul C_const
    exact ((tendsto_order.mp hlim).2 (min (ξ / 4) 1) (by positivity)).mono fun _ h ↦ h.le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  refine ⟨max 1 N₁, fun n hn {p} hp {L} hL ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₁) hn
  have hn_pos : 0 < n := hn1
  have hX_ne : Nonempty X := by
    obtain ⟨xSeq⟩ := hp.nonempty
    exact ⟨xSeq ⟨0, hn_pos⟩⟩
  let A' : ℝ := ((n + 1 : ℝ) ^ Fintype.card X) *
      ((Fintype.card X : ℝ) * Real.log (n + 1)) / (u ^ 2 * u)
  let A_T : ℝ := Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n) *
      ((n : ℝ) * Real.log (Fintype.card d) / (u ^ 2 * u))
  let L' : ℕ := Nat.ceil A' + 1
  let L_T : ℕ := Nat.ceil A_T + 1
  have hL'0 : 0 < L' := Nat.succ_pos _
  have hLT0 : 0 < L_T := Nat.succ_pos _
  have hL'_ge : A' ≤ L' := (Nat.le_ceil A').trans (by exact_mod_cast Nat.le_succ _)
  have hLT_ge : A_T ≤ L_T := (Nat.le_ceil A_T).trans (by exact_mod_cast Nat.le_succ _)
  have hA'_nn : 0 ≤ A' := by
    have : 0 ≤ Real.log (n + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  have hAT_nn : 0 ≤ A_T := by
    have : 0 ≤ Real.log (Fintype.card d) := by
      by_cases hd0 : Fintype.card d = 0
      · simp [hd0]
      · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0))
    positivity
  have hL'_bound : (L' : ℝ) ≤
      (2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
        (n : ℝ) ^ (Fintype.card X + 1) := by
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hn1_le : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have hpow_le : (n + 1 : ℝ) ^ Fintype.card X ≤ (2 * (n : ℝ)) ^ Fintype.card X := by gcongr
    have hlog_nn : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (n + 1) ≤ (n : ℝ) := by
      calc Real.log (n + 1) ≤ (n + 1 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = (n : ℝ) := by ring
    have hL'_ceil : (L' : ℝ) ≤ A' + 2 := by
      have : (Nat.ceil A' : ℝ) ≤ A' + 1 := (Nat.ceil_lt_add_one hA'_nn).le
      dsimp only [L']; push_cast; linarith
    have hA'_le : A' ≤ (2 ^ Fintype.card X * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
        (n : ℝ) ^ (Fintype.card X + 1) := by
      dsimp only [A']
      calc ((n + 1 : ℝ) ^ Fintype.card X) * ((Fintype.card X : ℝ) * Real.log (n + 1)) / (u ^ 2 * u)
          ≤ ((2 * (n : ℝ)) ^ Fintype.card X) * ((Fintype.card X : ℝ) * (n : ℝ)) / (u ^ 2 * u) := by
              gcongr
        _ = (2 ^ Fintype.card X * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
              (n : ℝ) ^ (Fintype.card X + 1) := by
              rw [mul_pow, pow_succ]; ring
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (Fintype.card X + 1) := one_le_pow₀ hn_ge1
    have h2pow : (2 : ℝ) ^ Fintype.card X ≤ 2 ^ (Fintype.card X + 1) := by
      rw [pow_succ]; linarith [pow_nonneg (zero_le_two (α := ℝ)) (Fintype.card X)]
    calc (L' : ℝ) ≤ A' + 2 := hL'_ceil
      _ ≤ (2 ^ Fintype.card X * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
            (n : ℝ) ^ (Fintype.card X + 1) + 2 * (n : ℝ) ^ (Fintype.card X + 1) := by
            linarith
      _ ≤ (2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
            (n : ℝ) ^ (Fintype.card X + 1) := by
            have : (2 ^ Fintype.card X * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
                (n : ℝ) ^ (Fintype.card X + 1) ≤
              (2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u)) *
                (n : ℝ) ^ (Fintype.card X + 1) := by gcongr
            linarith
  have hLT_bound : (L_T : ℝ) ≤
      ((Fintype.card d : ℝ) / (u ^ 2 * u) + 2) *
        ((n : ℝ) * Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n)) := by
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n) := by
      rw [Real.one_le_exp_iff]
      have : Nonempty d := ((isCQChannel_def W).mp hW (Classical.arbitrary X)).nonempty
      have hC_nn := holevoCapacity_nonneg hW
      have hc_nn : 0 ≤ c_subexp := by dsimp only [c_subexp]; positivity
      positivity
    have hlog_d : Real.log (Fintype.card d) ≤ (Fintype.card d : ℝ) := by
      by_cases hd0 : Fintype.card d = 0
      · simp [hd0]
      · have hd1 : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
        calc Real.log (Fintype.card d) ≤ (Fintype.card d : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
          _ ≤ (Fintype.card d : ℝ) := by linarith
    have hLT_ceil : (L_T : ℝ) ≤ A_T + 2 := by
      have : (Nat.ceil A_T : ℝ) ≤ A_T + 1 := (Nat.ceil_lt_add_one hAT_nn).le
      dsimp only [L_T]; push_cast; linarith
    have hAT_le : A_T ≤ ((Fintype.card d : ℝ) / (u ^ 2 * u)) *
        ((n : ℝ) * Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n)) := by
      dsimp only [A_T]
      calc Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n) *
              ((n : ℝ) * Real.log (Fintype.card d) / (u ^ 2 * u))
          ≤ Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n) *
              ((n : ℝ) * (Fintype.card d : ℝ) / (u ^ 2 * u)) := by gcongr
        _ = ((Fintype.card d : ℝ) / (u ^ 2 * u)) *
              ((n : ℝ) * Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n)) := by ring
    have h1_le :
        (1 : ℝ) ≤ (n : ℝ) * Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n) :=
      one_le_mul_of_one_le_of_one_le hn_ge1 hexp_ge1
    calc (L_T : ℝ) ≤ A_T + 2 := hLT_ceil
      _ ≤ ((Fintype.card d : ℝ) / (u ^ 2 * u)) *
            ((n : ℝ) * Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n)) +
          2 * ((n : ℝ) * Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n)) := by
            linarith
      _ = ((Fintype.card d : ℝ) / (u ^ 2 * u) + 2) *
            ((n : ℝ) * Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n)) := by ring
  have hprod_div_L : ((L' * L_T : ℝ) / L) ≤ min (ξ / 4) 1 := by
    have hL_pos : (0 : ℝ) < Real.exp ((n : ℝ) * (holevoCapacity W + κ)) := Real.exp_pos _
    have hprod_le : (L' : ℝ) * (L_T : ℝ) ≤
        C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - κ * n)) *
          Real.exp ((n : ℝ) * (holevoCapacity W + κ)) := by
      have h1 : (L' : ℝ) * (L_T : ℝ) ≤
          ((2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
            (n : ℝ) ^ (Fintype.card X + 1)) *
          (((Fintype.card d : ℝ) / (u ^ 2 * u) + 2) *
            ((n : ℝ) * Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n))) :=
        mul_le_mul hL'_bound hLT_bound (Nat.cast_nonneg _) (by positivity)
      have hexp_split :
          Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n) =
            Real.exp (c_subexp * Real.sqrt n - κ * n) *
              Real.exp ((n : ℝ) * (holevoCapacity W + κ)) := by
        rw [← Real.exp_add]
        congr 1; ring
      calc (L' : ℝ) * (L_T : ℝ)
          ≤ ((2 ^ (Fintype.card X + 1) * (Fintype.card X : ℝ) / (u ^ 2 * u) + 2) *
              (n : ℝ) ^ (Fintype.card X + 1)) *
            (((Fintype.card d : ℝ) / (u ^ 2 * u) + 2) *
              ((n : ℝ) * Real.exp ((n : ℝ) * holevoCapacity W + c_subexp * Real.sqrt n))) := h1
        _ = C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - κ * n)) *
              Real.exp ((n : ℝ) * (holevoCapacity W + κ)) := by
            rw [hexp_split]
            dsimp only [C_const, k_deg]
            rw [pow_succ]
            ring
    calc ((L' * L_T : ℝ) / L)
        ≤ ((L' * L_T : ℝ) / Real.exp ((n : ℝ) * (holevoCapacity W + κ))) :=
            div_le_div_of_nonneg_left (by positivity) hL_pos hL
      _ ≤ C_const * ((n : ℝ) ^ k_deg * Real.exp (c_subexp * Real.sqrt n - κ * n)) := by
            rw [div_le_iff₀ hL_pos]
            exact hprod_le
      _ ≤ min (ξ / 4) 1 := hN₁ n (le_trans (le_max_right 1 N₁) hn)
  have hL_ge_nat : L' * L_T ≤ L := by
    have hreal : ((L' * L_T : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      have hdiv_le : ((L' * L_T : ℝ) / L) ≤ 1 := hprod_div_L.trans (min_le_right _ _)
      have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hL
      rwa [div_le_one hL_pos] at hdiv_le
    exact Nat.cast_le.mp hreal
  refine ⟨typeMixtureCodebook W p u u u u u L' L_T L, ?_⟩
  have hmix := exists_typeMixtureCodebook_of_subset hW hp Finset.univ
    (R := holevoCapacity W) (η_tail := 0)
    (fun T _ ↦ holevoInfo_le_holevoCapacity hW (T.2.isProbDist hn_pos))
    (by simp)
    ⟨hu_pos, by linarith⟩ ⟨hu_pos, by linarith⟩ ⟨hu_pos, by linarith⟩
    hu_pos (by linarith) hu_pos (by linarith)
    hL'0 hLT0 hL_ge_nat hL'_ge hLT_ge
  have hprod_xi : ((L' * L_T : ℝ) / L) ≤ ξ / 4 := hprod_div_L.trans (min_le_left _ _)
  linarith

end GeneralInput

end Papers.arxiv_2601_12230
