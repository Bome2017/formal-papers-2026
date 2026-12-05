module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.CompositeSymmetries
public import Papers.arxiv_2605_12756.SdpRelaxation
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Wreath-Product Permutation Action and Commutant Block Structure

This module formalizes the wreath-product symmetry analysis from Section 7.3 of `arXiv:2605.12756`
using `TauCeti.WreathProduct`, together with the Section 7 SDP block-structure summary theorems
combining Reynolds group averaging (`exists_commutant_isSDPFeasible_le_sdpObj`) with the direct-sum,
direct-product, and wreath-product commutant characterizations:

- Row-major imprimitive action of `TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)` on
  `Fin (b * s)` (`instMulActionWreathProductFin`).
- Block-permutation and block-diagonal permutation matrix factorizations
  (`wreathBlockPermMatrix`, `wreathBlockDiagMatrix`,
  `permMatrix_wreathProduct_eq_diag_mul_blockPerm`,
  `permMatrix_wreathProduct_eq_blockPerm_mul_diag`).
- Exact commutant block characterization (`commute_permMatrix_wreathProduct_iff`,
  `exists_block_form_of_commute_permMatrix_wreathProduct`), strict subcommutant separation from the
  direct-product group on `Fin (2 * 2)` (`wreathProduct_strict_subcommutant_directProd_fin2`), and
  both concrete probability-orbit configurations (`wreathExample1`, `wreathExample2`,
  `wreathExamples_spec`).
- Section 7 SDP block-structure summary theorems for direct-sum, direct-product, and
  wreath-product orbit targets (`exists_directSumBlock_isSDPFeasible_le_sdpObj`,
  `exists_directProdBlock_isSDPFeasible_le_sdpObj`, `exists_wreathBlock_isSDPFeasible_le_sdpObj`,
  `exists_wreathFourParamBlock_isSDPFeasible_le_sdpObj`).

## Main declarations

- `wreathBlockPermMatrix`, `wreathBlockDiagMatrix`,
  `permMatrix_wreathProduct_eq_diag_mul_blockPerm`,
  `permMatrix_wreathProduct_eq_blockPerm_mul_diag`, `commute_permMatrix_wreathProduct_iff`,
  `exists_block_form_of_commute_permMatrix_wreathProduct`,
  `wreathProduct_strict_subcommutant_directProd_fin2`, `wreathExample1`, `wreathExample2`,
  `wreathExamples_spec`, `exists_directSumBlock_isSDPFeasible_le_sdpObj`,
  `exists_directProdBlock_isSDPFeasible_le_sdpObj`, `exists_wreathBlock_isSDPFeasible_le_sdpObj`,
  `exists_wreathFourParamBlock_isSDPFeasible_le_sdpObj`, `sdp_composite_nonvacuous_witness`.

## Source correspondence

From `main.tex` (`arXiv:2605.12756`):
- Section 7.1–7.3 (`main.tex:2587-2808`, `\label{fig:ds1}`–`\label{fig:wr2}`):
  `exists_directSumBlock_isSDPFeasible_le_sdpObj`,
  `exists_directProdBlock_isSDPFeasible_le_sdpObj`, `exists_wreathBlock_isSDPFeasible_le_sdpObj`,
  `exists_wreathFourParamBlock_isSDPFeasible_le_sdpObj`, `sdp_composite_nonvacuous_witness`.
- Section 7.3 (`\label{fig:wr1}`, `\label{fig:wr2}`): `wreathBlockPermMatrix`,
  `wreathBlockDiagMatrix`, `permMatrix_wreathProduct_eq_blockPerm_mul_diag`,
  `commute_permMatrix_wreathProduct_iff`,
  `exists_block_form_of_commute_permMatrix_wreathProduct`, `wreathExample1`, `wreathExample2`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped Matrix

/-! ### Wreath-Product Permutation Action and Commutant (Section 7.3) -/

section WreathSymmetry

/-- Row-major imprimitive action of `TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)` on
`Fin (b * s)` via `finProdFinEquiv` and `TauCeti.WreathProduct`'s imprimitive action on
`Fin b × Fin s`. -/
scoped instance instMulActionWreathProductFin {b s : ℕ} :
    MulAction (TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)) (Fin (b * s)) where
  smul w k := finProdFinEquiv (w • finProdFinEquiv.symm k)
  one_smul k := by
    change finProdFinEquiv
      ((1 : TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)) • finProdFinEquiv.symm k) = k
    rw [one_smul, finProdFinEquiv.apply_symm_apply]
  mul_smul σ τ k := by
    change finProdFinEquiv ((σ * τ) • finProdFinEquiv.symm k) =
      finProdFinEquiv (σ • finProdFinEquiv.symm
        (finProdFinEquiv (τ • finProdFinEquiv.symm k)))
    rw [finProdFinEquiv.symm_apply_apply, mul_smul]

@[simp, grind =] lemma wreathProduct_smul_finProdFinEquiv {b s : ℕ}
    (w : TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)) (i : Fin b) (j : Fin s) :
    w • finProdFinEquiv (i, j) = finProdFinEquiv (w.right i, w.left (w.right i) j) :=
  show finProdFinEquiv (w • finProdFinEquiv.symm (finProdFinEquiv (i, j))) =
      finProdFinEquiv (w.right i, w.left (w.right i) j) by
    rw [finProdFinEquiv.symm_apply_apply, TauCeti.WreathProduct.imprimitive_smul,
      Equiv.Perm.smul_def]

/-- Block-permutation matrix $B_{\tau_{\mathrm{blk}}} \in \mathbb{R}^{bs \times bs}$ permuting `b`
blocks of size `s`. -/
def wreathBlockPermMatrix {b s : ℕ} (τ_blk : Equiv.Perm (Fin b)) :
    Matrix (Fin (b * s)) (Fin (b * s)) ℝ :=
  Matrix.of fun p q ↦
    let u := finProdFinEquiv.symm p; let v := finProdFinEquiv.symm q
    if u.1 = τ_blk v.1 ∧ u.2 = v.2 then 1 else 0
lemma wreathBlockPermMatrix_def {b s : ℕ} (τ_blk : Equiv.Perm (Fin b)) :
    wreathBlockPermMatrix (s := s) τ_blk = Matrix.of fun p q ↦
      let u := finProdFinEquiv.symm p; let v := finProdFinEquiv.symm q
      if u.1 = τ_blk v.1 ∧ u.2 = v.2 then 1 else 0 := rfl
@[simp, grind =] lemma wreathBlockPermMatrix_apply_finProdFinEquiv {b s : ℕ}
    (τ_blk : Equiv.Perm (Fin b)) (i₁ i₂ : Fin b) (j₁ j₂ : Fin s) :
    wreathBlockPermMatrix τ_blk (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) =
      if i₁ = τ_blk i₂ ∧ j₁ = j₂ then 1 else 0 := by
  rw [wreathBlockPermMatrix_def, Matrix.of_apply]; dsimp only
  rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

/-- Block-diagonal permutation matrix $\mathrm{diag}(P_{\tau_0}, \dots, P_{\tau_{b-1}}) \in
\mathbb{R}^{bs \times bs}$. -/
def wreathBlockDiagMatrix {b s : ℕ} (τ_in : Fin b → Equiv.Perm (Fin s)) :
    Matrix (Fin (b * s)) (Fin (b * s)) ℝ :=
  Matrix.of fun p q ↦
    let u := finProdFinEquiv.symm p; let v := finProdFinEquiv.symm q
    if u.1 = v.1 then permMatrix (τ_in v.1) u.2 v.2 else 0
lemma wreathBlockDiagMatrix_def {b s : ℕ} (τ_in : Fin b → Equiv.Perm (Fin s)) :
    wreathBlockDiagMatrix τ_in = Matrix.of fun p q ↦
      let u := finProdFinEquiv.symm p; let v := finProdFinEquiv.symm q
      if u.1 = v.1 then permMatrix (τ_in v.1) u.2 v.2 else 0 := rfl
@[simp, grind =] lemma wreathBlockDiagMatrix_apply_finProdFinEquiv {b s : ℕ}
    (τ_in : Fin b → Equiv.Perm (Fin s)) (i₁ i₂ : Fin b) (j₁ j₂ : Fin s) :
    wreathBlockDiagMatrix τ_in (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) =
      if i₁ = i₂ then permMatrix (τ_in i₂) j₁ j₂ else 0 := by
  rw [wreathBlockDiagMatrix_def, Matrix.of_apply]; dsimp only
  rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

/-- Canonical semidirect factorization `permMatrix w = diag(P_{w.left}) * B_{w.right}` matching
`SemidirectProduct.inl w.left * SemidirectProduct.inr w.right = w`. -/
theorem permMatrix_wreathProduct_eq_diag_mul_blockPerm {b s : ℕ}
    (w : TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)) :
    permMatrix (m := b * s) w = wreathBlockDiagMatrix w.left * wreathBlockPermMatrix w.right := by
  ext p q
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [permMatrix_apply, wreathProduct_smul_finProdFinEquiv, finProdFinEquiv.apply_eq_iff_eq,
    Prod.mk.injEq, Matrix.mul_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv (w.right i₂, j₂))]
  · by_cases h1 : i₁ = w.right i₂ <;> simp [h1, permMatrix_apply, Equiv.Perm.smul_def]
  · intro r _ hr
    obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [wreathBlockPermMatrix_apply_finProdFinEquiv]
    have hne : ¬ (k = w.right i₂ ∧ l = j₂) := fun ⟨hk, hl⟩ ↦ hr (by rw [hk, hl])
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Block-permutation factorization $P_w = B_{w.\mathrm{right}}
\mathrm{diag}(P_{w.\mathrm{left}(w.\mathrm{right}\,i)})$. -/
theorem permMatrix_wreathProduct_eq_blockPerm_mul_diag {b s : ℕ}
    (w : TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)) :
    permMatrix (m := b * s) w =
      wreathBlockPermMatrix w.right * wreathBlockDiagMatrix (fun i ↦ w.left (w.right i)) := by
  ext p q
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [permMatrix_apply, wreathProduct_smul_finProdFinEquiv, finProdFinEquiv.apply_eq_iff_eq,
    Prod.mk.injEq, Matrix.mul_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv (i₂, w.left (w.right i₂) j₂))]
  · by_cases h1 : i₁ = w.right i₂ <;> simp [h1, permMatrix_apply, Equiv.Perm.smul_def]
  · intro r _ hr
    obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [wreathBlockPermMatrix_apply_finProdFinEquiv, wreathBlockDiagMatrix_apply_finProdFinEquiv]
    by_cases hki : k = i₂
    · subst hki
      have hlj : l ≠ w.left (w.right k) j₂ := fun h ↦ hr (by rw [h])
      simp [permMatrix_apply, Equiv.Perm.smul_def, hlj]
    · simp [hki]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Exact commutant characterization for `TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)`: a
matrix `M` commutes with all wreath-product permutation matrices iff there exist `α, β, γ : ℝ` such
that every diagonal `s × s` block equals `α • 1 + β • (allOnesMatrix - 1)` and every off-diagonal
`s × s` block equals `γ • allOnesMatrix`. -/
theorem commute_permMatrix_wreathProduct_iff {b s : ℕ}
    (M : Matrix (Fin (b * s)) (Fin (b * s)) ℝ) :
    (∀ w : TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b),
        permMatrix w * M = M * permMatrix w) ↔
      ∃ α β γ : ℝ,
        (∀ i : Fin b, gridBlock M i i =
          α • (1 : Matrix (Fin s) (Fin s) ℝ) + β • (Matrix.allOnesMatrix (Fin s) (Fin s) - 1)) ∧
        ∀ i₁ i₂ : Fin b, i₁ ≠ i₂ →
          gridBlock M i₁ i₂ = γ • Matrix.allOnesMatrix (Fin s) (Fin s) := by
  rw [permMatrix_mul_eq_mul_permMatrix_iff]
  refine ⟨fun hinv ↦ ?_, fun ⟨α, β, γ, hdiag, hoff⟩ w p q ↦ ?_⟩
  · have hwr (w : TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)) (i₁ i₂ : Fin b)
        (j₁ j₂ : Fin s) :
        gridBlock M (w.right i₁) (w.right i₂) (w.left (w.right i₁) j₁)
            (w.left (w.right i₂) j₂) = gridBlock M i₁ i₂ j₁ j₂ := by
      simpa [gridBlock_apply] using
        hinv w (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂))
    have hd_ex : ∃ α β : ℝ, ∀ i : Fin b, gridBlock M i i =
        α • (1 : Matrix (Fin s) (Fin s) ℝ) + β • (Matrix.allOnesMatrix (Fin s) (Fin s) - 1) := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact ⟨0, 0, fun i ↦ i.elim0⟩
      · obtain ⟨α, β, h0⟩ := eq_block_of_perm_inv (B := gridBlock M ⟨0, hb⟩ ⟨0, hb⟩) fun σ j₁ j₂ ↦
          hwr ⟨fun _ ↦ σ, 1⟩ ⟨0, hb⟩ ⟨0, hb⟩ j₁ j₂
        refine ⟨α, β, fun i ↦ ?_⟩
        have hi : gridBlock M i i = gridBlock M ⟨0, hb⟩ ⟨0, hb⟩ := Matrix.ext fun j₁ j₂ ↦ by
          simpa using hwr ⟨1, Equiv.swap ⟨0, hb⟩ i⟩ ⟨0, hb⟩ ⟨0, hb⟩ j₁ j₂
        exact hi.trans h0
    let γ : ℝ :=
      if h : 2 ≤ b ∧ 1 ≤ s then gridBlock M ⟨0, by omega⟩ ⟨1, h.1⟩ ⟨0, h.2⟩ ⟨0, h.2⟩ else 0
    obtain ⟨α, β, hdiag⟩ := hd_ex
    refine ⟨α, β, γ, hdiag, fun i₁ i₂ hi ↦ Matrix.ext fun j₁ j₂ ↦ ?_⟩
    have hb2 : 2 ≤ b := by
      have := i₁.isLt; have := i₂.isLt; have := Fin.val_ne_of_ne hi; omega
    have hs1 : 1 ≤ s := Fin.pos j₁
    have hbs' : 2 ≤ b ∧ 1 ≤ s := ⟨hb2, hs1⟩
    obtain ⟨τ_blk, hτ0, hτ1⟩ := exists_perm_map_pair
      (show (⟨0, by omega⟩ : Fin b) ≠ ⟨1, hb2⟩ by
        intro h; exact absurd (congrArg Fin.val h) (by norm_num)) hi
    let w : TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b) :=
      ⟨Function.update (fun _ ↦ Equiv.swap ⟨0, hs1⟩ j₁) i₂ (Equiv.swap ⟨0, hs1⟩ j₂), τ_blk⟩
    have h := hwr w ⟨0, by omega⟩ ⟨1, hb2⟩ ⟨0, hs1⟩ ⟨0, hs1⟩
    simp only [w, hτ0, hτ1, Function.update_of_ne hi, Function.update_self,
      Equiv.swap_apply_left] at h
    simp only [Matrix.smul_apply, Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one,
      γ, dite_eq_left_of_eq_true (eq_true hbs')]
    exact h
  · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [wreathProduct_smul_finProdFinEquiv, wreathProduct_smul_finProdFinEquiv]
    change gridBlock M (w.right i₁) (w.right i₂) (w.left (w.right i₁) j₁)
        (w.left (w.right i₂) j₂) = gridBlock M i₁ i₂ j₁ j₂
    by_cases hi : i₁ = i₂
    · subst hi; rw [hdiag (w.right i₁), hdiag i₁]
      simp [Matrix.one_apply, (w.left (w.right i₁)).injective.eq_iff]
    · have hi' : w.right i₁ ≠ w.right i₂ := fun h ↦ hi (w.right.injective h)
      rw [hoff _ _ hi', hoff _ _ hi]; simp

/-- Consequence in the `(α, β, α', β')` block notation of Section 7.3: any matrix commuting with
`TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)` has identical diagonal blocks
`α • 1 + β • (allOnesMatrix - 1)` and identical off-diagonal blocks
`α' • 1 + β' • (allOnesMatrix - 1)` (with `α' = β'`). -/
theorem exists_block_form_of_commute_permMatrix_wreathProduct {b s : ℕ}
    {M : Matrix (Fin (b * s)) (Fin (b * s)) ℝ}
    (hM : ∀ w : TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b),
      permMatrix w * M = M * permMatrix w) :
    ∃ α β α' β' : ℝ,
      (∀ i : Fin b, gridBlock M i i =
        α • (1 : Matrix (Fin s) (Fin s) ℝ) + β • (Matrix.allOnesMatrix (Fin s) (Fin s) - 1)) ∧
      ∀ i₁ i₂ : Fin b, i₁ ≠ i₂ → gridBlock M i₁ i₂ =
        α' • (1 : Matrix (Fin s) (Fin s) ℝ) +
          β' • (Matrix.allOnesMatrix (Fin s) (Fin s) - 1) := by
  obtain ⟨α, β, γ, hdiag, hoff⟩ := (commute_permMatrix_wreathProduct_iff M).mp hM
  refine ⟨α, β, γ, γ, hdiag, fun i₁ i₂ hi ↦ ?_⟩
  rw [hoff i₁ i₂ hi]; ext j₁ j₂; by_cases hj : j₁ = j₂ <;> simp [hj]

/-- Concrete `b = 2, s = 2` separation: the matrix with zero diagonal blocks and identity
off-diagonal blocks commutes with `Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)` (`α' = 1, β' = 0`)
but not with `TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 2)`. -/
theorem wreathProduct_strict_subcommutant_directProd_fin2 :
    ∃ M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
      (∀ τ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2), permMatrix τ * M = M * permMatrix τ) ∧
        ¬ ∀ w : TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 2),
          permMatrix w * M = M * permMatrix w := by
  let M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := Matrix.of fun p q ↦
    let u := finProdFinEquiv.symm p; let v := finProdFinEquiv.symm q
    if u.1 ≠ v.1 ∧ u.2 = v.2 then 1 else 0
  refine ⟨M, (commute_permMatrix_directProd_iff M).mpr ⟨0, 0, 1, 0, fun i ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩,
    fun hwr ↦ ?_⟩
  · ext j₁ j₂
    simp only [gridBlock_apply, M, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
    simp
  · ext j₁ j₂
    simp only [gridBlock_apply, M, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
    simp [hi, Matrix.one_apply]
  · obtain ⟨_, _, γ, _, hoff⟩ := (commute_permMatrix_wreathProduct_iff M).mp hwr
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hd := congrFun (congrFun (hoff 0 1 h01) 0) 0
    have ho := congrFun (congrFun (hoff 0 1 h01) 0) 1
    simp only [gridBlock_apply, M, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
      Matrix.smul_apply, Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one, h01] at hd ho
    simp at hd ho; linarith

/-- First Section 7.3 wreath-product example (`S₂ ≀ S₃`, `b = 3, s = 2`,
`[1/12, 1/4 | 1/4, 0 | 1/6, 1/4]`). -/
noncomputable def wreathExample1 : Fin (3 * 2) → ℝ :=
  vecRowMajor (Matrix.of ![![(1 : ℝ) / 12, 1 / 4], ![(1 : ℝ) / 4, 0], ![(1 : ℝ) / 6, 1 / 4]])

/-- Second Section 7.3 wreath-product example (`S₃ ≀ S₂`, `b = 2, s = 3`,
`[1/12, 1/4, 1/4 | 0, 1/6, 1/4]`). -/
noncomputable def wreathExample2 : Fin (2 * 3) → ℝ :=
  vecRowMajor (Matrix.of ![![(1 : ℝ) / 12, 1 / 4, 1 / 4], ![(0 : ℝ), 1 / 6, 1 / 4]])

/-- Verification of both Section 7.3 wreath-product configurations (`(S₂)^3 ⋊ S₃` with `n = 48`
and `(S₃)^2 ⋊ S₂` with `n = 72`). -/
theorem wreathExamples_spec :
    (Finset.univ.IsSimplexWeightOn wreathExample1 ∧
      IsNonuniformDist wreathExample1 ∧
      Nat.card (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)) = 48 ∧
      IsGroupOrbitBlock (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)) wreathExample1
        (orbitMatrix (G := TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3))
          wreathExample1)) ∧
    (Finset.univ.IsSimplexWeightOn wreathExample2 ∧
      IsNonuniformDist wreathExample2 ∧
      Nat.card (TauCeti.WreathProduct (Equiv.Perm (Fin 3)) (Fin 2)) = 72 ∧
      IsGroupOrbitBlock (TauCeti.WreathProduct (Equiv.Perm (Fin 3)) (Fin 2)) wreathExample2
        (orbitMatrix (G := TauCeti.WreathProduct (Equiv.Perm (Fin 3)) (Fin 2))
          wreathExample2)) := by
  have h1 : Finset.univ.IsSimplexWeightOn wreathExample1 :=
    isSimplexWeightOn_vecRowMajor (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
      (by simp [Fin.sum_univ_three, Fin.sum_univ_two]; norm_num)
  have h2 : Finset.univ.IsSimplexWeightOn wreathExample2 :=
    isSimplexWeightOn_vecRowMajor (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
      (by simp [Fin.sum_univ_two, Fin.sum_univ_three]; norm_num)
  refine ⟨⟨h1, ⟨h1, finProdFinEquiv ((0 : Fin 3), (0 : Fin 2)),
      finProdFinEquiv ((0 : Fin 3), (1 : Fin 2)), ?_⟩,
      by rw [TauCeti.WreathProduct.card, Nat.card_perm]
         simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num [Nat.factorial],
      isGroupOrbitBlock_orbitMatrix _ h1⟩,
    ⟨h2, ⟨h2, finProdFinEquiv ((0 : Fin 2), (0 : Fin 3)),
      finProdFinEquiv ((0 : Fin 2), (1 : Fin 3)), ?_⟩,
      by rw [TauCeti.WreathProduct.card, Nat.card_perm]
         simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num [Nat.factorial],
      isGroupOrbitBlock_orbitMatrix _ h2⟩⟩
  · rw [wreathExample1, vecRowMajor_apply_finProdFinEquiv, vecRowMajor_apply_finProdFinEquiv]
    norm_num
  · rw [wreathExample2, vecRowMajor_apply_finProdFinEquiv, vecRowMajor_apply_finProdFinEquiv]
    norm_num

/-! ### Section 7 SDP Block-Structure Summary Theorems (Sections 7.1–7.3) -/

/-- **Section 7.1 SDP block-structure theorem (direct sums)**: for any direct-sum orbit target
generated by `∀ b : Fin r, Equiv.Perm (Fin (sizes b))` acting on `Fin (∑ b : Fin r, sizes b)`
and any SDP-feasible matrix `X`, Reynolds averaging produces an SDP-feasible matrix `Xbar` of at
most the same `sdpObj` whose bottom-right block `Xbar.toBlocks₂₂` has diagonal blocks
`a b • 1 + c b • allOnesMatrix` and constant off-diagonal blocks `κ b₁ b₂ • allOnesMatrix`. -/
theorem exists_directSumBlock_isSDPFeasible_le_sdpObj {r n : ℕ} {sizes : Fin r → ℕ}
    (enum : Fin n ≃ ∀ b : Fin r, Equiv.Perm (Fin (sizes b)))
    {y : Fin (∑ b : Fin r, sizes b) → ℝ} (hy : ∑ i : Fin (∑ b : Fin r, sizes b), y i = 1)
    {E_W E_H : ℝ}
    {X : Matrix (Fin n ⊕ Fin (∑ b : Fin r, sizes b)) (Fin n ⊕ Fin (∑ b : Fin r, sizes b)) ℝ}
    (hX : IsSDPFeasible E_W E_H X) :
    let Y : Matrix (Fin (∑ b : Fin r, sizes b)) (Fin n) ℝ :=
      (orbitMatrix (G := ∀ b : Fin r, Equiv.Perm (Fin (sizes b))) y).submatrix id enum
    ∃ Xbar : Matrix (Fin n ⊕ Fin (∑ b : Fin r, sizes b)) (Fin n ⊕ Fin (∑ b : Fin r, sizes b)) ℝ,
      IsSDPFeasible E_W E_H Xbar ∧ sdpObj Y Xbar ≤ sdpObj Y X ∧
        ∃ (a c : Fin r → ℝ) (κ : Fin r → Fin r → ℝ),
          (∀ b : Fin r, directSumBlock Xbar.toBlocks₂₂ b b =
            a b • (1 : Matrix (Fin (sizes b)) (Fin (sizes b)) ℝ) +
              c b • Matrix.allOnesMatrix (Fin (sizes b)) (Fin (sizes b))) ∧
          ∀ b₁ b₂ : Fin r, b₁ ≠ b₂ → directSumBlock Xbar.toBlocks₂₂ b₁ b₂ =
            κ b₁ b₂ • Matrix.allOnesMatrix (Fin (sizes b₁)) (Fin (sizes b₂)) := by
  intro Y
  obtain ⟨Xbar, hfeas, hobj, hcomm⟩ := exists_commutant_isSDPFeasible_le_sdpObj enum hy hX
  exact ⟨Xbar, hfeas, hobj, (commute_permMatrix_directSum_iff Xbar.toBlocks₂₂).mp hcomm⟩

/-- **Section 7.2 SDP Kronecker-block theorem (direct products)**: for any direct-product orbit
target generated by `Equiv.Perm (Fin a) × Equiv.Perm (Fin l)` acting row-major on `Fin (a * l)`
and any SDP-feasible matrix `X`, Reynolds averaging produces an SDP-feasible matrix `Xbar` of at
most the same `sdpObj` whose bottom-right block `Xbar.toBlocks₂₂` has identical diagonal
`l × l` blocks `α • 1 + β • (allOnesMatrix - 1)` and identical off-diagonal `l × l` blocks
`α' • 1 + β' • (allOnesMatrix - 1)`. -/
theorem exists_directProdBlock_isSDPFeasible_le_sdpObj {a l n : ℕ}
    (enum : Fin n ≃ Equiv.Perm (Fin a) × Equiv.Perm (Fin l))
    {y : Fin (a * l) → ℝ} (hy : ∑ i : Fin (a * l), y i = 1)
    {E_W E_H : ℝ}
    {X : Matrix (Fin n ⊕ Fin (a * l)) (Fin n ⊕ Fin (a * l)) ℝ}
    (hX : IsSDPFeasible E_W E_H X) :
    let Y : Matrix (Fin (a * l)) (Fin n) ℝ :=
      (orbitMatrix (G := Equiv.Perm (Fin a) × Equiv.Perm (Fin l)) y).submatrix id enum
    ∃ Xbar : Matrix (Fin n ⊕ Fin (a * l)) (Fin n ⊕ Fin (a * l)) ℝ,
      IsSDPFeasible E_W E_H Xbar ∧ sdpObj Y Xbar ≤ sdpObj Y X ∧
        ∃ α β α' β' : ℝ,
          (∀ i : Fin a, gridBlock Xbar.toBlocks₂₂ i i =
            α • (1 : Matrix (Fin l) (Fin l) ℝ) +
              β • (Matrix.allOnesMatrix (Fin l) (Fin l) - 1)) ∧
          ∀ i₁ i₂ : Fin a, i₁ ≠ i₂ → gridBlock Xbar.toBlocks₂₂ i₁ i₂ =
            α' • (1 : Matrix (Fin l) (Fin l) ℝ) +
              β' • (Matrix.allOnesMatrix (Fin l) (Fin l) - 1) := by
  intro Y
  obtain ⟨Xbar, hfeas, hobj, hcomm⟩ := exists_commutant_isSDPFeasible_le_sdpObj enum hy hX
  exact ⟨Xbar, hfeas, hobj, (commute_permMatrix_directProd_iff Xbar.toBlocks₂₂).mp hcomm⟩

/-- **Section 7.3 SDP wreath-block theorem (wreath products, sharp 3-parameter form)**: for any
wreath-product orbit target generated by `TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)`
acting imprimitively on `Fin (b * s)` and any SDP-feasible matrix `X`, Reynolds averaging
produces an SDP-feasible matrix `Xbar` of at most the same `sdpObj` whose bottom-right block
`Xbar.toBlocks₂₂` has identical diagonal `s × s` blocks `α • 1 + β • (allOnesMatrix - 1)` and
identical constant off-diagonal `s × s` blocks `γ • allOnesMatrix`. -/
theorem exists_wreathBlock_isSDPFeasible_le_sdpObj {b s n : ℕ}
    (enum : Fin n ≃ TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b))
    {y : Fin (b * s) → ℝ} (hy : ∑ i : Fin (b * s), y i = 1)
    {E_W E_H : ℝ}
    {X : Matrix (Fin n ⊕ Fin (b * s)) (Fin n ⊕ Fin (b * s)) ℝ}
    (hX : IsSDPFeasible E_W E_H X) :
    let Y : Matrix (Fin (b * s)) (Fin n) ℝ :=
      (orbitMatrix (G := TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)) y).submatrix
        id enum
    ∃ Xbar : Matrix (Fin n ⊕ Fin (b * s)) (Fin n ⊕ Fin (b * s)) ℝ,
      IsSDPFeasible E_W E_H Xbar ∧ sdpObj Y Xbar ≤ sdpObj Y X ∧
        ∃ α β γ : ℝ,
          (∀ i : Fin b, gridBlock Xbar.toBlocks₂₂ i i =
            α • (1 : Matrix (Fin s) (Fin s) ℝ) +
              β • (Matrix.allOnesMatrix (Fin s) (Fin s) - 1)) ∧
          ∀ i₁ i₂ : Fin b, i₁ ≠ i₂ → gridBlock Xbar.toBlocks₂₂ i₁ i₂ =
            γ • Matrix.allOnesMatrix (Fin s) (Fin s) := by
  intro Y
  obtain ⟨Xbar, hfeas, hobj, hcomm⟩ := exists_commutant_isSDPFeasible_le_sdpObj enum hy hX
  exact ⟨Xbar, hfeas, hobj, (commute_permMatrix_wreathProduct_iff Xbar.toBlocks₂₂).mp hcomm⟩

/-- **Section 7.3 SDP wreath-block theorem (4-parameter block pattern)**: corollary in the
`(α, β, α', β')` notation of Section 7.3 (`main.tex:2800-2808`), showing that `Xbar.toBlocks₂₂`
has identical diagonal `s × s` blocks `α • 1 + β • (allOnesMatrix - 1)` and identical
off-diagonal `s × s` blocks `α' • 1 + β' • (allOnesMatrix - 1)`. -/
theorem exists_wreathFourParamBlock_isSDPFeasible_le_sdpObj {b s n : ℕ}
    (enum : Fin n ≃ TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b))
    {y : Fin (b * s) → ℝ} (hy : ∑ i : Fin (b * s), y i = 1)
    {E_W E_H : ℝ}
    {X : Matrix (Fin n ⊕ Fin (b * s)) (Fin n ⊕ Fin (b * s)) ℝ}
    (hX : IsSDPFeasible E_W E_H X) :
    let Y : Matrix (Fin (b * s)) (Fin n) ℝ :=
      (orbitMatrix (G := TauCeti.WreathProduct (Equiv.Perm (Fin s)) (Fin b)) y).submatrix
        id enum
    ∃ Xbar : Matrix (Fin n ⊕ Fin (b * s)) (Fin n ⊕ Fin (b * s)) ℝ,
      IsSDPFeasible E_W E_H Xbar ∧ sdpObj Y Xbar ≤ sdpObj Y X ∧
        ∃ α β α' β' : ℝ,
          (∀ i : Fin b, gridBlock Xbar.toBlocks₂₂ i i =
            α • (1 : Matrix (Fin s) (Fin s) ℝ) +
              β • (Matrix.allOnesMatrix (Fin s) (Fin s) - 1)) ∧
          ∀ i₁ i₂ : Fin b, i₁ ≠ i₂ → gridBlock Xbar.toBlocks₂₂ i₁ i₂ =
            α' • (1 : Matrix (Fin s) (Fin s) ℝ) +
              β' • (Matrix.allOnesMatrix (Fin s) (Fin s) - 1) := by
  intro Y
  obtain ⟨Xbar, hfeas, hobj, hcomm⟩ := exists_commutant_isSDPFeasible_le_sdpObj enum hy hX
  exact ⟨Xbar, hfeas, hobj,
    exists_block_form_of_commute_permMatrix_wreathProduct hcomm⟩

/-- Nonzero positive-budget non-vacuity witness for the Section 7 SDP summary theorems
`exists_directSumBlock_isSDPFeasible_le_sdpObj`, `exists_directProdBlock_isSDPFeasible_le_sdpObj`,
and `exists_wreathBlock_isSDPFeasible_le_sdpObj` with `E_W = 1, E_H = 1`. -/
theorem sdp_composite_nonvacuous_witness :
    ∃ (Xds : Matrix (Fin (Fintype.card (∀ b : Fin 3, Equiv.Perm (Fin (![3, 2, 2] b)))) ⊕
          Fin (∑ b : Fin 3, ![3, 2, 2] b))
        (Fin (Fintype.card (∀ b : Fin 3, Equiv.Perm (Fin (![3, 2, 2] b)))) ⊕
          Fin (∑ b : Fin 3, ![3, 2, 2] b)) ℝ)
      (Xdp : Matrix (Fin (Fintype.card (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3))) ⊕ Fin (2 * 3))
        (Fin (Fintype.card (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3))) ⊕ Fin (2 * 3)) ℝ)
      (Xwr : Matrix (Fin (Nat.card (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3))) ⊕
          Fin (3 * 2))
        (Fin (Nat.card (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3))) ⊕
          Fin (3 * 2)) ℝ),
      Xds ≠ 0 ∧ Xdp ≠ 0 ∧ Xwr ≠ 0 ∧
        IsSDPFeasible 1 1 Xds ∧ IsSDPFeasible 1 1 Xdp ∧ IsSDPFeasible 1 1 Xwr := by
  let mkW (m : ℕ) : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
  let mkH (n : ℕ) : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ k ↦ if k.1 = 0 then 1 else 0
  have hfeas (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      IsFeasiblePair 1 1 (mkW m) (mkH n) := by
    rw [isFeasiblePair_iff, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    constructor
    · simp only [Fin.sum_univ_one, mkW, Matrix.of_apply]
      have : (∑ i : Fin m, (if i.1 = 0 then (1 : ℝ) else 0) ^ 2) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · simp
        · intro i _ hi
          have hval : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [hval]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      linarith
    · simp only [Fin.sum_univ_one, mkH, Matrix.of_apply]
      have : (∑ k : Fin n, (if k.1 = 0 then (1 : ℝ) else 0) ^ 2) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp
        · intro k _ hk
          have hval : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
          simp [hval]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      linarith
  have hne {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
      sdpBlockMatrix (mkW m) (mkH n) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (Sum.inr ⟨0, hm⟩)) (Sum.inl ⟨0, hn⟩)
    simp [sdpBlockMatrix_inr_inl, Matrix.mul_apply, mkW, mkH] at h00
  have hwr_pos : 0 < Nat.card (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Fin 3)) := by
    rw [TauCeti.WreathProduct.card, Nat.card_perm]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num [Nat.factorial]
  refine ⟨sdpBlockMatrix (mkW _) (mkH _), sdpBlockMatrix (mkW _) (mkH _),
    sdpBlockMatrix (mkW _) (mkH _),
    hne (by decide) (Fintype.card_pos),
    hne (by decide) (Fintype.card_pos),
    hne (by decide) hwr_pos,
    isSDPFeasible_sdpBlockMatrix (hfeas _ _ (by decide) (Fintype.card_pos)),
    isSDPFeasible_sdpBlockMatrix (hfeas _ _ (by decide) (Fintype.card_pos)),
    isSDPFeasible_sdpBlockMatrix (hfeas _ _ (by decide) hwr_pos)⟩

end WreathSymmetry

end Papers.arxiv_2605_12756
