module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "($\lambda^+$)-injective Banach spaces", arXiv:2603.09710 (staged 2026-03-10),
   https://arxiv.org/abs/2603.09710. Original paper copyright (c) 2026 Tomasz Kania, Grzegorz
   Lewicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09710.Preliminaries

/-!
# The Zero-Sum Construction

This module formalizes Section 3 (`sec:zerosum`) of Tomasz Kania and Grzegorz Lewicki,
*($\lambda^+$)-injective Banach spaces* (`arXiv:2603.09710`).

Given a normed $\mathbb{K}$-space `X` and `n ≥ 2`, the **zero-sum subspace**
$\Sigma_n(X) \subseteq X_\infty^n$ consists of `n`-tuples summing to `0`, and for a subspace
`Y ⊆ Z`, `zeroSumInAmbient n Y` embeds $\Sigma_n(Y)$ isometrically inside $Z_\infty^n$. The
**centring projection** `S_n^X` is a retraction onto $\Sigma_n(X)$ of operator norm
`μ_n = 2 - 2 / n` when `X` is nontrivial. Symmetrizing arbitrary retractions over $\mathfrak{S}_n$
multiplies any finite unattained relative projection constant `λ(Y, Z)` by `μ_n` while preserving
non-attainment.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_09710.zeroSumSubspace`, `Papers.arxiv_2603_09710.zeroSumInAmbient`,
  `Papers.arxiv_2603_09710.zeroSumInAmbientEquiv`: zero-sum subspaces $\Sigma_n(X) \subseteq
  X_\infty^n$ and $\Sigma_n(Y) \subseteq Z_\infty^n$ with canonical linear isometric equivalence.
- `Papers.arxiv_2603_09710.zeroSumFactor`: the multiplier $\mu_n = 2 - 2 / n$.
- `Papers.arxiv_2603_09710.centeringProj`,
  `Papers.arxiv_2603_09710.centeringProj_isProjection_and_norm`: the centring projection $S_n^X$
  and its norm identity $\|S_n^X\| = \mu_n$ for nontrivial `X` and `2 ≤ n`.
- `Papers.arxiv_2603_09710.coordMap`, `Papers.arxiv_2603_09710.coordPerm`,
  `Papers.arxiv_2603_09710.coordPermSub`, `Papers.arxiv_2603_09710.symmetrizeProj`:
  coordinatewise maps, permutations $U_\sigma$ on $Z_\infty^n$, and symmetrization $\widetilde{P}$.
- `Papers.arxiv_2603_09710.relativeProjectionConstant_zeroSum_and_not_attained`,
  `Papers.arxiv_2603_09710.relativeProjectionConstant_zeroSum_ofReal_and_not_attained`:
  multiplicative scaling $\lambda(\Sigma_n(Y), Z_\infty^n) = \mu_n \lambda(Y, Z)$ and
  preservation of non-attainment.

## Source correspondence

Corresponds to `main.tex` (`sec:zerosum`, lines 293–436):
- Zero-sum subspace & factor (lines 296–309): `zeroSumSubspace`, `zeroSumInAmbient`,
  `zeroSumInAmbientEquiv`, `zeroSumFactor`.
- `lem:Sn` (lines 311–339): `centeringProj`, `centeringProj_isProjection_and_norm`.
- `lem:multiplication` (lines 343–436): `coordMap`, `coordPerm`, `symmetrizeProj`,
  `relativeProjectionConstant_zeroSum_and_not_attained`,
  `relativeProjectionConstant_zeroSum_ofReal_and_not_attained`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators

universe u v

namespace Papers.arxiv_2603_09710

section ZeroSumSubspace

/-- The **zero-sum subspace** `Σ_n(X)` inside `PiLp ∞ (fun _ : Fin n ↦ X)`, consisting of all
`n`-tuples `x` with `∑ i : Fin n, x i = 0`. -/
def zeroSumSubspace (𝕜 : Type u) (n : ℕ) (X : Type v) [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ X)) where
  carrier := {x | ∑ i : Fin n, x i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i : Fin n, (x i + y i) = 0; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by change ∑ i : Fin n, (0 : X) = 0; simp
  smul_mem' c {x} hx := by
    change ∑ i : Fin n, c • x i = 0; rw [← Finset.smul_sum, hx, smul_zero]

/-- Defining formula for `zeroSumSubspace`. -/
theorem zeroSumSubspace_def (𝕜 : Type u) (n : ℕ) (X : Type v) [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] :
    (zeroSumSubspace 𝕜 n X : Set (PiLp ∞ (fun _ : Fin n ↦ X))) =
      {x | ∑ i : Fin n, x i = 0} := (rfl)

@[simp, grind =]
theorem mem_zeroSumSubspace_iff {𝕜 : Type u} {n : ℕ} {X : Type v} [Semiring 𝕜]
    [AddCommGroup X] [Module 𝕜 X] {x : PiLp ∞ (fun _ : Fin n ↦ X)} :
    x ∈ zeroSumSubspace 𝕜 n X ↔ ∑ i : Fin n, x i = 0 := Iff.rfl

/-- `zeroSumSubspace 𝕜 n X` is closed in `PiLp ∞ (fun _ : Fin n ↦ X)`. -/
theorem isClosed_zeroSumSubspace (𝕜 : Type u) (n : ℕ) (X : Type v) [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] :
    IsClosed (zeroSumSubspace 𝕜 n X : Set (PiLp ∞ (fun _ : Fin n ↦ X))) := by
  have hc : Continuous (fun x : PiLp ∞ (fun _ : Fin n ↦ X) ↦ ∑ i : Fin n, x i) := by fun_prop
  exact isClosed_singleton.preimage hc

/-- The zero-sum subspace `Σ_n(Y)` realized inside `Z_∞^n` for a `𝕜`-submodule `Y ⊆ Z`. -/
def zeroSumInAmbient {𝕜 : Type u} {Z : Type v} [Semiring 𝕜] [AddCommGroup Z] [Module 𝕜 Z]
    (n : ℕ) (Y : Submodule 𝕜 Z) : Submodule 𝕜 (PiLp ∞ (fun _ : Fin n ↦ Z)) where
  carrier := {z | (∀ i : Fin n, z i ∈ Y) ∧ ∑ i : Fin n, z i = 0}
  add_mem' {x y} hx hy := ⟨fun i ↦ Y.add_mem (hx.1 i) (hy.1 i), by
    change ∑ i : Fin n, (x i + y i) = 0; rw [Finset.sum_add_distrib, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ Y.zero_mem, by change ∑ i : Fin n, (0 : Z) = 0; simp⟩
  smul_mem' c {x} hx := ⟨fun i ↦ Y.smul_mem c (hx.1 i), by
    change ∑ i : Fin n, c • x i = 0; rw [← Finset.smul_sum, hx.2, smul_zero]⟩

/-- Defining formula for `zeroSumInAmbient`. -/
theorem zeroSumInAmbient_def {𝕜 : Type u} {Z : Type v} [Semiring 𝕜] [AddCommGroup Z]
    [Module 𝕜 Z] (n : ℕ) (Y : Submodule 𝕜 Z) :
    (zeroSumInAmbient n Y : Set (PiLp ∞ (fun _ : Fin n ↦ Z))) =
      {z | (∀ i : Fin n, z i ∈ Y) ∧ ∑ i : Fin n, z i = 0} := (rfl)

@[simp, grind =]
theorem mem_zeroSumInAmbient_iff {𝕜 : Type u} {Z : Type v} [Semiring 𝕜] [AddCommGroup Z]
    [Module 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z} {z : PiLp ∞ (fun _ : Fin n ↦ Z)} :
    z ∈ zeroSumInAmbient n Y ↔ (∀ i : Fin n, z i ∈ Y) ∧ ∑ i : Fin n, z i = 0 := Iff.rfl

/-- `zeroSumInAmbient n Y` is closed in `Z_∞^n` whenever `Y` is closed in `Z`. -/
theorem isClosed_zeroSumInAmbient {𝕜 : Type u} {Z : Type v} [Semiring 𝕜]
    [NormedAddCommGroup Z] [Module 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z}
    (hY : IsClosed (Y : Set Z)) :
    IsClosed (zeroSumInAmbient n Y : Set (PiLp ∞ (fun _ : Fin n ↦ Z))) := by
  have h1 : IsClosed {z : PiLp ∞ (fun _ : Fin n ↦ Z) | ∀ i : Fin n, z i ∈ Y} := by
    have heq : {z : PiLp ∞ (fun _ : Fin n ↦ Z) | ∀ i : Fin n, z i ∈ Y} =
        ⋂ i : Fin n, (fun z : PiLp ∞ (fun _ : Fin n ↦ Z) ↦ z i) ⁻¹' (Y : Set Z) := by
      ext z; simp
    rw [heq]; exact isClosed_iInter fun i ↦ hY.preimage (PiLp.continuous_apply ∞ _ i)
  have hc : Continuous (fun z : PiLp ∞ (fun _ : Fin n ↦ Z) ↦ ∑ i : Fin n, z i) := by fun_prop
  exact h1.inter (isClosed_singleton.preimage hc)

/-- Canonical `𝕜`-linear isometric equivalence between `zeroSumInAmbient n Y` and
`zeroSumSubspace 𝕜 n Y`. -/
noncomputable def zeroSumInAmbientEquiv {𝕜 : Type u} {Z : Type v} [Ring 𝕜]
    [SeminormedAddCommGroup Z] [Module 𝕜 Z] (n : ℕ) (Y : Submodule 𝕜 Z) :
    zeroSumInAmbient n Y ≃ₗᵢ[𝕜] zeroSumSubspace 𝕜 n Y where
  toFun z := ⟨WithLp.toLp ∞ fun i ↦ ⟨z.1 i, z.2.1 i⟩, by
    rw [mem_zeroSumSubspace_iff]; ext; push_cast; exact z.2.2⟩
  invFun y := ⟨WithLp.toLp ∞ fun i ↦ (y.1 i : Z),
    ⟨fun i ↦ (y.1 i).2, by simpa using congrArg Subtype.val ((mem_zeroSumSubspace_iff).1 y.2)⟩⟩
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' z := by
    rcases n with _ | n
    · rw [Subsingleton.elim z 0, norm_zero]
      exact (congrArg norm (Subsingleton.elim (α := zeroSumSubspace 𝕜 0 Y) _ 0)).trans norm_zero
    · change ‖WithLp.toLp ∞ (fun i : Fin (n + 1) ↦ (⟨z.1 i, z.2.1 i⟩ : Y))‖ = ‖z.1‖
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]; rfl

@[simp, grind =]
theorem zeroSumInAmbientEquiv_apply_coord {𝕜 : Type u} {Z : Type v} [Ring 𝕜]
    [SeminormedAddCommGroup Z] [Module 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z}
    (z : zeroSumInAmbient n Y) (i : Fin n) :
    ((zeroSumInAmbientEquiv n Y z : zeroSumSubspace 𝕜 n Y).1.ofLp i : Z) = z.1.ofLp i := by rfl

@[simp, grind =]
theorem zeroSumInAmbientEquiv_symm_apply_coord {𝕜 : Type u} {Z : Type v} [Ring 𝕜]
    [SeminormedAddCommGroup Z] [Module 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z}
    (y : zeroSumSubspace 𝕜 n Y) (i : Fin n) :
    ((zeroSumInAmbientEquiv n Y).symm y).1.ofLp i = y.1.ofLp i := by rfl

/-- The zero-sum multiplier `μ_n := 2 - 2 / n` (`n : ℕ`). -/
noncomputable def zeroSumFactor (n : ℕ) : ℝ := 2 - 2 / (n : ℝ)

/-- Defining formula for `zeroSumFactor`. -/
theorem zeroSumFactor_def (n : ℕ) : zeroSumFactor n = 2 - 2 / (n : ℝ) := (rfl)

/-- For `n ≥ 2`, `1 ≤ zeroSumFactor n`. -/
theorem one_le_zeroSumFactor {n : ℕ} (hn : 2 ≤ n) : 1 ≤ zeroSumFactor n := by
  rw [zeroSumFactor_def]
  have hn_pos : (0 : ℝ) < n := by positivity
  linarith [(div_le_one hn_pos).2 (by exact_mod_cast hn : (2 : ℝ) ≤ n)]

/-- For `n ≥ 2`, `0 < zeroSumFactor n`. -/
theorem zeroSumFactor_pos {n : ℕ} (hn : 2 ≤ n) : 0 < zeroSumFactor n :=
  zero_lt_one.trans_le (one_le_zeroSumFactor hn)

/-- For `n ≥ 1`, `zeroSumFactor n < 2`. -/
theorem zeroSumFactor_lt_two {n : ℕ} (hn : 1 ≤ n) : zeroSumFactor n < 2 := by
  rw [zeroSumFactor_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  linarith [show (0 : ℝ) < 2 / n by positivity]

end ZeroSumSubspace

section CenteringProjection

/-- Auxiliary linear map underlying the centring projection `S_n^X`. -/
private noncomputable def centeringProjAux (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    PiLp ∞ (fun _ : Fin n ↦ X) →ₗ[𝕜] zeroSumSubspace 𝕜 n X where
  toFun x := ⟨WithLp.toLp ∞ fun i ↦ x i - ((n : 𝕜)⁻¹) • ∑ j : Fin n, x j, by
    rw [mem_zeroSumSubspace_iff]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul 𝕜 n, ← smul_assoc, smul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn0), one_smul, sub_self]⟩
  map_add' x y := by
    ext i; simp only [PiLp.add_apply, Submodule.coe_add, Finset.sum_add_distrib, smul_add]; abel
  map_smul' c x := by ext i; simp [← Finset.smul_sum, smul_sub, smul_comm c ((n : 𝕜)⁻¹)]

/-- Upper norm estimate for `centeringProjAux` (`n ≥ 2`): `‖S_n^X x‖ ≤ μ_n ‖x‖`. -/
private theorem norm_centeringProjAux_le (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : PiLp ∞ (fun _ : Fin n ↦ X)) :
    ‖centeringProjAux 𝕜 n X x‖ ≤ zeroSumFactor n * ‖x‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  change ‖WithLp.toLp ∞ (fun i : Fin n ↦ x i - ((n : 𝕜)⁻¹) • ∑ j : Fin n, x j)‖ ≤
    zeroSumFactor n * ‖x‖
  rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hcoord : x i - ((n : 𝕜)⁻¹) • ∑ j : Fin n, x j =
      (((n : 𝕜) - 1) / (n : 𝕜)) • x i - ((n : 𝕜)⁻¹) • ∑ j ∈ Finset.univ.erase i, x j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), smul_add, sub_add_eq_sub_sub, sub_div,
      div_self hn_ne, one_div, sub_smul, one_smul]
  rw [WithLp.ofLp_toLp, hcoord]
  have hnorm_c1 : ‖((n : 𝕜) - 1) / (n : 𝕜)‖ = ((n : ℝ) - 1) / (n : ℝ) := by
    rw [show ((n : 𝕜) - 1) / (n : 𝕜) = (((((n : ℝ) - 1) / (n : ℝ) : ℝ) : 𝕜)) by push_cast; rfl,
      RCLike.norm_ofReal, abs_of_nonneg (div_nonneg (sub_nonneg.2 h1n) hn_pos.le)]
  have hnorm_c2 : ‖((n : 𝕜)⁻¹)‖ = (n : ℝ)⁻¹ := by
    rw [show ((n : 𝕜)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : 𝕜) by push_cast; rfl, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
  have hle_sum : ‖∑ j ∈ Finset.univ.erase i, x j‖ ≤ ((n : ℝ) - 1) * ‖x‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase i, ‖x j‖
        ≤ ∑ _j ∈ Finset.univ.erase i, ‖x‖ := Finset.sum_le_sum fun j _ ↦ PiLp.norm_apply_le x j
      _ = ((n : ℝ) - 1) * ‖x‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc ‖(((n : 𝕜) - 1) / (n : 𝕜)) • x i - ((n : 𝕜)⁻¹) • ∑ j ∈ Finset.univ.erase i, x j‖
      ≤ ‖(((n : 𝕜) - 1) / (n : 𝕜)) • x i‖ + ‖((n : 𝕜)⁻¹) • ∑ j ∈ Finset.univ.erase i, x j‖ :=
        norm_sub_le _ _
    _ = ((n : ℝ) - 1) / (n : ℝ) * ‖x i‖ + (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, x j‖ := by
        rw [norm_smul, norm_smul, hnorm_c1, hnorm_c2]
    _ ≤ ((n : ℝ) - 1) / (n : ℝ) * ‖x‖ + (n : ℝ)⁻¹ * (((n : ℝ) - 1) * ‖x‖) := by
        have hxi := PiLp.norm_apply_le x i
        have hc : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (sub_nonneg.2 h1n) hn_pos.le
        gcongr
    _ = zeroSumFactor n * ‖x‖ := by rw [zeroSumFactor_def]; field_simp [hn_pos.ne']; ring

/-- The **centring projection** `S_n^X : X_∞^n →L[𝕜] Σ_n(X)` (`n ≥ 2`), sending
`x ↦ (x_i - n⁻¹ ∑_j x_j)_i`. -/
noncomputable def centeringProj (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    PiLp ∞ (fun _ : Fin n ↦ X) →L[𝕜] zeroSumSubspace 𝕜 n X :=
  (centeringProjAux 𝕜 n X).mkContinuous (zeroSumFactor n) (norm_centeringProjAux_le 𝕜 hn X)

/-- Defining formula for `centeringProj`. -/
theorem centeringProj_def (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : PiLp ∞ (fun _ : Fin n ↦ X)) :
    (centeringProj 𝕜 hn X x : PiLp ∞ (fun _ : Fin n ↦ X)) =
      WithLp.toLp ∞ fun i ↦ x i - ((n : 𝕜)⁻¹) • ∑ j : Fin n, x j := by rfl

@[simp, grind =]
theorem centeringProj_apply_coord (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : PiLp ∞ (fun _ : Fin n ↦ X)) (i : Fin n) :
    (centeringProj 𝕜 hn X x).1.ofLp i = x.ofLp i - ((n : 𝕜)⁻¹) • ∑ j : Fin n, x.ofLp j := by rfl

/-- `centeringProj 𝕜 hn X` restricts to the identity on `zeroSumSubspace 𝕜 n X`. -/
@[simp, grind =]
theorem centeringProj_fix (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (y : zeroSumSubspace 𝕜 n X) :
    centeringProj 𝕜 hn X y = y := by
  ext i; rw [centeringProj_apply_coord]
  rw [(mem_zeroSumSubspace_iff).1 y.2, smul_zero, sub_zero]

/-- `centeringProj 𝕜 hn X` lies in `boundedProjections 𝕜 (zeroSumSubspace 𝕜 n X)`. -/
theorem centeringProj_mem_boundedProjections (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    centeringProj 𝕜 hn X ∈ boundedProjections 𝕜 (zeroSumSubspace 𝕜 n X) :=
  (mem_boundedProjections_iff 𝕜).2 (centeringProj_fix 𝕜 hn X)

/-- Upper norm bound `‖S_n^X‖ ≤ μ_n` for `n ≥ 2`. -/
theorem norm_centeringProj_le (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    ‖centeringProj 𝕜 hn X‖ ≤ zeroSumFactor n :=
  LinearMap.mkContinuous_norm_le _ (zeroSumFactor_pos hn).le _

/-- Norm and 0-th centred coordinate of the extremal vector `(u, -u, ..., -u)`. -/
private theorem extremalVec_centering_props {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (u : X) :
    let i0 : Fin n := ⟨0, by omega⟩
    let x : PiLp ∞ (fun _ : Fin n ↦ X) :=
      WithLp.toLp ∞ fun i : Fin n ↦ if i.1 = 0 then u else -u
    ‖x‖ = ‖u‖ ∧ x i0 - ((n : 𝕜)⁻¹) • ∑ j : Fin n, x j = (zeroSumFactor n : 𝕜) • u := by
  intro i0 x
  have : Nonempty (Fin n) := ⟨i0⟩
  have hnorm_x : ‖x‖ = ‖u‖ := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · change ‖if i.1 = 0 then u else -u‖ ≤ ‖u‖; split_ifs <;> simp
    · refine le_trans ?_ (le_ciSup (f := fun i : Fin n ↦ ‖x.ofLp i‖)
        (Finite.bddAbove_range _) i0)
      change ‖u‖ ≤ ‖if i0.1 = 0 then u else -u‖; simp [i0]
  have hsum : ∑ j : Fin n, x j = (2 - (n : 𝕜)) • u := by
    have hterm : ∀ j ∈ Finset.univ.erase i0, x j = -u := fun j hj ↦ by
      simp [x, (show j.1 ≠ 0 from fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h))]
    have hrest : ∑ j ∈ Finset.univ.erase i0, x j = -(((n : 𝕜) - 1) • u) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin, smul_neg,
        ← Nat.cast_smul_eq_nsmul 𝕜 (n - 1) u, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), show x i0 = u by simp [x, i0], hrest]
    calc u + -(((n : 𝕜) - 1) • u)
        = (1 : 𝕜) • u + (-((n : 𝕜) - 1)) • u := by rw [one_smul, neg_smul]
      _ = (2 - (n : 𝕜)) • u := by rw [← add_smul]; congr 1; ring
  refine ⟨hnorm_x, ?_⟩
  rw [hsum, show x i0 = u by simp [x, i0], ← smul_assoc, smul_eq_mul]
  have hn_ne : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcoeff : (1 : 𝕜) - ((n : 𝕜)⁻¹) * (2 - (n : 𝕜)) = (zeroSumFactor n : 𝕜) := by
    rw [zeroSumFactor_def]; push_cast; field_simp [hn_ne]; ring
  rw [← hcoeff, sub_smul, one_smul]

/-- Exact operator norm `‖S_n^X‖ = μ_n` for any nontrivial normed `𝕜`-space `X` and `n ≥ 2`. -/
@[simp]
theorem norm_centeringProj (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] :
    ‖centeringProj 𝕜 hn X‖ = zeroSumFactor n := by
  refine le_antisymm (norm_centeringProj_le 𝕜 hn X) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let u : X := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hv_pos), inv_mul_cancel₀ hv_pos.ne']
  let i0 : Fin n := ⟨0, by omega⟩
  let x : PiLp ∞ (fun _ : Fin n ↦ X) := WithLp.toLp ∞ fun i : Fin n ↦ if i.1 = 0 then u else -u
  obtain ⟨hx_norm, hSx0⟩ := extremalVec_centering_props (𝕜 := 𝕜) hn u
  change ‖x‖ = ‖u‖ at hx_norm; rw [hu_norm] at hx_norm
  have hcoord0 : (centeringProj 𝕜 hn X x).1 i0 = (zeroSumFactor n : 𝕜) • u := by
    rw [centeringProj_apply_coord]; exact hSx0
  calc zeroSumFactor n = zeroSumFactor n * ‖u‖ := by rw [hu_norm, mul_one]
    _ = ‖(zeroSumFactor n : 𝕜) • u‖ := by
        rw [norm_smul (zeroSumFactor n : 𝕜) u, RCLike.norm_ofReal,
          abs_of_pos (zeroSumFactor_pos hn)]
    _ = ‖(centeringProj 𝕜 hn X x).1 i0‖ := by rw [hcoord0]
    _ ≤ ‖centeringProj 𝕜 hn X x‖ := PiLp.norm_apply_le (centeringProj 𝕜 hn X x).1 i0
    _ ≤ ‖centeringProj 𝕜 hn X‖ * ‖x‖ := (centeringProj 𝕜 hn X).le_opNorm x
    _ = ‖centeringProj 𝕜 hn X‖ := by rw [hx_norm, mul_one]

/-- For any nontrivial normed `𝕜`-space `X` and `n ≥ 2`, the centring projection `S_n^X` is a
bounded projection from `X_∞^n` onto `Σ_n(X)` of operator norm `μ_n = 2 - 2 / n`. -/
theorem centeringProj_isProjection_and_norm (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] :
    centeringProj 𝕜 hn X ∈ boundedProjections 𝕜 (zeroSumSubspace 𝕜 n X) ∧
      ‖centeringProj 𝕜 hn X‖ = zeroSumFactor n :=
  ⟨centeringProj_mem_boundedProjections 𝕜 hn X, norm_centeringProj 𝕜 hn X⟩

end CenteringProjection

section Symmetrisation

/-- Coordinatewise application of `Q : A →L[𝕜] B` on finite `ℓ_∞`-sums. -/
noncomputable def coordMap {𝕜 : Type u} {A B : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (n : ℕ) (Q : A →L[𝕜] B) :
    PiLp ∞ (fun _ : Fin n ↦ A) →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ B) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp ∞ fun i ↦ Q (x i)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    ‖Q‖
    fun x ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · have h0 : WithLp.toLp ∞ (fun i : Fin 0 ↦ Q (x i)) = 0 := Subsingleton.elim _ 0
        change ‖WithLp.toLp ∞ (fun i : Fin 0 ↦ Q (x i))‖ ≤ ‖Q‖ * ‖x‖
        rw [h0, norm_zero]; exact mul_nonneg (norm_nonneg Q) (norm_nonneg x)
      · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
        change ‖WithLp.toLp ∞ (fun i : Fin n ↦ Q (x i))‖ ≤ ‖Q‖ * ‖x‖
        rw [PiLp.norm_eq_ciSup]
        exact ciSup_le fun i ↦ (Q.le_opNorm (x i)).trans
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg Q))

@[simp, grind =]
theorem coordMap_apply_coord {𝕜 : Type u} {A B : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    {n : ℕ} (Q : A →L[𝕜] B) (x : PiLp ∞ (fun _ : Fin n ↦ A)) (i : Fin n) :
    (coordMap n Q x).ofLp i = Q (x.ofLp i) := by rfl

/-- Norm bound `‖coordMap n Q‖ ≤ ‖Q‖`. -/
theorem norm_coordMap_le {𝕜 : Type u} {A B : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (n : ℕ) (Q : A →L[𝕜] B) : ‖coordMap n Q‖ ≤ ‖Q‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Q) _

/-- Coordinate permutation linear isometric equivalence `U_σ : Z_∞^n ≃ₗᵢ[𝕜] Z_∞^n`, acting by
`(U_σ z)_i = z (σ⁻¹ i)`. -/
noncomputable def coordPerm (𝕜 : Type u) {Z : Type v} [Ring 𝕜] [NormedAddCommGroup Z]
    [Module 𝕜 Z] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PiLp ∞ (fun _ : Fin n ↦ Z) ≃ₗᵢ[𝕜] PiLp ∞ (fun _ : Fin n ↦ Z) where
  toFun z := WithLp.toLp ∞ fun i ↦ z (σ⁻¹ i)
  invFun z := WithLp.toLp ∞ fun i ↦ z (σ i)
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' z := by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Subsingleton.elim (α := PiLp ∞ fun _ : Fin 0 ↦ Z) z 0]
      exact congrArg norm (Subsingleton.elim _ 0)
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      change ‖WithLp.toLp ∞ (fun i : Fin n ↦ z (σ⁻¹ i))‖ = ‖z‖
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ ?_) (ciSup_le fun j ↦ ?_)
      · exact le_ciSup (f := fun j : Fin n ↦ ‖z.ofLp j‖) (Finite.bddAbove_range _) (σ⁻¹ i)
      · simpa using le_ciSup (f := fun i : Fin n ↦ ‖z.ofLp (σ⁻¹ i)‖)
          (Finite.bddAbove_range _) (σ j)

@[simp, grind =]
theorem coordPerm_apply_coord {𝕜 : Type u} {Z : Type v} [Ring 𝕜] [NormedAddCommGroup Z]
    [Module 𝕜 Z] {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : PiLp ∞ (fun _ : Fin n ↦ Z))
    (i : Fin n) : (coordPerm 𝕜 σ z).ofLp i = z.ofLp (σ⁻¹ i) := by rfl

/-- Coordinate evaluation of `(coordPerm 𝕜 σ).symm`. -/
theorem coordPerm_symm_apply_coord {𝕜 : Type u} {Z : Type v} [Ring 𝕜] [NormedAddCommGroup Z]
    [Module 𝕜 Z] {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : PiLp ∞ (fun _ : Fin n ↦ Z))
    (i : Fin n) : ((coordPerm 𝕜 σ).symm z).ofLp i = z.ofLp (σ i) := by rfl

@[simp, grind =]
theorem coordPerm_one {𝕜 : Type u} {Z : Type v} [Ring 𝕜] [NormedAddCommGroup Z] [Module 𝕜 Z]
    {n : ℕ} :
    coordPerm 𝕜 (1 : Equiv.Perm (Fin n)) =
      LinearIsometryEquiv.refl 𝕜 (PiLp ∞ (fun _ : Fin n ↦ Z)) := by
  ext z i; change (coordPerm 𝕜 (1 : Equiv.Perm (Fin n)) z).ofLp i = z.ofLp i
  rw [coordPerm_apply_coord, inv_one, Equiv.Perm.one_apply]

@[simp, grind =]
theorem coordPerm_mul {𝕜 : Type u} {Z : Type v} [Ring 𝕜] [NormedAddCommGroup Z] [Module 𝕜 Z]
    {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (coordPerm 𝕜 (Z := Z) σ).trans (coordPerm 𝕜 τ) = coordPerm 𝕜 (τ * σ) := by
  ext z i; change (coordPerm 𝕜 τ (coordPerm 𝕜 σ z)).ofLp i = (coordPerm 𝕜 (τ * σ) z).ofLp i
  rw [coordPerm_apply_coord, coordPerm_apply_coord, coordPerm_apply_coord, mul_inv_rev,
    Equiv.Perm.mul_apply]

@[simp, grind =]
theorem coordPerm_inv {𝕜 : Type u} {Z : Type v} [Ring 𝕜] [NormedAddCommGroup Z] [Module 𝕜 Z]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (coordPerm 𝕜 (Z := Z) σ).symm = coordPerm 𝕜 σ⁻¹ := by
  ext z i; change ((coordPerm 𝕜 σ).symm z).ofLp i = (coordPerm 𝕜 σ⁻¹ z).ofLp i
  rw [coordPerm_symm_apply_coord, coordPerm_apply_coord, inv_inv]

/-- `coordPerm 𝕜 σ` preserves `zeroSumInAmbient n Y`. -/
theorem coordPerm_mem_zeroSumInAmbient_iff {𝕜 : Type u} {Z : Type v} [Ring 𝕜]
    [NormedAddCommGroup Z] [Module 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z}
    (σ : Equiv.Perm (Fin n)) (z : PiLp ∞ (fun _ : Fin n ↦ Z)) :
    coordPerm 𝕜 σ z ∈ zeroSumInAmbient n Y ↔ z ∈ zeroSumInAmbient n Y := by
  rw [mem_zeroSumInAmbient_iff, mem_zeroSumInAmbient_iff]
  constructor
  · rintro ⟨hmem, hsum⟩
    refine ⟨fun i ↦ by simpa [coordPerm_apply_coord] using hmem (σ i), ?_⟩
    simpa [coordPerm_apply_coord] using (Equiv.sum_comp σ⁻¹ (fun j ↦ z j)).symm.trans hsum
  · rintro ⟨hmem, hsum⟩
    refine ⟨fun i ↦ hmem (σ⁻¹ i), ?_⟩
    simpa [coordPerm_apply_coord] using (Equiv.sum_comp σ⁻¹ (fun j ↦ z j)).trans hsum

/-- Restriction of `coordPerm 𝕜 σ` to `zeroSumInAmbient n Y` as a linear isometric equivalence. -/
noncomputable def coordPermSub {𝕜 : Type u} {Z : Type v} [Ring 𝕜] [NormedAddCommGroup Z]
    [Module 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z} (σ : Equiv.Perm (Fin n)) :
    zeroSumInAmbient n Y ≃ₗᵢ[𝕜] zeroSumInAmbient n Y where
  toFun y := ⟨coordPerm 𝕜 σ y.1, (coordPerm_mem_zeroSumInAmbient_iff σ y.1).2 y.2⟩
  invFun y := ⟨coordPerm 𝕜 σ⁻¹ y.1, (coordPerm_mem_zeroSumInAmbient_iff σ⁻¹ y.1).2 y.2⟩
  left_inv y := by
    ext i; change (coordPerm 𝕜 σ⁻¹ (coordPerm 𝕜 σ y.1)).ofLp i = y.1.ofLp i
    rw [coordPerm_apply_coord, coordPerm_apply_coord, inv_inv]; simp
  right_inv y := by
    ext i; change (coordPerm 𝕜 σ (coordPerm 𝕜 σ⁻¹ y.1)).ofLp i = y.1.ofLp i
    rw [coordPerm_apply_coord, coordPerm_apply_coord, inv_inv]; simp
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' y := (coordPerm 𝕜 σ).norm_map y.1

@[simp, grind =]
theorem coordPermSub_apply_coord {𝕜 : Type u} {Z : Type v} [Ring 𝕜] [NormedAddCommGroup Z]
    [Module 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z} (σ : Equiv.Perm (Fin n))
    (y : zeroSumInAmbient n Y) (i : Fin n) :
    ((coordPermSub σ y).1).ofLp i = y.1.ofLp (σ⁻¹ i) := by rfl

/-- **Symmetrised retraction** `P̃ := (n!)⁻¹ • ∑ σ, U_σ⁻¹ ∘ P ∘ U_σ`. -/
noncomputable def symmetrizeProj {𝕜 : Type u} {Z : Type v} [RCLike 𝕜] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z}
    (P : PiLp ∞ (fun _ : Fin n ↦ Z) →L[𝕜] zeroSumInAmbient n Y) :
    PiLp ∞ (fun _ : Fin n ↦ Z) →L[𝕜] zeroSumInAmbient n Y :=
  ((Nat.factorial n : 𝕜)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n),
      (coordPermSub σ⁻¹).toLinearIsometry.toContinuousLinearMap.comp
        (P.comp (coordPerm 𝕜 σ).toLinearIsometry.toContinuousLinearMap)

/-- Defining formula for `symmetrizeProj`. -/
theorem symmetrizeProj_def {𝕜 : Type u} {Z : Type v} [RCLike 𝕜] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z}
    (P : PiLp ∞ (fun _ : Fin n ↦ Z) →L[𝕜] zeroSumInAmbient n Y) :
    symmetrizeProj P = ((Nat.factorial n : 𝕜)⁻¹) •
      ∑ σ : Equiv.Perm (Fin n),
        (coordPermSub σ⁻¹).toLinearIsometry.toContinuousLinearMap.comp
          (P.comp (coordPerm 𝕜 σ).toLinearIsometry.toContinuousLinearMap) := (rfl)

/-- `symmetrizeProj P` restricts to the identity on `zeroSumInAmbient n Y` whenever `P` does. -/
theorem symmetrizeProj_fix {𝕜 : Type u} {Z : Type v} [RCLike 𝕜] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z}
    {P : PiLp ∞ (fun _ : Fin n ↦ Z) →L[𝕜] zeroSumInAmbient n Y}
    (hP : ∀ y : zeroSumInAmbient n Y, P y = y) (y : zeroSumInAmbient n Y) :
    symmetrizeProj P y = y := by
  rw [symmetrizeProj_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      coordPermSub σ⁻¹ (P (coordPerm 𝕜 σ (y : PiLp ∞ (fun _ : Fin n ↦ Z)))) = y := fun σ ↦ by
    rw [show (coordPerm 𝕜 σ (y : PiLp ∞ (fun _ : Fin n ↦ Z))) = (coordPermSub σ y : _) from rfl,
      hP (coordPermSub σ y)]
    ext i; rw [coordPermSub_apply_coord, coordPermSub_apply_coord, inv_inv]; simp
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜 (Nat.factorial n) y,
    ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)),
    one_smul]

/-- Norm bound `‖symmetrizeProj P‖ ≤ ‖P‖`. -/
theorem norm_symmetrizeProj_le {𝕜 : Type u} {Z : Type v} [RCLike 𝕜] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z}
    (P : PiLp ∞ (fun _ : Fin n ↦ Z) →L[𝕜] zeroSumInAmbient n Y) :
    ‖symmetrizeProj P‖ ≤ ‖P‖ := by
  rw [symmetrizeProj_def]
  have hfact_pos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hsmul : ‖((Nat.factorial n : 𝕜)⁻¹)‖ = (Nat.factorial n : ℝ)⁻¹ := by
    rw [show ((Nat.factorial n : 𝕜)⁻¹) = (((Nat.factorial n : ℝ)⁻¹ : ℝ) : 𝕜) by push_cast; rfl,
      RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hfact_pos.le)]
  rw [norm_smul, hsmul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hfact_pos.le)).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ‖(coordPermSub σ⁻¹).toLinearIsometry.toContinuousLinearMap.comp
          (P.comp (coordPerm 𝕜 σ).toLinearIsometry.toContinuousLinearMap)‖ ≤ ‖P‖ := fun σ ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun z ↦ by
      change ‖coordPermSub σ⁻¹ (P (coordPerm 𝕜 σ z))‖ ≤ ‖P‖ * ‖z‖
      rw [(coordPermSub σ⁻¹).norm_map]
      exact (P.le_opNorm _).trans_eq (by rw [(coordPerm 𝕜 σ).norm_map])
  calc (Nat.factorial n : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
          ‖(coordPermSub σ⁻¹).toLinearIsometry.toContinuousLinearMap.comp
            (P.comp (coordPerm 𝕜 σ).toLinearIsometry.toContinuousLinearMap)‖
      ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), ‖P‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ)
          (inv_nonneg.2 hfact_pos.le)
    _ = ‖P‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hfact_pos.ne', one_mul]

/-- `symmetrizeProj P` commutes with every coordinate permutation `coordPerm 𝕜 τ`. -/
theorem coordPermSub_symmetrizeProj {𝕜 : Type u} {Z : Type v} [RCLike 𝕜] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z}
    (P : PiLp ∞ (fun _ : Fin n ↦ Z) →L[𝕜] zeroSumInAmbient n Y)
    (τ : Equiv.Perm (Fin n)) (z : PiLp ∞ (fun _ : Fin n ↦ Z)) :
    coordPermSub τ (symmetrizeProj P z) = symmetrizeProj P (coordPerm 𝕜 τ z) := by
  rw [symmetrizeProj_def]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ ↦ ?_
  have hcomp : coordPerm 𝕜 σ z = coordPerm 𝕜 (σ * τ⁻¹) (coordPerm 𝕜 τ z) := by
    ext i
    rw [coordPerm_apply_coord, coordPerm_apply_coord, coordPerm_apply_coord, mul_inv_rev, inv_inv,
      Equiv.Perm.mul_apply]; simp
  have hsub : ∀ w : zeroSumInAmbient n Y,
      coordPermSub τ (coordPermSub σ⁻¹ w) = coordPermSub (σ * τ⁻¹)⁻¹ w := fun w ↦ by
    ext i
    rw [coordPermSub_apply_coord, coordPermSub_apply_coord, coordPermSub_apply_coord, inv_inv,
      inv_inv, Equiv.Perm.mul_apply]
  rw [hsub, hcomp]; rfl

/-- Single-coordinate embedding `e_j(z) : Z →L[𝕜] Z_∞^n`. -/
private noncomputable def singleCoordCLM {𝕜 : Type u} {Z : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {n : ℕ} (j : Fin n) :
    Z →L[𝕜] PiLp ∞ (fun _ : Fin n ↦ Z) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp ∞ (Pi.single (M := fun _ : Fin n ↦ Z) j z)
      map_add' := fun x y ↦ by
        ext i; change Pi.single (M := fun _ : Fin n ↦ Z) j (x + y) i = _
        by_cases hi : i = j <;> simp [hi]
      map_smul' := fun c x ↦ by
        ext i; change Pi.single (M := fun _ : Fin n ↦ Z) j (c • x) i = _
        by_cases hi : i = j <;> simp [hi] }
    1
    fun z ↦ by
      rw [one_mul]; have : Nonempty (Fin n) := ⟨j⟩
      change ‖WithLp.toLp ∞ (Pi.single (M := fun _ : Fin n ↦ Z) j z)‖ ≤ ‖z‖
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
      change ‖Pi.single (M := fun _ : Fin n ↦ Z) j z i‖ ≤ ‖z‖
      by_cases hi : i = j <;> simp [hi]

private theorem singleCoordCLM_apply_coord {𝕜 : Type u} {Z : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {n : ℕ} (j : Fin n) (z : Z) (i : Fin n) :
    (singleCoordCLM (𝕜 := 𝕜) j z).ofLp i = if i = j then z else 0 := by
  change Pi.single (M := fun _ : Fin n ↦ Z) j z i = if i = j then z else 0
  simp [Pi.single_apply]

private theorem sum_singleCoordCLM {𝕜 : Type u} {Z : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {n : ℕ} (z : PiLp ∞ (fun _ : Fin n ↦ Z)) :
    z = ∑ j : Fin n, singleCoordCLM (𝕜 := 𝕜) j (z j) := by
  ext i; change z i = (∑ j : Fin n, singleCoordCLM (𝕜 := 𝕜) j (z j)).ofLp i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ j : Fin n, (singleCoordCLM (𝕜 := 𝕜) j (z j)).ofLp i =
      if j = i then z j else 0 := fun j ↦ by
    rw [singleCoordCLM_apply_coord]; by_cases h : i = j <;> simp [h, eq_comm]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp

/-- Coordinate evaluation `w ↦ w_i` on `zeroSumInAmbient n Y` valued in `Y`. -/
private noncomputable def evalInAmbientCLM {𝕜 : Type u} {Z : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z} (i : Fin n) :
    zeroSumInAmbient n Y →L[𝕜] Y :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨w.1 i, w.2.1 i⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun w ↦ by rw [one_mul]; exact PiLp.norm_apply_le w.1 i

private theorem evalInAmbientCLM_apply {𝕜 : Type u} {Z : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {n : ℕ} {Y : Submodule 𝕜 Z} (i : Fin n)
    (w : zeroSumInAmbient n Y) : (evalInAmbientCLM i w : Z) = w.1 i := rfl

/-- Symmetry factorization of `symmetrizeProj`: produces `R : Z →L[𝕜] Y` fixing `Y` with
`‖symmetrizeProj P‖ = μ_n * ‖R‖`. -/
private theorem symmetrizeProj_factor_and_norm {𝕜 : Type u} {Z : Type v} [RCLike 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {n : ℕ} (hn : 2 ≤ n) {Y : Submodule 𝕜 Z}
    (P : PiLp ∞ (fun _ : Fin n ↦ Z) →L[𝕜] zeroSumInAmbient n Y)
    (hP : ∀ y : zeroSumInAmbient n Y, P y = y) :
    ∃ R : Z →L[𝕜] Y, (∀ y : Y, R y = y) ∧ ‖symmetrizeProj P‖ = zeroSumFactor n * ‖R‖ := by
  let Ptilde := symmetrizeProj P
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  let A : Z →L[𝕜] Y := (evalInAmbientCLM i0).comp (Ptilde.comp (singleCoordCLM (𝕜 := 𝕜) i0))
  let B : Z →L[𝕜] Y := (evalInAmbientCLM i1).comp (Ptilde.comp (singleCoordCLM (𝕜 := 𝕜) i0))
  have hPtilde_e0_other : ∀ (z : Z) (j : Fin n), j ≠ i0 →
      evalInAmbientCLM j (Ptilde (singleCoordCLM (𝕜 := 𝕜) i0 z)) = B z := fun z j hj0 ↦ by
    let τ : Equiv.Perm (Fin n) := Equiv.swap i1 j
    have he0 : coordPerm 𝕜 τ (singleCoordCLM (𝕜 := 𝕜) i0 z) = singleCoordCLM (𝕜 := 𝕜) i0 z := by
      ext k; rw [coordPerm_apply_coord, singleCoordCLM_apply_coord, singleCoordCLM_apply_coord]
      have hiff : τ⁻¹ k = i0 ↔ k = i0 := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, Equiv.swap_apply_of_ne_of_ne hi01 hj0.symm]
      simp only [hiff]
    have hcomm := coordPermSub_symmetrizeProj P τ (singleCoordCLM (𝕜 := 𝕜) i0 z)
    rw [he0] at hcomm
    have hk := congrArg (fun w : zeroSumInAmbient n Y ↦ w.1 j) hcomm
    change (Ptilde (singleCoordCLM (𝕜 := 𝕜) i0 z)).1 (τ⁻¹ j) =
      (Ptilde (singleCoordCLM (𝕜 := 𝕜) i0 z)).1 j at hk
    rw [show τ⁻¹ j = i1 by simp [τ, Equiv.swap_inv, Equiv.swap_apply_right]] at hk
    exact Subtype.ext hk.symm
  have hPtilde_ej : ∀ (z : Z) (j i : Fin n),
      (evalInAmbientCLM i (Ptilde (singleCoordCLM (𝕜 := 𝕜) j z)) : Z) =
        if i = j then (A z : Z) else (B z : Z) := fun z j i ↦ by
    let σ : Equiv.Perm (Fin n) := Equiv.swap i0 j
    have hej : coordPerm 𝕜 σ (singleCoordCLM (𝕜 := 𝕜) i0 z) = singleCoordCLM (𝕜 := 𝕜) j z := by
      ext k; rw [coordPerm_apply_coord, singleCoordCLM_apply_coord, singleCoordCLM_apply_coord]
      have hiff : σ⁻¹ k = i0 ↔ k = j := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; simp [σ, Equiv.swap_apply_left]
      simp only [hiff]
    have hcomm := coordPermSub_symmetrizeProj P σ (singleCoordCLM (𝕜 := 𝕜) i0 z)
    rw [hej] at hcomm
    have hk := congrArg (fun w : zeroSumInAmbient n Y ↦ w.1 i) hcomm
    change (Ptilde (singleCoordCLM (𝕜 := 𝕜) i0 z)).1 (σ⁻¹ i) =
      (Ptilde (singleCoordCLM (𝕜 := 𝕜) j z)).1 i at hk
    rw [evalInAmbientCLM_apply, ← hk]
    by_cases hij : i = j
    · subst hij
      rw [show σ⁻¹ i = i0 by simp [σ, Equiv.swap_inv, Equiv.swap_apply_right], ite_eq_left rfl]
      rfl
    · have hσinv : σ⁻¹ i ≠ i0 := fun heq ↦ by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq] at heq
        exact hij (by simpa [σ, Equiv.swap_apply_left] using heq)
      have hb := congrArg Subtype.val (hPtilde_e0_other z (σ⁻¹ i) hσinv)
      simp only [evalInAmbientCLM_apply] at hb; rw [ite_eq_right hij]; exact hb
  have hPtilde_coord : ∀ (z : PiLp ∞ (fun _ : Fin n ↦ Z)) (i : Fin n),
      ((Ptilde z).1 i : Z) = (A (z i) : Z) + (B (∑ j ∈ Finset.univ.erase i, z j) : Z) := by
    intro z i
    have hsum : Ptilde z = ∑ j : Fin n, Ptilde (singleCoordCLM (𝕜 := 𝕜) j (z j)) := by
      conv_lhs => rw [sum_singleCoordCLM (𝕜 := 𝕜) z]
      exact map_sum Ptilde _ Finset.univ
    have hval : ((Ptilde z).1 i : Z) =
        ∑ j : Fin n, (evalInAmbientCLM i (Ptilde (singleCoordCLM (𝕜 := 𝕜) j (z j))) : Z) := by
      rw [hsum]; simp [evalInAmbientCLM_apply]
    have hterm : ∀ j : Fin n,
        (evalInAmbientCLM i (Ptilde (singleCoordCLM (𝕜 := 𝕜) j (z j))) : Z) =
          if j = i then (A (z j) : Z) else (B (z j) : Z) := fun j ↦ by
      rw [hPtilde_ej (z j) j i]; by_cases h : i = j <;> simp [h, eq_comm]
    have hconst :
        ∑ j ∈ Finset.univ.erase i, (if j = i then (A (z j) : Z) else (B (z j) : Z)) =
          ∑ j ∈ Finset.univ.erase i, (B (z j) : Z) :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.1 hj).1
    rw [hval, Finset.sum_congr rfl fun j _ ↦ hterm j,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, hconst,
      ← Y.coe_sum, ← map_sum B]
  have hAB_sum : ∀ z : Z, (A z : Z) + ((n : 𝕜) - 1) • (B z : Z) = 0 := fun z ↦ by
    have hsum0 := (Ptilde (singleCoordCLM (𝕜 := 𝕜) i0 z)).2.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum0
    have ha0 : (Ptilde (singleCoordCLM (𝕜 := 𝕜) i0 z)).1 i0 = (A z : Z) := by
      have h := hPtilde_ej z i0 i0; rwa [evalInAmbientCLM_apply, ite_eq_left rfl] at h
    have hterm : ∀ i ∈ Finset.univ.erase i0,
        (Ptilde (singleCoordCLM (𝕜 := 𝕜) i0 z)).1 i = (B z : Z) := fun i hi ↦
      congrArg Subtype.val (hPtilde_e0_other z i (Finset.mem_erase.1 hi).1)
    rwa [ha0, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul 𝕜 (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hsum0
  let R : Z →L[𝕜] Y := A - B
  have hR_fix : ∀ y : Y, R y = y := fun y ↦ by
    let w0 : PiLp ∞ (fun _ : Fin n ↦ Z) :=
      singleCoordCLM (𝕜 := 𝕜) i0 (y : Z) - singleCoordCLM (𝕜 := 𝕜) i1 (y : Z)
    have hw0_mem : w0 ∈ zeroSumInAmbient n Y := by
      rw [mem_zeroSumInAmbient_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · change (singleCoordCLM (𝕜 := 𝕜) i0 (y : Z)).ofLp i -
            (singleCoordCLM (𝕜 := 𝕜) i1 (y : Z)).ofLp i ∈ Y
        rw [singleCoordCLM_apply_coord, singleCoordCLM_apply_coord]
        split_ifs <;> simp [Y.zero_mem, Y.neg_mem, y.2]
      · change ∑ i : Fin n, ((singleCoordCLM (𝕜 := 𝕜) i0 (y : Z)).ofLp i -
            (singleCoordCLM (𝕜 := 𝕜) i1 (y : Z)).ofLp i) = 0
        rw [Finset.sum_sub_distrib]; simp [singleCoordCLM_apply_coord]
    have hcoord0 := congrArg (fun w : zeroSumInAmbient n Y ↦ w.1 i0)
      (symmetrizeProj_fix hP ⟨w0, hw0_mem⟩)
    have hPw0 : (Ptilde w0).1 i0 = (A (y : Z) : Z) - (B (y : Z) : Z) := by
      rw [map_sub]
      change (Ptilde (singleCoordCLM (𝕜 := 𝕜) i0 (y : Z))).1 i0 -
          (Ptilde (singleCoordCLM (𝕜 := 𝕜) i1 (y : Z))).1 i0 = _
      have ha : (Ptilde (singleCoordCLM (𝕜 := 𝕜) i0 (y : Z))).1 i0 = (A (y : Z) : Z) := by
        have h := hPtilde_ej (y : Z) i0 i0; rwa [evalInAmbientCLM_apply, ite_eq_left rfl] at h
      have hb : (Ptilde (singleCoordCLM (𝕜 := 𝕜) i1 (y : Z))).1 i0 = (B (y : Z) : Z) := by
        have h := hPtilde_ej (y : Z) i1 i0; rwa [evalInAmbientCLM_apply, ite_eq_right hi01] at h
      rw [ha, hb]
    have hw0_coord : w0 i0 = (y : Z) := by
      change (singleCoordCLM (𝕜 := 𝕜) i0 (y : Z)).ofLp i0 -
          (singleCoordCLM (𝕜 := 𝕜) i1 (y : Z)).ofLp i0 = y
      rw [singleCoordCLM_apply_coord, singleCoordCLM_apply_coord, ite_eq_left rfl,
        ite_eq_right hi01, sub_zero]
    rw [hPw0, hw0_coord] at hcoord0; exact Subtype.ext hcoord0
  have hn_ne : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB_eq : ∀ z : Z, (B z : Z) = (-((n : 𝕜)⁻¹)) • (R z : Z) := fun z ↦ by
    have h1 := hAB_sum z
    rw [show (A z : Z) = (R z : Z) + (B z : Z) by
      change (A z : Z) = ((A z : Z) - (B z : Z)) + (B z : Z); abel] at h1
    have h3 : (n : 𝕜) • (B z : Z) = -(R z : Z) := by
      rw [show (n : 𝕜) • (B z : Z) = (B z : Z) + ((n : 𝕜) - 1) • (B z : Z) by
        rw [sub_smul, one_smul]; abel]
      exact eq_neg_of_add_eq_zero_left (by
        calc (B z : Z) + ((n : 𝕜) - 1) • (B z : Z) + (R z : Z)
            = (R z : Z) + (B z : Z) + ((n : 𝕜) - 1) • (B z : Z) := by abel
          _ = 0 := h1)
    calc (B z : Z) = (((n : 𝕜)⁻¹) * (n : 𝕜)) • (B z : Z) := by rw [inv_mul_cancel₀ hn_ne, one_smul]
      _ = ((n : 𝕜)⁻¹) • ((n : 𝕜) • (B z : Z)) := smul_assoc ((n : 𝕜)⁻¹) (n : 𝕜) (B z : Z)
      _ = (-((n : 𝕜)⁻¹)) • (R z : Z) := by rw [h3, smul_neg, neg_smul]
  have hA_eq : ∀ z : Z, (A z : Z) = (((n : 𝕜) - 1) / (n : 𝕜)) • (R z : Z) := fun z ↦ by
    rw [show (A z : Z) = (R z : Z) + (B z : Z) by
      change (A z : Z) = ((A z : Z) - (B z : Z)) + (B z : Z); abel, hB_eq z]
    calc (R z : Z) + (-((n : 𝕜)⁻¹)) • (R z : Z)
        = (1 + -((n : 𝕜)⁻¹)) • (R z : Z) := by rw [add_smul, one_smul]
      _ = (((n : 𝕜) - 1) / (n : 𝕜)) • (R z : Z) := by congr 1; field_simp [hn_ne]; ring
  have hPtilde_eq : ∀ (z : PiLp ∞ (fun _ : Fin n ↦ Z)) (i : Fin n),
      ((Ptilde z).1 i : Z) = (R (z i - ((n : 𝕜)⁻¹) • ∑ j : Fin n, z j) : Z) := fun z i ↦ by
    rw [hPtilde_coord z i, hA_eq (z i), hB_eq (∑ j ∈ Finset.univ.erase i, z j)]
    have hsub : z i - ((n : 𝕜)⁻¹) • ∑ j : Fin n, z j =
        (((n : 𝕜) - 1) / (n : 𝕜)) • z i + (-((n : 𝕜)⁻¹)) • ∑ j ∈ Finset.univ.erase i, z j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), smul_add, neg_smul, sub_div,
        div_self hn_ne, one_div, sub_smul, one_smul]; abel
    rw [hsub, map_add, map_smul, map_smul, Y.coe_add, Y.coe_smul, Y.coe_smul]
  have hnorm_le : ‖Ptilde‖ ≤ zeroSumFactor n * ‖R‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (zeroSumFactor_pos hn).le (norm_nonneg R)) fun z ↦ ?_
    have : Nonempty (Fin n) := ⟨i0⟩
    change ‖(Ptilde z).1‖ ≤ zeroSumFactor n * ‖R‖ * ‖z‖
    rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
    change ‖((Ptilde z).1 i : Z)‖ ≤ zeroSumFactor n * ‖R‖ * ‖z‖; rw [hPtilde_eq z i]
    have hSn : ‖(centeringProj 𝕜 hn Z z).1 i‖ ≤ zeroSumFactor n * ‖z‖ :=
      (PiLp.norm_apply_le (centeringProj 𝕜 hn Z z).1 i).trans (norm_centeringProjAux_le 𝕜 hn Z z)
    rw [centeringProj_apply_coord] at hSn
    calc ‖(R (z i - ((n : 𝕜)⁻¹) • ∑ j : Fin n, z j) : Z)‖
        ≤ ‖R‖ * ‖z i - ((n : 𝕜)⁻¹) • ∑ j : Fin n, z j‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (zeroSumFactor n * ‖z‖) := mul_le_mul_of_nonneg_left hSn (norm_nonneg R)
      _ = zeroSumFactor n * ‖R‖ * ‖z‖ := by ring
  have hnorm_ge : zeroSumFactor n * ‖R‖ ≤ ‖Ptilde‖ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hμ_pos : 0 < zeroSumFactor n := zeroSumFactor_pos hn
    by_cases hlt0 : ‖R‖ - ε / zeroSumFactor n < 0
    · have hmul : zeroSumFactor n * ‖R‖ < ε := by
        have := mul_lt_mul_of_pos_left hlt0 hμ_pos
        rw [mul_sub, mul_zero, mul_div_cancel₀ _ hμ_pos.ne'] at this; linarith
      exact hmul.trans_le (le_add_of_nonneg_left (norm_nonneg Ptilde))
    · push Not at hlt0
      have hlt : ‖R‖ - ε / zeroSumFactor n < ‖R‖ := sub_lt_self _ (div_pos hε hμ_pos)
      have hex : ∃ u0 : Z, (‖R‖ - ε / zeroSumFactor n) * ‖u0‖ < ‖R u0‖ := by
        by_contra! hle; exact not_le_of_gt hlt (ContinuousLinearMap.opNorm_le_bound R hlt0 hle)
      obtain ⟨u0, hu0⟩ := hex
      have hu0_pos : 0 < ‖u0‖ := norm_pos_iff.2 (by rintro rfl; simp at hu0)
      let u : Z := ((‖u0‖⁻¹ : ℝ) : 𝕜) • u0
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hu0_pos),
          inv_mul_cancel₀ hu0_pos.ne']
      have hRu : ‖R‖ - ε / zeroSumFactor n < ‖R u‖ := by
        have hRu_eq : ‖R u‖ = ‖u0‖⁻¹ * ‖R u0‖ := by
          dsimp [u]; rw [map_smul, Submodule.norm_coe, norm_smul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.2 hu0_pos), Submodule.norm_coe]
        rw [hRu_eq, lt_inv_mul_iff₀ hu0_pos]; simpa [mul_comm] using hu0
      let x : PiLp ∞ (fun _ : Fin n ↦ Z) :=
        WithLp.toLp ∞ fun i : Fin n ↦ if i.1 = 0 then u else -u
      obtain ⟨hx_norm, hSx0⟩ := extremalVec_centering_props (𝕜 := 𝕜) hn u
      change ‖x‖ = ‖u‖ at hx_norm; rw [hu_norm] at hx_norm
      have hPx0 : ‖(Ptilde x).1 i0‖ = zeroSumFactor n * ‖R u‖ := by
        rw [← Submodule.norm_coe, hPtilde_eq x i0, hSx0, map_smul, Y.coe_smul, norm_smul,
          RCLike.norm_ofReal, abs_of_pos hμ_pos, Submodule.norm_coe]
      have hPtilde_ge : zeroSumFactor n * ‖R u‖ ≤ ‖Ptilde‖ :=
        (hPx0 ▸ PiLp.norm_apply_le (Ptilde x).1 i0).trans
          (by simpa [hx_norm] using Ptilde.le_opNorm x)
      calc zeroSumFactor n * ‖R‖
          = zeroSumFactor n * (‖R‖ - ε / zeroSumFactor n) + ε := by
            field_simp [hμ_pos.ne']; ring
        _ < zeroSumFactor n * ‖R u‖ + ε := by gcongr
        _ ≤ ‖Ptilde‖ + ε := add_le_add_left hPtilde_ge ε
  exact ⟨R, hR_fix, le_antisymm hnorm_le hnorm_ge⟩

/-- For any `𝕜`-submodule `Y ⊆ Z` (`[RCLike 𝕜]`, normed `Z`) with `Y.relativeProjectionConstant ≠ ⊤`
whose infimum is not attained, and any `n ≥ 2`, the zero-sum subspace `Σ_n(Y) ⊆ Z_∞^n` satisfies
`λ(Σ_n(Y), Z_∞^n) = μ_n * λ(Y, Z)` and its infimum is also not attained. -/
theorem relativeProjectionConstant_zeroSum_and_not_attained {𝕜 : Type u} {Z : Type v} [RCLike 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {n : ℕ} (hn : 2 ≤ n) {Y : Submodule 𝕜 Z}
    (hfin : Y.relativeProjectionConstant ≠ ⊤) (hnot : ¬ Y.IsRelativeProjConstAttained) :
    (zeroSumInAmbient n Y).relativeProjectionConstant =
        ENNReal.ofReal (zeroSumFactor n) * Y.relativeProjectionConstant ∧
      ¬ (zeroSumInAmbient n Y).IsRelativeProjConstAttained := by
  have : Nontrivial Y := Submodule.nontrivial_of_not_isRelativeProjConstAttained hnot
  set a : ℝ := Y.relativeProjectionConstant.toReal
  have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
  have hY_eq : Y.relativeProjectionConstant = ENNReal.ofReal a := (ENNReal.ofReal_toReal hfin).symm
  have hμ_pos : 0 < zeroSumFactor n := zeroSumFactor_pos hn
  have hupper : (zeroSumInAmbient n Y).relativeProjectionConstant ≤
      ENNReal.ofReal (zeroSumFactor n) * Y.relativeProjectionConstant := by
    rw [hY_eq, ← ENNReal.ofReal_mul hμ_pos.le]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_pos : (0 : ℝ) < δ := hδ
    have hε_pos : 0 < (δ : ℝ) / zeroSumFactor n := div_pos hδ_pos hμ_pos
    have hlt : Y.relativeProjectionConstant < ENNReal.ofReal (a + (δ : ℝ) / zeroSumFactor n) := by
      rw [hY_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ha_nonneg hε_pos)).2
        (lt_add_of_pos_right a hε_pos)
    obtain ⟨Q, hQ, hQ_lt⟩ := Y.relativeProjectionConstant_lt_iff.1 hlt
    have hQ_le : ‖Q‖ ≤ a + (δ : ℝ) / zeroSumFactor n := by
      rw [← ofReal_norm] at hQ_lt
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ha_nonneg hε_pos)).1 hQ_lt |>.le
    let P : PiLp ∞ (fun _ : Fin n ↦ Z) →L[𝕜] zeroSumInAmbient n Y :=
      (zeroSumInAmbientEquiv n Y).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((centeringProj 𝕜 hn Y).comp (coordMap n Q))
    have hP : ∀ w : zeroSumInAmbient n Y, P w = w := fun w ↦ by
      have hQw : coordMap n Q w.1 = (zeroSumInAmbientEquiv n Y w).1 := by
        ext i; rw [coordMap_apply_coord, zeroSumInAmbientEquiv_apply_coord]
        exact congrArg Subtype.val (hQ ⟨w.1 i, w.2.1 i⟩)
      change (zeroSumInAmbientEquiv n Y).symm (centeringProj 𝕜 hn Y (coordMap n Q w.1)) = w
      rw [hQw, centeringProj_fix, (zeroSumInAmbientEquiv n Y).symm_apply_apply]
    refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
    have hcomp1 : ‖P‖ ≤ ‖(centeringProj 𝕜 hn Y).comp (coordMap n Q)‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by
        change ‖(zeroSumInAmbientEquiv n Y).symm (centeringProj 𝕜 hn Y (coordMap n Q z))‖ ≤ _
        rw [(zeroSumInAmbientEquiv n Y).symm.norm_map]
        exact ((centeringProj 𝕜 hn Y).comp (coordMap n Q)).le_opNorm z
    have hP_norm : ‖P‖ ≤ zeroSumFactor n * a + δ := by
      have h1 : ‖P‖ ≤ zeroSumFactor n * (a + (δ : ℝ) / zeroSumFactor n) :=
        calc ‖P‖ ≤ ‖(centeringProj 𝕜 hn Y).comp (coordMap n Q)‖ := hcomp1
          _ ≤ ‖centeringProj 𝕜 hn Y‖ * ‖coordMap n Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ zeroSumFactor n * ‖Q‖ := by
              gcongr; exacts [norm_centeringProj_le 𝕜 hn Y, norm_coordMap_le n Q]
          _ ≤ zeroSumFactor n * (a + (δ : ℝ) / zeroSumFactor n) :=
              mul_le_mul_of_nonneg_left hQ_le hμ_pos.le
      refine h1.trans_eq ?_; field_simp [hμ_pos.ne']
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal (p := δ),
      ← ENNReal.ofReal_add (mul_nonneg hμ_pos.le ha_nonneg) hδ_pos.le]
    exact ENNReal.ofReal_le_ofReal hP_norm
  have hstrict : ∀ P : PiLp ∞ (fun _ : Fin n ↦ Z) →L[𝕜] zeroSumInAmbient n Y,
      (∀ w : zeroSumInAmbient n Y, P w = w) →
      ENNReal.ofReal (zeroSumFactor n) * Y.relativeProjectionConstant < ‖P‖ₑ := fun P hP ↦ by
    obtain ⟨R, hR_fix, hnorm_eq⟩ := symmetrizeProj_factor_and_norm hn P hP
    have ha_lt_R := Submodule.toReal_relativeProjectionConstant_lt_norm_of_not_attained
      hfin hnot R hR_fix
    have hmul : zeroSumFactor n * a < ‖symmetrizeProj P‖ := by
      rw [hnorm_eq]; exact mul_lt_mul_of_pos_left ha_lt_R hμ_pos
    have hP_lt : zeroSumFactor n * a < ‖P‖ := hmul.trans_le (norm_symmetrizeProj_le P)
    rw [hY_eq, ← ENNReal.ofReal_mul hμ_pos.le, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (mul_nonneg hμ_pos.le ha_nonneg) hP_lt)).2
      hP_lt
  have heq : (zeroSumInAmbient n Y).relativeProjectionConstant =
      ENNReal.ofReal (zeroSumFactor n) * Y.relativeProjectionConstant := by
    refine le_antisymm hupper ?_
    rw [Submodule.le_relativeProjectionConstant_iff]; exact fun P hP ↦ (hstrict P hP).le
  refine ⟨heq, fun hatt ↦ ?_⟩
  rw [Submodule.isRelativeProjConstAttained_iff] at hatt
  obtain ⟨P, hP, hPnorm⟩ := hatt
  have hlt := hstrict P hP
  rw [← heq, hPnorm] at hlt
  exact lt_irrefl _ hlt

/-- For any `𝕜`-submodule `Y ⊆ Z` (`[RCLike 𝕜]`, normed `Z`) with relative projection constant
`ENNReal.ofReal a` (`0 ≤ a`) that is not attained, and any `n ≥ 2`, the zero-sum subspace
`Σ_n(Y) ⊆ Z_∞^n` has relative projection constant `ENNReal.ofReal (μ_n * a)` and its infimum is
also not attained. -/
theorem relativeProjectionConstant_zeroSum_ofReal_and_not_attained {𝕜 : Type u} {Z : Type v}
    [RCLike 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {n : ℕ} (hn : 2 ≤ n)
    {Y : Submodule 𝕜 Z} {a : ℝ} (ha : 0 ≤ a)
    (hconst : Y.relativeProjectionConstant = ENNReal.ofReal a)
    (hnot : ¬ Y.IsRelativeProjConstAttained) :
    (zeroSumInAmbient n Y).relativeProjectionConstant =
        ENNReal.ofReal (zeroSumFactor n * a) ∧
      ¬ (zeroSumInAmbient n Y).IsRelativeProjConstAttained := by
  have hfin : Y.relativeProjectionConstant ≠ ⊤ := by simp [hconst]
  have hres := relativeProjectionConstant_zeroSum_and_not_attained hn hfin hnot
  have hconst_real : Y.relativeProjectionConstant.toReal = a := by
    rw [hconst, ENNReal.toReal_ofReal ha]
  rw [hconst, ← ENNReal.ofReal_mul (zeroSumFactor_pos hn).le] at hres
  simpa [hconst_real] using hres

end Symmetrisation

end Papers.arxiv_2603_09710
