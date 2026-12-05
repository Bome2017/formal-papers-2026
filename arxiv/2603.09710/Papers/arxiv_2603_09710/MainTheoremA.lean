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

public import PaperLib.Analysis.BanachLocalTheory.Injective.NonAttainedHyperplane
public import Papers.arxiv_2603_09710.ZeroSum

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-!
# Proof of Theorem A: $(\lambda^+)$-Injective Banach Spaces Not $\lambda$-Injective

This module formalizes Section 4 (`sec:main_proof`) and Introduction Theorem A of Tomasz Kania and
Grzegorz Lewicki, *($\lambda^+$)-injective Banach spaces* (`arXiv:2603.09710`), completing
Pełczyński's theorem across the entire parameter range $\lambda > 1$ over both $\mathbb{R}$ and
$\mathbb{C}$.

Combining the companion-paper hyperplane theorem on $(1, 2]$ (`kania_lewicki_interval`) with
iterated applications of the zero-sum construction $\Sigma_N$ on finite $\ell_\infty$-towers
`iteratedAmbient 𝕜 N k`, we produce for every $\lambda > 2$ integers $m \ge 1$ and $N \ge 3$ with
$\lambda / 2 < \mu_N^m < \lambda$, scale a hyperplane $Y_0 \subseteq \ell_\infty(\mathbb{N},
\mathbb{K})$ of unattained relative projection constant $\alpha = \lambda / \mu_N^m \in (1, 2]$ up
to $\mu_N^m \alpha = \lambda$ inside $Z_m$, transport $Z_m \simeq_{\mathrm{iso}}
\ell_\infty(\mathbb{N}, \mathbb{K})$ explicitly via modulo-$M$ residue classes (`rem:ambient_linf`),
and conclude Theorem A for every $\lambda > 1$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_09710.kania_lewicki_interval`: Theorem 4.1 (`thm:KL`), existence of a closed
  subspace $Y_0 \subseteq \ell_\infty(\mathbb{N}, \mathbb{K})$ with unattained relative projection
  constant $\alpha \in (1, 2]$.
- `Papers.arxiv_2603_09710.iteratedAmbient`, `Papers.arxiv_2603_09710.iteratedZeroSum`,
  `Papers.arxiv_2603_09710.isBanachInjective_one_iteratedAmbient`,
  `Papers.arxiv_2603_09710.isClosed_iteratedZeroSum`,
  `Papers.arxiv_2603_09710.relativeProjectionConstant_iteratedZeroSum`: the recursive tower
  $Z_k = (Z_{k-1})_\infty^N$ and $Y_k = \Sigma_N(Y_{k-1}) \subseteq Z_k$, its $1$-injectivity,
  closedness, and inductive formula $\lambda(Y_k, Z_k) = \mu_N^k \alpha$ with non-attainment.
- `Papers.arxiv_2603_09710.finProdNatEquivNat`,
  `Papers.arxiv_2603_09710.piLpFinLpInftyEquiv`,
  `Papers.arxiv_2603_09710.iteratedAmbientEquivLpInfty`,
  `Papers.arxiv_2603_09710.iteratedAmbientEquivPiLpPow`,
  `Papers.arxiv_2603_09710.iteratedZeroSumInLpInfty`,
  `Papers.arxiv_2603_09710.iteratedZeroSumInLpInfty_props`: Remark 4.3 (`rem:ambient_linf`),
  surjective linear isometries $(\ell_\infty)_\infty^M \simeq_{\mathrm{iso}} \ell_\infty$,
  $Z_m \simeq_{\mathrm{iso}} (\ell_\infty)_\infty^{N^m}$, and $Z_m \simeq_{\mathrm{iso}}
  \ell_\infty$ realizing $Y_m$ as a closed subspace of $\ell_\infty$.
- `Papers.arxiv_2603_09710.exists_exponent_and_size_for_gt_two`: parameter selection producing
  $m \ge 1$ and $N \ge 3$ with $\lambda / 2 < \mu_N^m < \lambda$ for any $\lambda > 2$.
- `Papers.arxiv_2603_09710.exists_closed_submodule_lp_infty_gt_two`,
  `Papers.arxiv_2603_09710.theorem_main_real`: Theorem 4.2 (`thm:main_real`) for $\lambda > 2$,
  both as a closed subspace of $\ell_\infty(\mathbb{N}, \mathbb{K})$ and as an abstract Banach
  space.
- `Papers.arxiv_2603_09710.exists_closed_submodule_lp_infty_gt_one`,
  `Papers.arxiv_2603_09710.theorem_A`: Introduction Theorem A and Remark 4.4 (`rem:thm_A_summary`)
  for all $\lambda > 1$, together with concrete instantiations over $\mathbb{R}$ and $\mathbb{C}$ at
  $\lambda \in \{3/2, 2, 5\}$.

## Source correspondence

Corresponds to `main.tex` (Introduction lines 155–166 and Section 4
`sec:main_proof`, lines 439–513):
- `thm:KL` (lines 445–450): `kania_lewicki_interval`.
- `thm:main_real` (lines 452–488): `iteratedAmbient`, `iteratedZeroSum`,
  `isBanachInjective_one_iteratedAmbient`, `isClosed_iteratedZeroSum`,
  `relativeProjectionConstant_iteratedZeroSum`, `tendsto_zeroSumFactor_atTop`,
  `exists_exponent_and_size_for_gt_two`, `exists_closed_submodule_lp_infty_gt_two`,
  `theorem_main_real`.
- `rem:ambient_linf` (lines 490–502): `finProdNatEquivNat`, `piLpFinLpInftyEquiv`,
  `iteratedAmbientEquivLpInfty`, `iteratedAmbientEquivPiLpPow`, `iteratedZeroSumInLpInfty`,
  `iteratedZeroSumInLpInfty_props`.
- Introduction Theorem A & `rem:thm_A_summary` (lines 158–161, 504–513):
  `exists_closed_submodule_lp_infty_gt_one`, `theorem_A`, and concrete witnesses.

## Formalization Notes

None. (At `main.tex:465`, the proof remark `2^m ≥ λ > λ / 2` is a minor slip for `2^m > λ / 2`,
which follows immediately from `λ < 2^{m+1}` on `main.tex:459`; Theorem 4.2 holds unchanged.)
-/

public section

open scoped ENNReal BigOperators
open Filter Topology

universe u

namespace Papers.arxiv_2603_09710

section KaniaLewickiInput

/-- For every scalar field `𝕜` (`[RCLike 𝕜]`) and every `α ∈ (1, 2]`, there exists a closed
subspace `Y₀ ⊆ ℓ_∞(ℕ, 𝕜)` whose relative projection constant equals `ENNReal.ofReal α` and is not
attained by any continuous linear projection from `ℓ_∞(ℕ, 𝕜)` onto `Y₀`. -/
theorem kania_lewicki_interval (𝕜 : Type u) [RCLike 𝕜] {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      IsClosed (Y₀ : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) ∧
      Y₀.relativeProjectionConstant = ENNReal.ofReal α ∧
      ¬ Y₀.IsRelativeProjConstAttained :=
  NormedSpace.exists_closed_hyperplane_lp_infty_relativeProjectionConstant_not_attained 𝕜 hα1 hα2

end KaniaLewickiInput

section IteratedTower

/-- Recursive ambient Banach-space tower `Z_k`, with `Z_0 = ℓ_∞(ℕ, 𝕜)` and
`Z_{k+1} = (Z_k)_∞^N = PiLp ∞ (fun _ : Fin N ↦ Z_k)`. -/
@[expose]
def iteratedAmbient (𝕜 : Type u) [RCLike 𝕜] (N : ℕ) : ℕ → Type u
  | 0 => lp (fun _ : ℕ ↦ 𝕜) ∞
  | k + 1 => PiLp ∞ (fun _ : Fin N ↦ iteratedAmbient 𝕜 N k)

/-- Base-step unfolding `iteratedAmbient 𝕜 N 0 = lp (fun _ : ℕ ↦ 𝕜) ∞`. -/
theorem iteratedAmbient_zero (𝕜 : Type u) [RCLike 𝕜] (N : ℕ) :
    iteratedAmbient 𝕜 N 0 = lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  (rfl)

/-- Recursive-step unfolding `iteratedAmbient 𝕜 N (k + 1) = PiLp ∞ (fun _ : Fin N ↦ ...)`. -/
theorem iteratedAmbient_succ (𝕜 : Type u) [RCLike 𝕜] (N k : ℕ) :
    iteratedAmbient 𝕜 N (k + 1) = PiLp ∞ (fun _ : Fin N ↦ iteratedAmbient 𝕜 N k) :=
  (rfl)

/-- Canonical `NormedAddCommGroup` structure on `iteratedAmbient 𝕜 N k`. -/
@[expose, instance_reducible]
noncomputable def instNormedAddCommGroupIteratedAmbient (𝕜 : Type u) [RCLike 𝕜] (N k : ℕ) :
    NormedAddCommGroup (iteratedAmbient 𝕜 N k) :=
  Nat.recOn k
    (inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℕ ↦ 𝕜) ∞)))
    fun j ih ↦
      let _ : NormedAddCommGroup (iteratedAmbient 𝕜 N j) := ih
      inferInstanceAs (NormedAddCommGroup (PiLp ∞ (fun _ : Fin N ↦ iteratedAmbient 𝕜 N j)))

attribute [instance] instNormedAddCommGroupIteratedAmbient

/-- Canonical `NormedSpace 𝕜` structure on `iteratedAmbient 𝕜 N k`. -/
@[expose, instance_reducible]
noncomputable def instNormedSpaceIteratedAmbient (𝕜 : Type u) [RCLike 𝕜] (N k : ℕ) :
    NormedSpace 𝕜 (iteratedAmbient 𝕜 N k) :=
  Nat.recOn k
    (inferInstanceAs (NormedSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)))
    fun j ih ↦
      let _ : NormedSpace 𝕜 (iteratedAmbient 𝕜 N j) := ih
      inferInstanceAs (NormedSpace 𝕜 (PiLp ∞ (fun _ : Fin N ↦ iteratedAmbient 𝕜 N j)))

attribute [instance] instNormedSpaceIteratedAmbient

/-- Completeness of each ambient stage `iteratedAmbient 𝕜 N k`. -/
instance instCompleteSpaceIteratedAmbient (𝕜 : Type u) [RCLike 𝕜] (N k : ℕ) :
    CompleteSpace (iteratedAmbient 𝕜 N k) :=
  Nat.recOn k
    (inferInstanceAs (CompleteSpace (lp (fun _ : ℕ ↦ 𝕜) ∞)))
    fun j ih ↦
      let _ : CompleteSpace (iteratedAmbient 𝕜 N j) := ih
      inferInstanceAs (CompleteSpace (PiLp ∞ (fun _ : Fin N ↦ iteratedAmbient 𝕜 N j)))

/-- Recursive zero-sum subspace tower `Y_k ⊆ Z_k`, with `Y_0 = Y₀` and
`Y_{k+1} = Σ_N(Y_k) ⊆ Z_{k+1}`. -/
@[expose]
noncomputable def iteratedZeroSum {𝕜 : Type u} [RCLike 𝕜]
    (Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) (N : ℕ) :
    ∀ k : ℕ, Submodule 𝕜 (iteratedAmbient 𝕜 N k)
  | 0 => Y₀
  | k + 1 => zeroSumInAmbient N (iteratedZeroSum Y₀ N k)

/-- Base-step formula for `iteratedZeroSum`. -/
@[simp, grind =]
theorem iteratedZeroSum_zero {𝕜 : Type u} [RCLike 𝕜] (Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
    (N : ℕ) : iteratedZeroSum Y₀ N 0 = Y₀ :=
  (rfl)

/-- Recursive-step formula for `iteratedZeroSum`. -/
theorem iteratedZeroSum_succ {𝕜 : Type u} [RCLike 𝕜] (Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
    (N k : ℕ) :
    iteratedZeroSum Y₀ N (k + 1) = zeroSumInAmbient N (iteratedZeroSum Y₀ N k) :=
  (rfl)

/-- Every stage `iteratedAmbient 𝕜 N k` of the recursive ambient tower is `1`-injective. -/
theorem isBanachInjective_one_iteratedAmbient (𝕜 : Type u) [RCLike 𝕜] (N k : ℕ) :
    NormedSpace.IsBanachInjective 𝕜 1 (iteratedAmbient 𝕜 N k) := by
  induction k with
  | zero => exact NormedSpace.isBanachInjective_lp_infty (𝕜 := 𝕜) ℕ
  | succ k ih =>
    exact (isBanachInjective_one_piLp_infty_fin (fun _ : Fin N ↦ iteratedAmbient 𝕜 N k)
      fun _ ↦ ih).2

/-- Closedness of `Y₀ ⊆ ℓ_∞(ℕ, 𝕜)` propagates to `iteratedZeroSum Y₀ N k ⊆ Z_k` for every `k`. -/
theorem isClosed_iteratedZeroSum {𝕜 : Type u} [RCLike 𝕜]
    {Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hY₀ : IsClosed (Y₀ : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)))
    (N k : ℕ) :
    IsClosed (iteratedZeroSum Y₀ N k : Set (iteratedAmbient 𝕜 N k)) := by
  induction k with
  | zero => exact hY₀
  | succ k ih => exact isClosed_zeroSumInAmbient ih

/-- Inductive scaling of the relative projection constant and preservation of non-attainment along
the zero-sum tower: `λ(Y_k, Z_k) = μ_N^k · α` and non-attainment holds at every stage `k`. -/
theorem relativeProjectionConstant_iteratedZeroSum {𝕜 : Type u} [RCLike 𝕜]
    {Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} {α : ℝ} (hα : 0 ≤ α)
    (hconst : Y₀.relativeProjectionConstant = ENNReal.ofReal α)
    (hnot : ¬ Y₀.IsRelativeProjConstAttained) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    (iteratedZeroSum Y₀ N k).relativeProjectionConstant =
        ENNReal.ofReal (zeroSumFactor N ^ k * α) ∧
      ¬ (iteratedZeroSum Y₀ N k).IsRelativeProjConstAttained := by
  induction k with
  | zero =>
    simpa using ⟨hconst, hnot⟩
  | succ k ih =>
    have hk_nonneg : 0 ≤ zeroSumFactor N ^ k * α :=
      mul_nonneg (pow_nonneg (zeroSumFactor_pos hN).le k) hα
    obtain ⟨hconst_k, hnot_k⟩ := ih
    obtain ⟨hconst_succ, hnot_succ⟩ :=
      relativeProjectionConstant_zeroSum_ofReal_and_not_attained hN hk_nonneg hconst_k hnot_k
    refine ⟨?_, hnot_succ⟩
    change (zeroSumInAmbient N (iteratedZeroSum Y₀ N k)).relativeProjectionConstant = _
    rw [hconst_succ, pow_succ', mul_assoc]

end IteratedTower

section AmbientIsometry

/-- Partition bijection `Fin M × ℕ ≃ ℕ` (`M > 0`) sending `(j, k) ↦ M * k + j`, realizing the
partition of `ℕ` into `M` residue classes. -/
def finProdNatEquivNat {M : ℕ} (hM : 0 < M) : Fin M × ℕ ≃ ℕ where
  toFun p := M * p.2 + p.1.1
  invFun n := (⟨n % M, Nat.mod_lt n hM⟩, n / M)
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, k⟩
    ext
    · dsimp
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]
    · dsimp
      rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hj, add_zero]
  right_inv n := by
    dsimp
    exact Nat.div_add_mod n M

/-- Forward formula for `finProdNatEquivNat`. -/
@[simp, grind =]
theorem finProdNatEquivNat_apply {M : ℕ} (hM : 0 < M) (j : Fin M) (k : ℕ) :
    finProdNatEquivNat hM (j, k) = M * k + j.1 :=
  (rfl)

/-- Inverse formula for `finProdNatEquivNat`. -/
@[simp, grind =]
theorem finProdNatEquivNat_symm_apply {M : ℕ} (hM : 0 < M) (n : ℕ) :
    (finProdNatEquivNat hM).symm n = (⟨n % M, Nat.mod_lt n hM⟩, n / M) :=
  (rfl)

/-- Surjective linear isometric equivalence `(ℓ_∞(ℕ, 𝕜))_∞^M ≃ₗᵢ[𝕜] ℓ_∞(ℕ, 𝕜)` (`M > 0`),
defined by `J(x^{(1)}, ..., x^{(M)})(M * k + j) = x^{(j)}_k`. -/
noncomputable def piLpFinLpInftyEquiv (𝕜 : Type u) [RCLike 𝕜] {M : ℕ} (hM : 0 < M) :
    PiLp ∞ (fun _ : Fin M ↦ lp (fun _ : ℕ ↦ 𝕜) ∞) ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ where
  toFun x :=
    ⟨fun n ↦ x ((finProdNatEquivNat hM).symm n).1 ((finProdNatEquivNat hM).symm n).2,
      lp.memℓp_infty_of_forall_le ‖x‖ fun n ↦
        (lp.norm_apply_le_norm ENNReal.top_ne_zero
          (x ((finProdNatEquivNat hM).symm n).1) ((finProdNatEquivNat hM).symm n).2).trans
          (PiLp.norm_apply_le x ((finProdNatEquivNat hM).symm n).1)⟩
  invFun f := WithLp.toLp ∞ fun j : Fin M ↦
    ⟨fun k ↦ f (finProdNatEquivNat hM (j, k)),
      lp.memℓp_infty_of_forall_le ‖f‖ fun k ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero f (finProdNatEquivNat hM (j, k))⟩
  left_inv x := by
    ext j k
    change x ((finProdNatEquivNat hM).symm (finProdNatEquivNat hM (j, k))).1
      ((finProdNatEquivNat hM).symm (finProdNatEquivNat hM (j, k))).2 = x j k
    rw [(finProdNatEquivNat hM).symm_apply_apply]
  right_inv f := by
    ext n
    change f (finProdNatEquivNat hM ((finProdNatEquivNat hM).symm n)) = f n
    rw [(finProdNatEquivNat hM).apply_symm_apply]
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' x := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let g : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
      ⟨fun n ↦ x ((finProdNatEquivNat hM).symm n).1 ((finProdNatEquivNat hM).symm n).2,
        lp.memℓp_infty_of_forall_le ‖x‖ fun n ↦
          (lp.norm_apply_le_norm ENNReal.top_ne_zero
            (x ((finProdNatEquivNat hM).symm n).1) ((finProdNatEquivNat hM).symm n).2).trans
            (PiLp.norm_apply_le x ((finProdNatEquivNat hM).symm n).1)⟩
    change ‖g‖ = ‖x‖
    refine le_antisymm
      (lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦
        (lp.norm_apply_le_norm ENNReal.top_ne_zero
          (x ((finProdNatEquivNat hM).symm n).1) ((finProdNatEquivNat hM).symm n).2).trans
          (PiLp.norm_apply_le x ((finProdNatEquivNat hM).symm n).1)) ?_
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun j ↦ lp.norm_le_of_forall_le (norm_nonneg g) fun k ↦ ?_
    have hgk : g (finProdNatEquivNat hM (j, k)) = x j k := by
      change x ((finProdNatEquivNat hM).symm (finProdNatEquivNat hM (j, k))).1
        ((finProdNatEquivNat hM).symm (finProdNatEquivNat hM (j, k))).2 = x j k
      rw [(finProdNatEquivNat hM).symm_apply_apply]
    rw [← hgk]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero g (finProdNatEquivNat hM (j, k))

/-- Coordinate evaluation `J(x)(M * k + j) = x_j(k)` for the residue-class partition isometry. -/
@[simp, grind =]
theorem piLpFinLpInftyEquiv_apply_mul_add (𝕜 : Type u) [RCLike 𝕜] {M : ℕ} (hM : 0 < M)
    (x : PiLp ∞ (fun _ : Fin M ↦ lp (fun _ : ℕ ↦ 𝕜) ∞)) (j : Fin M) (k : ℕ) :
    piLpFinLpInftyEquiv 𝕜 hM x (M * k + j.1) = x.ofLp j k := by
  change x.ofLp ((finProdNatEquivNat hM).symm (finProdNatEquivNat hM (j, k))).1
    ((finProdNatEquivNat hM).symm (finProdNatEquivNat hM (j, k))).2 = x.ofLp j k
  rw [(finProdNatEquivNat hM).symm_apply_apply]

/-- Coordinatewise congruence `PiLp ∞ (fun _ : Fin N ↦ E) ≃ₗᵢ[𝕜] PiLp ∞ (fun _ : Fin N ↦ F)`
induced by `e : E ≃ₗᵢ[𝕜] F` (`N > 0`). -/
private noncomputable def piLpFinCongr {𝕜 : Type u} [RCLike 𝕜] {N : ℕ} (hN : 0 < N) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) :
    PiLp ∞ (fun _ : Fin N ↦ E) ≃ₗᵢ[𝕜] PiLp ∞ (fun _ : Fin N ↦ F) where
  toFun x := WithLp.toLp ∞ fun i : Fin N ↦ e (x i)
  invFun y := WithLp.toLp ∞ fun i : Fin N ↦ e.symm (y i)
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  map_add' x y := by
    ext i
    exact e.map_add (x.ofLp i) (y.ofLp i)
  map_smul' c x := by
    ext i
    exact e.map_smul c (x.ofLp i)
  norm_map' x := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    change ‖WithLp.toLp ∞ (fun i : Fin N ↦ e (x i))‖ = ‖x‖
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    refine iSup_congr fun i ↦ ?_
    exact e.norm_map (x.ofLp i)

/-- For any `N > 0` and `m : ℕ`, the recursive ambient space `Z_m = iteratedAmbient 𝕜 N m` is
surjectively linearly isometric to `ℓ_∞(ℕ, 𝕜)`. -/
noncomputable def iteratedAmbientEquivLpInfty (𝕜 : Type u) [RCLike 𝕜] {N : ℕ} (hN : 0 < N) :
    ∀ m : ℕ, iteratedAmbient 𝕜 N m ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞
  | 0 => LinearIsometryEquiv.refl 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)
  | m + 1 =>
    (piLpFinCongr hN (iteratedAmbientEquivLpInfty 𝕜 hN m)).trans (piLpFinLpInftyEquiv 𝕜 hN)

/-- Base-step formula for `iteratedAmbientEquivLpInfty`. -/
@[simp, grind =]
theorem iteratedAmbientEquivLpInfty_zero (𝕜 : Type u) [RCLike 𝕜] {N : ℕ} (hN : 0 < N) :
    iteratedAmbientEquivLpInfty 𝕜 hN 0 = LinearIsometryEquiv.refl 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  (rfl)

/-- Flattening linear isometric equivalence `Z_m ≃ₗᵢ[𝕜] (ℓ_∞(ℕ, 𝕜))_∞^{N^m}` for `N > 0`. -/
noncomputable def iteratedAmbientEquivPiLpPow (𝕜 : Type u) [RCLike 𝕜] {N : ℕ} (hN : 0 < N)
    (m : ℕ) :
    iteratedAmbient 𝕜 N m ≃ₗᵢ[𝕜] PiLp ∞ (fun _ : Fin (N ^ m) ↦ lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  (iteratedAmbientEquivLpInfty 𝕜 hN m).trans
    (piLpFinLpInftyEquiv 𝕜 (Nat.pow_pos hN)).symm

/-- Composing `iteratedAmbientEquivPiLpPow` with the residue-class partition isometry
`piLpFinLpInftyEquiv` (`M = N ^ m`) recovers `iteratedAmbientEquivLpInfty`. -/
@[simp, grind =]
theorem iteratedAmbientEquivPiLpPow_trans_piLpFinLpInftyEquiv (𝕜 : Type u) [RCLike 𝕜] {N : ℕ}
    (hN : 0 < N) (m : ℕ) :
    (iteratedAmbientEquivPiLpPow 𝕜 hN m).trans (piLpFinLpInftyEquiv 𝕜 (Nat.pow_pos hN)) =
      iteratedAmbientEquivLpInfty 𝕜 hN m := by
  ext x n
  simp [iteratedAmbientEquivPiLpPow]

/-- Realization of `Y_m = iteratedZeroSum Y₀ N m` as a subspace of `ℓ_∞(ℕ, 𝕜)` via
`iteratedAmbientEquivLpInfty`. -/
noncomputable def iteratedZeroSumInLpInfty {𝕜 : Type u} [RCLike 𝕜]
    (Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) {N : ℕ} (hN : 0 < N) (m : ℕ) :
    Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  (iteratedZeroSum Y₀ N m).map (iteratedAmbientEquivLpInfty 𝕜 hN m).toLinearEquiv.toLinearMap

/-- Defining formula for `iteratedZeroSumInLpInfty`. -/
theorem iteratedZeroSumInLpInfty_def {𝕜 : Type u} [RCLike 𝕜]
    (Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) {N : ℕ} (hN : 0 < N) (m : ℕ) :
    iteratedZeroSumInLpInfty Y₀ hN m =
      (iteratedZeroSum Y₀ N m).map
        (iteratedAmbientEquivLpInfty 𝕜 hN m).toLinearEquiv.toLinearMap :=
  (rfl)

/-- Transporting `iteratedZeroSum Y₀ N m` along `iteratedAmbientEquivLpInfty` produces a closed
subspace of `ℓ_∞(ℕ, 𝕜)` with relative projection constant `μ_N^m · α` and preserved
non-attainment. -/
theorem iteratedZeroSumInLpInfty_props {𝕜 : Type u} [RCLike 𝕜]
    {Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hY₀ : IsClosed (Y₀ : Set (lp (fun _ : ℕ ↦ 𝕜) ∞))) {α : ℝ} (hα : 0 ≤ α)
    (hconst : Y₀.relativeProjectionConstant = ENNReal.ofReal α)
    (hnot : ¬ Y₀.IsRelativeProjConstAttained) {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    IsClosed (iteratedZeroSumInLpInfty Y₀ (Nat.zero_lt_of_lt hN) m :
        Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) ∧
      (iteratedZeroSumInLpInfty Y₀ (Nat.zero_lt_of_lt hN) m).relativeProjectionConstant =
        ENNReal.ofReal (zeroSumFactor N ^ m * α) ∧
      ¬ (iteratedZeroSumInLpInfty Y₀ (Nat.zero_lt_of_lt hN) m).IsRelativeProjConstAttained := by
  let hN_pos : 0 < N := Nat.zero_lt_of_lt hN
  let U := iteratedAmbientEquivLpInfty 𝕜 hN_pos m
  have hclosed_m : IsClosed (iteratedZeroSum Y₀ N m : Set (iteratedAmbient 𝕜 N m)) :=
    isClosed_iteratedZeroSum hY₀ N m
  obtain ⟨hconst_m, hnot_m⟩ :=
    relativeProjectionConstant_iteratedZeroSum hα hconst hnot hN m
  have hclosed_img :
      IsClosed (iteratedZeroSumInLpInfty Y₀ hN_pos m : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) := by
    change IsClosed (U '' (iteratedZeroSum Y₀ N m : Set (iteratedAmbient 𝕜 N m)))
    exact U.toHomeomorph.isClosed_image.2 hclosed_m
  refine ⟨hclosed_img, ?_, ?_⟩
  · rw [iteratedZeroSumInLpInfty_def, Submodule.relativeProjectionConstant_map_linearIsometryEquiv]
    exact hconst_m
  · rw [iteratedZeroSumInLpInfty_def,
      Submodule.isRelativeProjConstAttained_map_linearIsometryEquiv]
    exact hnot_m

end AmbientIsometry

section MainProof

/-- Convergence `μ_N = 2 - 2 / N → 2` as `N → ∞`. -/
theorem tendsto_zeroSumFactor_atTop :
    Tendsto zeroSumFactor atTop (𝓝 (2 : ℝ)) := by
  have hfun : zeroSumFactor = fun N : ℕ ↦ (2 : ℝ) - (2 : ℝ) / (N : ℝ) := by
    ext N; exact zeroSumFactor_def N
  rw [hfun]
  have hdiv : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv

/-- For every `λ > 2`, there exist integers `m ≥ 1` and `N ≥ 3` such that
`2^m ≤ λ < 2^(m + 1)` and `λ / 2 < μ_N^m < λ`. -/
theorem exists_exponent_and_size_for_gt_two {lam : ℝ} (hlam : 2 < lam) :
    ∃ m N : ℕ, 1 ≤ m ∧ 3 ≤ N ∧
      (2 : ℝ) ^ m ≤ lam ∧ lam < (2 : ℝ) ^ (m + 1) ∧
      lam / 2 < zeroSumFactor N ^ m ∧ zeroSumFactor N ^ m < lam := by
  set k : ℕ := ⌊lam⌋₊
  have hk_ge2 : 2 ≤ k := (Nat.le_floor_iff (by linarith)).2 (by norm_num; linarith)
  set m : ℕ := Nat.log 2 k
  have hm_ge1 : 1 ≤ m := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hk_ge2
  have h2m_le_k : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hk_lt_2m1 : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h2m_le_lam : (2 : ℝ) ^ m ≤ lam := by
    calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by norm_cast
      _ ≤ (k : ℝ) := by exact_mod_cast h2m_le_k
      _ ≤ lam := Nat.floor_le (by linarith)
  have hlam_lt_2m1 : lam < (2 : ℝ) ^ (m + 1) := by
    have hk1 : lam < (k : ℝ) + 1 := Nat.lt_floor_add_one lam
    have hk1_le : (k : ℝ) + 1 ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hk_lt_2m1
    calc lam < (k : ℝ) + 1 := hk1
      _ ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := hk1_le
      _ = (2 : ℝ) ^ (m + 1) := by norm_cast
  have hhalf_lt_2m : lam / 2 < (2 : ℝ) ^ m := by
    have : lam < (2 : ℝ) ^ m * 2 := by simpa [pow_succ] using hlam_lt_2m1
    linarith
  have htend_pow : Tendsto (fun N : ℕ ↦ zeroSumFactor N ^ m) atTop (𝓝 ((2 : ℝ) ^ m)) :=
    tendsto_zeroSumFactor_atTop.pow m
  have hev : ∀ᶠ N : ℕ in atTop, lam / 2 < zeroSumFactor N ^ m :=
    htend_pow.eventually (Ioi_mem_nhds hhalf_lt_2m)
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let N : ℕ := max 3 N₀
  have hN3 : 3 ≤ N := le_max_left 3 N₀
  have hgt_half : lam / 2 < zeroSumFactor N ^ m := hN₀ N (le_max_right 3 N₀)
  have hlt_lam : zeroSumFactor N ^ m < lam := by
    have hμ_pos : 0 ≤ zeroSumFactor N := (zeroSumFactor_pos (by omega : 2 ≤ N)).le
    have hμ_lt2 : zeroSumFactor N < 2 := zeroSumFactor_lt_two (by omega : 1 ≤ N)
    have hpow_lt : zeroSumFactor N ^ m < (2 : ℝ) ^ m :=
      pow_lt_pow_left₀ hμ_lt2 hμ_pos (by omega : m ≠ 0)
    exact hpow_lt.trans_le h2m_le_lam
  exact ⟨m, N, hm_ge1, hN3, h2m_le_lam, hlam_lt_2m1, hgt_half, hlt_lam⟩

/-- For every scalar field `𝕜` (`[RCLike 𝕜]`) and every `λ > 2`, there exists a closed subspace
`Y ⊆ ℓ_∞(ℕ, 𝕜)` whose relative projection constant in `ℓ_∞(ℕ, 𝕜)` equals `ENNReal.ofReal λ` and is
not attained, and which is therefore `(λ⁺)`-injective and not `λ`-injective. -/
theorem exists_closed_submodule_lp_infty_gt_two (𝕜 : Type u) [RCLike 𝕜] {lam : ℝ}
    (hlam : 2 < lam) :
    ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      IsClosed (Y : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) ∧
      Y.relativeProjectionConstant = ENNReal.ofReal lam ∧
      ¬ Y.IsRelativeProjConstAttained ∧
      NormedSpace.IsBanachPlusInjective 𝕜 lam Y ∧
      ¬ NormedSpace.IsBanachInjective 𝕜 lam Y := by
  obtain ⟨m, N, _, hN3, _, _, hgt_half, hlt_lam⟩ := exists_exponent_and_size_for_gt_two hlam
  have hN2 : 2 ≤ N := by omega
  have hpow_pos : 0 < zeroSumFactor N ^ m := pow_pos (zeroSumFactor_pos hN2) m
  set α : ℝ := lam / zeroSumFactor N ^ m
  have hα_gt1 : 1 < α := (one_lt_div hpow_pos).2 hlt_lam
  have hα_lt2 : α < 2 := by
    rw [div_lt_iff₀ hpow_pos]
    linarith
  have hmul_α : zeroSumFactor N ^ m * α = lam := mul_div_cancel₀ lam hpow_pos.ne'
  obtain ⟨Y₀, hY₀_closed, hY₀_const, hY₀_not⟩ :=
    kania_lewicki_interval 𝕜 hα_gt1 hα_lt2.le
  obtain ⟨hclosed, hconst, hnot⟩ :=
    iteratedZeroSumInLpInfty_props hY₀_closed (by linarith : 0 ≤ α) hY₀_const hY₀_not hN2 m
  rw [hmul_α] at hconst
  obtain ⟨_, hplus, hnot_inj⟩ :=
    completeSpace_and_isBanachPlusInjective_not_isBanachInjective_ofReal
      (NormedSpace.isBanachInjective_lp_infty (𝕜 := 𝕜) ℕ) hclosed (by linarith : 0 ≤ lam)
      hconst hnot
  exact ⟨iteratedZeroSumInLpInfty Y₀ (Nat.zero_lt_of_lt hN2) m,
    hclosed, hconst, hnot, hplus, hnot_inj⟩

/-- For every scalar field `𝕜` (`[RCLike 𝕜]`) and every `λ > 2`, there exists a Banach space over
`𝕜` that is `(λ⁺)`-injective but not `λ`-injective. -/
theorem theorem_main_real (𝕜 : Type u) [RCLike 𝕜] {lam : ℝ} (hlam : 2 < lam) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      NormedSpace.IsBanachPlusInjective 𝕜 lam X ∧ ¬ NormedSpace.IsBanachInjective 𝕜 lam X := by
  obtain ⟨Y, hclosed, _, _, hplus, hnot_inj⟩ := exists_closed_submodule_lp_infty_gt_two 𝕜 hlam
  exact ⟨Y, inferInstance, inferInstance, hclosed.completeSpace_coe, hplus, hnot_inj⟩

/-- For every scalar field `𝕜` (`[RCLike 𝕜]`) and every `λ > 1`, there exists a closed subspace
`Y ⊆ ℓ_∞(ℕ, 𝕜)` whose relative projection constant in `ℓ_∞(ℕ, 𝕜)` equals `ENNReal.ofReal λ` and is
not attained, and which is `(λ⁺)`-injective and not `λ`-injective. -/
theorem exists_closed_submodule_lp_infty_gt_one (𝕜 : Type u) [RCLike 𝕜] {lam : ℝ}
    (hlam : 1 < lam) :
    ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      IsClosed (Y : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) ∧
      Y.relativeProjectionConstant = ENNReal.ofReal lam ∧
      ¬ Y.IsRelativeProjConstAttained ∧
      NormedSpace.IsBanachPlusInjective 𝕜 lam Y ∧
      ¬ NormedSpace.IsBanachInjective 𝕜 lam Y := by
  rcases le_or_gt lam 2 with hle2 | hgt2
  · obtain ⟨Y₀, hclosed, hconst, hnot⟩ := kania_lewicki_interval 𝕜 hlam hle2
    obtain ⟨_, hplus, hnot_inj⟩ :=
      completeSpace_and_isBanachPlusInjective_not_isBanachInjective_ofReal
        (NormedSpace.isBanachInjective_lp_infty (𝕜 := 𝕜) ℕ) hclosed (by linarith : 0 ≤ lam)
        hconst hnot
    exact ⟨Y₀, hclosed, hconst, hnot, hplus, hnot_inj⟩
  · exact exists_closed_submodule_lp_infty_gt_two 𝕜 hgt2

/-- For every scalar field `𝕜` (`[RCLike 𝕜]`) and every `λ > 1`, there exists a Banach space over
`𝕜` that is `(λ⁺)`-injective but not `λ`-injective. -/
theorem theorem_A (𝕜 : Type u) [RCLike 𝕜] {lam : ℝ} (hlam : 1 < lam) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      NormedSpace.IsBanachPlusInjective 𝕜 lam X ∧ ¬ NormedSpace.IsBanachInjective 𝕜 lam X := by
  obtain ⟨Y, hclosed, _, _, hplus, hnot_inj⟩ := exists_closed_submodule_lp_infty_gt_one 𝕜 hlam
  exact ⟨Y, inferInstance, inferInstance, hclosed.completeSpace_coe, hplus, hnot_inj⟩

end MainProof

section ConcreteWitnesses

/-- Concrete intended-domain witness over `ℝ` at `λ = 3 / 2 ∈ (1, 2)`: a real Banach space that is
`((3 / 2)⁺)`-injective and not `(3 / 2)`-injective. -/
theorem theorem_A_real_three_halves :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      NormedSpace.IsBanachPlusInjective ℝ (3 / 2) X ∧
        ¬ NormedSpace.IsBanachInjective ℝ (3 / 2) X :=
  theorem_A ℝ (by norm_num : (1 : ℝ) < 3 / 2)

/-- Concrete intended-domain witness over `ℂ` at `λ = 3 / 2 ∈ (1, 2)`: a complex Banach space that
is `((3 / 2)⁺)`-injective and not `(3 / 2)`-injective. -/
theorem theorem_A_complex_three_halves :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
      NormedSpace.IsBanachPlusInjective ℂ (3 / 2) X ∧
        ¬ NormedSpace.IsBanachInjective ℂ (3 / 2) X :=
  theorem_A ℂ (by norm_num : (1 : ℝ) < 3 / 2)

/-- Concrete intended-domain witness over `ℝ` at `λ = 2`: a real Banach space that is
`(2⁺)`-injective and not `2`-injective. -/
theorem theorem_A_real_two :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      NormedSpace.IsBanachPlusInjective ℝ 2 X ∧ ¬ NormedSpace.IsBanachInjective ℝ 2 X :=
  theorem_A ℝ (by norm_num : (1 : ℝ) < 2)

/-- Concrete intended-domain witness over `ℂ` at `λ = 2`: a complex Banach space that is
`(2⁺)`-injective and not `2`-injective. -/
theorem theorem_A_complex_two :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
      NormedSpace.IsBanachPlusInjective ℂ 2 X ∧ ¬ NormedSpace.IsBanachInjective ℂ 2 X :=
  theorem_A ℂ (by norm_num : (1 : ℝ) < 2)

/-- Concrete intended-domain witness over `ℝ` at `λ = 5 > 2`: a real Banach space that is
`(5⁺)`-injective and not `5`-injective. -/
theorem theorem_A_real_five :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      NormedSpace.IsBanachPlusInjective ℝ 5 X ∧ ¬ NormedSpace.IsBanachInjective ℝ 5 X :=
  theorem_A ℝ (by norm_num : (1 : ℝ) < 5)

/-- Concrete intended-domain witness over `ℂ` at `λ = 5 > 2`: a complex Banach space that is
`(5⁺)`-injective and not `5`-injective. -/
theorem theorem_A_complex_five :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
      NormedSpace.IsBanachPlusInjective ℂ 5 X ∧ ¬ NormedSpace.IsBanachInjective ℂ 5 X :=
  theorem_A ℂ (by norm_num : (1 : ℝ) < 5)

end ConcreteWitnesses

end Papers.arxiv_2603_09710
