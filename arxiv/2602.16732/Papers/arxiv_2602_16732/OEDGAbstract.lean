module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, Guosheng Fu, "An
   entropy-stable oscillation-eliminating dgsem for the euler equations on curvilinear meshes",
   arXiv:2602.16732 (v1), https://arxiv.org/abs/2602.16732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Abstract Oscillation-Eliminating DG Evolution in Hilbert Spaces

Formalization of the abstract Hilbert-space oscillation-eliminating (OE) projection framework
from Section 4 and Section 4.2 of Yang and Fu (arXiv:2602.16732v1), proved under standard Lean
axioms.

## Main Definitions and Results

* `oeProj`: nested orthogonal projection operator `P^m` with the `P^{-1} := P^0` convention.
* `oeZeroComp`, `oeDelta`, `oeTelescoping`: base projection `u_0`, increments `Δ_k`, and
  telescoping decomposition on `V N`.
* `inner_oeDelta_eq_zero`: orthogonality of `Δ_k` to `V (k - 1)` (`lemma:oe_orthogonality`).
* `sub_oeProj_oeZeroComp_eq_zero`, `sub_oeProj_oeDelta_eq_zero`, `sub_oeProj_oeDelta_eq_self`:
  action of `I - P^{m-1}` on `u_0` and `Δ_k` (`lemma:oe_projection_action`).
* `IsOEWeakSolution`, `oeFlow`, `oeFlow_isOEWeakSolution`, `eq_oeFlow_of_isOEWeakSolution`:
  weak-form OE evolution IVP, explicit exponential flow, existence, and uniqueness.
* `oeZeroComp_oeFlow`, `inner_oeFlow_eq_of_mem_V0`, `norm_sq_oeFlow`, `norm_oeFlow_le`:
  exact `V 0` conservation, Pythagorean `L^2` identity, and `L^2` contraction.
* `oe_nonvacuous_witness`: explicit concrete instantiation on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2602_16732

section NestedProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (V : ℕ → Submodule ℝ E) [∀ m, (V m).HasOrthogonalProjection]

/-- Nested orthogonal projection `P^m` onto a subspace hierarchy `V`, using `V 0` when
`m ≤ 0`. -/
noncomputable def oeProj (m : ℤ) (u : E) : E :=
  ((V (if m ≤ 0 then 0 else m.toNat)).starProjection u : E)

theorem oeProj_def : oeProj V =
    fun m u ↦ ((V (if m ≤ 0 then 0 else m.toNat)).starProjection u : E) := by rfl

@[simp] theorem oeProj_apply (m : ℤ) (u : E) :
    oeProj V m u = ((V (if m ≤ 0 then 0 else m.toNat)).starProjection u : E) := by rfl

private lemma oeIdx_mono {m n : ℤ} (hmn : m ≤ n) :
    (if m ≤ 0 then 0 else m.toNat) ≤ (if n ≤ 0 then 0 else n.toNat) := by
  split_ifs with hm hn hn <;> [exact le_rfl; exact Nat.zero_le _; omega;
    exact Int.toNat_le_toNat hmn]

theorem oeProj_of_nonpos {m : ℤ} (hm : m ≤ 0) (u : E) : oeProj V m u = oeProj V 0 u := by
  simp [oeProj_apply, hm]
theorem oeProj_neg_one (u : E) : oeProj V (-1) u = oeProj V 0 u := oeProj_of_nonpos V (by omega) u
theorem oeProj_zero (u : E) : oeProj V 0 u = (V 0).starProjection u := by simp [oeProj_apply]
theorem oeProj_natCast (n : ℕ) (u : E) : oeProj V n u = (V n).starProjection u := by
  rw [oeProj_apply]
  have hidx : (if (n : ℤ) ≤ 0 then 0 else (n : ℤ).toNat) = n := by split_ifs <;> omega
  rw [hidx]

theorem oeProj_mem (m : ℤ) (u : E) : oeProj V m u ∈ V (if m ≤ 0 then 0 else m.toNat) := by
  rw [oeProj_apply]; exact Submodule.starProjection_apply_mem _ u
theorem oeProj_natCast_mem (n : ℕ) (u : E) : oeProj V n u ∈ V n := by
  rw [oeProj_natCast]; exact Submodule.starProjection_apply_mem _ u

theorem oeProj_eq_self_of_mem {m : ℤ} {u : E}
    (hu : u ∈ V (if m ≤ 0 then 0 else m.toNat)) : oeProj V m u = u := by
  rw [oeProj_apply]; exact Submodule.starProjection_eq_self_iff.mpr hu
theorem oeProj_natCast_eq_self_of_mem {n : ℕ} {u : E} (hu : u ∈ V n) : oeProj V n u = u := by
  rw [oeProj_natCast]; exact Submodule.starProjection_eq_self_iff.mpr hu

theorem inner_sub_oeProj_eq_zero (m : ℤ) (u v : E)
    (hv : v ∈ V (if m ≤ 0 then 0 else m.toNat)) : ⟪u - oeProj V m u, v⟫_ℝ = 0 := by
  rw [oeProj_apply]; exact Submodule.starProjection_inner_eq_zero u v hv

theorem inner_oeProj_eq_of_mem {n : ℕ} {u v : E} (hv : v ∈ V n) :
    ⟪oeProj V n u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have h0 : ⟪u - oeProj V n u, v⟫_ℝ = 0 := by
    rw [oeProj_natCast]; exact Submodule.starProjection_inner_eq_zero u v hv
  rw [inner_sub_left, sub_eq_zero] at h0; exact h0.symm

theorem oeProj_comp_le (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) {m n : ℤ}
    (hmn : m ≤ n) (u : E) : oeProj V m (oeProj V n u) = oeProj V m u := by
  simp only [oeProj_apply]
  exact DFunLike.congr_fun
    (Submodule.starProjection_comp_starProjection_of_le (hmono (oeIdx_mono hmn))) u

theorem oeProj_comp_of_ge (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) {m n : ℤ}
    (hnm : n ≤ m) (u : E) : oeProj V m (oeProj V n u) = oeProj V n u :=
  oeProj_eq_self_of_mem V (hmono (oeIdx_mono hnm) (oeProj_mem V n u))

theorem oeProj_idempotent (m : ℤ) (u : E) : oeProj V m (oeProj V m u) = oeProj V m u :=
  oeProj_eq_self_of_mem V (oeProj_mem V m u)

theorem inner_oeProj_symm (m : ℤ) (u v : E) : ⟪oeProj V m u, v⟫_ℝ = ⟪u, oeProj V m v⟫_ℝ := by
  simp only [oeProj_apply]; exact Submodule.inner_starProjection_left_eq_right _ u v

theorem oeProj_add (m : ℤ) (u v : E) : oeProj V m (u + v) = oeProj V m u + oeProj V m v := by
  simp only [oeProj_apply, map_add]
theorem oeProj_sub (m : ℤ) (u v : E) : oeProj V m (u - v) = oeProj V m u - oeProj V m v := by
  simp only [oeProj_apply, map_sub]
theorem oeProj_smul (m : ℤ) (c : ℝ) (u : E) : oeProj V m (c • u) = c • oeProj V m u := by
  simp only [oeProj_apply, map_smul]
theorem oeProj_sum {ι : Type*} (s : Finset ι) (f : ι → E) (m : ℤ) :
    oeProj V m (∑ i ∈ s, f i) = ∑ i ∈ s, oeProj V m (f i) := by
  simp only [oeProj_apply, map_sum]

theorem hasDerivAt_oeProj (m : ℤ) {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ oeProj V m (f s)) (oeProj V m f') t := by
  simp only [oeProj_apply]
  exact ((V (if m ≤ 0 then 0 else m.toNat)).starProjection.hasFDerivAt).comp_hasDerivAt t hf

end NestedProjection

section TelescopingAndLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (V : ℕ → Submodule ℝ E) [∀ m, (V m).HasOrthogonalProjection]

/-- Base projection component `u_0 = P^0 u`. -/
noncomputable def oeZeroComp (u : E) : E := oeProj V 0 u

theorem oeZeroComp_def : oeZeroComp V = oeProj V 0 := by rfl
@[simp] theorem oeZeroComp_apply (u : E) : oeZeroComp V u = oeProj V 0 u := by rfl

theorem oeZeroComp_mem (u : E) : oeZeroComp V u ∈ V 0 := by
  rw [oeZeroComp_apply, oeProj_zero]; exact Submodule.starProjection_apply_mem _ u
theorem oeZeroComp_eq_self_of_mem {u : E} (hu : u ∈ V 0) : oeZeroComp V u = u :=
  oeProj_natCast_eq_self_of_mem V hu
theorem inner_oeZeroComp_eq_of_mem {u v : E} (hv : v ∈ V 0) :
    ⟪oeZeroComp V u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [oeZeroComp_apply, ← Nat.cast_zero, inner_oeProj_eq_of_mem V hv]

/-- Incremental projection component `Δ_k = P^k u - P^{k-1} u`. -/
noncomputable def oeDelta (u : E) (k : ℕ) : E := oeProj V k u - oeProj V (↑(k - 1)) u

theorem oeDelta_def : oeDelta V = fun (u : E) (k : ℕ) ↦ oeProj V k u - oeProj V (↑(k - 1)) u := by
  rfl
@[simp] theorem oeDelta_apply (u : E) (k : ℕ) :
    oeDelta V u k = oeProj V k u - oeProj V (↑(k - 1)) u := by rfl

theorem oeDelta_zero (u : E) : oeDelta V u 0 = 0 := by simp [oeDelta_apply]
theorem oeDelta_eq_sub_int (u : E) (k : ℕ) :
    oeDelta V u k = oeProj V k u - oeProj V ((k : ℤ) - 1) u := by
  rw [oeDelta_apply]; cases k <;> simp

theorem oeDelta_mem (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (u : E) (k : ℕ) : oeDelta V u k ∈ V k := by
  rw [oeDelta_apply]
  exact Submodule.sub_mem _ (oeProj_natCast_mem V k u)
    (hmono (Nat.sub_le k 1) (oeProj_natCast_mem V (k - 1) u))

theorem hasDerivAt_oeDelta (k : ℕ) {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ oeDelta V (f s) k) (oeDelta V f' k) t :=
  (hasDerivAt_oeProj V k hf).sub (hasDerivAt_oeProj V (↑(k - 1)) hf)

theorem oeZeroComp_add_sum_oeDelta (N : ℕ) (u : E) :
    oeZeroComp V u + ∑ k ∈ Finset.Icc 1 N, oeDelta V u k = oeProj V N u := by
  induction N with
  | zero => simp [oeZeroComp_apply]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ← add_assoc, ih, oeDelta_apply]; simp

/-- Telescoping decomposition of an element in `V N` into its base projection and increments. -/
theorem oeTelescoping (N : ℕ) (u : E) (hu : u ∈ V N) :
    u = oeZeroComp V u + ∑ k ∈ Finset.Icc 1 N, oeDelta V u k := by
  rw [oeZeroComp_add_sum_oeDelta, oeProj_natCast_eq_self_of_mem V hu]

/-- Orthogonality of the increment `Δ_k` to `V (k - 1)`. -/
theorem inner_oeDelta_eq_zero (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (u : E) {k : ℕ}
    (_hk : 1 ≤ k) {v : E} (hv : v ∈ V (k - 1)) : ⟪oeDelta V u k, v⟫_ℝ = 0 := by
  have hk_mem : v ∈ V k := hmono (Nat.sub_le k 1) hv
  rw [oeDelta_apply, inner_sub_left, inner_oeProj_eq_of_mem V hk_mem,
    inner_oeProj_eq_of_mem V hv, sub_self]

theorem inner_oeDelta_eq_zero_of_lt (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (u : E) {j k : ℕ}
    (hjk : j < k) {v : E} (hv : v ∈ V j) : ⟪oeDelta V u k, v⟫_ℝ = 0 :=
  inner_oeDelta_eq_zero V hmono u (by omega) (hmono (Nat.le_pred_of_lt hjk) hv)

theorem inner_oeZeroComp_oeDelta (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (u w : E) {k : ℕ}
    (hk : 1 ≤ k) : ⟪oeZeroComp V u, oeDelta V w k⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_oeDelta_eq_zero V hmono w hk (hmono (Nat.zero_le _) (oeZeroComp_mem V u))

theorem inner_oeDelta_ne' (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (u w : E) {j k : ℕ}
    (hjk : j ≠ k) (_hj : 1 ≤ j) (_hk : 1 ≤ k) : ⟪oeDelta V u j, oeDelta V w k⟫_ℝ = 0 := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · rw [real_inner_comm]; exact inner_oeDelta_eq_zero_of_lt V hmono w hlt (oeDelta_mem V hmono u j)
  · exact absurd heq hjk
  · exact inner_oeDelta_eq_zero_of_lt V hmono u hgt (oeDelta_mem V hmono w k)

theorem inner_oeDelta_ne (hmono : ∀ {m n}, m ≤ n → V m ≤ V n) (u : E) {j k : ℕ}
    (hjk : j ≠ k) (hj : 1 ≤ j) (hk : 1 ≤ k) : ⟪oeDelta V u j, oeDelta V u k⟫_ℝ = 0 :=
  inner_oeDelta_ne' V hmono u u hjk hj hk

/-- Action of `I - P^{m-1}` on the base projection component `u_0`. -/
theorem sub_oeProj_oeZeroComp_eq_zero (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    (m : ℕ) (u : E) : oeZeroComp V u - oeProj V ((m : ℤ) - 1) (oeZeroComp V u) = 0 := by
  have hmem : oeZeroComp V u ∈ V (if (m : ℤ) - 1 ≤ 0 then 0 else ((m : ℤ) - 1).toNat) :=
    hmono (Nat.zero_le _) (oeZeroComp_mem V u)
  rw [oeProj_eq_self_of_mem V hmem, sub_self]

/-- Action of `I - P^{m-1}` on `Δ_k` when `k ≤ m - 1`. -/
theorem sub_oeProj_oeDelta_eq_zero (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    {k m : ℕ} (_hk : 1 ≤ k) (hkm : (k : ℤ) ≤ (m : ℤ) - 1) (u : E) :
    oeDelta V u k - oeProj V ((m : ℤ) - 1) (oeDelta V u k) = 0 := by
  have hk_sub : (↑(k - 1) : ℤ) ≤ (m : ℤ) - 1 := by omega
  rw [oeDelta_apply, oeProj_sub, oeProj_comp_of_ge V hmono hkm,
    oeProj_comp_of_ge V hmono hk_sub, sub_self]

/-- Action of `I - P^{m-1}` on `Δ_k` when `m ≤ k`. -/
theorem sub_oeProj_oeDelta_eq_self (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    {k m : ℕ} (_hk : 1 ≤ k) (hmk : m ≤ k) (u : E) :
    oeDelta V u k - oeProj V ((m : ℤ) - 1) (oeDelta V u k) = oeDelta V u k := by
  have hk_sub : (m : ℤ) - 1 ≤ (↑(k - 1) : ℤ) := by omega
  rw [oeDelta_apply, oeProj_sub, oeProj_comp_le V hmono (by omega : (m : ℤ) - 1 ≤ k),
    oeProj_comp_le V hmono hk_sub, sub_self, sub_zero]

private lemma sub_oeProj_eq_sum_oeDelta (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    (N m : ℕ) {u : E} (hu : u ∈ V N) :
    u - oeProj V ((m : ℤ) - 1) u = ∑ k ∈ Finset.Icc 1 N, (if m ≤ k then oeDelta V u k else 0) := by
  conv_lhs => rw [oeTelescoping V N u hu]
  rw [oeProj_add, oeProj_sum, add_sub_add_comm, sub_oeProj_oeZeroComp_eq_zero V hmono m u,
    zero_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  split_ifs with hmk
  · exact sub_oeProj_oeDelta_eq_self V hmono hk1 hmk u
  · exact sub_oeProj_oeDelta_eq_zero V hmono hk1 (by omega) u

end TelescopingAndLemmas

section EvolutionIVP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (V : ℕ → Submodule ℝ E) [∀ m, (V m).HasOrthogonalProjection]

/-- Weak-form initial value problem defining the oscillation-eliminating evolution operator. -/
def IsOEWeakSolution (N : ℕ) (δ : ℕ → ℝ) (u₀ : E) (uσ : ℝ → E) : Prop :=
  uσ 0 = u₀ ∧ (∀ t, uσ t ∈ V N) ∧ (∀ t, DifferentiableAt ℝ uσ t) ∧
    ∀ t, ∀ v ∈ V N, deriv (fun s ↦ ⟪uσ s, v⟫_ℝ) t +
      ∑ m ∈ Finset.range (N + 1), δ m * ⟪uσ t - oeProj V ((m : ℤ) - 1) (uσ t), v⟫_ℝ = 0

theorem isOEWeakSolution_def (N : ℕ) (δ : ℕ → ℝ) (u₀ : E) (uσ : ℝ → E) :
    IsOEWeakSolution V N δ u₀ uσ = (uσ 0 = u₀ ∧ (∀ t, uσ t ∈ V N) ∧
      (∀ t, DifferentiableAt ℝ uσ t) ∧ ∀ t, ∀ v ∈ V N, deriv (fun s ↦ ⟪uσ s, v⟫_ℝ) t +
        ∑ m ∈ Finset.range (N + 1),
          δ m * ⟪uσ t - oeProj V ((m : ℤ) - 1) (uσ t), v⟫_ℝ = 0) := by rfl

@[simp] theorem isOEWeakSolution_iff (N : ℕ) (δ : ℕ → ℝ) (u₀ : E) (uσ : ℝ → E) :
    IsOEWeakSolution V N δ u₀ uσ ↔ (uσ 0 = u₀ ∧ (∀ t, uσ t ∈ V N) ∧
      (∀ t, DifferentiableAt ℝ uσ t) ∧ ∀ t, ∀ v ∈ V N, deriv (fun s ↦ ⟪uσ s, v⟫_ℝ) t +
        ∑ m ∈ Finset.range (N + 1),
          δ m * ⟪uσ t - oeProj V ((m : ℤ) - 1) (uσ t), v⟫_ℝ = 0) := by rfl

/-- Explicit exponential flow solving the oscillation-eliminating evolution IVP. -/
noncomputable def oeFlow (N : ℕ) (δ : ℕ → ℝ) (τ : ℝ) (u : E) : E :=
  oeZeroComp V u +
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-τ * ∑ m ∈ Finset.range (k + 1), δ m) • oeDelta V u k

theorem oeFlow_def (N : ℕ) (δ : ℕ → ℝ) : oeFlow V N δ = fun τ u ↦ oeZeroComp V u +
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-τ * ∑ m ∈ Finset.range (k + 1), δ m) • oeDelta V u k := by
  rfl

@[simp] theorem oeFlow_apply (N : ℕ) (δ : ℕ → ℝ) (τ : ℝ) (u : E) : oeFlow V N δ τ u =
    oeZeroComp V u + ∑ k ∈ Finset.Icc 1 N,
      Real.exp (-τ * ∑ m ∈ Finset.range (k + 1), δ m) • oeDelta V u k := by rfl

theorem oeFlow_zero (N : ℕ) (δ : ℕ → ℝ) {u : E} (hu : u ∈ V N) : oeFlow V N δ 0 u = u := by
  simp only [oeFlow_apply, neg_zero, zero_mul, Real.exp_zero, one_smul]
  exact (oeTelescoping V N u hu).symm

theorem oeFlow_mem (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    (N : ℕ) (δ : ℕ → ℝ) (τ : ℝ) (u : E) : oeFlow V N δ τ u ∈ V N := by
  rw [oeFlow_apply]
  refine Submodule.add_mem _ (hmono (Nat.zero_le N) (oeZeroComp_mem V u)) ?_
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
    (hmono (Finset.mem_Icc.mp hk).2 (oeDelta_mem V hmono u k))

theorem hasDerivAt_oeFlow (N : ℕ) (δ : ℕ → ℝ) (t : ℝ) (u : E) :
    HasDerivAt (fun s ↦ oeFlow V N δ s u) (∑ k ∈ Finset.Icc 1 N,
      (-(∑ m ∈ Finset.range (k + 1), δ m) *
        Real.exp (-t * ∑ m ∈ Finset.range (k + 1), δ m)) • oeDelta V u k) t := by
  simp only [oeFlow_apply]
  refine HasDerivAt.const_add (oeZeroComp V u) (HasDerivAt.fun_sum fun k _ ↦ ?_)
  have hlin : HasDerivAt (fun s : ℝ ↦ -s * ∑ m ∈ Finset.range (k + 1), δ m)
      (-(∑ m ∈ Finset.range (k + 1), δ m)) t := by
    simpa using ((hasDerivAt_id t).neg.mul_const (∑ m ∈ Finset.range (k + 1), δ m))
  simpa [mul_comm] using hlin.exp.smul_const (oeDelta V u k)

private lemma sum_range_ite_le {N k : ℕ} (hk : k ≤ N) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (N + 1), if m ≤ k then f m else 0) =
      ∑ m ∈ Finset.range (k + 1), f m := by
  rw [← Finset.sum_filter]; congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- The explicit flow `oeFlow` satisfies the weak-form OE evolution problem. -/
theorem oeFlow_isOEWeakSolution (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    (N : ℕ) (δ : ℕ → ℝ) {u₀ : E} (hu₀ : u₀ ∈ V N) :
    IsOEWeakSolution V N δ u₀ (fun τ ↦ oeFlow V N δ τ u₀) := by
  refine ⟨oeFlow_zero V N δ hu₀, fun t ↦ oeFlow_mem V hmono N δ t u₀,
    fun t ↦ (hasDerivAt_oeFlow V N δ t u₀).differentiableAt, fun t v _hv ↦ ?_⟩
  have hderiv : deriv (fun s ↦ ⟪oeFlow V N δ s u₀, v⟫_ℝ) t = ∑ k ∈ Finset.Icc 1 N,
      -(∑ m ∈ Finset.range (k + 1), δ m) *
        Real.exp (-t * ∑ m ∈ Finset.range (k + 1), δ m) * ⟪oeDelta V u₀ k, v⟫_ℝ := by
    have hd := (hasDerivAt_oeFlow V N δ t u₀).inner ℝ (hasDerivAt_const t v)
    rw [hd.deriv, inner_zero_right, zero_add, sum_inner]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
  have hsub (m : ℕ) : oeFlow V N δ t u₀ - oeProj V ((m : ℤ) - 1) (oeFlow V N δ t u₀) =
      ∑ k ∈ Finset.Icc 1 N, if m ≤ k then
        Real.exp (-t * ∑ j ∈ Finset.range (k + 1), δ j) • oeDelta V u₀ k else 0 := by
    rw [oeFlow_apply, oeProj_add, oeProj_sum, add_sub_add_comm,
      sub_oeProj_oeZeroComp_eq_zero V hmono m u₀, zero_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [oeProj_smul, ← smul_sub]
    split_ifs with hmk
    · rw [sub_oeProj_oeDelta_eq_self V hmono hk1 hmk u₀]
    · rw [sub_oeProj_oeDelta_eq_zero V hmono hk1 (by omega) u₀, smul_zero]
  have hdamp : ∑ m ∈ Finset.range (N + 1),
      δ m * ⟪oeFlow V N δ t u₀ - oeProj V ((m : ℤ) - 1) (oeFlow V N δ t u₀), v⟫_ℝ =
      ∑ k ∈ Finset.Icc 1 N, (∑ m ∈ Finset.range (k + 1), δ m) *
        Real.exp (-t * ∑ m ∈ Finset.range (k + 1), δ m) * ⟪oeDelta V u₀ k, v⟫_ℝ := by
    have hsplit : ∑ m ∈ Finset.range (N + 1),
        δ m * ⟪oeFlow V N δ t u₀ - oeProj V ((m : ℤ) - 1) (oeFlow V N δ t u₀), v⟫_ℝ =
        ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc 1 N, if m ≤ k then
          δ m * (Real.exp (-t * ∑ j ∈ Finset.range (k + 1), δ j) * ⟪oeDelta V u₀ k, v⟫_ℝ)
        else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hsub m, sum_inner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [real_inner_smul_left]
    rw [hsplit, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [sum_range_ite_le (Finset.mem_Icc.mp hk).2, ← Finset.sum_mul, mul_assoc]
  rw [hderiv, hdamp, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ ↦ by ring

/-- Simplified modal weak equation obtained after applying the projection action lemma. -/
theorem isOEWeakSolution_weak_simplified (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    {N : ℕ} {δ : ℕ → ℝ} {u₀ : E} {uσ : ℝ → E}
    (hsol : IsOEWeakSolution V N δ u₀ uσ) (t : ℝ) {v : E} (hv : v ∈ V N) :
    deriv (fun s ↦ ⟪uσ s, v⟫_ℝ) t + ∑ k ∈ Finset.Icc 1 N,
      (∑ m ∈ Finset.range (k + 1), δ m) * ⟪oeDelta V (uσ t) k, v⟫_ℝ = 0 := by
  have heq := hsol.2.2.2 t v hv
  have hsplit : ∑ m ∈ Finset.range (N + 1), δ m * ⟪uσ t - oeProj V ((m : ℤ) - 1) (uσ t), v⟫_ℝ =
      ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc 1 N,
        if m ≤ k then δ m * ⟪oeDelta V (uσ t) k, v⟫_ℝ else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sub_oeProj_eq_sum_oeDelta V hmono N m (hsol.2.1 t), sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  have hrew : ∑ m ∈ Finset.range (N + 1), δ m * ⟪uσ t - oeProj V ((m : ℤ) - 1) (uσ t), v⟫_ℝ =
      ∑ k ∈ Finset.Icc 1 N, (∑ m ∈ Finset.range (k + 1), δ m) * ⟪oeDelta V (uσ t) k, v⟫_ℝ := by
    rw [hsplit, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [sum_range_ite_le (Finset.mem_Icc.mp hk).2, ← Finset.sum_mul]
  rwa [hrew] at heq

/-- Restricted weak equation on `V ℓ` for `ℓ ≤ N`. -/
theorem isOEWeakSolution_restricted (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    {N : ℕ} {δ : ℕ → ℝ} {u₀ : E} {uσ : ℝ → E}
    (hsol : IsOEWeakSolution V N δ u₀ uσ) {ℓ : ℕ} (hℓ : ℓ ≤ N) (t : ℝ)
    {v : E} (hv : v ∈ V ℓ) : deriv (fun s ↦ ⟪uσ s, v⟫_ℝ) t +
      ∑ k ∈ Finset.Icc 1 ℓ, (∑ m ∈ Finset.range (k + 1), δ m) * ⟪oeDelta V (uσ t) k, v⟫_ℝ = 0 := by
  have heq := isOEWeakSolution_weak_simplified V hmono hsol t (hmono hℓ hv)
  have htrunc : ∑ k ∈ Finset.Icc 1 N,
      (∑ m ∈ Finset.range (k + 1), δ m) * ⟪oeDelta V (uσ t) k, v⟫_ℝ = ∑ k ∈ Finset.Icc 1 ℓ,
        (∑ m ∈ Finset.range (k + 1), δ m) * ⟪oeDelta V (uσ t) k, v⟫_ℝ := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hℓ) fun k hk_mem hk ↦ ?_).symm
    simp only [Finset.mem_Icc, not_and, not_le] at hk
    rw [inner_oeDelta_eq_zero_of_lt V hmono (uσ t) (hk (Finset.mem_Icc.mp hk_mem).1) hv, mul_zero]
  rwa [htrunc] at heq

/-- Invariance of the base projection component along any weak OE solution. -/
theorem oeZeroComp_of_isOEWeakSolution (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    {N : ℕ} {δ : ℕ → ℝ} {u₀ : E} {uσ : ℝ → E}
    (hsol : IsOEWeakSolution V N δ u₀ uσ) (t : ℝ) : oeZeroComp V (uσ t) = oeZeroComp V u₀ := by
  have hinner (v : E) (hv : v ∈ V 0) : ⟪oeZeroComp V (uσ t) - oeZeroComp V u₀, v⟫_ℝ = 0 := by
    have hdiff : Differentiable ℝ (fun s ↦ ⟪uσ s, v⟫_ℝ) :=
      fun s ↦ (hsol.2.2.1 s).inner ℝ (differentiableAt_const v)
    have hzero : ∀ s, deriv (fun r ↦ ⟪uσ r, v⟫_ℝ) s = 0 := fun s ↦ by
      simpa using isOEWeakSolution_restricted V hmono hsol (Nat.zero_le N) s hv
    have hconst : ⟪uσ t, v⟫_ℝ = ⟪u₀, v⟫_ℝ := by
      simpa [hsol.1] using is_const_of_deriv_eq_zero hdiff hzero t 0
    rw [inner_sub_left, inner_oeZeroComp_eq_of_mem V hv, inner_oeZeroComp_eq_of_mem V hv,
      hconst, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner _
    (Submodule.sub_mem _ (oeZeroComp_mem V (uσ t)) (oeZeroComp_mem V u₀))))

/-- Strong increment ODE induced by any weak OE solution. -/
theorem deriv_oeDelta_add_smul_eq_zero (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    {N : ℕ} {δ : ℕ → ℝ} {u₀ : E} {uσ : ℝ → E}
    (hsol : IsOEWeakSolution V N δ u₀ uσ) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓN : ℓ ≤ N) (t : ℝ) :
    deriv (fun s ↦ oeDelta V (uσ s) ℓ) t +
      (∑ m ∈ Finset.range (ℓ + 1), δ m) • oeDelta V (uσ t) ℓ = 0 := by
  let d := deriv (fun s ↦ oeDelta V (uσ s) ℓ) t
  have hd : HasDerivAt (fun s ↦ oeDelta V (uσ s) ℓ) d t :=
    (hasDerivAt_oeDelta V ℓ (hsol.2.2.1 t).hasDerivAt).differentiableAt.hasDerivAt
  have hd_mem : d ∈ V ℓ := by
    rw [show d = oeDelta V (deriv uσ t) ℓ from
      (hasDerivAt_oeDelta V ℓ (hsol.2.2.1 t).hasDerivAt).deriv]
    exact oeDelta_mem V hmono (deriv uσ t) ℓ
  have hinner (v : E) (hv : v ∈ V ℓ) :
      ⟪d + (∑ m ∈ Finset.range (ℓ + 1), δ m) • oeDelta V (uσ t) ℓ, v⟫_ℝ = 0 := by
    let w := oeDelta V v ℓ
    have hproj_v : w = v - oeProj V (↑(ℓ - 1)) v := by
      rw [show w = oeDelta V v ℓ from rfl, oeDelta_apply, oeProj_natCast_eq_self_of_mem V hv]
    have hkd (s : ℝ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
        ⟪oeDelta V (uσ s) k, w⟫_ℝ = if k = ℓ then ⟪oeDelta V (uσ s) ℓ, v⟫_ℝ else 0 := by
      split_ifs with hke
      · rw [hke, hproj_v, inner_sub_right,
          inner_oeDelta_eq_zero V hmono (uσ s) hℓ1 (oeProj_natCast_mem V (ℓ - 1) v), sub_zero]
      · exact inner_oeDelta_ne' V hmono (uσ s) v hke (Finset.mem_Icc.mp hk).1 hℓ1
    have hinner_s (s : ℝ) : ⟪uσ s, w⟫_ℝ = ⟪oeDelta V (uσ s) ℓ, v⟫_ℝ := by
      conv_lhs => rw [oeTelescoping V N (uσ s) (hsol.2.1 s)]
      rw [inner_add_left, inner_oeZeroComp_oeDelta V hmono (uσ s) v hℓ1, zero_add, sum_inner,
        Finset.sum_congr rfl (fun k hk ↦ hkd s hk), Finset.sum_ite_eq']
      simp [Finset.mem_Icc.mpr ⟨hℓ1, hℓN⟩]
    have hderiv_w : deriv (fun s ↦ ⟪uσ s, w⟫_ℝ) t = ⟪d, v⟫_ℝ := by
      rw [funext hinner_s]; simpa using (hd.inner ℝ (hasDerivAt_const t v)).deriv
    have hsum_w : ∑ k ∈ Finset.Icc 1 N,
        (∑ m ∈ Finset.range (k + 1), δ m) * ⟪oeDelta V (uσ t) k, w⟫_ℝ =
        (∑ m ∈ Finset.range (ℓ + 1), δ m) * ⟪oeDelta V (uσ t) ℓ, v⟫_ℝ := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hkd t hk], Finset.sum_eq_single ℓ]
      · simp
      · intro k _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hℓ1, hℓN⟩) hnot
    have heq := isOEWeakSolution_weak_simplified V hmono hsol t
      (hmono hℓN (oeDelta_mem V hmono v ℓ))
    rw [hderiv_w, hsum_w] at heq; rwa [inner_add_left, real_inner_smul_left]
  exact inner_self_eq_zero.mp (hinner _ (Submodule.add_mem _ hd_mem
    (Submodule.smul_mem _ _ (oeDelta_mem V hmono (uσ t) ℓ))))

/-- Exponential formula for each increment `Δ_ℓ` of a weak OE solution. -/
theorem oeDelta_of_isOEWeakSolution (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    {N : ℕ} {δ : ℕ → ℝ} {u₀ : E} {uσ : ℝ → E}
    (hsol : IsOEWeakSolution V N δ u₀ uσ) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓN : ℓ ≤ N) (t : ℝ) :
    oeDelta V (uσ t) ℓ = Real.exp (-t * ∑ m ∈ Finset.range (ℓ + 1), δ m) • oeDelta V u₀ ℓ := by
  let c : ℝ := ∑ m ∈ Finset.range (ℓ + 1), δ m
  let g : ℝ → E := fun s ↦ Real.exp (s * c) • oeDelta V (uσ s) ℓ
  have hg_hasDeriv (s : ℝ) : HasDerivAt g 0 s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r * c)) (Real.exp (s * c) * c) s := by
      simpa using ((hasDerivAt_id s).mul_const c).exp
    have h2 : HasDerivAt (fun r : ℝ ↦ oeDelta V (uσ r) ℓ) (-c • oeDelta V (uσ s) ℓ) s := by
      have heq : deriv (fun r ↦ oeDelta V (uσ r) ℓ) s = -c • oeDelta V (uσ s) ℓ := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left
          (deriv_oeDelta_add_smul_eq_zero V hmono hsol hℓ1 hℓN s)
      exact heq ▸ (hasDerivAt_oeDelta V ℓ (hsol.2.2.1 s).hasDerivAt).differentiableAt.hasDerivAt
    have hzero : Real.exp (s * c) • (-c • oeDelta V (uσ s) ℓ) +
        (Real.exp (s * c) * c) • oeDelta V (uσ s) ℓ = 0 := by
      rw [smul_smul, ← add_smul]; simp [mul_comm]
    exact hzero ▸ (h1.smul h2)
  have hg_const : g t = g 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hg_hasDeriv s).differentiableAt) (fun s ↦ (hg_hasDeriv s).deriv) t 0
  have hgt : Real.exp (t * c) • oeDelta V (uσ t) ℓ = oeDelta V u₀ ℓ := by
    rw [← hsol.1]; simpa [g] using hg_const
  calc oeDelta V (uσ t) ℓ
    _ = Real.exp (-t * c + t * c) • oeDelta V (uσ t) ℓ := by simp
    _ = Real.exp (-t * c) • (Real.exp (t * c) • oeDelta V (uσ t) ℓ) := by
        rw [Real.exp_add, smul_smul]
    _ = Real.exp (-t * c) • oeDelta V u₀ ℓ := by rw [hgt]

/-- Uniqueness of the weak-form OE evolution solution. -/
theorem eq_oeFlow_of_isOEWeakSolution (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    {N : ℕ} {δ : ℕ → ℝ} {u₀ : E} {uσ : ℝ → E}
    (hsol : IsOEWeakSolution V N δ u₀ uσ) (t : ℝ) : uσ t = oeFlow V N δ t u₀ := by
  rw [oeTelescoping V N (uσ t) (hsol.2.1 t), oeFlow_apply,
    oeZeroComp_of_isOEWeakSolution V hmono hsol t]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    oeDelta_of_isOEWeakSolution V hmono hsol (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 t

/-- Exact invariance of the `P^0` projection under the OE flow (cell average conservation). -/
theorem oeZeroComp_oeFlow (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    (N : ℕ) (δ : ℕ → ℝ) (τ : ℝ) (u : E) : oeZeroComp V (oeFlow V N δ τ u) = oeZeroComp V u := by
  rw [oeFlow_apply]
  simp_rw [oeZeroComp_apply]
  rw [oeProj_add, oeProj_sum, oeProj_idempotent]
  have hzero : ∑ k ∈ Finset.Icc 1 N,
      oeProj V 0 (Real.exp (-τ * ∑ m ∈ Finset.range (k + 1), δ m) • oeDelta V u k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [oeProj_smul, oeDelta_apply, oeProj_sub,
      oeProj_comp_le V hmono (by omega : (0 : ℤ) ≤ k),
      oeProj_comp_le V hmono (by omega : (0 : ℤ) ≤ ↑(k - 1)), sub_self, smul_zero]
  rw [hzero, add_zero]

theorem inner_oeFlow_eq_of_mem_V0 (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    (N : ℕ) (δ : ℕ → ℝ) (τ : ℝ) (u : E) {v : E} (hv : v ∈ V 0) :
    ⟪oeFlow V N δ τ u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [← inner_oeZeroComp_eq_of_mem V hv, oeZeroComp_oeFlow V hmono N δ τ u,
    inner_oeZeroComp_eq_of_mem V hv]

private lemma norm_sq_add_sum_of_orthogonal (x₀ : E) (s : Finset ℕ) (f : ℕ → E)
    (hx₀ : ∀ k ∈ s, ⟪x₀, f k⟫_ℝ = 0)
    (hpair : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ⟪f j, f k⟫_ℝ = 0) :
    ‖x₀ + ∑ k ∈ s, f k‖ ^ 2 = ‖x₀‖ ^ 2 + ∑ k ∈ s, ‖f k‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hortho : ⟪x₀ + ∑ k ∈ s, f k, f a⟫_ℝ = 0 := by
      rw [inner_add_left, hx₀ a (Finset.mem_insert_self a s), zero_add, sum_inner]
      exact Finset.sum_eq_zero fun k hk ↦ hpair k (Finset.mem_insert_of_mem hk) a
        (Finset.mem_insert_self a s) (fun h ↦ ha (h ▸ hk))
    rw [Finset.sum_insert ha, add_comm (f a), ← add_assoc, norm_add_sq_real, hortho,
      ih (fun k hk ↦ hx₀ k (Finset.mem_insert_of_mem hk))
        (fun j hj k hk hne ↦ hpair j (Finset.mem_insert_of_mem hj) k
          (Finset.mem_insert_of_mem hk) hne),
      Finset.sum_insert ha]
    ring

/-- Pythagorean `L^2` decomposition of the OE flow. -/
theorem norm_sq_oeFlow (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    (N : ℕ) (δ : ℕ → ℝ) (τ : ℝ) (u : E) : ‖oeFlow V N δ τ u‖ ^ 2 = ‖oeZeroComp V u‖ ^ 2 +
      ∑ k ∈ Finset.Icc 1 N,
        Real.exp (-τ * ∑ m ∈ Finset.range (k + 1), δ m) ^ 2 * ‖oeDelta V u k‖ ^ 2 := by
  rw [oeFlow_apply]
  have hpyth := norm_sq_add_sum_of_orthogonal (oeZeroComp V u) (Finset.Icc 1 N)
    (fun k ↦ Real.exp (-τ * ∑ m ∈ Finset.range (k + 1), δ m) • oeDelta V u k)
    (fun k hk ↦ by
      rw [real_inner_smul_right,
        inner_oeZeroComp_oeDelta V hmono u u (Finset.mem_Icc.mp hk).1, mul_zero])
    (fun j hj k hk hne ↦ by
      rw [real_inner_smul_left, real_inner_smul_right,
        inner_oeDelta_ne V hmono u hne (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1,
        mul_zero, mul_zero])
  rw [hpyth]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `L^2` contraction of the OE flow for nonnegative pseudo-time and damping coefficients. -/
theorem norm_oeFlow_le (hmono : ∀ {m n}, m ≤ n → V m ≤ V n)
    (N : ℕ) (δ : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hδ : ∀ m ≤ N, 0 ≤ δ m)
    {u : E} (hu : u ∈ V N) : ‖oeFlow V N δ τ u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_oeFlow V hmono]
  have hu_sq : ‖u‖ ^ 2 = ‖oeZeroComp V u‖ ^ 2 + ∑ k ∈ Finset.Icc 1 N, ‖oeDelta V u k‖ ^ 2 := by
    have h0 := norm_sq_oeFlow V hmono N δ 0 u; rw [oeFlow_zero V N δ hu] at h0; simpa using h0
  rw [hu_sq, add_le_add_iff_left]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range (k + 1), δ m :=
    Finset.sum_nonneg fun m hm ↦ hδ m (by have := Finset.mem_range.mp hm; omega)
  have hexp_le : Real.exp (-τ * ∑ m ∈ Finset.range (k + 1), δ m) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_sq : Real.exp (-τ * ∑ m ∈ Finset.range (k + 1), δ m) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-τ * ∑ m ∈ Finset.range (k + 1), δ m)]
  exact mul_le_of_le_one_left (sq_nonneg _) hexp_sq

end EvolutionIVP

section NonVacuity

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with
`V 0 = span {!₂[1, 0]}` and `V 1 = ⊤`, verifying strict nesting, weak-form OE solvability,
`V 0` conservation, `L^2` contraction, and nontrivial damping. -/
theorem oe_nonvacuous_witness :
    ∃ (V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : ∀ m, (V m).HasOrthogonalProjection)
      (δ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)),
      V 0 = Submodule.span ℝ {!₂[(1 : ℝ), 0]} ∧ V 1 = ⊤ ∧
      (∀ {m n}, m ≤ n → V m ≤ V n) ∧ u₀ ∈ V 1 ∧
      IsOEWeakSolution V 1 δ u₀ (fun τ ↦ oeFlow V 1 δ τ u₀) ∧
      oeZeroComp V (oeFlow V 1 δ 1 u₀) = oeZeroComp V u₀ ∧
      ‖oeFlow V 1 δ 1 u₀‖ ≤ ‖u₀‖ ∧ oeFlow V 1 δ 1 u₀ ≠ u₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun m ↦ if m = 0 then Submodule.span ℝ {e₀} else ⊤
  have hmono : ∀ {m n}, m ≤ n → V m ≤ V n := fun {_ _} hmn ↦ by
    simp only [V]; split_ifs <;> first | exact le_rfl | exact le_top | omega
  let δ : ℕ → ℝ := fun _ ↦ 1
  let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 4]
  have hu₀ : u₀ ∈ V 1 := by simp [V]
  refine ⟨V, fun _ ↦ inferInstance, δ, u₀, ?_, ?_, hmono, hu₀,
    oeFlow_isOEWeakSolution V hmono 1 δ hu₀, oeZeroComp_oeFlow V hmono 1 δ 1 u₀,
    norm_oeFlow_le V hmono 1 δ zero_le_one (fun _ _ ↦ zero_le_one) hu₀, ?_⟩
  · simp [V, e₀]
  · simp [V]
  · intro heq
    have hV0_mem : (3 : ℝ) • e₀ ∈ V 0 :=
      Submodule.smul_mem _ _ (by simp [V, Submodule.mem_span_singleton_self])
    have hV0_ortho : ∀ w ∈ V 0, ⟪u₀ - (3 : ℝ) • e₀, w⟫_ℝ = 0 := by
      intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (by simpa [V] using hw)
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, star_trivial, e₀, u₀]
      norm_num
    have hV0_proj : (V 0).starProjection u₀ = (3 : ℝ) • e₀ :=
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero hV0_mem hV0_ortho
    have hV1_proj : (V 1).starProjection u₀ = u₀ := Submodule.starProjection_eq_self_iff.mpr hu₀
    have hdelta1 : oeDelta V u₀ 1 = u₀ - (3 : ℝ) • e₀ := by
      rw [oeDelta_apply, oeProj_natCast, oeProj_natCast, Nat.sub_self, hV1_proj, hV0_proj]
    have hflow1 : oeFlow V 1 δ 1 u₀ = (3 : ℝ) • e₀ + Real.exp (-2 : ℝ) • (u₀ - (3 : ℝ) • e₀) := by
      rw [oeFlow_apply, Finset.Icc_self, Finset.sum_singleton, oeZeroComp_apply, oeProj_zero,
        hV0_proj, hdelta1]
      norm_num [δ, Finset.sum_range_succ]
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (hflow1.symm.trans heq)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e₀, u₀] at hcoord
    norm_num at hcoord

end NonVacuity

end Papers.arxiv_2602_16732
