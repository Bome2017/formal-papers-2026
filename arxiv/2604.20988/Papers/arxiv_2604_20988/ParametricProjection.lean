module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.Basic
public import Papers.arxiv_2604_20988.PiecewiseSmooth
import PaperLib.Optimization.NonlinearProgramming.AbadieCQ
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Parametric Projection Regularity under MFCQ and CRCQ

Parametric variational inequality and projection regularity results underlying Chapter 4
under standard Lean axioms: Carathéodory conic reduction, calculus and KKT matrix helpers,
MFCQ local feasibility, KKT existence, and projection continuity, and `PC¹` parametric
projection regularity under MFCQ and CRCQ.

## Source correspondence

- `ch4.tex`: Sections 1.5–1.6.

## Formalization Notes

None.
-/

public section

open Filter Set Metric Matrix
open GameTheory (IsVariationalInequalitySol hilbertProjection hilbertProjection_mem
  inner_hilbertProjection_le_zero isVariationalInequalitySol_iff_hilbertProjection_eq)
open InnerProductSpace (toDual toDual_apply_apply)
open Finset (mem_filter sum_congr sum_subset sum_coe_sort sum_sub_distrib sum_add_distrib
  sum_neg_distrib smul_sum mul_sum sum_eq_zero single_le_sum sum_nonneg sum_le_sum
  sum_bij card_erase_lt_of_mem card_eq_zero notMem_empty exists_min_image mem_erase
  sum_filter_add_sum_filter_not mem_univ subset_univ univ_nonempty)
open ContinuousLinearMap (coe_id' coe_coe proj_apply smulRight_apply fst snd inr compL)
open Submodule (span)
open FunLike (coe_add coe_sub coe_sum coe_smul)
open WithLp (ofLp_add ofLp_sum ofLp_smul)
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2604_20988

local notation "Euc(" k ")" => EuclideanSpace ℝ (Fin k)
local notation "idL" => ContinuousLinearMap.id ℝ
local notation "eUnit" => EuclideanSpace.single
local notation "gradY(" f ", " x ", " y ")" => ∇ (fun z ↦ f (x, z)) y
local notation "hessY(" f ", " x ", " y ")" => fderiv ℝ (fun z ↦ ∇ (fun w ↦ f (x, w)) z) y
local notation "projCLM(" J ", " j ")" => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) j
local notation "LCS(" g ", " x ")" => lowerConstraintSet g x
local notation "SCOC(" F ", " g ", " x ", " y ")" => scocIndexFamilies F g x y
local notation "LMS(" F ", " g ", " x ", " y ")" => lowerMultiplierSet F g x y
local notation "ACS(" g ", " x ", " y ")" => activeConstraintSet g x y
local notation "basisM(" m ")" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin m) ℝ)
local notation "VI" => IsVariationalInequalitySol
local notation "hProj" => hilbertProjection
local notation "kktOM" => kktOrientationMatrix

/-! ### 1. Carathéodory Conic Reduction and Calculus/Matrix Helpers -/

/-- **Carathéodory conic reduction**: any finite nonnegative linear combination reduces to a
nonnegative combination on a linearly independent subset of its support. -/
theorem exists_linearIndependent_conic_combination_local {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype ι] (a : ι → V) (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∃ lam' : ι → ℝ, (∀ i, 0 ≤ lam' i) ∧ (∀ i, lam' i ≠ 0 → lam i ≠ 0) ∧
      (∑ i, lam' i • a i = ∑ i, lam i • a i) ∧
      LinearIndependent ℝ (fun i : {i : ι // lam' i ≠ 0} ↦ a i.1) := by
  classical
  let S (ν : ι → ℝ) : Finset ι := Finset.univ.filter fun i ↦ ν i ≠ 0
  suffices h : ∀ (k : ℕ) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) → (S μ).card ≤ k →
      ∃ μ' : ι → ℝ, (∀ i, 0 ≤ μ' i) ∧ (∀ i, μ' i ≠ 0 → μ i ≠ 0) ∧
        (∑ i, μ' i • a i = ∑ i, μ i • a i) ∧
        LinearIndependent ℝ (fun i : {i : ι // μ' i ≠ 0} ↦ a i.1) from h _ lam hlam le_rfl
  intro k; induction k with
  | zero =>
    intro μ hμ hc; have h0 : ∀ i, μ i = 0 := fun i ↦ by_contra fun hne ↦ notMem_empty i <|
      (card_eq_zero.mp (Nat.le_zero.mp hc)) ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
    exact ⟨μ, hμ, fun _ h ↦ h, rfl,
      Fintype.linearIndependent_iff.mpr fun _ _ i ↦ (i.2 (h0 i.1)).elim⟩
  | succ k ih =>
    intro μ hμ hc; by_cases hli : LinearIndependent ℝ (fun i : {i : ι // μ i ≠ 0} ↦ a i.1)
    · exact ⟨μ, hμ, fun _ h ↦ h, rfl, hli⟩
    · rw [Fintype.linearIndependent_iff] at hli; push Not at hli; rcases hli with ⟨c, hcs, j₀, hj₀⟩
      have ⟨c', hc's, j₁, hj₁⟩ : ∃ c' : {i : ι // μ i ≠ 0} → ℝ, (∑ j, c' j • a j.1 = 0) ∧
          ∃ j, 0 < c' j := (lt_or_gt_of_ne hj₀).elim
        (fun h ↦ ⟨-c, by simp [neg_smul, sum_neg_distrib, hcs], j₀, neg_pos.mpr h⟩)
        (fun h ↦ ⟨c, hcs, j₀, h⟩)
      rcases exists_min_image (Finset.univ.filter fun j : {i : ι // μ i ≠ 0} ↦ 0 < c' j)
        (fun j ↦ μ j.1 / c' j) ⟨j₁, mem_filter.mpr ⟨mem_univ _, hj₁⟩⟩ with ⟨jS, hjSP, hjS_min⟩
      have hcS : 0 < c' jS := (mem_filter.mp hjSP).2; let t := μ jS.1 / c' jS
      have ht_pos : 0 < t := div_pos (lt_of_le_of_ne (hμ jS.1) (Ne.symm jS.2)) hcS
      let μ₁ : ι → ℝ := fun i ↦ if h : μ i ≠ 0 then μ i - t * c' ⟨i, h⟩ else 0
      have hμ₁_nn : ∀ i, 0 ≤ μ₁ i := fun i ↦ by
        dsimp only [μ₁]; split_ifs with h
        · by_cases hc : 0 < c' ⟨i, h⟩
          · linarith [(le_div_iff₀ hc).mp (hjS_min ⟨i, h⟩ (mem_filter.mpr ⟨mem_univ _, hc⟩))]
          · linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le (le_of_not_gt hc), hμ i]
        · exact le_rfl
      have hμ₁_supp : ∀ i, μ₁ i ≠ 0 → μ i ≠ 0 := fun i hi ↦ by
        dsimp only [μ₁] at hi; split_ifs at hi with h
        · exact h
        · exact (hi rfl).elim
      have hcard₁ : (S μ₁).card ≤ k := by
        have := card_erase_lt_of_mem (s := S μ) (mem_filter.mpr ⟨mem_univ _, jS.2⟩)
        have := Finset.card_le_card (show S μ₁ ⊆ (S μ).erase jS.1 from fun i hi ↦ mem_erase.mpr
          ⟨fun h ↦ (mem_filter.mp hi).2 (by simp [h, μ₁, jS.2, t, div_mul_cancel₀ _ hcS.ne']),
            mem_filter.mpr ⟨mem_univ _, hμ₁_supp i (mem_filter.mp hi).2⟩⟩); omega
      have hsum₁ : ∑ i, μ₁ i • a i = ∑ i, μ i • a i := by
        have hdiff : ∑ i : ι, (μ i - μ₁ i) • a i = t • ∑ j : {i : ι // μ i ≠ 0}, c' j • a j.1 := by
          rw [smul_sum, ← sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ μ i ≠ 0),
            sum_eq_zero (s := Finset.univ.filter fun i : ι ↦ ¬ μ i ≠ 0) fun i hi ↦ by
              have hmi := not_not.mp (mem_filter.mp hi).2
              simp [hmi, show μ₁ i = 0 by by_contra hne; exact hμ₁_supp i hne hmi], add_zero]
          exact sum_bij (fun i hi ↦ ⟨i, (mem_filter.mp hi).2⟩) (fun _ _ ↦ mem_univ _)
            (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
            (fun j _ ↦ ⟨j.1, mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩)
            fun i hi ↦ by simp [μ₁, (mem_filter.mp hi).2, mul_smul]
        rw [hc's, smul_zero] at hdiff
        exact (sub_eq_zero.mp (by rw [← sum_sub_distrib]; simpa [sub_smul] using hdiff)).symm
      rcases ih μ₁ hμ₁_nn hcard₁ with ⟨μ', h1, h2, h3, h4⟩
      exact ⟨μ', h1, fun i hi ↦ hμ₁_supp i (h2 i hi), h3.trans hsum₁, h4⟩

/-- Any sequence into a finite type admits a constant strictly increasing subsequence. -/
theorem exists_constant_subseq {κ : Type*} [Finite κ] (f : ℕ → κ) :
    ∃ (k : κ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ r, f (φ r) = k := by
  have ⟨k, hk⟩ : ∃ k : κ, {r : ℕ | f r = k}.Infinite := by
    by_contra h; push Not at h
    exact infinite_univ ((finite_iUnion fun k ↦ h k).subset fun r _ ↦ mem_iUnion.mpr ⟨f r, rfl⟩)
  refine ⟨k, Nat.rec hk.nonempty.some fun _ r ↦ (hk.exists_gt r).choose,
    strictMono_nat_of_lt_succ fun r ↦ (hk.exists_gt _).choose_spec.2,
    fun r ↦ by cases r <;> [exact hk.nonempty.some_mem; exact (hk.exists_gt _).choose_spec.1]⟩

private lemma tendsto_one_div {α : Type*} [PseudoMetricSpace α] {p : ℕ → α} {p₀ : α}
    (hp : ∀ k : ℕ, dist (p k) p₀ < 1 / ((k : ℝ) + 1)) : Tendsto p atTop (𝓝 p₀) :=
  tendsto_atTop.mpr fun _ hδ ↦ let ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    ⟨N, fun k hk ↦ (hp k).trans (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) hN)⟩

/-- Summing a weighted family over a finset containing its support equals the full sum. -/
theorem sum_subtype_eq_univ_of_support {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module ℝ V]
    (J : Finset ι) (lam : ι → ℝ) (v : ι → V) (hsupp : ∀ i, lam i ≠ 0 → i ∈ J) :
    ∑ j : J, lam j.1 • v j.1 = ∑ i : ι, lam i • v i :=
  (sum_coe_sort J (fun i ↦ lam i • v i)).trans (sum_subset (subset_univ J) fun i _ hi ↦ by
    have : lam i = 0 := by_contra fun hne ↦ hi (hsupp i hne); simp [this])

private lemma kktOM_eq {m : ℕ} {J : Type*} (H : Matrix (Fin m) (Fin m) ℝ)
    (G : Matrix (Fin m) J ℝ) : kktOM H G = fromBlocks H G (-Gᵀ) 0 := rfl

/-- A function differentiable at `(x, y)` is differentiable in its second variable at `y`. -/
theorem differentiableAt_snd_of_differentiableAt {n m : ℕ} {E₃ : Type*} [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] {f : Euc(n) × Euc(m) → E₃} {x : Euc(n)} {y : Euc(m)}
    (hf : DifferentiableAt ℝ f (x, y)) : DifferentiableAt ℝ (fun z ↦ f (x, z)) y :=
  hf.comp y ((differentiableAt_const x).prodMk differentiableAt_id)

private noncomputable def dualInv (m : ℕ) : StrongDual ℝ Euc(m) →L[ℝ] Euc(m) :=
  (toDual ℝ Euc(m)).symm.toLinearMap.mkContinuous 1 fun _ ↦ by simp

/-- For a `C²` scalar function `f (x, y)`, the partial gradient `(x, y) ↦ ∇_y f(x, y)` is `C¹`. -/
theorem contDiff_grad_snd {n m : ℕ} {f : Euc(n) × Euc(m) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : Euc(n) × Euc(m) ↦ gradY(f, p.1, p.2)) := by
  let T := (dualInv m).comp ((compL ℝ Euc(m) (Euc(n) × Euc(m)) ℝ).flip (inr ℝ Euc(n) Euc(m)))
  rw [show (fun p : Euc(n) × Euc(m) ↦ gradY(f, p.1, p.2)) = T ∘ fderiv ℝ f from funext fun p ↦ by
    have hfd : HasFDerivAt (fun z ↦ f (p.1, z)) ((fderiv ℝ f p).comp (inr ℝ Euc(n) Euc(m))) p.2 :=
      (hf.differentiable (by norm_num) p).hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa [T, dualInv] using hfd)).gradient]
  exact T.contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))

/-- The partial Fréchet derivative of a `C²` scalar function `f (x, ·)` is the Riesz dual of its
gradient. -/
theorem hasFDerivAt_snd_toDual_grad {n m : ℕ} {f : Euc(n) × Euc(m) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Euc(n)) (y : Euc(m)) :
    HasFDerivAt (fun z ↦ f (x, z)) (toDual ℝ Euc(m) (gradY(f, x, y))) y :=
  hasGradientAt_iff_hasFDerivAt.mp
    (differentiableAt_snd_of_differentiableAt
      (hf.differentiable (by norm_num) (x, y))).hasGradientAt

private lemma grad_eq_dualInv {m : ℕ} {h : Euc(m) → ℝ} (hh : ContDiff ℝ 2 h) :
    ∇ h = dualInv m ∘ fderiv ℝ h := funext fun z ↦ (hasGradientAt_iff_hasFDerivAt.mpr
      (((toDual ℝ Euc(m)).apply_symm_apply _).symm ▸
        (hh.differentiable (by norm_num) z).hasFDerivAt)).gradient
private lemma hess_symm {m : ℕ} {h : Euc(m) → ℝ} (hh : ContDiff ℝ 2 h) (y : Euc(m)) :
    (fderiv ℝ (∇ h) y).toLinearMap.IsSymmetric := fun u w ↦ by
  have h1 := hh.fderiv_right (m := 1) (by norm_num)
  have hfd : HasFDerivAt (∇ h) ((dualInv m).comp (fderiv ℝ (fderiv ℝ h) y)) y :=
    grad_eq_dualInv hh ▸
      (dualInv m).hasFDerivAt.comp y (h1.differentiable one_ne_zero y).hasFDerivAt
  have hL : ∀ L : StrongDual ℝ Euc(m), ∀ v, ⟪dualInv m L, v⟫_ℝ = L v := fun L v ↦ by
    change ⟪(toDual ℝ Euc(m)).symm L, v⟫_ℝ = L v; simp
  rw [hfd.fderiv]; simp only [coe_coe, ContinuousLinearMap.comp_apply]; rw [hL, real_inner_comm, hL]
  exact second_derivative_symmetric (fun z ↦ (hh.differentiable (by norm_num) z).hasFDerivAt)
    (h1.differentiable one_ne_zero y).hasFDerivAt u w
private lemma conv_line {m : ℕ} {h : Euc(m) → ℝ} (hconv : ConvexOn ℝ univ h) (y u : Euc(m)) :
    ConvexOn ℝ univ (fun t : ℝ ↦ h (y + t • u)) :=
  ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
    have haff : y + (a * s + b * t) • u = a • (y + s • u) + b • (y + t • u) := by
      calc y + (a * s + b * t) • u = (a + b) • y + (a * s + b * t) • u := by rw [hab, one_smul]
        _ = a • (y + s • u) + b • (y + t • u) := by module
    simpa only [haff, smul_eq_mul] using hconv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
private lemma hess_psd {m : ℕ} {h : Euc(m) → ℝ} (hh : ContDiff ℝ 2 h)
    (hconv : ConvexOn ℝ univ h) (y u : Euc(m)) : 0 ≤ ⟪fderiv ℝ (∇ h) y u, u⟫_ℝ := by
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ h (y + s • u)) ⟪∇ h (y + t • u), u⟫_ℝ t :=
    fun t ↦ by simpa [Function.comp_def, toDual_apply_apply] using (hasGradientAt_iff_hasFDerivAt.mp
      (hh.differentiable (by norm_num) _).hasGradientAt).comp_hasDerivAt t (by
        simpa using (hasDerivAt_const t y).fun_add ((hasDerivAt_id t).smul_const u))
  have hmono : Monotone (deriv (fun s : ℝ ↦ h (y + s • u))) := by
    simpa [monotoneOn_univ] using
      (conv_line hconv y u).monotoneOn_deriv fun t _ ↦ (hφ t).differentiableAt
  have hgrad_c1 : ContDiff ℝ 1 (∇ h) := grad_eq_dualInv hh ▸
    (dualInv m).contDiff.comp (hh.fderiv_right (m := 1) (by norm_num))
  have hdir := HasFDerivAt.hasDirDerivAt ((toDual ℝ Euc(m) u).hasFDerivAt.comp y
    (hgrad_c1.differentiable one_ne_zero y).hasFDerivAt) u; rw [hasDirDerivAt_def] at hdir
  refine ge_of_tendsto (show Tendsto (fun t : ℝ ↦ t⁻¹ • (deriv (fun s : ℝ ↦ h (y + s • u)) t -
      deriv (fun s : ℝ ↦ h (y + s • u)) 0)) (𝓝[>] 0) (𝓝 ⟪fderiv ℝ (∇ h) y u, u⟫_ℝ) by
    simpa [show deriv (fun s : ℝ ↦ h (y + s • u)) = fun t ↦ ⟪∇ h (y + t • u), u⟫_ℝ from
      funext fun t ↦ (hφ t).deriv, toDual_apply_apply, real_inner_comm] using hdir) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using
    mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono ht.le))
private lemma grad_subgrad {m : ℕ} {h : Euc(m) → ℝ} (hd : ∀ z, DifferentiableAt ℝ h z)
    (hconv : ConvexOn ℝ univ h) (y z : Euc(m)) : h y + ⟪∇ h y, z - y⟫_ℝ ≤ h z := by
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • (z - y)) (z - y) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) y).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (z - y))
  have hφ : HasDerivAt (fun t : ℝ ↦ h (y + t • (z - y))) ⟪∇ h y, z - y⟫_ℝ 0 := by
    simpa [Function.comp_def, toDual_apply_apply] using
      ((by simpa using hasGradientAt_iff_hasFDerivAt.mp (hd y).hasGradientAt :
        HasFDerivAt h (toDual ℝ Euc(m) (∇ h y)) (y + (0 : ℝ) • (z - y))).comp_hasDerivAt 0 hγ)
  have hle := (conv_line hconv y (z - y)).deriv_le_slope (mem_univ 0) (mem_univ 1)
    zero_lt_one hφ.differentiableAt; rw [hφ.deriv, slope_def_field] at hle
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one, add_sub_cancel] at hle; linarith

/-- Linear independence of a finite family is preserved by any family spanning a subspace of equal
rank. -/
theorem linearIndependent_of_rank_eq {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {J : Finset ι} {f g : ι → V}
    (hli : LinearIndependent ℝ (fun j : J ↦ f j.1))
    (hrank : Module.rank ℝ (span ℝ (f '' (J : Set ι))) =
      Module.rank ℝ (span ℝ (g '' (J : Set ι)))) : LinearIndependent ℝ (fun j : J ↦ g j.1) := by
  have hfin_eq : Module.finrank ℝ (span ℝ (f '' (J : Set ι))) =
      Module.finrank ℝ (span ℝ (g '' (J : Set ι))) := Nat.cast_injective (R := Cardinal)
    ((Module.finrank_eq_rank ℝ _).trans (hrank.trans (Module.finrank_eq_rank ℝ _).symm))
  rw [← show range (fun j : J ↦ f j.1) = f '' (J : Set ι) by ext; simp, finrank_span_eq_card hli,
    ← show range (fun j : J ↦ g j.1) = g '' (J : Set ι) by ext; simp] at hfin_eq
  let S := span ℝ (range (fun j : J ↦ g j.1))
  let bg : J → S := fun j ↦ ⟨g j.1, Submodule.subset_span (mem_range_self j)⟩
  let φ : (J → ℝ) →ₗ[ℝ] S := Fintype.linearCombination ℝ bg
  have hinj : Function.Injective φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simpa [Module.finrank_pi, S] using hfin_eq)).mpr fun v ↦
      let ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp v.2
      ⟨fun j ↦ c j, Subtype.ext (by
        simpa [φ, Fintype.linearCombination_apply, bg, Finsupp.sum_fintype] using hc)⟩
  exact Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    simp [hinj ((Subtype.ext (by simpa [φ, Fintype.linearCombination_apply, bg] using hc) :
      φ c = 0).trans (map_zero φ).symm)]
private lemma det_kktOM_pos {m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {Q : Matrix (Fin m) (Fin m) ℝ} {G : Matrix (Fin m) J ℝ}
    (hQ : Q.PosDef) (hG : LinearIndependent ℝ (fun j : J ↦ Gᵀ j)) : 0 < (kktOM Q G).det := by
  have hQp := hQ.det_pos
  let _ : Invertible Q := invertibleOfIsUnitDet Q (isUnit_iff_ne_zero.mpr hQp.ne')
  rw [kktOM_eq, det_fromBlocks₁₁, invOf_eq_nonsing_inv Q]
  simp only [Matrix.neg_mul, sub_neg_eq_add, zero_add]
  have hB_inj : Function.Injective (fun v : J → ℝ ↦ v ᵥ* Gᵀ) := fun v₁ v₂ hv ↦ by
    dsimp only at hv; have h0 : (v₁ - v₂) ᵥ* Gᵀ = 0 := by rw [sub_vecMul, hv, sub_self]
    funext j; exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hG) (v₁ - v₂) (by
      ext a; simpa [vecMul, dotProduct, Finset.sum_apply, mul_comm] using congr_fun h0 a) j)
  exact mul_pos hQp (by simpa [conjTranspose_eq_transpose_of_trivial]
    using hQ.inv.mul_mul_conjTranspose_same hB_inj : (Gᵀ * Q⁻¹ * G).PosDef).det_pos

/-! ### 2. MFCQ Local Feasibility, KKT Existence, and Projection Continuity -/

variable {n m : ℕ} {ι : Type*} {g : ι → Euc(n) × Euc(m) → ℝ} {F : Euc(n) × Euc(m) → Euc(m)}
  {xBar : Euc(n)} {yBar : Euc(m)}

private abbrev CProps (g : ι → Euc(n) × Euc(m) → ℝ) (x : Euc(n)) : Prop :=
  (LCS(g, x)).Nonempty ∧ IsComplete (LCS(g, x)) ∧ Convex ℝ (LCS(g, x))
private abbrev ProjEq (g : ι → Euc(n) × Euc(m) → ℝ) (U₀ : Set Euc(n))
    (proj : Euc(n) × Euc(m) → Euc(m)) : Prop :=
  ∀ x ∈ U₀, ∀ hne hcomp hcvx v, proj (x, v) = hProj (LCS(g, x)) hne hcomp hcvx v
private lemma lcs_cc (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y))) (x : Euc(n)) :
    IsComplete (LCS(g, x)) ∧ Convex ℝ (LCS(g, x)) :=
  ⟨IsClosed.isComplete (by
      rw [show lowerConstraintSet g x = ⋂ i : ι, {y | g i (x, y) ≤ 0} by ext y; simp]
      exact isClosed_iInter fun i ↦ isClosed_le
        ((hg i).continuous.comp (continuous_const.prodMk continuous_id)) continuous_const),
    fun y₁ hy₁ y₂ hy₂ a b ha hb hab i ↦ by
      have hle := (hconv i x).2 (mem_univ y₁) (mem_univ y₂) ha hb hab
      simp only [smul_eq_mul] at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos ha (hy₁ i),
        mul_nonpos_of_nonneg_of_nonpos hb (hy₂ i)]⟩

/-- KKT equivalence for variational inequalities on `lowerConstraintSet g x` under MFCQ. -/
theorem isVariationalInequalitySol_lowerConstraintSet_iff_kkt_of_mfcq [Fintype ι]
    {G : Euc(m) → Euc(m)} {x : Euc(n)} {y : Euc(m)} (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun z ↦ g i (x, z))) (hy : y ∈ LCS(g, x))
    (hMFCQ : HasLowerMFCQ g x y) :
    VI (LCS(g, x)) G y ↔ ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧
      G y + ∑ i, lam i • gradY(g i, x, y) = 0 ∧ ∀ i, lam i * g i (x, y) = 0 := by
  let P : Optimization.NonlinearProgram Euc(m) (Fin 0) ι :=
    ⟨fun _ ↦ 0, Fin.elim0, fun i z ↦ -g i (x, z)⟩
  have hgi_c1 : ∀ i, ContDiffAt ℝ 1 (fun z ↦ g i (x, z)) y := fun i ↦
    ((hg i).of_le (by norm_num)).contDiffAt.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hP_mfcq : P.HasMFCQ y := (P.hasMFCQ_iff_gradient y).mpr
    ⟨Fintype.linearIndependent_iff.mpr fun _ _ i ↦ Fin.elim0 i, by
      rcases hMFCQ with ⟨d, hd⟩; refine ⟨d, fun i ↦ Fin.elim0 i, fun j hj ↦ ?_⟩
      have h1 := (hasFDerivAt_snd_toDual_grad (hg j) x y).fun_neg; rw [← map_neg] at h1
      simpa [P, (hasGradientAt_iff_hasFDerivAt.2 h1).gradient, inner_neg_left] using
        hd j (mem_activeConstraintSet_iff.mpr (neg_eq_zero.mp hj))⟩
  have hP_acq := hP_mfcq.hasACQ_of_contDiffAt ⟨fun i ↦ Fin.elim0 i, fun i ↦ neg_nonneg.2 (hy i)⟩
    (fun i ↦ Fin.elim0 i) (fun j ↦ (hgi_c1 j).neg)
  rw [Optimization.isVariationalInequalitySol_iff_exists_kkt_upper_of_eq_of_hasACQ
    (fun i z ↦ g i (x, z)) (fun j : Fin 0 ↦ (Fin.elim0 j : Euc(m) → ℝ))
    (by ext z; simp [mem_lowerConstraintSet_iff]) (lcs_cc hg hconv x).2
    hy (fun i ↦ (hgi_c1 i).differentiableAt one_ne_zero) (fun j ↦ Fin.elim0 j) hP_acq (G := G)]
  exact ⟨fun ⟨lam, _, hnn, hcomp, hstat⟩ ↦ ⟨lam, hnn, by simpa using hstat, hcomp⟩,
    fun ⟨lam, hnn, hstat, hcomp⟩ ↦ ⟨lam, Fin.elim0, hnn, hcomp, by simpa using hstat⟩⟩

/-- Under MFCQ and convexity of `g i (xBar, ·)`, `lowerMultiplierSet F g xBar yBar` is nonempty. -/
theorem lowerMultiplierSet_nonempty_of_mfcq [Fintype ι] (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun z ↦ g i (x, z)))
    (hVI : VI (LCS(g, xBar)) (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar) : (LMS(F, g, xBar, yBar)).Nonempty :=
  (isVariationalInequalitySol_lowerConstraintSet_iff_kkt_of_mfcq hg hconv hVI.1 hMFCQ).mp hVI

/-- Under MFCQ and convexity of `g i (xBar, ·)`, `scocIndexFamilies F g xBar yBar` is nonempty. -/
theorem scocIndexFamilies_nonempty_of_mfcq [Fintype ι] (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun z ↦ g i (x, z)))
    (hVI : VI (LCS(g, xBar)) (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar) : (SCOC(F, g, xBar, yBar)).Nonempty := by
  classical
  rcases lowerMultiplierSet_nonempty_of_mfcq hg hconv hVI hMFCQ with ⟨lam, hnn, hstat, hcomp⟩
  rcases exists_linearIndependent_conic_combination_local (fun i ↦ gradY(g i, xBar, yBar))
    lam hnn with ⟨lam', hnn', hsupp, hsum, hli⟩
  let J : Finset ι := Finset.univ.filter fun i ↦ lam' i ≠ 0
  refine ⟨J, fun i hi ↦ (mul_eq_zero.mp (hcomp i)).resolve_left (hsupp i (mem_filter.mp hi).2),
    ⟨lam', ⟨hnn', by simpa [hsum] using hstat, fun i ↦ by
      by_cases hi : lam' i = 0; · simp [hi]
      · simp [(mul_eq_zero.mp (hcomp i)).resolve_left (hsupp i hi)]⟩,
      fun i hi ↦ mem_filter.mpr ⟨mem_univ _, hi⟩⟩,
    hli.comp (fun j : J ↦ ⟨j.1, (mem_filter.mp j.2).2⟩) fun _ _ h ↦
      Subtype.ext (congrArg (fun x : {i : ι // lam' i ≠ 0} ↦ x.1) h)⟩
private lemma slater_mfcq [Fintype ι] (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun z ↦ g i (x, z))) {x : Euc(n)} {y y_s : Euc(m)} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hys : ∀ i, g i (x, y_s) ≤ -δ₀) :
    HasLowerMFCQ g x y ∧ ∀ (v_op : Euc(m)) (lam : ι → ℝ), (∀ i, 0 ≤ lam i) →
      v_op + ∑ i, lam i • gradY(g i, x, y) = 0 → (∀ i, lam i * g i (x, y) = 0) →
      δ₀ * ∑ i, lam i ≤ ‖v_op‖ * ‖y_s - y‖ := by
  have hsubg : ∀ i, g i (x, y) + ⟪gradY(g i, x, y), y_s - y⟫_ℝ ≤ g i (x, y_s) := fun i ↦
    grad_subgrad (fun z ↦ differentiableAt_snd_of_differentiableAt
      ((hg i).differentiable (by norm_num) (x, z))) (hconv i x) y y_s
  refine ⟨⟨y_s - y, fun i hi ↦ by linarith [hsubg i, hys i, show g i (x, y) = 0 from hi]⟩,
    fun v_op lam hnn hstat hcomp ↦ ?_⟩
  have hinner : ⟪v_op, y_s - y⟫_ℝ + ∑ i, lam i * ⟪gradY(g i, x, y), y_s - y⟫_ℝ = 0 := by
    simpa [inner_add_left, sum_inner, real_inner_smul_left] using
      (by rw [hstat, inner_zero_left] : ⟪v_op + ∑ i, lam i • gradY(g i, x, y), y_s - y⟫_ℝ = 0)
  exact (calc δ₀ * ∑ i, lam i = ∑ i, δ₀ * lam i := mul_sum _ _ _
    _ ≤ ∑ i, -(lam i * ⟪gradY(g i, x, y), y_s - y⟫_ℝ) := sum_le_sum fun i _ ↦ by
        by_cases hi : lam i = 0; · simp [hi]
        · have hg0 := (mul_eq_zero.mp (hcomp i)).resolve_left hi
          linarith [mul_le_mul_of_nonneg_right
            (show δ₀ ≤ -⟪gradY(g i, x, y), y_s - y⟫_ℝ by linarith [hsubg i, hys i]) (hnn i)]
    _ = ⟪v_op, y_s - y⟫_ℝ := by rw [sum_neg_distrib]; linarith).trans (real_inner_le_norm _ _)
private lemma contAt_proj_slater [Finite ι] {U₀ : Set Euc(n)} {y_s : Euc(m)} {δ₀ : ℝ}
    {proj : Euc(n) × Euc(m) → Euc(m)} (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y))) (hδ₀ : 0 < δ₀) (hUo : IsOpen U₀)
    (hys : ∀ x ∈ U₀, ∀ i : ι, g i (x, y_s) ≤ -δ₀) (hCp : ∀ x ∈ U₀, CProps g x)
    (hpe : ProjEq g U₀ proj) {p₀ : Euc(n) × Euc(m)} (hp₀ : p₀.1 ∈ U₀) : ContinuousAt proj p₀ := by
  have hmem : ∀ x ∈ U₀, ∀ v, proj (x, v) ∈ LCS(g, x) := fun x hx v ↦
    (hpe x hx (hCp x hx).1 (hCp x hx).2.1 (hCp x hx).2.2 v).symm ▸ hilbertProjection_mem _ _ _ _ _
  have hsq : ∀ x ∈ U₀, ∀ v, ∀ y ∈ LCS(g, x),
      ‖v - proj (x, v)‖ ^ 2 + ‖y - proj (x, v)‖ ^ 2 ≤ ‖v - y‖ ^ 2 := fun x hx v y hy ↦ by
    have hin : ⟪v - proj (x, v), y - proj (x, v)⟫_ℝ ≤ 0 := (hpe x hx (hCp x hx).1 (hCp x hx).2.1
      (hCp x hx).2.2 v).symm ▸ inner_hilbertProjection_le_zero _ _ _ v hy
    have h1 : ‖v - y‖ ^ 2 = ‖v - proj (x, v)‖ ^ 2 -
        2 * ⟪v - proj (x, v), y - proj (x, v)⟫_ℝ + ‖y - proj (x, v)‖ ^ 2 := by
      rw [show v - y = (v - proj (x, v)) - (y - proj (x, v)) by abel, norm_sub_sq_real]
    linarith
  have hle_p : ∀ x ∈ U₀, ∀ v, ∀ y ∈ LCS(g, x), ‖v - proj (x, v)‖ ≤ ‖v - y‖ := fun x hx v y hy ↦ by
    nlinarith [hsq x hx v y hy, norm_nonneg (v - proj (x, v)), norm_nonneg (v - y),
      sq_nonneg ‖y - proj (x, v)‖]
  rw [continuousAt_iff]; intro ε hε; by_contra hnot; push Not at hnot
  rcases Classical.axiomOfChoice (fun k : ℕ ↦ hnot ((1 : ℝ) / (k + 1 : ℝ)) (by positivity))
    with ⟨p, hp⟩
  have hp_lim : Tendsto p atTop (𝓝 p₀) := tendsto_one_div fun k ↦ (hp k).1
  rcases eventually_atTop.mp (((continuous_fst.continuousAt.tendsto.comp hp_lim).eventually
    (hUo.mem_nhds hp₀)).and ((continuous_snd.continuousAt.tendsto.comp hp_lim).eventually
    (ball_mem_nhds _ one_pos))) with ⟨K₀, hK₀⟩
  let M : ℝ := 2 * (‖p₀.2‖ + 1) + ‖y_s‖; let qseq : ℕ → Euc(m) := fun k ↦ proj (p (k + K₀))
  have hq_mem : ∀ k, qseq k ∈ closedBall (0 : Euc(m)) M := fun k ↦ by
    have hk := hK₀ (k + K₀) (Nat.le_add_left K₀ k); dsimp only [Function.comp_apply] at hk
    have hle := hle_p (p (k + K₀)).1 hk.1 (p (k + K₀)).2 y_s
      fun i ↦ le_trans (hys _ hk.1 i) (neg_nonpos.mpr hδ₀.le)
    have h1 : ‖(p (k + K₀)).2 - p₀.2‖ < 1 := by simpa [dist_eq_norm] using hk.2
    have hq_n : ‖qseq k‖ ≤ ‖(p (k + K₀)).2‖ + ‖(p (k + K₀)).2 - qseq k‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (p (k + K₀)).2 ((p (k + K₀)).2 - qseq k)
    rw [mem_closedBall_zero_iff]; linarith [norm_sub_norm_le (p (k + K₀)).2 p₀.2,
      norm_sub_le (p (k + K₀)).2 y_s]
  rcases (isCompact_closedBall (0 : Euc(m)) M).tendsto_subseq hq_mem with ⟨q, _, φ, hmφ, hq_lim⟩
  let ψ : ℕ → ℕ := fun k ↦ φ k + K₀
  have hpψ := hp_lim.comp (StrictMono.tendsto_atTop fun _ _ h ↦ Nat.add_lt_add_right (hmφ h) K₀)
  have hxψ : ∀ k, (p (ψ k)).1 ∈ U₀ := fun k ↦ (hK₀ (ψ k) (Nat.le_add_left K₀ _)).1
  have hq_feas : q ∈ LCS(g, p₀.1) := fun i ↦ le_of_tendsto ((hg i).continuous.continuousAt.tendsto
    |>.comp ((continuous_fst.continuousAt.tendsto.comp hpψ).prodMk_nhds hq_lim))
    (Eventually.of_forall fun k ↦ hmem _ (hxψ k) _ i)
  have hq_le : ‖p₀.2 - q‖ ≤ ‖p₀.2 - proj p₀‖ := by
    have hcont : Continuous (fun θ : ℝ ↦ ‖p₀.2 - ((1 - θ) • proj p₀ + θ • y_s)‖) :=
      (continuous_const.sub (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))).norm
    refine ge_of_tendsto ((by simp : ‖p₀.2 - ((1 - (0 : ℝ)) • proj p₀ + (0 : ℝ) • y_s)‖ =
      ‖p₀.2 - proj p₀‖) ▸ hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    let yθ := (1 - θ) • proj p₀ + θ • y_s
    have hstr : ∀ i : ι, g i (p₀.1, yθ) < 0 := fun i ↦ by
      have hcv := (hconv i p₀.1).2 (mem_univ (proj p₀)) (mem_univ y_s) (sub_nonneg.mpr hθ.2.le)
        hθ.1.le (sub_add_cancel 1 θ); simp only [smul_eq_mul] at hcv
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ.2.le) (hmem p₀.1 hp₀ p₀.2 i),
        mul_neg_of_pos_of_neg hθ.1 (lt_of_le_of_lt (hys p₀.1 hp₀ i) (neg_lt_zero.mpr hδ₀))]
    refine le_of_tendsto_of_tendsto
      (((continuous_snd.continuousAt.tendsto.comp hpψ).sub hq_lim).norm)
      (((continuous_snd.continuousAt.tendsto.comp hpψ).sub tendsto_const_nhds).norm) ?_
    filter_upwards [eventually_all.mpr fun i ↦ (((hg i).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hpψ)).eventually (Iio_mem_nhds (hstr i))]
      with k hk using hle_p _ (hxψ k) _ yθ fun i ↦ (hk i).le
  have hq_eq : q = proj p₀ := sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [hsq p₀.1 hp₀ p₀.2 q hq_feas, pow_le_pow_left₀ (norm_nonneg _) hq_le 2,
      norm_nonneg (q - proj p₀)]))
  have hlim0 : Tendsto (fun k ↦ dist (qseq (φ k)) (proj p₀)) atTop (𝓝 0) := by
    simpa [hq_eq, dist_self] using hq_lim.dist (tendsto_const_nhds (x := proj p₀))
  linarith [ge_of_tendsto hlim0 (Eventually.of_forall fun k ↦ (hp (ψ k)).2)]
private lemma slater_proj [Finite ι] (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)))
    (hVI : VI (LCS(g, xBar)) (fun y ↦ F (xBar, y)) yBar) (hMFCQ : HasLowerMFCQ g xBar yBar) :
    ∃ (y_s : Euc(m)) (δ₀ : ℝ) (U₀ : Set Euc(n)) (proj : Euc(n) × Euc(m) → Euc(m)),
      0 < δ₀ ∧ IsOpen U₀ ∧ xBar ∈ U₀ ∧ (∀ x ∈ U₀, ∀ i : ι, g i (x, y_s) ≤ -δ₀) ∧
      (∀ x ∈ U₀, CProps g x) ∧ ProjEq g U₀ proj ∧
      proj (xBar, yBar - F (xBar, yBar)) = yBar ∧ ContinuousOn proj (U₀ ×ˢ univ) := by
  classical
  let _ := Fintype.ofFinite ι; rcases hMFCQ with ⟨d, hd⟩
  have hev_i : ∀ i : ι, ∀ᶠ t : ℝ in 𝓝[>] 0, g i (xBar, yBar + t • d) < 0 := fun i ↦ by
    by_cases hi : g i (xBar, yBar) = 0
    · have hdir := HasFDerivAt.hasDirDerivAt (hasFDerivAt_snd_toDual_grad (hg i) xBar yBar) d
      rw [hasDirDerivAt_def] at hdir
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * g i (xBar, yBar + t • d)) (𝓝[>] 0)
          (𝓝 ⟪gradY(g i, xBar, yBar), d⟫_ℝ) := by simpa [hi, toDual_apply_apply] using hdir
      filter_upwards [hslope.eventually (Iio_mem_nhds (hd i hi)), self_mem_nhdsWithin] with
        t ht (htp : 0 < t)
      have := mul_neg_of_pos_of_neg htp ht; rwa [mul_inv_cancel_left₀ htp.ne'] at this
    · exact nhdsWithin_le_nhds (((hg i).continuous.comp (continuous_const.prodMk
        (continuous_const.add (continuous_id.smul continuous_const)))).continuousAt.tendsto
        |>.eventually (Iio_mem_nhds (by simpa using lt_of_le_of_ne (hVI.1 i) hi)))
  rcases (eventually_all.mpr hev_i).exists with ⟨t₀, ht₀⟩; let y_s := yBar + t₀ • d
  have ⟨δ₀, hδ₀, hlt_δ⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ i : ι, g i (xBar, y_s) < -δ₀ := by
    by_cases hι : Nonempty ι
    · rcases exists_min_image Finset.univ (fun i : ι ↦ -g i (xBar, y_s)) univ_nonempty with
        ⟨i₀, _, hi₀⟩
      exact ⟨(-g i₀ (xBar, y_s)) / 2, half_pos (neg_pos.mpr (ht₀ i₀)), fun i ↦ by
        linarith [hi₀ i (mem_univ i), neg_pos.mpr (ht₀ i₀)]⟩
    · exact ⟨1, one_pos, fun i ↦ (hι ⟨i⟩).elim⟩
  let U₀ := ⋂ i : ι, {x | g i (x, y_s) < -δ₀}
  have hUo : IsOpen U₀ := isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((hg i).continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hxB : xBar ∈ U₀ := mem_iInter.mpr hlt_δ
  have hys : ∀ x ∈ U₀, ∀ i : ι, g i (x, y_s) ≤ -δ₀ := fun x hx i ↦ le_of_lt (mem_iInter.mp hx i)
  have hCp : ∀ x ∈ U₀, CProps g x := fun x hx ↦ let hcc := lcs_cc hg hconv x
    ⟨⟨y_s, fun i ↦ le_trans (hys x hx i) (neg_nonpos.mpr hδ₀.le)⟩, hcc.1, hcc.2⟩
  let proj : Euc(n) × Euc(m) → Euc(m) := fun p ↦ if hx : p.1 ∈ U₀ then
    hProj (LCS(g, p.1)) (hCp p.1 hx).1 (hCp p.1 hx).2.1 (hCp p.1 hx).2.2 p.2 else 0
  have hpe : ProjEq g U₀ proj := fun x hx _ _ _ v ↦ by simp [proj, hx]
  have hpb : proj (xBar, yBar - F (xBar, yBar)) = yBar := by
    rw [hpe xBar hxB (hCp xBar hxB).1 (hCp xBar hxB).2.1 (hCp xBar hxB).2.2]
    simpa [one_smul] using (isVariationalInequalitySol_iff_hilbertProjection_eq
      (hCp xBar hxB).1 (hCp xBar hxB).2.1 (hCp xBar hxB).2.2 zero_lt_one).mp hVI
  exact ⟨y_s, δ₀, U₀, proj, hδ₀, hUo, hxB, hys, hCp, hpe, hpb, fun p₀ hp₀ ↦
    (contAt_proj_slater hg hconv hδ₀ hUo hys hCp hpe hp₀.1).continuousWithinAt⟩

/-- **MFCQ local feasibility and parametric projection continuity**: there exist an open
neighborhood `U₀` of `xBar` and `proj` agreeing with `GameTheory.hilbertProjection` on
`lowerConstraintSet g x` (`x ∈ U₀`) with `proj (xBar, yBar - F (xBar, yBar)) = yBar` and continuous
on `U₀ ×ˢ univ`. -/
theorem exists_parametricProjection_continuousAt [Finite ι] (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)))
    (hVI : VI (LCS(g, xBar)) (fun y ↦ F (xBar, y)) yBar) (hMFCQ : HasLowerMFCQ g xBar yBar) :
    ∃ (U₀ : Set Euc(n)) (proj : Euc(n) × Euc(m) → Euc(m)), IsOpen U₀ ∧ xBar ∈ U₀ ∧
      (∀ x ∈ U₀, (LCS(g, x)).Nonempty ∧ IsComplete (LCS(g, x)) ∧ Convex ℝ (LCS(g, x))) ∧
      (∀ x ∈ U₀, ∀ hne hcomp hcvx v, proj (x, v) = hProj (LCS(g, x)) hne hcomp hcvx v) ∧
      proj (xBar, yBar - F (xBar, yBar)) = yBar ∧
      ContinuousOn proj (U₀ ×ˢ univ) ∧ ContinuousAt proj (xBar, yBar - F (xBar, yBar)) := by
  rcases slater_proj hg hconv hVI hMFCQ with ⟨_, _, U₀, proj, _, hUo, hxB, _, hCp, hpe, hpb, hpc⟩
  exact ⟨U₀, proj, hUo, hxB, hCp, hpe, hpb, hpc,
    hpc.continuousAt ((hUo.prod isOpen_univ).mem_nhds ⟨hxB, mem_univ _⟩)⟩

/-! ### 3. `PC¹` Regularity of the Parametric Projection under MFCQ and CRCQ -/

private abbrev KKTEq (g : ι → Euc(n) × Euc(m) → ℝ) (J : Finset ι) (p : Euc(n) × Euc(m))
    (y : Euc(m)) (μ : J → ℝ) : Prop :=
  y - p.2 + ∑ j : J, μ j • gradY(g j.1, p.1, y) = 0 ∧ ∀ j : J, g j.1 (p.1, y) = 0
private abbrev SelProp [Fintype ι] (F : Euc(n) × Euc(m) → Euc(m)) (g : ι → Euc(n) × Euc(m) → ℝ)
    (xBar : Euc(n)) (yBar : Euc(m)) (J : Finset ι) (lam : ι → ℝ) (yJ : Euc(n) × Euc(m) → Euc(m))
    (μJ : Euc(n) × Euc(m) → (J → ℝ)) : Prop :=
  let v := yBar - F (xBar, yBar)
  lam ∈ LMS(F, g, xBar, yBar) ∧ (∀ i, lam i ≠ 0 → i ∈ J) ∧ ContDiffAt ℝ 1 yJ (xBar, v) ∧
  ContDiffAt ℝ 1 μJ (xBar, v) ∧ yJ (xBar, v) = yBar ∧ μJ (xBar, v) = (fun j : J ↦ lam j.1) ∧
  (∀ᶠ p in 𝓝 (xBar, v), KKTEq g J p (yJ p) (μJ p)) ∧
  (∀ᶠ q : (Euc(n) × Euc(m)) × (Euc(m) × (J → ℝ)) in 𝓝 ((xBar, v), (yBar, fun j : J ↦ lam j.1)),
    KKTEq g J q.1 q.2.1 q.2.2 → yJ q.1 = q.2.1 ∧ μJ q.1 = q.2.2)
private noncomputable def mCLM {m : ℕ} (L : Euc(m) →L[ℝ] Euc(m)) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix basisM(m) basisM(m) L.toLinearMap
private lemma mCLM_apply {m : ℕ} (L : Euc(m) →L[ℝ] Euc(m)) (a b : Fin m) :
    mCLM L a b = (L (eUnit b 1)).ofLp a := by
  simp [mCLM, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
private lemma mCLM_mulVec {m : ℕ} (L : Euc(m) →L[ℝ] Euc(m)) (y : Euc(m)) :
    mCLM L *ᵥ y.ofLp = (L y).ofLp := by
  ext a; have ha := congr_fun (LinearMap.toMatrix_mulVec_repr basisM(m) basisM(m) L.toLinearMap y) a
  rw [show ⇑(basisM(m).repr y) = y.ofLp from funext fun _ ↦ by
    simp [EuclideanSpace.basisFun_repr]] at ha; simpa [mCLM, EuclideanSpace.basisFun_repr] using ha
private lemma uniq_mult [Fintype ι] {J : Finset ι} (hJ : J ∈ SCOC(F, g, xBar, yBar))
    {lam₁ lam₂ : ι → ℝ} (h1 : lam₁ ∈ LMS(F, g, xBar, yBar)) (hs1 : ∀ i, lam₁ i ≠ 0 → i ∈ J)
    (h2 : lam₂ ∈ LMS(F, g, xBar, yBar)) (hs2 : ∀ i, lam₂ i ≠ 0 → i ∈ J) : lam₁ = lam₂ := by
  have hsum : ∀ {μ : ι → ℝ}, μ ∈ LMS(F, g, xBar, yBar) → (∀ i, μ i ≠ 0 → i ∈ J) →
      ∑ j : J, μ j.1 • gradY(g j.1, xBar, yBar) = -F (xBar, yBar) := fun hμ hs ↦
    (sum_subtype_eq_univ_of_support J _ _ hs).trans (eq_neg_of_add_eq_zero_right hμ.2.1)
  have h0 := Fintype.linearIndependent_iff.mp hJ.2.2 (fun j : J ↦ lam₁ j.1 - lam₂ j.1)
    (by simp only [sub_smul, sum_sub_distrib, hsum h1 hs1, hsum h2 hs2, sub_self])
  funext i; by_cases hi : i ∈ J; · exact sub_eq_zero.mp (h0 ⟨i, hi⟩)
  · rw [show lam₁ i = 0 by by_contra h; exact hi (hs1 i h),
      show lam₂ i = 0 by by_contra h; exact hi (hs2 i h)]

/-- For convex `C²` constraints and nonnegative multipliers, the KKT Hessian operator
`I + ∑_{j ∈ J} lam_j ∇²_{yy} g_j(xBar, yBar)` is symmetric and strictly positive definite. -/
theorem kktOperator_isSymmetric_and_pos (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y))) {J : Finset ι} {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    let Q_op : Euc(m) →L[ℝ] Euc(m) := idL Euc(m) + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar)
    (∀ u w : Euc(m), ⟪Q_op u, w⟫_ℝ = ⟪u, Q_op w⟫_ℝ) ∧
      (∀ y : Euc(m), y ≠ 0 → 0 < ⟪Q_op y, y⟫_ℝ) := by
  intro Q_op
  have hgj : ∀ j : J, ContDiff ℝ 2 (fun z ↦ g j.1 (xBar, z)) :=
    fun j ↦ (hg j.1).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun u w ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [Q_op, coe_add, coe_id', coe_sum, coe_smul, Pi.add_apply, id_eq,
      Finset.sum_apply, Pi.smul_apply, inner_add_left, inner_add_right, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    congr 1; exact sum_congr rfl fun j _ ↦ by congr 1; exact hess_symm (hgj j) yBar u w
  · simp only [Q_op, coe_add, coe_id', coe_sum, coe_smul, Pi.add_apply, id_eq, Finset.sum_apply,
      Pi.smul_apply, inner_add_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [sum_nonneg (s := (Finset.univ : Finset J)) fun j _ ↦
        mul_nonneg (hlam j.1) (hess_psd (hgj j) (hconv j.1 xBar) yBar y),
      sq_pos_of_pos (norm_pos_iff.mpr hy)]

private lemma kktQ_posDef (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y))) {J : Finset ι} {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    (mCLM (idL Euc(m) + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar))).PosDef := by
  let Q_op : Euc(m) →L[ℝ] Euc(m) := idL Euc(m) + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar)
  obtain ⟨hQ_symm, hQ_pos⟩ := kktOperator_isSymmetric_and_pos hg hconv hlam
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun u hu ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b; simp only [transpose_apply, mCLM_apply]
    have h1 : ∀ c d : Fin m, (Q_op (eUnit d (1 : ℝ))).ofLp c = ⟪eUnit c 1, Q_op (eUnit d 1)⟫_ℝ :=
      fun c d ↦ by simpa [EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun_inner (Fin m) ℝ (Q_op (eUnit d (1 : ℝ))) c).symm
    rw [h1 a b, h1 b a, real_inner_comm _ (eUnit b 1)]; exact hQ_symm (eUnit a 1) (eUnit b 1)
  · let y : Euc(m) := WithLp.toLp 2 u
    rw [show star u ⬝ᵥ mCLM Q_op *ᵥ u = ⟪Q_op y, y⟫_ℝ by
      rw [show u = y.ofLp from rfl, mCLM_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial, dotProduct_comm]]
    exact hQ_pos y fun h ↦ hu (congrArg WithLp.ofLp h)

/-- Under convexity and nonnegative multipliers, the KKT orientation matrix for
`J ∈ scocIndexFamilies` has strictly positive determinant. -/
theorem det_kktOrientationMatrix_pos_of_scoc [Fintype ι] [DecidableEq ι]
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)))
    {J : Finset ι} (hJ : J ∈ SCOC(F, g, xBar, yBar)) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    let Q_op : Euc(m) →L[ℝ] Euc(m) := idL Euc(m) + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar)
    0 < (kktOM (fun a b ↦ (Q_op (eUnit b 1)).ofLp a)
      (fun a (j : J) ↦ (gradY(g j.1, xBar, yBar)).ofLp a)).det := by
  intro Q_op
  have hQ_eq : (fun a b ↦ (Q_op (eUnit b 1)).ofLp a) = mCLM Q_op := by
    ext a b; exact (mCLM_apply Q_op a b).symm
  let G : Matrix (Fin m) J ℝ := fun a j ↦ (gradY(g j.1, xBar, yBar)).ofLp a
  change 0 < (kktOM (fun a b ↦ (Q_op (eUnit b 1)).ofLp a) G).det
  rw [hQ_eq]
  refine det_kktOM_pos (kktQ_posDef hg hconv hlam)
    (Fintype.linearIndependent_iff.mpr fun c hc j ↦ Fintype.linearIndependent_iff.mp hJ.2.2 c ?_ j)
  ext a; have h0 := congr_fun hc a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply] at h0
  simpa [G, ofLp_sum, ofLp_smul, Finset.sum_apply] using h0

private lemma implicit_sel [Fintype ι] (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y))) {J : Finset ι}
    (hJ : J ∈ SCOC(F, g, xBar, yBar)) :
    ∃ lam y_J μ_J, SelProp F g xBar yBar J lam y_J μ_J := by
  classical
  let E_x := Euc(n); let E_y := Euc(m); let vBar := yBar - F (xBar, yBar)
  rcases hJ.2.1 with ⟨lam, hlam_mem, hlam_supp⟩
  let Φ : (E_x × E_y) × (E_y × (J → ℝ)) → E_y × (J → ℝ) := fun q ↦
    (q.2.1 - q.1.2 + ∑ j : J, q.2.2 j • gradY(g j.1, q.1.1, q.2.1), fun j ↦ -g j.1 (q.1.1, q.2.1))
  let u₀ : (E_x × E_y) × (E_y × (J → ℝ)) := ((xBar, vBar), (yBar, fun j : J ↦ lam j.1))
  have hΦ_u₀ : Φ u₀ = 0 := by
    ext
    · change (yBar - vBar + ∑ j : J, lam j.1 • gradY(g j.1, xBar, yBar)).ofLp _ = 0
      rw [show yBar - vBar = F (xBar, yBar) by simp [vBar],
        sum_subtype_eq_univ_of_support J lam (fun i ↦ gradY(g i, xBar, yBar)) hlam_supp,
        hlam_mem.2.1]; rfl
    · rename_i j; simp [Φ, u₀, show g j.1 (xBar, yBar) = 0 from hJ.1 j.2]
  have hxy : ContDiff ℝ 1 (fun q : (E_x × E_y) × (E_y × (J → ℝ)) ↦ (q.1.1, q.2.1)) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
  have hΦ_c1 : ContDiff ℝ 1 Φ := ContDiff.prodMk (((contDiff_fst.comp contDiff_snd).sub
    (contDiff_snd.comp contDiff_fst)).add (ContDiff.sum fun j _ ↦ ((projCLM(J, j).contDiff).comp
      (contDiff_snd.comp contDiff_snd)).smul ((contDiff_grad_snd (hg j.1)).comp hxy)))
    (contDiff_pi.mpr fun j ↦ (((hg j.1).of_le (by norm_num)).comp hxy).neg)
  let gy : J → E_y := fun j ↦ gradY(g j.1, xBar, yBar)
  let Q_op : E_y →L[ℝ] E_y := idL E_y + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar)
  let G_J : Matrix (Fin m) J ℝ := fun a j ↦ (gy j).ofLp a
  let L_q1 : E_y × (J → ℝ) →L[ℝ] E_y := Q_op.comp (fst ℝ E_y (J → ℝ)) +
    ∑ j : J, ((projCLM(J, j)).comp (snd ℝ E_y (J → ℝ))).smulRight (gy j)
  let L_q : E_y × (J → ℝ) →L[ℝ] E_y × (J → ℝ) := L_q1.prod (ContinuousLinearMap.pi fun j : J ↦
    -(toDual ℝ E_y (gy j)).comp (fst ℝ E_y (J → ℝ)))
  have hLq_eq : fderiv ℝ Φ u₀ ∘L inr ℝ (E_x × E_y) (E_y × (J → ℝ)) = L_q := by
    refine ((hΦ_c1.differentiable one_ne_zero u₀).hasFDerivAt.comp u₀.2
      ((hasFDerivAt_const u₀.1 u₀.2).prodMk (hasFDerivAt_id u₀.2))).unique
      (HasFDerivAt.prodMk ?_ (hasFDerivAt_pi.mpr fun j ↦
        ((hasFDerivAt_snd_toDual_grad (hg j.1) xBar yBar).comp u₀.2
          (hasFDerivAt_fst (𝕜 := ℝ) (p := u₀.2))).fun_neg))
    have h2 : HasFDerivAt (fun q : E_y × (J → ℝ) ↦ ∑ j : J, q.2 j • gradY(g j.1, xBar, q.1))
        (∑ j : J, (lam j.1 • (hessY(g j.1, xBar, yBar)).comp (fst ℝ E_y (J → ℝ)) +
          ((projCLM(J, j)).comp (snd ℝ E_y (J → ℝ))).smulRight (gy j))) u₀.2 :=
      HasFDerivAt.fun_sum fun j _ ↦ by
        simpa [u₀, gy] using ((projCLM(J, j)).hasFDerivAt.comp u₀.2
          (hasFDerivAt_snd (p := u₀.2))).fun_smul ((differentiableAt_snd_of_differentiableAt
            ((contDiff_grad_snd (hg j.1)).differentiable one_ne_zero
              (xBar, yBar))).hasFDerivAt.comp u₀.2
          (hasFDerivAt_fst (𝕜 := ℝ) (p := u₀.2)))
    convert (hasFDerivAt_fst.sub_const vBar).fun_add h2 using 1
    refine ContinuousLinearMap.ext fun ⟨dy, dμ⟩ ↦ ?_; simp [L_q1, Q_op, sum_add_distrib]; abel
  have hM_det_pos : 0 < (kktOM (mCLM Q_op) G_J).det := by
    have hQ_mat : mCLM Q_op = fun a b ↦ (Q_op (eUnit b 1)).ofLp a := by
      ext a b; exact mCLM_apply Q_op a b
    rw [hQ_mat]; exact det_kktOrientationMatrix_pos_of_scoc hg hconv hJ hlam_mem.1
  have hM_unit := isUnit_iff_ne_zero.mpr hM_det_pos.ne'
  have hLq_inv : (fderiv ℝ Φ u₀ ∘L inr ℝ (E_x × E_y) (E_y × (J → ℝ))).IsInvertible := by
    rw [hLq_eq]; let M : Matrix (Fin m ⊕ J) (Fin m ⊕ J) ℝ := kktOM (mCLM Q_op) G_J
    let eJ : (E_y × (J → ℝ)) ≃ₗ[ℝ] (Fin m ⊕ J → ℝ) :=
      ⟨⟨⟨fun q ↦ Sum.elim q.1.ofLp q.2, fun _ _ ↦ by ext (a | j) <;> rfl⟩,
        fun _ _ ↦ by ext (a | j) <;> rfl⟩, fun v ↦ (WithLp.toLp 2 (v ∘ Sum.inl), v ∘ Sum.inr),
        fun ⟨_, _⟩ ↦ by ext <;> rfl, fun _ ↦ by ext (a | j) <;> rfl⟩
    have hLq_mat : ∀ q : E_y × (J → ℝ), eJ (L_q q) = M *ᵥ eJ q := fun ⟨dy, dμ⟩ ↦ by
      have hMmv : M *ᵥ Sum.elim dy.ofLp dμ =
          Sum.elim (mCLM Q_op *ᵥ dy.ofLp + G_J *ᵥ dμ) ((-G_Jᵀ) *ᵥ dy.ofLp) := by
        dsimp only [M]; rw [kktOM_eq, fromBlocks_mulVec]; simp
      ext (a | j)
      · change (L_q1 (dy, dμ)).ofLp a = (M *ᵥ Sum.elim dy.ofLp dμ) (Sum.inl a)
        rw [show L_q1 (dy, dμ) = Q_op dy + ∑ j : J, dμ j • gy j by simp [L_q1], hMmv, Sum.elim_inl,
          Pi.add_apply, congr_fun (mCLM_mulVec Q_op dy) a, ofLp_add, Pi.add_apply, ofLp_sum,
          Finset.sum_apply]; congr 1; exact sum_congr rfl fun j _ ↦ by simp [G_J, mul_comm]; rfl
      · change -⟪gy j, dy⟫_ℝ = (M *ᵥ Sum.elim dy.ofLp dμ) (Sum.inr j)
        rw [hMmv, Sum.elim_inr, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        simp only [mulVec, dotProduct]; rw [← sum_neg_distrib]
        exact sum_congr rfl fun a _ ↦ by
          change -(dy.ofLp a * G_J a j) = -(G_J a j) * dy.ofLp a; ring
    let L_inv := eJ.symm.toLinearMap.comp ((mulVecLin M⁻¹).comp eJ.toLinearMap)
    refine ⟨(LinearEquiv.ofLinearMap L_q.toLinearMap L_inv
      (LinearMap.ext fun q ↦ eJ.injective
        (by simp [L_inv, hLq_mat, mulVec_mulVec, mul_nonsing_inv M hM_unit]))
      (LinearMap.ext fun q ↦ by
        simp [L_inv, hLq_mat, mulVec_mulVec, nonsing_inv_mul M hM_unit])).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let cdf : ContDiffAt ℝ 1 Φ u₀ := hΦ_c1.contDiffAt
  let ψ := cdf.implicitFunction one_ne_zero hLq_inv
  have hψ_c1 := cdf.contDiffAt_implicitFunction one_ne_zero hLq_inv
  have hψ_self := cdf.implicitFunction_apply_self one_ne_zero hLq_inv
  refine ⟨lam, fun p ↦ (ψ p).1, fun p ↦ (ψ p).2, hlam_mem, hlam_supp,
    contDiffAt_fst.comp (xBar, vBar) hψ_c1, contDiffAt_snd.comp (xBar, vBar) hψ_c1,
    congrArg Prod.fst hψ_self, congrArg Prod.snd hψ_self, ?_, ?_⟩
  · filter_upwards [show ∀ᶠ p in 𝓝 (xBar, vBar), Φ (p, ψ p) = 0 by
      simpa [hΦ_u₀] using cdf.eventually_apply_implicitFunction one_ne_zero hLq_inv] with p hp using
      ⟨congrArg Prod.fst hp, fun j ↦ neg_eq_zero.mp (congr_fun (congrArg Prod.snd hp) j)⟩
  · filter_upwards [show ∀ᶠ q in 𝓝 u₀, Φ q = 0 ↔ ψ q.1 = q.2 by
      simpa [hΦ_u₀] using cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero hLq_inv]
      with q hq ⟨hstat, hact⟩
    have heq := hq.mp (Prod.ext hstat (funext fun j ↦ by simp [Φ, hact j]))
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
private lemma ev_covered [Fintype ι] {U₀ : Set Euc(n)} {y_s : Euc(m)} {δ₀ : ℝ}
    {proj : Euc(n) × Euc(m) → Euc(m)} {lam_J : Finset ι → ι → ℝ}
    {y_J : Finset ι → Euc(n) × Euc(m) → Euc(m)}
    {μ_J : ∀ J : Finset ι, Euc(n) × Euc(m) → (J → ℝ)} (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y))) (hyBar : yBar ∈ LCS(g, xBar))
    (hCRCQ : HasLowerCRCQ g xBar yBar) (hδ₀ : 0 < δ₀) (hUo : IsOpen U₀) (hxB : xBar ∈ U₀)
    (hys : ∀ x ∈ U₀, ∀ i : ι, g i (x, y_s) ≤ -δ₀) (hCp : ∀ x ∈ U₀, CProps g x)
    (hpe : ProjEq g U₀ proj) (hpb : proj (xBar, yBar - F (xBar, yBar)) = yBar)
    (hpc : ContinuousAt proj (xBar, yBar - F (xBar, yBar)))
    (hsel : ∀ J ∈ SCOC(F, g, xBar, yBar), SelProp F g xBar yBar J (lam_J J) (y_J J) (μ_J J)) :
    ∀ᶠ p : Euc(n) × Euc(m) in 𝓝 (xBar, yBar - F (xBar, yBar)),
      ∃ J ∈ SCOC(F, g, xBar, yBar), proj p = y_J J p ∧ ∀ j : J, 0 ≤ μ_J J p j := by
  classical
  let vBar : Euc(m) := yBar - F (xBar, yBar); by_contra hnot; have hfreq := not_eventually.mp hnot
  rcases Classical.axiomOfChoice (fun k : ℕ ↦ (hfreq.and_eventually (ball_mem_nhds _
    (by positivity : (0 : ℝ) < 1 / (k + 1)))).exists) with ⟨p, hp⟩
  have hp_lim : Tendsto p atTop (𝓝 (xBar, vBar)) := tendsto_one_div fun k ↦ (hp k).2
  have hproj_lim : Tendsto (fun k ↦ proj (p k)) atTop (𝓝 yBar) := hpb ▸ hpc.tendsto.comp hp_lim
  have hpy_lim := (continuous_fst.continuousAt.tendsto.comp hp_lim).prodMk_nhds hproj_lim
  rcases hCRCQ with ⟨W_crcq, hW_crcq, hcrcq_rank⟩
  let B_bd : ℝ := (‖yBar - vBar‖ * ‖y_s - yBar‖ + 1) / δ₀
  have hδB : δ₀ * B_bd = ‖yBar - vBar‖ * ‖y_s - yBar‖ + 1 := mul_div_cancel₀ _ hδ₀.ne'
  have hev_good : ∀ᶠ k in atTop, (p k).1 ∈ U₀ ∧ ((p k).1, proj (p k)) ∈ W_crcq ∧
      (∀ i : ι, i ∉ ACS(g, xBar, yBar) → g i ((p k).1, proj (p k)) < 0) ∧
      ‖proj (p k) - (p k).2‖ * ‖y_s - proj (p k)‖ ≤ δ₀ * B_bd := by
    refine ((continuous_fst.continuousAt.tendsto.comp hp_lim).eventually (hUo.mem_nhds hxB)).and
      ((hpy_lim.eventually hW_crcq).and ((eventually_all.mpr fun i ↦ ?_).and ?_))
    · by_cases hi : i ∈ ACS(g, xBar, yBar); · exact Eventually.of_forall fun _ h ↦ (h hi).elim
      · filter_upwards [((hg i).continuous.continuousAt.tendsto.comp hpy_lim).eventually
          (Iio_mem_nhds (lt_of_le_of_ne (hyBar i) hi))] with k hk _ using hk
    · have hnl := ((hproj_lim.sub (continuous_snd.continuousAt.tendsto.comp hp_lim)).norm).mul
        (((tendsto_const_nhds (x := y_s)).sub hproj_lim).norm)
      rw [hδB]; filter_upwards [hnl.eventually (Iio_mem_nhds (lt_add_one _))] with k hk using hk.le
  rcases eventually_atTop.mp hev_good with ⟨K₀, hK₀⟩
  let pk : ℕ → Euc(n) × Euc(m) := fun k ↦ p (k + K₀)
  rcases Classical.axiomOfChoice (fun k : ℕ ↦ show ∃ q : (ι → ℝ) × Finset ι,
    (∀ i, 0 ≤ q.1 i) ∧ (∀ i, q.1 i ≤ B_bd) ∧
    (proj (pk k) - (pk k).2 + ∑ i, q.1 i • gradY(g i, (pk k).1, proj (pk k)) = 0) ∧
    (∀ i, q.1 i * g i ((pk k).1, proj (pk k)) = 0) ∧ (∀ i, i ∈ q.2 ↔ q.1 i ≠ 0) ∧
    (q.2 : Set ι) ⊆ ACS(g, xBar, yBar) ∧
    LinearIndependent ℝ (fun j : q.2 ↦ gradY(g j.1, (pk k).1, proj (pk k))) from by
      have hk := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      have hy_eq := hpe (pk k).1 hk.1 (hCp _ hk.1).1 (hCp _ hk.1).2.1 (hCp _ hk.1).2.2 (pk k).2
      have hy_mem : proj (pk k) ∈ LCS(g, (pk k).1) := hy_eq ▸ hilbertProjection_mem _ _ _ _ _
      have hy_vi : VI (LCS(g, (pk k).1)) (fun w ↦ w - (pk k).2) (proj (pk k)) := ⟨hy_mem, fun w hw ↦
        by
          have := hy_eq ▸ inner_hilbertProjection_le_zero _ _ _ (pk k).2 hw
          change 0 ≤ ⟪proj (pk k) - (pk k).2, w - proj (pk k)⟫_ℝ
          rw [show proj (pk k) - (pk k).2 = -((pk k).2 - proj (pk k)) by abel, inner_neg_left]
          linarith⟩
      have hmfcq := slater_mfcq hg hconv hδ₀ (hys _ hk.1) (y := proj (pk k))
      rcases (isVariationalInequalitySol_lowerConstraintSet_iff_kkt_of_mfcq hg hconv hy_mem
        hmfcq.1).mp hy_vi with ⟨lam0, hnn0, hstat0, hcomp0⟩
      rcases exists_linearIndependent_conic_combination_local
        (fun i ↦ gradY(g i, (pk k).1, proj (pk k))) lam0 hnn0 with ⟨lam, hnn, hsupp, hsum, hli⟩
      have hstat : proj (pk k) - (pk k).2 + ∑ i, lam i • gradY(g i, (pk k).1, proj (pk k)) = 0 := by
        simpa [hsum] using hstat0
      have hcomp_lam : ∀ i, lam i * g i ((pk k).1, proj (pk k)) = 0 := fun i ↦ by
        by_cases hi : lam i = 0; · simp [hi]
        · simp [(mul_eq_zero.mp (hcomp0 i)).resolve_left (hsupp i hi)]
      have hsum_bdd : ∑ i, lam i ≤ B_bd := by
        have := hmfcq.2 (proj (pk k) - (pk k).2) lam hnn hstat hcomp_lam; nlinarith [hk.2.2.2]
      let Jk := Finset.univ.filter (fun i ↦ lam i ≠ 0)
      exact ⟨(lam, Jk), hnn, fun i ↦ (single_le_sum (fun j _ ↦ hnn j) (mem_univ i)).trans hsum_bdd,
        hstat, hcomp_lam, fun i ↦ by simp [Jk], fun i hi ↦ by_contra fun hna ↦
          (hk.2.2.1 i hna).ne ((mul_eq_zero.mp (hcomp_lam i)).resolve_left (mem_filter.mp hi).2),
        hli.comp (fun j : Jk ↦ ⟨j.1, (mem_filter.mp j.2).2⟩) fun _ _ h ↦
          Subtype.ext (congrArg (fun x : {i : ι // lam i ≠ 0} ↦ x.1) h)⟩) with ⟨qk, hqk⟩
  rcases exists_constant_subseq (fun k ↦ (qk k).2) with ⟨J, φ₁, hφ₁_mono, hφ₁_mem⟩
  rcases (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := B_bd)).tendsto_subseq
    (fun k i _ ↦ ⟨(hqk (φ₁ k)).1 i, (hqk (φ₁ k)).2.1 i⟩) with ⟨lamStar, _, φ₂, hφ₂_mono, hlam_lim⟩
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k) + K₀; let lam_s : ℕ → ι → ℝ := fun k ↦ (qk (φ₁ (φ₂ k))).1
  have hψ_top := StrictMono.tendsto_atTop fun _ _ hab ↦
    Nat.add_lt_add_right (hφ₁_mono (hφ₂_mono hab)) K₀
  have hJ_sub : (J : Set ι) ⊆ ACS(g, xBar, yBar) := hφ₁_mem 0 ▸ (hqk (φ₁ 0)).2.2.2.2.2.1
  have hlamStar_supp : ∀ i, lamStar i ≠ 0 → i ∈ J := fun i hi ↦ by_contra fun hni ↦ by
    have h0 : ∀ k, lam_s k i = 0 := fun k ↦ by_contra fun hne ↦
      hni (hφ₁_mem (φ₂ k) ▸ ((hqk _).2.2.2.2.1 i).mpr hne)
    exact hi (tendsto_nhds_unique ((continuous_apply i).continuousAt.tendsto.comp hlam_lim)
      (show Tendsto (fun k ↦ lam_s k i) atTop (𝓝 0) by simp [h0]))
  have hlamStar_mem : lamStar ∈ LMS(F, g, xBar, yBar) :=
    ⟨fun i ↦ ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlam_lim)
      (Eventually.of_forall fun k ↦ (hqk _).1 i), by
        let Sfun : (ι → ℝ) × (Euc(n) × Euc(m)) → Euc(m) :=
          fun q ↦ ∑ i : ι, q.1 i • gradY(g i, q.2.1, q.2.2)
        have hScont : Continuous Sfun := (ContDiff.sum (n := 1) fun i _ ↦
          ((projCLM(ι, i)).contDiff.comp contDiff_fst).smul
            ((contDiff_grad_snd (hg i)).comp contDiff_snd)).continuous
        have h0 : ∀ k, proj (p (ψ k)) - (p (ψ k)).2 +
            Sfun (lam_s k, ((p (ψ k)).1, proj (p (ψ k)))) = 0 := fun k ↦ (hqk (φ₁ (φ₂ k))).2.2.1
        simpa [Sfun, vBar] using tendsto_nhds_unique (((hproj_lim.comp hψ_top).sub
          (continuous_snd.continuousAt.tendsto.comp (hp_lim.comp hψ_top))).add
          (hScont.continuousAt.tendsto.comp (hlam_lim.prodMk_nhds (hpy_lim.comp hψ_top))))
          (show Tendsto (fun k ↦ proj (p (ψ k)) - (p (ψ k)).2 +
              Sfun (lam_s k, ((p (ψ k)).1, proj (p (ψ k))))) atTop (𝓝 0) by simp [h0]),
      fun i ↦ by
        by_cases hi : lamStar i = 0; · simp [hi]
        · simp [show g i (xBar, yBar) = 0 from hJ_sub (hlamStar_supp i hi)]⟩
  have hJ_li : LinearIndependent ℝ (fun j : J ↦ gradY(g j.1, xBar, yBar)) :=
    linearIndependent_of_rank_eq
      (f := fun i ↦ gradY(g i, (p (φ₁ 0 + K₀)).1, proj (p (φ₁ 0 + K₀))))
      (g := fun i ↦ gradY(g i, xBar, yBar))
      ((hqk (φ₁ 0)).2.2.2.2.2.2.comp (fun j : J ↦ ⟨j.1, (hφ₁_mem 0).symm ▸ j.2⟩) fun _ _ hab ↦
        Subtype.ext (congrArg (fun x : (qk (φ₁ 0)).2 ↦ x.1) hab))
      (hcrcq_rank (J : Set ι) hJ_sub ((p (φ₁ 0 + K₀)).1, proj (p (φ₁ 0 + K₀)))
        (hK₀ (φ₁ 0 + K₀) (Nat.le_add_left K₀ _)).2.1)
  have hJ_mem : J ∈ SCOC(F, g, xBar, yBar) :=
    ⟨hJ_sub, ⟨lamStar, hlamStar_mem, hlamStar_supp⟩, hJ_li⟩
  have hsel_J := hsel J hJ_mem
  have hlam_eq := uniq_mult hJ_mem hlamStar_mem hlamStar_supp hsel_J.1 hsel_J.2.1
  have hq_lim : Tendsto (fun k ↦ (p (ψ k), (proj (p (ψ k)), fun j : J ↦ lam_s k j.1))) atTop
      (𝓝 ((xBar, vBar), (yBar, fun j : J ↦ lam_J J j.1))) :=
    (hp_lim.comp hψ_top).prodMk_nhds ((hproj_lim.comp hψ_top).prodMk_nhds (by
      rw [← hlam_eq]; exact tendsto_pi_nhds.mpr fun j ↦
        (continuous_apply j.1).continuousAt.tendsto.comp hlam_lim))
  rcases (hq_lim.eventually hsel_J.2.2.2.2.2.2.2).exists with ⟨k, hk_uniq⟩
  have hstat_J : proj (p (ψ k)) - (p (ψ k)).2 +
      ∑ j : J, lam_s k j.1 • gradY(g j.1, (p (ψ k)).1, proj (p (ψ k))) = 0 := by
    rw [sum_subtype_eq_univ_of_support J (lam_s k)
      (fun i ↦ gradY(g i, (p (ψ k)).1, proj (p (ψ k))))
      fun i hi ↦ hφ₁_mem (φ₂ k) ▸ ((hqk _).2.2.2.2.1 i).mpr hi]; exact (hqk (φ₁ (φ₂ k))).2.2.1
  rcases hk_uniq ⟨hstat_J, fun j ↦ (mul_eq_zero.mp ((hqk (φ₁ (φ₂ k))).2.2.2.1 j.1)).resolve_left
    (((hqk _).2.2.2.2.1 j.1).mp ((hφ₁_mem (φ₂ k)).symm ▸ j.2))⟩ with ⟨hy_eq, hμ_eq⟩
  exact (hp (ψ k)).1 ⟨J, hJ_mem, hy_eq.symm, fun j ↦ by rw [congr_fun hμ_eq j]; exact (hqk _).1 j.1⟩

/-- **PC¹ regularity of the parametric Euclidean projection under MFCQ and CRCQ**. -/
theorem exists_pc1_parametricProjection_of_mfcq_crcq [Fintype ι] (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)))
    (hVI : VI (LCS(g, xBar)) (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar) (hCRCQ : HasLowerCRCQ g xBar yBar) :
    let vBar := yBar - F (xBar, yBar)
    ∃ (U₀ : Set Euc(n)) (W : Set (Euc(n) × Euc(m))) (proj : Euc(n) × Euc(m) → Euc(m))
      (y_J : Finset ι → Euc(n) × Euc(m) → Euc(m))
      (μ_J : ∀ J : Finset ι, Euc(n) × Euc(m) → (J → ℝ)),
      IsOpen U₀ ∧ xBar ∈ U₀ ∧ IsOpen W ∧ (xBar, vBar) ∈ W ∧ W ⊆ U₀ ×ˢ univ ∧
      (∀ x ∈ U₀, (LCS(g, x)).Nonempty ∧ IsComplete (LCS(g, x)) ∧ Convex ℝ (LCS(g, x))) ∧
      (∀ x ∈ U₀, ∀ hne hcomp hcvx v, proj (x, v) = hProj (LCS(g, x)) hne hcomp hcvx v) ∧
      proj (xBar, vBar) = yBar ∧ IsPC1On proj W ∧
      (∀ J ∈ SCOC(F, g, xBar, yBar), ContDiffOn ℝ 1 (y_J J) W ∧ ContDiffOn ℝ 1 (μ_J J) W ∧
        y_J J (xBar, vBar) = yBar ∧ (∃ lam ∈ LMS(F, g, xBar, yBar),
          (∀ i, lam i ≠ 0 → i ∈ J) ∧ ∀ j : J, μ_J J (xBar, vBar) j = lam j.1) ∧
        ∀ p ∈ W, y_J J p - p.2 + ∑ j : J, μ_J J p j • gradY(g j.1, p.1, y_J J p) = 0 ∧
          ∀ j : J, g j.1 (p.1, y_J J p) = 0) ∧
      (∀ p ∈ W, ∃ J ∈ SCOC(F, g, xBar, yBar), proj p = y_J J p ∧ ∀ j : J, 0 ≤ μ_J J p j) := by
  classical
  intro vBar; let ℬ := SCOC(F, g, xBar, yBar)
  rcases slater_proj hg hconv hVI hMFCQ with
    ⟨y_s, δ₀, U₀, proj, hδ₀, hUo, hxB, hys, hCp, hpe, hpb, hpc⟩
  have hU_mem : U₀ ×ˢ (univ : Set Euc(m)) ∈ 𝓝 (xBar, vBar) :=
    (hUo.prod isOpen_univ).mem_nhds ⟨hxB, mem_univ _⟩
  choose lam_J y_J μ_J hsel using fun J : Finset ι ↦ show ∃ lam yJ μJ, J ∈ ℬ →
    SelProp F g xBar yBar J lam yJ μJ from by
      by_cases hJ : J ∈ ℬ
      · rcases implicit_sel hg hconv hJ with ⟨lam, yJ, μJ, h⟩; exact ⟨lam, yJ, μJ, fun _ ↦ h⟩
      · exact ⟨0, fun _ ↦ 0, fun _ _ ↦ 0, fun h ↦ (hJ h).elim⟩
  have hev_cov := ev_covered hg hconv hVI.1 hCRCQ hδ₀ hUo hxB hys hCp hpe hpb
    (hpc.continuousAt hU_mem) hsel
  have hall_sel : ∀ᶠ p in 𝓝 (xBar, vBar), p ∈ U₀ ×ˢ (univ : Set Euc(m)) ∧
      (∃ J ∈ ℬ, proj p = y_J J p ∧ ∀ j : J, 0 ≤ μ_J J p j) ∧
      (∀ J ∈ ℬ, KKTEq g J p (y_J J p) (μ_J J p)) :=
    Filter.Eventually.and hU_mem (hev_cov.and (eventually_all.mpr fun J ↦ by
      by_cases hJ : J ∈ ℬ
      · filter_upwards [(hsel J hJ).2.2.2.2.2.2.1] with p hp _ using hp
      · exact Eventually.of_forall fun _ h ↦ (hJ h).elim))
  choose V_J hV_J hV_c1 using fun J : Finset ι ↦ show ∃ V, V ∈ 𝓝 (xBar, vBar) ∧
    (J ∈ ℬ → ContDiffOn ℝ 1 (y_J J) V ∧ ContDiffOn ℝ 1 (μ_J J) V) from by
    by_cases hJ : J ∈ ℬ
    · rcases (hsel J hJ).2.2.1.contDiffOn le_rfl (by simp) with ⟨V₁, hV₁, hc₁⟩
      rcases (hsel J hJ).2.2.2.1.contDiffOn le_rfl (by simp) with ⟨V₂, hV₂, hc₂⟩
      exact ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, fun _ ↦
        ⟨hc₁.mono inter_subset_left, hc₂.mono inter_subset_right⟩⟩
    · exact ⟨univ, univ_mem, fun h ↦ (hJ h).elim⟩
  rcases _root_.mem_nhds_iff.mp (inter_mem hall_sel (iInter_mem.mpr hV_J)) with
    ⟨W, hW_sub, hW_open, hW_mem⟩
  have hW_subU : W ⊆ U₀ ×ˢ univ := fun p hp ↦ (hW_sub hp).1.1
  have hℬ_fin : ℬ.Finite := toFinite ℬ; let eℬ := hℬ_fin.toFinset.equivFin.symm
  refine ⟨U₀, W, proj, y_J, μ_J, hUo, hxB, hW_open, hW_mem, hW_subU, hCp, hpe, hpb,
    ⟨hpc.mono hW_subU, hℬ_fin.toFinset.card, fun k ↦ y_J (eℬ k).1,
      fun k ↦ (hV_c1 _ (hℬ_fin.mem_toFinset.mp (eℬ k).2)).1.mono fun p hp ↦
        mem_iInter.mp (hW_sub hp).2 _, fun p hp ↦ by
      rcases (hW_sub hp).1.2.1 with ⟨J, hJ, hEq, _⟩
      exact ⟨eℬ.symm ⟨J, hℬ_fin.mem_toFinset.mpr hJ⟩, by simpa using hEq⟩⟩,
    fun J hJ ↦ let hs := hsel J hJ
      ⟨(hV_c1 J hJ).1.mono fun p hp ↦ mem_iInter.mp (hW_sub hp).2 J,
        (hV_c1 J hJ).2.mono fun p hp ↦ mem_iInter.mp (hW_sub hp).2 J, hs.2.2.2.2.1,
        ⟨lam_J J, hs.1, hs.2.1, fun j ↦ congr_fun hs.2.2.2.2.2.1 j⟩,
        fun p hp ↦ (hW_sub hp).1.2.2 J hJ⟩,
    fun p hp ↦ (hW_sub hp).1.2.1⟩

end Papers.arxiv_2604_20988
