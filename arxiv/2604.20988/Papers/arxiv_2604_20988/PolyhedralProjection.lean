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
import PaperLib.Optimization.NonlinearProgramming.AbadieCQ
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Polyhedral Hilbert Projection and Local Critical-Cone Reduction

Establishes the linear normal map `F_P(ξ) = M (Π_P ξ) + ξ - Π_P ξ`, the finite piecewise-affine
representation of the Hilbert projection onto a nonempty polyhedral convex set, and the local
critical-cone identity `Π_P(ξ₀ + h) = Π_P(ξ₀) + Π_{K₀}(h)` for small `h`, under standard Lean
axioms (`ch4.tex`).

## Main declarations

- `Papers.arxiv_2604_20988.linearNormalMap`: `F_P(ξ) = M (Π_P ξ) + ξ - Π_P ξ`.
- `Papers.arxiv_2604_20988.hilbertProjection_polyhedral_exists_finite_affine`: finite
  piecewise-affine covering of polyhedral Hilbert projection.
- `Papers.arxiv_2604_20988.hilbertProjection_polyhedral_local_criticalCone`: local critical-cone
  reduction `Π_P(ξ₀ + h) = Π_P(ξ₀) + Π_{K₀}(h)` for small `h`.
-/

public section

open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2604_20988

/-! ### 1. Linear Normal Map, Polyhedral KKT, and Carathéodory Bounds -/
section PolyhedralKKT
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear normal map `F_P(ξ) = M (Π_P ξ) + ξ - Π_P ξ` associated with a nonempty complete
convex set `P` and a continuous linear map `M : E →L[ℝ] E`. -/
@[expose] noncomputable def linearNormalMap (P : Set E) (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (M : E →L[ℝ] E) (ξ : E) : E :=
  M (GameTheory.hilbertProjection P hne hcomp hconv ξ) + ξ -
    GameTheory.hilbertProjection P hne hcomp hconv ξ

/-- Definitional unfolding of `linearNormalMap`. -/
theorem linearNormalMap_def (P : Set E) (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (M : E →L[ℝ] E) :
    linearNormalMap P hne hcomp hconv M = fun ξ ↦
      M (GameTheory.hilbertProjection P hne hcomp hconv ξ) + ξ -
        GameTheory.hilbertProjection P hne hcomp hconv ξ := rfl

/-- Pointwise evaluation of `linearNormalMap`. -/
@[simp] theorem linearNormalMap_apply (P : Set E) (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (M : E →L[ℝ] E) (ξ : E) :
    linearNormalMap P hne hcomp hconv M ξ =
      M (GameTheory.hilbertProjection P hne hcomp hconv ξ) + ξ -
        GameTheory.hilbertProjection P hne hcomp hconv ξ := rfl

private abbrev polySet {ι : Type*} (a : ι → E) (c : ι → ℝ) : Set E :=
  {u | ∀ i, inner ℝ (a i) u ≤ c i}
private abbrev pCone {ι : Type*} (a : ι → E) : Set E := polySet a (fun _ ↦ 0)

/-- Any intersection of closed half-spaces `{u | ∀ i, ⟪a i, u⟫ ≤ c i}` is closed. -/
theorem isClosed_polyhedral {ι : Type*} (a : ι → E) (c : ι → ℝ) :
    IsClosed {u : E | ∀ i, inner ℝ (a i) u ≤ c i} := by
  rw [show {u : E | ∀ i, inner ℝ (a i) u ≤ c i} = ⋂ i, {u | inner ℝ (a i) u ≤ c i} by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Any intersection of closed half-spaces `{u | ∀ i, ⟪a i, u⟫ ≤ c i}` is convex. -/
theorem convex_polyhedral {ι : Type*} (a : ι → E) (c : ι → ℝ) :
    Convex ℝ {u : E | ∀ i, inner ℝ (a i) u ≤ c i} :=
  fun _ hx _ hy _ _ ht hs hts i ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have := add_le_add (mul_le_mul_of_nonneg_left (hx i) ht) (mul_le_mul_of_nonneg_left (hy i) hs)
    rwa [← add_mul, hts, one_mul] at this

/-- A polyhedral cone `{u | ∀ i, ⟪a i, u⟫ ≤ 0}` is closed under nonnegative scalar multiples. -/
theorem polyhedralCone_smul {ι : Type*} (a : ι → E) {t : ℝ} (ht : 0 ≤ t) {u : E}
    (hu : u ∈ {u : E | ∀ i, inner ℝ (a i) u ≤ 0}) :
    t • u ∈ {u : E | ∀ i, inner ℝ (a i) u ≤ 0} := fun i ↦ by
  rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos ht (hu i)

/-- Congruence of `GameTheory.hilbertProjection` with respect to set equality. -/
theorem hilbertProjection_congr_set {S₁ S₂ : Set E} (hS : S₁ = S₂)
    (hne₁ : S₁.Nonempty) (hcomp₁ : IsComplete S₁) (hconv₁ : Convex ℝ S₁)
    (hne₂ : S₂.Nonempty) (hcomp₂ : IsComplete S₂) (hconv₂ : Convex ℝ S₂) (ξ : E) :
    GameTheory.hilbertProjection S₁ hne₁ hcomp₁ hconv₁ ξ =
      GameTheory.hilbertProjection S₂ hne₂ hcomp₂ hconv₂ ξ := by subst hS; rfl

/-- Continuity of `linearNormalMap P hne hcomp hconv M`. -/
theorem continuous_linearNormalMap (P : Set E) (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (M : E →L[ℝ] E) : Continuous (linearNormalMap P hne hcomp hconv M) :=
  ((M.continuous.comp (GameTheory.continuous_hilbertProjection P hne hcomp hconv)).add
    continuous_id).sub (GameTheory.continuous_hilbertProjection P hne hcomp hconv)

/-- Positive homogeneity of Hilbert projection onto a polyhedral cone. -/
theorem hilbertProjection_polyhedralCone_smul {ι : Type*} (a : ι → E)
    (hne : {u : E | ∀ i, inner ℝ (a i) u ≤ 0}.Nonempty)
    (hcomp : IsComplete {u : E | ∀ i, inner ℝ (a i) u ≤ 0})
    (hconv : Convex ℝ {u : E | ∀ i, inner ℝ (a i) u ≤ 0})
    {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv (t • ξ) =
      t • GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv ξ := by
  symm; rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  refine ⟨polyhedralCone_smul a ht (GameTheory.hilbertProjection_mem _ _ _ _ ξ), fun z hz ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  · rw [← smul_sub, show z - t • GameTheory.hilbertProjection _ hne hcomp hconv ξ =
      t • (t⁻¹ • z - GameTheory.hilbertProjection _ hne hcomp hconv ξ) by
        rw [smul_sub, smul_inv_smul₀ htpos.ne'], real_inner_smul_left, real_inner_smul_right]
    have hle := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv ξ
      (polyhedralCone_smul a (inv_nonneg.mpr htpos.le) hz)
    nlinarith [mul_nonneg htpos.le htpos.le]

/-- Positive homogeneity of the linear normal map associated with a polyhedral cone. -/
theorem linearNormalMap_polyhedralCone_smul {ι : Type*} (a : ι → E)
    (hne : {u : E | ∀ i, inner ℝ (a i) u ≤ 0}.Nonempty)
    (hcomp : IsComplete {u : E | ∀ i, inner ℝ (a i) u ≤ 0})
    (hconv : Convex ℝ {u : E | ∀ i, inner ℝ (a i) u ≤ 0})
    (M : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    linearNormalMap {u : E | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv M (t • ξ) =
      t • linearNormalMap {u : E | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv M ξ := by
  rw [linearNormalMap_apply, linearNormalMap_apply,
    hilbertProjection_polyhedralCone_smul a hne hcomp hconv ht, map_smul, ← smul_add, ← smul_sub]

/-- The linear normal map associated with a polyhedral cone vanishes at `0`. -/
theorem linearNormalMap_polyhedralCone_zero {ι : Type*} (a : ι → E)
    (hne : {u : E | ∀ i, inner ℝ (a i) u ≤ 0}.Nonempty)
    (hcomp : IsComplete {u : E | ∀ i, inner ℝ (a i) u ≤ 0})
    (hconv : Convex ℝ {u : E | ∀ i, inner ℝ (a i) u ≤ 0}) (M : E →L[ℝ] E) :
    linearNormalMap {u : E | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv M 0 = 0 := by
  have h0 : GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv 0 = 0 :=
    by symm; rw [GameTheory.eq_hilbertProjection_iff]; exact ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  rw [linearNormalMap_apply, h0]; simp

private lemma gradient_inner_sub [CompleteSpace E] (v : E) (c : ℝ) (y : E) :
    ∇ (fun u : E ↦ inner ℝ v u - c) y = v := by
  have hfd : HasFDerivAt (fun u : E ↦ inner ℝ v u - c) (innerSL ℝ v) y :=
    (innerSL ℝ v).hasFDerivAt.sub_const c
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by convert hfd using 1; ext; simp)).gradient

private lemma eq_hilbertProjection_iff_exists_kkt_mixed [CompleteSpace E]
    {ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]
    (a : ιIneq → E) (c : ιIneq → ℝ) (b : ιEq → E) (d : ιEq → ℝ) {P : Set E}
    (hP : P = {u : E | (∀ i, inner ℝ (a i) u ≤ c i) ∧ (∀ j, inner ℝ (b j) u = d j)})
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) {ξ y : E} :
    y = GameTheory.hilbertProjection P hne hcomp hconv ξ ↔
      y ∈ P ∧ ∃ (lam : ιIneq → ℝ) (mu : ιEq → ℝ), (∀ i, 0 ≤ lam i) ∧
        (∀ i, lam i * (inner ℝ (a i) y - c i) = 0) ∧
        ξ - y = (∑ i, lam i • a i) + ∑ j, mu j • b j := by
  have hiff_vi : y = GameTheory.hilbertProjection P hne hcomp hconv ξ ↔
      GameTheory.IsVariationalInequalitySol P (fun z ↦ z - ξ) y := by
    rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv,
      GameTheory.isVariationalInequalitySol_iff]
    have hneg : ∀ z : E, inner ℝ (y - ξ) (z - y) = -inner ℝ (ξ - y) (z - y) := fun z ↦ by
      rw [← inner_neg_left, neg_sub]
    constructor <;> rintro ⟨hy, h⟩ <;> refine ⟨hy, fun z hz ↦ ?_⟩ <;> linarith [h z hz, hneg z]
  rw [hiff_vi]; by_cases hy : y ∈ P
  · let g : ιIneq → E → ℝ := fun i u ↦ inner ℝ (a i) u - c i
    let h : ιEq → E → ℝ := fun j u ↦ inner ℝ (b j) u - d j
    have hP' : P = {u : E | (∀ i, g i u ≤ 0) ∧ (∀ j, h j u = 0)} := by
      rw [hP]; ext; simp [g, h, sub_eq_zero]
    have hacq : (⟨fun _ ↦ 0, h, fun i u ↦ -g i u⟩ :
        Optimization.NonlinearProgram E ιEq ιIneq).HasACQ y :=
      Optimization.hasACQ_upper_of_affine g h (L₁ := fun i ↦ innerSL ℝ (a i)) (c₁ := fun i ↦ -c i)
        (L₂ := fun j ↦ innerSL ℝ (b j)) (c₂ := fun j ↦ -d j)
        (fun _ _ ↦ by simp [g, sub_eq_add_neg]) (fun _ _ ↦ by simp [h, sub_eq_add_neg]) (hP' ▸ hy)
    rw [Optimization.isVariationalInequalitySol_iff_exists_kkt_upper_of_eq_of_hasACQ g h hP' hconv
      hy (fun i ↦ ((innerSL ℝ (a i)).hasFDerivAt.sub_const (c i)).differentiableAt)
      (fun j ↦ ((innerSL ℝ (b j)).hasFDerivAt.sub_const (d j)).differentiableAt) hacq]
    simp only [g, h, gradient_inner_sub, hy, true_and]
    exact ⟨fun ⟨lam, mu, h1, h2, h3⟩ ↦ ⟨lam, mu, h1, h2, by
        calc ξ - y = ((y - ξ) + (∑ i, lam i • a i) + ∑ j, mu j • b j) - (y - ξ) := by rw [h3]; abel
          _ = _ := by abel⟩,
      fun ⟨lam, mu, h1, h2, h3⟩ ↦ ⟨lam, mu, h1, h2, by rw [add_assoc, ← h3]; abel⟩⟩
  · exact ⟨fun h ↦ (hy h.1).elim, fun h ↦ (hy h.1).elim⟩

private lemma exists_linearIndependent_nonneg_comb {ι : Type*}
    (a : ι → E) {B : Finset ι} {ν : ι → ℝ} (hν : ∀ j ∈ B, 0 ≤ ν j) (v : E)
    (hv : v = ∑ j ∈ B, ν j • a j) :
    ∃ (B' : Finset ι) (ν' : ι → ℝ), B' ⊆ B ∧ (∀ j ∈ B', 0 ≤ ν' j) ∧
      LinearIndependent ℝ (fun k : B' ↦ a k.1) ∧ v = ∑ j ∈ B', ν' j • a j := by
  classical
  induction hn : B.card generalizing B ν with
  | zero =>
    obtain rfl : B = ∅ := Finset.card_eq_zero.mp hn
    exact ⟨∅, ν, Subset.rfl, hν, by
      rw [Fintype.linearIndependent_iff]; intro _ _ k; exact (Finset.notMem_empty k.1 k.2).elim, hv⟩
  | succ n ih =>
    by_cases hli : LinearIndependent ℝ (fun k : B ↦ a k.1)
    · exact ⟨B, ν, Subset.rfl, hν, hli, hv⟩
    · rw [Fintype.linearIndependent_iff] at hli; push Not at hli
      rcases hli with ⟨g, hgsum, k₀, hk₀⟩
      let sg : ℝ := if 0 < g k₀ then 1 else -1
      let c : ι → ℝ := fun k ↦ if hk : k ∈ B then sg * g ⟨k, hk⟩ else 0
      have hcsum : ∑ j ∈ B, c j • a j = 0 := by
        rw [← Finset.sum_coe_sort B (fun j ↦ c j • a j),
          show ∑ x : B, c x.1 • a x.1 = ∑ x : B, sg • (g x • a x.1) from
            Finset.sum_congr rfl fun x _ ↦ by simp [c, x.2, mul_smul],
          ← Finset.smul_sum, hgsum, smul_zero]
      have hk₀pos : 0 < c k₀.1 := by
        simp only [c, k₀.2, ↓reduceDIte, sg]; split_ifs with hp
        · linarith
        · linarith [lt_of_le_of_ne (le_of_not_gt hp) hk₀]
      rcases Finset.exists_min_image (B.filter fun j ↦ 0 < c j) (fun j ↦ ν j / c j)
          ⟨k₀.1, Finset.mem_filter.mpr ⟨k₀.2, hk₀pos⟩⟩ with ⟨j₀, hj₀, hmin⟩
      have ⟨hj₀B, hj₀pos⟩ := Finset.mem_filter.mp hj₀
      set t : ℝ := ν j₀ / c j₀; let ν1 : ι → ℝ := fun j ↦ ν j - t * c j
      have hν1 : ∀ j ∈ B.erase j₀, 0 ≤ ν1 j := fun j hj ↦ by
        have hjB := Finset.mem_of_mem_erase hj; by_cases hp : 0 < c j
        · have := (le_div_iff₀ hp).mp (hmin j (Finset.mem_filter.mpr ⟨hjB, hp⟩))
          dsimp [ν1]; linarith
        · have := mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (hν j₀ hj₀B) hj₀pos.le) (le_of_not_gt hp); dsimp [ν1]; linarith [hν j hjB]
      have hv1 : v = ∑ j ∈ B.erase j₀, ν1 j • a j := by
        rw [show ∑ j ∈ B.erase j₀, ν1 j • a j = ∑ j ∈ B, ν1 j • a j by
          rw [← Finset.add_sum_erase B _ hj₀B,
            show ν1 j₀ = 0 by dsimp [ν1, t]; rw [div_mul_cancel₀ _ hj₀pos.ne', sub_self],
            zero_smul, zero_add]]
        simp only [ν1, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hcsum,
          smul_zero, sub_zero]; exact hv
      rcases ih hν1 hv1 (by rw [Finset.card_erase_of_mem hj₀B, hn]; rfl) with
        ⟨B', ν', hB', hν', hli', hv'⟩
      exact ⟨B', ν', hB'.trans (Finset.erase_subset j₀ B), hν', hli', hv'⟩

private lemma exists_coeff_bound_of_linearIndependent {ι : Type*} [Fintype ι]
    (b : ι → E) (hb : LinearIndependent ℝ b) :
    ∃ C > 0, ∀ (c : ι → ℝ) (i : ι), |c i| ≤ C * ‖∑ j, c j • b j‖ := by
  let T : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ b
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun c hc ↦ funext fun i ↦ Fintype.linearIndependent_iff.mp hb c hc i
  let eC := (LinearEquiv.ofInjective T hinj).toContinuousLinearEquiv
  refine ⟨‖eC.symm.toContinuousLinearMap‖ + 1, by positivity, fun c i ↦ ?_⟩
  have h1 : |c i| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm c i
  have h2 : ‖c‖ = ‖eC.symm.toContinuousLinearMap (eC c)‖ := by change ‖c‖ = ‖eC.symm (eC c)‖; simp
  have h3 := eC.symm.toContinuousLinearMap.le_opNorm (eC c)
  have h4 : ‖eC c‖ = ‖∑ j, c j • b j‖ := by
    change ‖T c‖ = _; simp [T, Fintype.linearCombination_apply]
  rw [h4] at h3; nlinarith [norm_nonneg (∑ j, c j • b j)]

end PolyhedralKKT

/-! ### 2. Finite Piecewise-Affine Representation and Local Critical-Cone Reduction -/
section PolyhedralProjectionStructure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite piecewise-affine representation of polyhedral Hilbert projection**: for any nonempty
polyhedral convex set `P = {u : E | ∀ i : Fin ℓ, inner ℝ (a i) u ≤ c i}`, there is a finite
collection of affine maps `ξ ↦ L k ξ + d k` (each `L k` an orthogonal projection onto
`V_J = {u | ∀ j ∈ J, inner ℝ (a j) u = 0}` for linearly independent `{a j | j ∈ J}`, with `d k = 0`
whenever `c = 0`) that pointwise covers `hilbertProjection P`. -/
theorem hilbertProjection_polyhedral_exists_finite_affine {ℓ : ℕ} (a : Fin ℓ → E) (c : Fin ℓ → ℝ)
    (hne : {u : E | ∀ i, inner ℝ (a i) u ≤ c i}.Nonempty)
    (hcomp : IsComplete {u : E | ∀ i, inner ℝ (a i) u ≤ c i})
    (hconv : Convex ℝ {u : E | ∀ i, inner ℝ (a i) u ≤ c i}) :
    ∃ (r : ℕ) (L : Fin r → (E →L[ℝ] E)) (d : Fin r → E),
      (∀ k : Fin r, ∃ (J : Finset (Fin ℓ)) (V : Submodule ℝ E),
        (V : Set E) = {u : E | ∀ j ∈ J, inner ℝ (a j) u = 0} ∧
        LinearIndependent ℝ (fun j : J ↦ a j.1) ∧ L k = V.starProjection) ∧
      ((∀ i, c i = 0) → ∀ k, d k = 0) ∧
      ∀ ξ : E, ∃ k : Fin r,
        GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv ξ =
          L k ξ + d k := by
  classical
  let P : Set E := polySet a c
  let ι := {J : Finset (Fin ℓ) // LinearIndependent ℝ (fun j : J ↦ a j.1)}
  have : Fintype ι := Subtype.fintype _; let eFin := Fintype.equivFin ι
  let V : Finset (Fin ℓ) → Submodule ℝ E := fun J ↦
    { carrier := {u : E | ∀ j ∈ J, inner ℝ (a j) u = 0}
      add_mem' := fun hx hy j hj ↦ by rw [inner_add_right, hx j hj, hy j hj, add_zero]
      zero_mem' := fun _ _ ↦ inner_zero_right _
      smul_mem' := fun _ _ hx j hj ↦ by rw [real_inner_smul_right, hx j hj, mul_zero] }
  let y₀ : Finset (Fin ℓ) → E := fun J ↦
    if ∀ j ∈ J, c j = 0 then 0 else if h : ∃ u : E, ∀ j ∈ J, inner ℝ (a j) u = c j
      then h.choose else 0
  let L : Fin (Fintype.card ι) → (E →L[ℝ] E) := fun k ↦ (V (eFin.symm k).1).starProjection
  let d : Fin (Fintype.card ι) → E := fun k ↦ y₀ (eFin.symm k).1 - L k (y₀ (eFin.symm k).1)
  refine ⟨Fintype.card ι, L, d,
    fun k ↦ ⟨(eFin.symm k).1, V (eFin.symm k).1, rfl, (eFin.symm k).2, rfl⟩,
    fun hc0 k ↦ by
      have hy0 : y₀ (eFin.symm k).1 = 0 := by
        dsimp only [y₀]; exact ite_eq_left_iff.mpr fun h ↦ (h fun j _ ↦ hc0 j).elim
      simp [d, hy0], fun ξ ↦ ?_⟩
  set y := GameTheory.hilbertProjection P hne hcomp hconv ξ
  rcases (eq_hilbertProjection_iff_exists_kkt_mixed a c (Fin.elim0 : Fin 0 → E) Fin.elim0
      (P := P) (by ext; simp [P]) hne hcomp hconv (ξ := ξ) (y := y)).mp rfl with
    ⟨_, lam, _, hlam_nn, hcomp_kkt, hstat⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hstat
  let I : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ inner ℝ (a i) y = c i
  have hstatI : ξ - y = ∑ i ∈ I, lam i • a i := by
    rw [hstat]; symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
    rw [(mul_eq_zero.mp (hcomp_kkt i)).resolve_right fun h0 ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, sub_eq_zero.mp h0⟩), zero_smul]
  rcases exists_linearIndependent_nonneg_comb a (fun j _ ↦ hlam_nn j) (ξ - y) hstatI with
    ⟨J, ν', hJI, _, hliJ, hcomb⟩
  refine ⟨eFin ⟨J, hliJ⟩, ?_⟩
  have hyJ : ∀ j ∈ J, inner ℝ (a j) y = c j := fun j hj ↦ (Finset.mem_filter.mp (hJI hj)).2
  have hy0J : ∀ j ∈ J, inner ℝ (a j) (y₀ J) = c j := by
    by_cases hcJ : ∀ j ∈ J, c j = 0
    · intro j hj
      rw [show y₀ J = 0 by dsimp only [y₀]; exact ite_eq_left_iff.mpr fun h ↦ (h hcJ).elim,
        inner_zero_right, hcJ j hj]
    · have hex : ∃ u : E, ∀ j ∈ J, inner ℝ (a j) u = c j := ⟨y, hyJ⟩
      rw [show y₀ J = hex.choose by
        dsimp only [y₀]; rw [ite_eq_right_iff.mpr fun h ↦ (hcJ h).elim,
          dite_eq_left_of_eq_true (eq_true hex)]]
      exact hex.choose_spec
  have hmemV : y - y₀ J ∈ V J := fun j hj ↦ by rw [inner_sub_right, hyJ j hj, hy0J j hj, sub_self]
  have horth : ξ - y ∈ (V J)ᗮ := (Submodule.mem_orthogonal (V J) _).mpr fun v hv ↦ by
    rw [real_inner_comm, hcomb, sum_inner]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [real_inner_smul_left, hv j hj, mul_zero]
  have horth0 : (V J).starProjection (ξ - y) = 0 := by
    have hadd := Submodule.starProjection_add_starProjection_orthogonal (K := V J) (ξ - y)
    rw [Submodule.starProjection_eq_self_iff.mpr horth] at hadd
    exact add_right_cancel (b := ξ - y) (by simpa [zero_add] using hadd)
  have hproj_eq : (V J).starProjection ξ - (V J).starProjection (y₀ J) = y - y₀ J := by
    rw [← map_sub, show ξ - y₀ J = (y - y₀ J) + (ξ - y) by abel, map_add,
      Submodule.starProjection_eq_self_iff.mpr hmemV, horth0, add_zero]
  simp only [L, d, Equiv.symm_apply_apply]
  calc y = ((V J).starProjection ξ - (V J).starProjection (y₀ J)) + y₀ J := by rw [hproj_eq]; abel
    _ = (V J).starProjection ξ + (y₀ J - (V J).starProjection (y₀ J)) := by abel

/-- Finite piecewise-linear covering of the Hilbert projection onto a polyhedral cone. -/
theorem hilbertProjection_polyhedralCone_exists_finite_linear {ℓ : ℕ} (a : Fin ℓ → E)
    (hne : {u : E | ∀ i, inner ℝ (a i) u ≤ 0}.Nonempty)
    (hcomp : IsComplete {u : E | ∀ i, inner ℝ (a i) u ≤ 0})
    (hconv : Convex ℝ {u : E | ∀ i, inner ℝ (a i) u ≤ 0}) :
    ∃ (r : ℕ) (L : Fin r → (E →L[ℝ] E)), ∀ ξ : E, ∃ k : Fin r,
      GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv ξ =
        L k ξ := by
  rcases hilbertProjection_polyhedral_exists_finite_affine a (fun _ ↦ 0) hne hcomp hconv with
    ⟨r, L, d, _, hd0, hcov⟩
  exact ⟨r, L, fun ξ ↦ by
    rcases hcov ξ with ⟨k, hk⟩; exact ⟨k, by simpa [hd0 (fun _ ↦ rfl) k] using hk⟩⟩

/-- **Local critical-cone reduction for polyhedral Hilbert projection**: at every `ξ₀ : E` with
`y₀ = Π_P ξ₀` and critical cone
`K₀ = {w | (∀ i, ⟪a i, y₀⟫ = c i → ⟪a i, w⟫ ≤ 0) ∧ ⟪ξ₀ - y₀, w⟫ = 0}`,
there exists `δ > 0` such that `Π_P(ξ₀ + h) = y₀ + Π_{K₀}(h)` for all `‖h‖ < δ`. -/
theorem hilbertProjection_polyhedral_local_criticalCone {ℓ : ℕ}
    (a : Fin ℓ → E) (c : Fin ℓ → ℝ)
    (hne : {u : E | ∀ i, inner ℝ (a i) u ≤ c i}.Nonempty)
    (hcomp : IsComplete {u : E | ∀ i, inner ℝ (a i) u ≤ c i})
    (hconv : Convex ℝ {u : E | ∀ i, inner ℝ (a i) u ≤ c i}) (ξ₀ : E)
    (hneK : {w : E | (∀ i : Fin ℓ, inner ℝ (a i) (GameTheory.hilbertProjection
        {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv ξ₀) = c i → inner ℝ (a i) w ≤ 0) ∧
      inner ℝ (ξ₀ - GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ c i}
        hne hcomp hconv ξ₀) w = 0}.Nonempty)
    (hcompK : IsComplete {w : E | (∀ i : Fin ℓ, inner ℝ (a i) (GameTheory.hilbertProjection
        {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv ξ₀) = c i → inner ℝ (a i) w ≤ 0) ∧
      inner ℝ (ξ₀ - GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ c i}
        hne hcomp hconv ξ₀) w = 0})
    (hconvK : Convex ℝ {w : E | (∀ i : Fin ℓ, inner ℝ (a i) (GameTheory.hilbertProjection
        {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv ξ₀) = c i → inner ℝ (a i) w ≤ 0) ∧
      inner ℝ (ξ₀ - GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ c i}
        hne hcomp hconv ξ₀) w = 0}) :
    ∃ δ > 0, ∀ h : E, ‖h‖ < δ →
      GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv (ξ₀ + h) =
        GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv ξ₀ +
          GameTheory.hilbertProjection
            {w : E | (∀ i : Fin ℓ, inner ℝ (a i) (GameTheory.hilbertProjection
                {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv ξ₀) = c i →
                  inner ℝ (a i) w ≤ 0) ∧
              inner ℝ (ξ₀ - GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ c i}
                hne hcomp hconv ξ₀) w = 0} hneK hcompK hconvK h := by
  classical
  let P : Set E := polySet a c; set y₀ := GameTheory.hilbertProjection P hne hcomp hconv ξ₀
  have hy₀P : y₀ ∈ P := GameTheory.hilbertProjection_mem P hne hcomp hconv ξ₀
  let K₀ : Set E := {w | (∀ i : Fin ℓ, inner ℝ (a i) y₀ = c i → inner ℝ (a i) w ≤ 0) ∧
    inner ℝ (ξ₀ - y₀) w = 0}
  let I₀ := Finset.univ.filter fun i : Fin ℓ ↦ inner ℝ (a i) y₀ = c i
  have hK₀_eq : K₀ = {w | (∀ i : I₀, inner ℝ (a i.1) w ≤ 0) ∧
      (∀ _ : Unit, inner ℝ (ξ₀ - y₀) w = 0)} := by ext w; simp [K₀, I₀]
  let b : Bool ⊕ Fin ℓ → E := Sum.elim (fun s ↦ if s then ξ₀ - y₀ else -(ξ₀ - y₀)) a
  let LI := {S : Finset (Bool ⊕ Fin ℓ) // LinearIndependent ℝ (fun k : S ↦ b k.1)}
  have : Fintype LI := Subtype.fintype _
  choose CS hCS_pos hCS_bound using fun S : LI ↦
    exists_coeff_bound_of_linearIndependent (fun k : S.1 ↦ b k.1) S.2
  let emptyLI : LI := ⟨∅, by
    rw [Fintype.linearIndependent_iff]; intro _ _ k; exact (Finset.notMem_empty k.1 k.2).elim⟩
  let C : ℝ := Finset.univ.sup' ⟨emptyLI, Finset.mem_univ _⟩ CS
  have hC_pos : 0 < C := lt_of_lt_of_le (hCS_pos emptyLI) (Finset.le_sup' CS (Finset.mem_univ _))
  let Iinact := Finset.univ.filter fun i : Fin ℓ ↦ i ∉ I₀
  let δ₁ : ℝ := if h : Iinact.Nonempty then
    Iinact.inf' h fun i ↦ (c i - inner ℝ (a i) y₀) / (‖a i‖ + 1) else 1
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]; split_ifs with hne_in
    · exact (Finset.lt_inf'_iff hne_in).mpr fun i hi ↦ div_pos (sub_pos.mpr (lt_of_le_of_ne (hy₀P i)
        fun heq ↦ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)))
        (by positivity)
    · exact one_pos
  refine ⟨min δ₁ (1 / (2 * C)), lt_min hδ₁_pos (by positivity), fun h hh ↦ ?_⟩
  have hh₁ : ‖h‖ < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh₂ : ‖h‖ < 1 / (2 * C) := lt_of_lt_of_le hh (min_le_right _ _)
  set w := GameTheory.hilbertProjection K₀ hneK hcompK hconvK h
  have h0K₀ : (0 : E) ∈ K₀ := ⟨fun _ _ ↦ by simp, by simp⟩
  have hw_norm : ‖w‖ ≤ ‖h‖ := by
    have hd := (GameTheory.lipschitzWith_one_hilbertProjection K₀ hneK hcompK hconvK).dist_le_mul
      h 0
    rwa [dist_eq_norm, dist_eq_norm, GameTheory.hilbertProjection_eq_self hneK hcompK hconvK h0K₀,
      sub_zero, sub_zero, NNReal.coe_one, one_mul] at hd
  have hhw_norm : ‖h - w‖ ≤ ‖h‖ := by
    rw [GameTheory.norm_sub_hilbertProjection_eq_iInf]
    exact (ciInf_le (f := fun u : K₀ ↦ ‖h - u.1‖) ⟨0, by rintro _ ⟨u, rfl⟩; positivity⟩
      ⟨0, h0K₀⟩).trans (by simp)
  rcases (eq_hilbertProjection_iff_exists_kkt_mixed (fun i : I₀ ↦ a i.1) (fun _ ↦ 0)
      (fun _ : Unit ↦ ξ₀ - y₀) (fun _ ↦ 0) hK₀_eq hneK hcompK hconvK (ξ := h) (y := w)).mp rfl with
    ⟨hwK₀, ν, α, hν_nn, hν_comp, hν_stat⟩
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hν_stat
  let B := I₀.filter fun i ↦ inner ℝ (a i) w = 0
  let T : Finset (Bool ⊕ Fin ℓ) :=
    {Sum.inl true, Sum.inl false} ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩
  let w0 : Bool ⊕ Fin ℓ → ℝ := Sum.elim (fun s ↦ if s then max (α ()) 0 else max (-α ()) 0)
    (fun i ↦ if hi : i ∈ I₀ then ν ⟨i, hi⟩ else 0)
  have hcomb_hw : h - w = ∑ k ∈ T, w0 k • b k := by
    have hdisj : Disjoint ({Sum.inl true, Sum.inl false} : Finset (Bool ⊕ Fin ℓ))
        (B.map ⟨Sum.inr, Sum.inr_injective⟩) := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rcases Finset.mem_map.mp h2 with ⟨_, _, rfl⟩; simp at h1
    have htf : (Sum.inl true : Bool ⊕ Fin ℓ) ≠ Sum.inl false := fun h ↦ by cases h
    rw [show ∑ k ∈ T, w0 k • b k = (w0 (Sum.inl true) • b (Sum.inl true) +
        w0 (Sum.inl false) • b (Sum.inl false)) + ∑ i ∈ B, w0 (Sum.inr i) • b (Sum.inr i) by
      rw [Finset.sum_union hdisj, Finset.sum_pair htf, Finset.sum_map]; rfl, hν_stat, add_comm]
    congr 1
    · simp only [w0, b, Sum.elim_inl, ↓reduceIte, Bool.false_eq_true, smul_neg, ← sub_eq_add_neg,
        ← sub_smul]; congr 1
      rcases le_total (α ()) 0 with hle | hle
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
      · rw [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)]; ring
    · rw [Finset.sum_coe_sort I₀ (fun i ↦ (if hi : i ∈ I₀ then ν ⟨i, hi⟩ else 0) • a i) |>.symm
        |>.trans (Finset.sum_congr rfl fun i _ ↦ by simp [i.2]) |>.symm]
      symm; refine Finset.sum_subset (Finset.filter_subset _ I₀) fun i hi0 hiB ↦ ?_
      have hν0 : ν ⟨i, hi0⟩ = 0 := (mul_eq_zero.mp (by simpa using hν_comp ⟨i, hi0⟩)).resolve_right
        fun h0 ↦ hiB (Finset.mem_filter.mpr ⟨hi0, h0⟩)
      simp [w0, b, hi0, hν0]
  rcases exists_linearIndependent_nonneg_comb b (fun k _ ↦ by
      cases k with
      | inl s => cases s <;> exact le_max_right _ _
      | inr i =>
        simp only [w0, Sum.elim_inr]; split_ifs with hi
        · exact hν_nn ⟨i, hi⟩
        · exact le_rfl)
      (h - w) hcomb_hw with ⟨S, w', hST, hw'_nn, hli', hcomb'⟩
  have hw'_bd : ∀ k ∈ S, w' k ≤ C * ‖h‖ := fun k hk ↦ by
    have hbd := hCS_bound ⟨S, hli'⟩ (fun x : S ↦ w' x.1) ⟨k, hk⟩
    rw [show ∑ x : S, w' x.1 • b x.1 = h - w by rw [hcomb', ← Finset.sum_coe_sort S]] at hbd
    exact (le_abs_self _).trans (hbd.trans ((mul_le_mul_of_nonneg_right
      (Finset.le_sup' CS (Finset.mem_univ _)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hhw_norm hC_pos.le)))
  symm; rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  refine ⟨fun i ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hi : i ∈ I₀
    · have hi_eq : inner ℝ (a i) y₀ = c i := (Finset.mem_filter.mp hi).2
      rw [inner_add_right, hi_eq]; linarith [hwK₀.1 i hi_eq]
    · have hi_in : i ∈ Iinact := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hδ₁_le : δ₁ ≤ (c i - inner ℝ (a i) y₀) / (‖a i‖ + 1) := by
        dsimp only [δ₁]; rw [dite_eq_left_of_eq_true (eq_true ⟨i, hi_in⟩)]
        exact Finset.inf'_le _ hi_in
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖a i‖ + 1)).mp
        (lt_of_le_of_lt hw_norm (lt_of_lt_of_le hh₁ hδ₁_le))
      rw [inner_add_right]; nlinarith [real_inner_le_norm (a i) w, norm_nonneg w]
  · have hv0_le : inner ℝ (ξ₀ - y₀) (z - (y₀ + w)) ≤ 0 := by
      rw [show z - (y₀ + w) = (z - y₀) - w by abel, inner_sub_right, hwK₀.2, sub_zero]
      exact GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv ξ₀ hz
    have hsplit : ξ₀ + h - (y₀ + w) =
        (1 - if Sum.inl false ∈ S then w' (Sum.inl false) else 0) • (ξ₀ - y₀) +
        ∑ k ∈ S.erase (Sum.inl false), w' k • b k := by
      by_cases hf : Sum.inl false ∈ S
      · simp only [hf, ↓reduceIte, sub_smul, one_smul]; rw [← Finset.add_sum_erase S _ hf] at hcomb'
        simp only [b, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, smul_neg] at hcomb'
        calc ξ₀ + h - (y₀ + w) = (ξ₀ - y₀) + (h - w) := by abel
          _ = _ := by rw [hcomb']; abel
      · simp only [hf, ↓reduceIte, sub_zero, one_smul, Finset.erase_eq_of_notMem hf]
        calc ξ₀ + h - (y₀ + w) = (ξ₀ - y₀) + (h - w) := by abel
          _ = _ := by rw [hcomb']
    rw [hsplit, inner_add_left, real_inner_smul_left, sum_inner]
    refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos ?_ hv0_le) (Finset.sum_nonpos fun k hk ↦ ?_)
    · split_ifs with hf
      · nlinarith [hw'_bd _ hf, (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hh₂]
      · norm_num
    · have hkS := Finset.mem_of_mem_erase hk
      rw [real_inner_smul_left]; refine mul_nonpos_of_nonneg_of_nonpos (hw'_nn k hkS) ?_
      cases k with
      | inl s =>
        cases s with | false => exact (Finset.ne_of_mem_erase hk rfl).elim | true => exact hv0_le
      | inr i =>
        have hiB : i ∈ B := by
          have := hST hkS; simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, false_or, Sum.inr.injEq,
            exists_eq_right] at this; exact this
        rw [show b (Sum.inr i) = a i from rfl, inner_sub_right, inner_add_right,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hiB).1).2, (Finset.mem_filter.mp hiB).2,
          add_zero]; linarith [hz i]

end PolyhedralProjectionStructure
end Papers.arxiv_2604_20988
