module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Anqi Li, Dor Minzer, "An FKN
   Theorem for the Binary Grassmann Scheme", arXiv:2608.11320 (v1),
   https://arxiv.org/abs/2608.11320v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11320.BilinearReduction
public import Papers.arxiv_2608_11320.Projections

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Global Hypercontractivity and Residual Bounds on the Binary Grassmann Scheme

This module completes the reduction from the binary Grassmann scheme
$\mathcal{G}_\ell(V)$ to the bilinear scheme $M_{n \times \ell}(\mathbb{F}_2)$ via the
hyperplane averaging operator $S$, establishes the degree-1 global hypercontractive inequality,
and proves $(1, \eta)$-globalness and the $L^2$ residual estimate
for $h_\eta = f \mathbf{1}_{\overline{E_\eta}}$ for Yuval Filmus, Anqi Li, and Dor Minzer, *An
FKN Theorem for the
Binary Grassmann Scheme*, `arXiv:2608.11320v1`. All results are proved unconditionally under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_11320.hyperplaneAvgOp`: hyperplane averaging operator
  $S h(W) = \mathbb{E}_{L \le W}[h(L)]$ and `hyperplaneAvgOp_eq_expect_add`.
- `Papers.arxiv_2608_11320.hyperplaneOfNeZero`,
  `Papers.arxiv_2608_11320.walshFourier_bilinLift_rankOne`,
  `Papers.arxiv_2608_11320.l2NormSq_hyperplaneAvgOp_projEqOne_le`,
  `Papers.arxiv_2608_11320.l2NormSq_projEqOne_le_two_pow_mul`,
  `Papers.arxiv_2608_11320.l2NormSq_projEqOne_le_bilin`: Appendix A.1
  Fourier-analytic reduction on $\mathcal{G}_\ell(\mathbb{F}_2^n)$.
- `Papers.arxiv_2608_11320.l2NormSq_projLeOne_le_of_isOneGlobal`:
  level-1 global hypercontractive inequality $\|P_{\le 1} f\|_2^2 \le C \eta^{1/4} \mathbb{E}[f]$.
- `Papers.arxiv_2608_11320.hEta_isOneGlobal`:
  $(1, \eta)$-globalness of $h_\eta$.
- `Papers.arxiv_2608_11320.l2Norm_hEta_le`:
  residual bound $\|h_\eta\|_2 \le (\sqrt{\varepsilon} + C \eta^{1/16}) \|f\|_2$.

## Source correspondence

- `main.tex` (`arXiv:2608.11320v1`):
  - Section 3.3 (`main.tex:369-375`): `l2NormSq_projLeOne_le_of_isOneGlobal`.
  - Section 3.3 (`main.tex:391-396`): `hEta_isOneGlobal`.
  - Section 3.3 (`main.tex:406-446`): `l2Norm_hEta_le`.
  - Appendix A.1 (`main.tex:727-843`): `hyperplaneAvgOp`, `hyperplaneAvgOp_eq_expect_add`,
    `walshFourier_bilinLift_rankOne`,
    `l2NormSq_hyperplaneAvgOp_projEqOne_le`,
    `l2NormSq_projEqOne_le_two_pow_mul`, `l2NormSq_projEqOne_le_bilin`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_11320

open scoped BigOperators Finset
open GrassmannScheme BooleanFunction

section HyperplaneAveraging

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [left; right] <;> rfl

private lemma muHyperplane_const {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ : ℕ} (hℓn : ℓ < Module.finrank (ZMod 2) V) (c : ℝ)
    {W : Submodule (ZMod 2) V}
    (hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) :
    muHyperplane (fun _ : Grassmannian (ZMod 2) ℓ V ↦ c) W = c := by
  classical
  rw [muHyperplane_def]
  set s := Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W
  have hs_pos : (s.card : ℝ) ≠ 0 := by
    rw [show s.card = qBinom 2 (Module.finrank (ZMod 2) V - 1) ℓ from
      card_grassmannian_le_hyperplane hW]
    exact (Nat.cast_pos.mpr (Nat.qBinom_pos 2 (by omega))).ne'
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs_pos, one_mul]

/-- Hyperplane averaging operator $S \colon L^2(\sqbinom{V}{\ell}) \to L^2(\sqbinom{V}{n - 1})$
given by $S h(W) = \mathbb{E}_{L \le W}[h(L)]$. -/
def hyperplaneAvgOp {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] (ℓ : ℕ) :
    Space (ZMod 2) V ℓ →ₗ[ℝ] Space (ZMod 2) V (Module.finrank (ZMod 2) V - 1) where
  toFun h := WithLp.toLp 2 fun W ↦ muHyperplane (⇑h) W.submodule
  map_add' h₁ h₂ := by
    ext W
    classical
    simp [muHyperplane_def, Finset.sum_add_distrib, mul_add]
  map_smul' c h := by
    ext W
    classical
    simp [muHyperplane_def, ← Finset.mul_sum, mul_left_comm]

/-- Definitional unfolding of `hyperplaneAvgOp`. -/
theorem hyperplaneAvgOp_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] (ℓ : ℕ)
    (h : Space (ZMod 2) V ℓ) :
    hyperplaneAvgOp ℓ h = WithLp.toLp 2 fun W ↦ muHyperplane (⇑h) W.submodule := by
  rfl

/-- Coordinate evaluation of `hyperplaneAvgOp`. -/
@[simp, grind =]
theorem hyperplaneAvgOp_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (ℓ : ℕ) (h : Space (ZMod 2) V ℓ)
    (W : Grassmannian (ZMod 2) (Module.finrank (ZMod 2) V - 1) V) :
    hyperplaneAvgOp ℓ h W = muHyperplane (⇑h) W.submodule := by
  rfl

/-- Hyperplane averaging annihilates components orthogonal to $J_{\le 1}$ (`\label{eq:6}`,
`main.tex:752-754`): $S h = \mathbb{E}[h] + S(P_{=1} h)$. -/
theorem hyperplaneAvgOp_eq_expect_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < Module.finrank (ZMod 2) V)
    (h : Space (ZMod 2) V ℓ) :
    hyperplaneAvgOp ℓ h =
      (WithLp.toLp 2 fun _ ↦ expect ⇑h) + hyperplaneAvgOp ℓ (projEqOne ℓ h) := by
  have hdecomp : h = (h - projLeOne ℓ h) + (projEqZero ℓ h + projEqOne ℓ h) := by
    rw [← projLeOne_eq_projEqZero_add_projEqOne hℓ h]
    abel
  have hS_orth : hyperplaneAvgOp ℓ (h - projLeOne ℓ h) = 0 := by
    ext W
    rw [hyperplaneAvgOp_apply, PiLp.zero_apply]
    have hW : Module.finrank (ZMod 2) W.submodule + 1 = Module.finrank (ZMod 2) V := by
      rw [W.finrank_submodule]
      omega
    have hexp := expect_mul_hyperplaneIndicator hℓn.le ⇑(h - projLeOne ℓ h) hW
    have hprob : expect (fun L ↦
        (h - projLeOne ℓ h) L * hyperplaneIndicator (F := ZMod 2) W.submodule ℓ L) = 0 := by
      rw [← probInner_def, probInner_eq_card_inv_mul_inner]
      have horth : h - projLeOne ℓ h ∈ (inclSubspace (F := ZMod 2) (V := V) ℓ 1)ᗮ := by
        rw [projLeOne_def]
        exact Submodule.sub_starProjection_mem_orthogonal h
      have hmem : hyperplaneIndicator (F := ZMod 2) W.submodule ℓ ∈
          inclSubspace (F := ZMod 2) (V := V) ℓ 1 :=
        hyperplaneIndicator_mem_inclSubspace_one hW hℓ
      rw [(Submodule.mem_orthogonal' _ _).mp horth _ hmem, mul_zero]
    rw [hprob] at hexp
    have hnum_pos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hcoeff_pos :
        0 < ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
          ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) :=
      div_pos hnum_pos hden_pos
    exact ((mul_eq_zero.mp hexp.symm).resolve_left hcoeff_pos.ne')
  have hS_zero : hyperplaneAvgOp ℓ (projEqZero ℓ h) = WithLp.toLp 2 fun _ ↦ expect ⇑h := by
    ext W
    rw [hyperplaneAvgOp_apply, projEqZero_eq_const hℓn.le h]
    have hW : Module.finrank (ZMod 2) W.submodule + 1 = Module.finrank (ZMod 2) V := by
      rw [W.finrank_submodule]
      omega
    exact muHyperplane_const hℓn (expect ⇑h) hW
  conv_lhs => rw [hdecomp, map_add, map_add, hS_orth, zero_add, hS_zero]

end HyperplaneAveraging

section CoordinateRankOneAndBilinearEq

private lemma finrank_ker_dotProductDualEquiv {n : ℕ} (hn : 1 ≤ n)
    {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (dotProductDualEquiv n u)) = n - 1 := by
  let φ := dotProductDualEquiv n u
  have hφ0 : φ ≠ 0 := fun h ↦ hu ((dotProductDualEquiv n).injective (h.trans (map_zero _).symm))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, φ x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ0 (LinearMap.ext h)
  have hx1 : φ x₀ = 1 := (zmod2_eq_zero_or_one (φ x₀)).resolve_left hx₀
  have hrange : LinearMap.range φ = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨c • x₀, by rw [map_smul, hx1, smul_eq_mul, mul_one]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  dsimp only [φ] at hrk
  omega

/-- Canonical bijection $u \mapsto \mathrm{span}(u)^\perp = \ker(x \mapsto u \cdot x)$ between
nonzero vectors in $\mathbb{F}_2^n$ and hyperplanes in $\mathbb{F}_2^n$. -/
def hyperplaneOfNeZero {n : ℕ} (hn : 1 ≤ n) :
    {u : Fin n → ZMod 2 // u ≠ 0} ≃
      Grassmannian (ZMod 2) (Module.finrank (ZMod 2) (Fin n → ZMod 2) - 1) (Fin n → ZMod 2) :=
  let f : {u : Fin n → ZMod 2 // u ≠ 0} →
      Grassmannian (ZMod 2) (Module.finrank (ZMod 2) (Fin n → ZMod 2) - 1) (Fin n → ZMod 2) :=
    fun u ↦ ⟨LinearMap.ker (dotProductDualEquiv n u.1), Module.Finite.of_finite, by
      rw [Module.finrank_fin_fun]
      exact finrank_ker_dotProductDualEquiv hn u.2⟩
  Equiv.ofBijective f <| by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · intro u₁ u₂ h
      have hker : LinearMap.ker (dotProductDualEquiv n u₁.1) =
          LinearMap.ker (dotProductDualEquiv n u₂.1) := congrArg Grassmannian.submodule h
      have hφ : dotProductDualEquiv n u₁.1 = dotProductDualEquiv n u₂.1 := by
        refine LinearMap.ext fun x ↦ ?_
        have h0 : dotProductDualEquiv n u₁.1 x = 0 ↔ dotProductDualEquiv n u₂.1 x = 0 := by
          simpa [LinearMap.mem_ker] using SetLike.ext_iff.mp hker x
        rcases zmod2_eq_zero_or_one (dotProductDualEquiv n u₁.1 x) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (dotProductDualEquiv n u₂.1 x) with h2 | h2
        · exact h1.trans h2.symm
        · exfalso; have := h0.mp h1; simp [this] at h2
        · exfalso; have := h0.mpr h2; simp [this] at h1
        · exact h1.trans h2.symm
      exact Subtype.ext ((dotProductDualEquiv n).injective hφ)
    · have hcard_u : Fintype.card {u : Fin n → ZMod 2 // u ≠ 0} = 2 ^ n - 1 := by
        rw [Fintype.card_subtype,
          show Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ u ≠ 0) = Finset.univ.erase 0 by
            ext u; simp,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
          ZMod.card 2, Fintype.card_fin]
      have hq : qBinom 2 n 1 = 2 ^ n - 1 := by
        have h := qBinom_succ_succ_mul_pow_sub_one 2 (a := n - 1) (b := 0) (Nat.zero_le _)
        rw [show n - 1 + 1 = n by omega, zero_add, pow_one, show 2 - 1 = 1 by decide, mul_one,
          qBinom_zero_right, one_mul] at h
        exact h
      rw [hcard_u, card_grassmannian, ZMod.card 2, Module.finrank_fin_fun,
        ← qBinom_symm 2 (Nat.sub_le n 1), Nat.sub_sub_self hn, hq]

/-- Underlying submodule of `hyperplaneOfNeZero hn u` is
`LinearMap.ker (dotProductDualEquiv n u.1)`. -/
@[simp, grind =]
theorem hyperplaneOfNeZero_submodule {n : ℕ} (hn : 1 ≤ n)
    (u : {u : Fin n → ZMod 2 // u ≠ 0}) :
    (hyperplaneOfNeZero hn u).submodule = LinearMap.ker (dotProductDualEquiv n u.1) := by
  rfl

/-- Membership characterization for `hyperplaneOfNeZero hn u`. -/
theorem mem_hyperplaneOfNeZero_iff {n : ℕ} (hn : 1 ≤ n)
    (u : {u : Fin n → ZMod 2 // u ≠ 0}) (x : Fin n → ZMod 2) :
    x ∈ (hyperplaneOfNeZero hn u).submodule ↔ dotProduct u.1 x = 0 := by
  rw [hyperplaneOfNeZero_submodule, LinearMap.mem_ker, dotProductDualEquiv_apply]

private lemma sum_rank_eq_fiberwise {n ℓ : ℕ} (hℓn : ℓ ≤ n)
    (g : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ)
    (hg : ∀ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), M.rank ≠ ℓ → g M = 0) :
    ∑ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), g M =
      ∑ L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2),
        ∑ M ∈ Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          colSpan M = L.submodule), g M := by
  classical
  obtain ⟨W₀, -, hW₀⟩ := Submodule.exists_le_and_finrank_eq
    (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) (by simpa [Module.finrank_fin_fun] using hℓn)
  let L₀ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) := ⟨W₀, Module.Finite.of_finite, hW₀⟩
  let toL : Matrix (Fin n) (Fin ℓ) (ZMod 2) → Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) :=
    fun M ↦ if h : M.rank = ℓ then
      ⟨colSpan M, ⟨Module.Finite.of_finite, (finrank_colSpan_eq_rank M).trans h⟩⟩ else L₀
  have htoL_eq : ∀ {M : Matrix (Fin n) (Fin ℓ) (ZMod 2)} (h : M.rank = ℓ),
      toL M = ⟨colSpan M, ⟨Module.Finite.of_finite, (finrank_colSpan_eq_rank M).trans h⟩⟩ :=
    fun h ↦ dite_eq_left h
  have hsplit : ∑ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), g M =
      ∑ M ∈ Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ M.rank = ℓ), g M := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases h : M.rank = ℓ
    · simp [h]
    · simp [h, hg M h]
  rw [hsplit, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ M.rank = ℓ)
    (t := (Finset.univ : Finset (Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2))))
    (g := toL) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  congr 1
  ext M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hM, hto⟩
    rw [htoL_eq hM] at hto
    exact congrArg Grassmannian.submodule hto
  · intro hcol
    have hr : M.rank = ℓ := by rw [← finrank_colSpan_eq_rank, hcol, L.finrank_submodule]
    refine ⟨hr, ?_⟩
    rw [htoL_eq hr]
    exact Grassmannian.ext hcol

private lemma fiber_zmod2Sign_dotProduct {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    {u : Fin n → ZMod 2} (hu : u ≠ 0) (L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2)) :
    (∑ M ∈ Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
        colSpan M = L.submodule),
      zmod2Sign (dotProduct u (fun i ↦ M i ⟨0, hℓ⟩))) =
      (fullRankCount ℓ : ℝ) *
        (((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) *
          hyperplaneIndicator (F := ZMod 2) (hyperplaneOfNeZero hn ⟨u, hu⟩).submodule ℓ L -
          ((2 : ℝ) ^ ℓ - 1)⁻¹) := by
  classical
  let j₀ : Fin ℓ := ⟨0, hℓ⟩
  let W := (hyperplaneOfNeZero hn ⟨u, hu⟩).submodule
  have h2l_gt : (1 : ℝ) < (2 : ℝ) ^ ℓ := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
    linarith
  have h2l_ne : (2 : ℝ) ^ ℓ - 1 ≠ 0 := by linarith
  by_cases hLW : L.submodule ≤ W
  · have hconst : ∀ M ∈ Finset.univ.filter
        (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ colSpan M = L.submodule),
        zmod2Sign (dotProduct u (fun i ↦ M i j₀)) = 1 := fun M hM ↦ by
      have hcolM : (fun i ↦ M i j₀) ∈ L.submodule :=
        (SetLike.ext_iff.mp (Finset.mem_filter.mp hM).2 _).mp (col_mem_colSpan M j₀)
      have hdot0 : dotProduct u (fun i ↦ M i j₀) = 0 :=
        (mem_hyperplaneOfNeZero_iff hn ⟨u, hu⟩ _).mp (hLW hcolM)
      rw [hdot0, zmod2Sign_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one, card_colSpan_eq L,
      hyperplaneIndicator_apply_of_le hLW]
    field_simp
  · let γL : Module.Dual (ZMod 2) L.submodule :=
      (dotProductDualEquiv n u).comp L.submodule.subtype
    have hγL_ne : γL ≠ 0 := by
      intro h0
      apply hLW
      intro x hx
      rw [mem_hyperplaneOfNeZero_iff]
      have hx0 := LinearMap.congr_fun h0 ⟨x, hx⟩
      simpa [γL] using hx0
    have hsum_γL : ∑ x : L.submodule, zmod2Sign (γL x) = 0 := sum_zmod2Sign_eq_zero_of_ne hγL_ne
    have hsum_erase :
        ∑ x ∈ Finset.univ.erase (0 : L.submodule), zmod2Sign (γL x) = -1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun x : L.submodule ↦ zmod2Sign (γL x))
        (Finset.mem_univ 0)] at hsum_γL
      have h0 : zmod2Sign (γL 0) = 1 := by simp
      linarith
    let s := Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ colSpan M = L.submodule
    let t := Finset.univ.erase (0 : L.submodule)
    let col0 : Matrix (Fin n) (Fin ℓ) (ZMod 2) → L.submodule := fun M ↦
      if h : (fun i ↦ M i j₀) ∈ L.submodule then ⟨fun i ↦ M i j₀, h⟩ else 0
    have hmaps : ∀ M ∈ s, col0 M ∈ t := fun M hM ↦ by
      have hspan : colSpan M = L.submodule := (Finset.mem_filter.mp hM).2
      have hmem : (fun i ↦ M i j₀) ∈ L.submodule :=
        (SetLike.ext_iff.mp hspan _).mp (col_mem_colSpan M j₀)
      have hrank : M.rank = ℓ := by rw [← finrank_colSpan_eq_rank, hspan, L.finrank_submodule]
      have hli : LinearIndependent (ZMod 2) (fun j : Fin ℓ ↦ fun i : Fin n ↦ M i j) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [← Matrix.rank, hrank, Module.finrank_fin_fun] at hrk
        have hker : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc_ker : c ∈ LinearMap.ker M.mulVecLin := by
          rw [LinearMap.mem_ker]
          ext i
          have hci := congrFun hc i
          simpa [Matrix.mulVec, dotProduct, mul_comm] using hci
        rw [hker] at hc_ker
        intro j
        exact congrFun hc_ker j
      have hne0 : (fun i ↦ M i j₀) ≠ 0 := hli.ne_zero j₀
      refine Finset.mem_erase.mpr ⟨fun h0 ↦ hne0 ?_, Finset.mem_univ _⟩
      have hcol0 : col0 M = ⟨fun i ↦ M i j₀, hmem⟩ := dite_eq_left hmem
      rw [hcol0] at h0
      exact congrArg Subtype.val h0
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps
      (fun M ↦ zmod2Sign (dotProduct u (fun i ↦ M i j₀)))
    have heach : ∀ x ∈ t,
        (∑ M ∈ s.filter (fun M ↦ col0 M = x), zmod2Sign (dotProduct u (fun i ↦ M i j₀))) =
          (fixedColCount ℓ j₀ : ℝ) * zmod2Sign (γL x) := fun x hx ↦ by
      have hx0 : x.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h0)
      have hflt : s.filter (fun M ↦ col0 M = x) =
          Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
            (∀ i, M i j₀ = x.1 i) ∧ colSpan M = L.submodule := by
        ext M
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hspan, hcol⟩
          have hmem : (fun i ↦ M i j₀) ∈ L.submodule :=
            (SetLike.ext_iff.mp hspan _).mp (col_mem_colSpan M j₀)
          have hcol0 : col0 M = ⟨fun i ↦ M i j₀, hmem⟩ := dite_eq_left hmem
          rw [hcol0] at hcol
          exact ⟨fun i ↦ congrFun (congrArg Subtype.val hcol) i, hspan⟩
        · rintro ⟨hcol, hspan⟩
          have hmem : (fun i ↦ M i j₀) ∈ L.submodule :=
            (SetLike.ext_iff.mp hspan _).mp (col_mem_colSpan M j₀)
          have hcol0 : col0 M = ⟨fun i ↦ M i j₀, hmem⟩ := dite_eq_left hmem
          refine ⟨hspan, ?_⟩
          rw [hcol0]
          exact Subtype.ext (funext hcol)
      have hconst : ∀ M ∈ s.filter (fun M ↦ col0 M = x),
          zmod2Sign (dotProduct u (fun i ↦ M i j₀)) = zmod2Sign (γL x) := fun M hM ↦ by
        rw [hflt, Finset.mem_filter] at hM
        rw [show (fun i ↦ M i j₀) = x.1 from funext hM.2.1]
        rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hflt,
        card_col_eq_and_colSpan_eq L j₀ hx0 x.2, nsmul_eq_mul]
    rw [← hfib, Finset.sum_congr rfl heach, ← Finset.mul_sum, hsum_erase, mul_neg_one]
    have hfull : (fullRankCount ℓ : ℝ) = ((2 : ℝ) ^ ℓ - 1) * (fixedColCount ℓ j₀ : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (fullRankCount_eq_mul_fixedColCount ℓ j₀)
      push_cast [Nat.one_le_pow ℓ 2 (by decide)] at h
      exact h
    rw [hyperplaneIndicator_apply_of_not_le hLW, hfull, mul_zero, zero_sub]
    field_simp

/-- Rank-1 Walsh–Fourier coefficient of the bilinear lift (`\label{eq:9}`, `main.tex:776-789`):
for $1 \le \ell < n$, $u \ne 0$, and $v \ne 0$,
$\widehat{f^\star}(u \otimes v) = c(n,\ell)\bigl(\frac{2^\ell}{2^\ell - 1}
\frac{2^{n-\ell}-1}{2^n-1} (S P_{=1} f)(u^\perp)
- \frac{1}{2^n - 1}\mathbb{E}[f]\bigr)$. -/
theorem walshFourier_bilinLift_rankOne {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    {u : Fin n → ZMod 2} {v : Fin ℓ → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (f : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ) :
    walshFourier (bilinLift f) (matrixDotEquiv n ℓ (rankOneMatrix u v)) =
      bilinRankDensity n ℓ *
        (((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) *
          (((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ n - 1)) *
          hyperplaneAvgOp ℓ (projEqOne ℓ (WithLp.toLp 2 f))
            (hyperplaneOfNeZero (by omega) ⟨u, hu⟩) -
          ((2 : ℝ) ^ n - 1)⁻¹ * expect f) := by
  let j₀ : Fin ℓ := ⟨0, hℓ⟩
  let e₀ : Fin ℓ → ZMod 2 := Pi.single j₀ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have := congrFun h j₀
    simp [e₀] at this
  rw [walshFourier_rankOne_eq_of_isBasisInvariant (bilinLift_isBasisInvariant f) u hv he₀,
    walshFourier_apply]
  have hg_zero : ∀ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), M.rank ≠ ℓ →
      bilinLift f M * zmod2Sign (matrixDotEquiv n ℓ (rankOneMatrix u e₀) M) = 0 := fun M hne ↦ by
    rw [bilinLift_apply_of_rank_ne f hne, zero_mul]
  rw [sum_rank_eq_fiberwise hℓn.le _ hg_zero]
  let W := (hyperplaneOfNeZero (by omega : 1 ≤ n) ⟨u, hu⟩).submodule
  have hfib_sum : ∀ L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2),
      (∑ M ∈ Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          colSpan M = L.submodule),
        bilinLift f M * zmod2Sign (matrixDotEquiv n ℓ (rankOneMatrix u e₀) M)) =
      (fullRankCount ℓ : ℝ) *
        (f L * (((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) * hyperplaneIndicator (F := ZMod 2) W ℓ L -
          ((2 : ℝ) ^ ℓ - 1)⁻¹)) := fun L ↦ by
    have hterm : ∀ M ∈ Finset.univ.filter (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          colSpan M = L.submodule),
        bilinLift f M * zmod2Sign (matrixDotEquiv n ℓ (rankOneMatrix u e₀) M) =
          f L * zmod2Sign (dotProduct u (fun i ↦ M i j₀)) := fun M hM ↦ by
      rw [bilinLift_apply_of_colSpan f (Finset.mem_filter.mp hM).2,
        matrixDotEquiv_rankOneMatrix_eq_dotProduct]
      congr 2
      simp only [e₀, dotProduct]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h), Pi.single_eq_same, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      fiber_zmod2Sign_dotProduct hℓ (by omega) hu L]
    ring
  simp_rw [hfib_sum, ← Finset.mul_sum]
  have hcardG_pos : (0 : ℝ) < (Fintype.card (Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2)) : ℝ) := by
    apply card_grassmannian_pos_real
    simpa [Module.finrank_fin_fun] using hℓn.le
  have hdens := bilinRankDensity_eq_fullRankCount_mul_card_div hℓn.le
  have hstep1 : (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ)⁻¹ *
      ((fullRankCount ℓ : ℝ) *
        ∑ L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2),
          f L * (((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) * hyperplaneIndicator (F := ZMod 2) W ℓ L -
            ((2 : ℝ) ^ ℓ - 1)⁻¹)) =
      bilinRankDensity n ℓ *
        expect (fun L ↦ f L * (((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) *
          hyperplaneIndicator (F := ZMod 2) W ℓ L - ((2 : ℝ) ^ ℓ - 1)⁻¹)) := by
    rw [expect_def, hdens]
    field_simp [hcardG_pos.ne']
  rw [hstep1]
  have hexp_split :
      expect (fun L ↦ f L * (((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) *
          hyperplaneIndicator (F := ZMod 2) W ℓ L - ((2 : ℝ) ^ ℓ - 1)⁻¹)) =
        ((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) *
          expect (fun L ↦ f L * hyperplaneIndicator (F := ZMod 2) W ℓ L) -
          ((2 : ℝ) ^ ℓ - 1)⁻¹ * expect f := by
    have hfun :
        (fun L ↦ f L * (((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) *
          hyperplaneIndicator (F := ZMod 2) W ℓ L - ((2 : ℝ) ^ ℓ - 1)⁻¹)) =
        fun L ↦ ((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) *
            (f L * hyperplaneIndicator (F := ZMod 2) W ℓ L) -
          ((2 : ℝ) ^ ℓ - 1)⁻¹ * f L := by
      ext L; ring
    rw [hfun, expect_sub, expect_smul, expect_smul]
  have hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
    have hw := (hyperplaneOfNeZero (by omega : 1 ≤ n) ⟨u, hu⟩).finrank_submodule
    dsimp only [W]
    rw [hw]
    have hdim : 1 ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
      rw [Module.finrank_fin_fun]
      omega
    omega
  have hmu := expect_mul_hyperplaneIndicator (by simpa [Module.finrank_fin_fun] using hℓn.le) f hW
  rw [Module.finrank_fin_fun] at hmu
  have hS : muHyperplane f W =
      hyperplaneAvgOp ℓ (WithLp.toLp 2 f) (hyperplaneOfNeZero (by omega) ⟨u, hu⟩) := rfl
  have hSf : hyperplaneAvgOp ℓ (WithLp.toLp 2 f) (hyperplaneOfNeZero (by omega) ⟨u, hu⟩) =
      expect f + hyperplaneAvgOp ℓ (projEqOne ℓ (WithLp.toLp 2 f))
        (hyperplaneOfNeZero (by omega) ⟨u, hu⟩) := by
    have h6 := hyperplaneAvgOp_eq_expect_add hℓ
      (by simpa [Module.finrank_fin_fun] using hℓn) (WithLp.toLp 2 f)
    have hev := congrArg (fun g ↦ g (hyperplaneOfNeZero (by omega : 1 ≤ n) ⟨u, hu⟩)) h6
    simpa [PiLp.add_apply] using hev
  rw [hexp_split, hmu, hS, hSf]
  congr 1
  have h2l_ne : (2 : ℝ) ^ ℓ - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
    linarith
  have h2n_ne : (2 : ℝ) ^ n - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpow : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (n - ℓ) = (2 : ℝ) ^ n := by
    rw [← pow_add, show ℓ + (n - ℓ) = n by omega]
  field_simp [h2l_ne, h2n_ne]
  linear_combination expect f * hpow

/-- Level-1 squared $L^2$ norm of $S(P_{=1} f)$ bounded by the bilinear scheme level-1 energy and
expectation (`\label{eq:7}`, `main.tex:791-799`). -/
theorem l2NormSq_hyperplaneAvgOp_projEqOne_le {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    (f : Space (ZMod 2) (Fin n → ZMod 2) ℓ) :
    ((2 : ℝ) ^ n - 1) * l2NormSq ⇑(hyperplaneAvgOp ℓ (projEqOne ℓ f)) ≤
      (16 / (bilinRankDensity n ℓ) ^ 2) * (2 : ℝ) ^ ℓ *
        bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) +
        16 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) * (expect ⇑f) ^ 2 := by
  classical
  let c := bilinRankDensity n ℓ
  let A := ((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1)) * (((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ n - 1))
  have hc_pos : 0 < c := bilinRankDensity_pos hℓn.le
  have h2l_ge : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
  have h2nl_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (n - ℓ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (n - ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2n_ge : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hA_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ A := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ - 1) :=
      (one_le_div (by linarith)).mpr (by linarith)
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (n - ℓ) ≤ (2 : ℝ) ^ (n - ℓ) - 1 := by linarith
    have h3 : ((1 / 2 : ℝ) * (2 : ℝ) ^ (n - ℓ)) / (2 : ℝ) ^ n ≤
        ((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ n - 1) :=
      div_le_div₀ (by linarith) h2 (by linarith) (by linarith)
    have hpow : ((1 / 2 : ℝ) * (2 : ℝ) ^ (n - ℓ)) / (2 : ℝ) ^ n =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      have hpow' : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (n - ℓ) = (2 : ℝ) ^ n := by
        rw [← pow_add, show ℓ + (n - ℓ) = n by omega]
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_assoc]
      congr 1
      rw [← hpow', mul_inv, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))
        = 1 * (((1 / 2 : ℝ) * (2 : ℝ) ^ (n - ℓ)) / (2 : ℝ) ^ n) := by rw [hpow, one_mul]
      _ ≤ A := mul_le_mul h1 h3 (by positivity) (by positivity)
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_ge
  have hA_inv : A⁻¹ ≤ 2 * (2 : ℝ) ^ ℓ := by
    rw [← one_div, div_le_iff₀ hA_pos]
    calc (1 : ℝ) = (2 * (2 : ℝ) ^ ℓ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) := by
          rw [zpow_neg, zpow_natCast]; field_simp
      _ ≤ (2 * (2 : ℝ) ^ ℓ) * A := mul_le_mul_of_nonneg_left hA_ge (by positivity)
  have hA_inv_sq : A⁻¹ ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * ℓ) := by
    calc A⁻¹ ^ 2 ≤ (2 * (2 : ℝ) ^ ℓ) ^ 2 := pow_le_pow_left₀ (by positivity) hA_inv 2
      _ = 4 * (2 : ℝ) ^ (2 * ℓ) := by rw [mul_pow, ← pow_mul, mul_comm ℓ 2]; norm_num
  let j₀ : Fin ℓ := ⟨0, hℓ⟩
  let v₀ : Fin ℓ → ZMod 2 := Pi.single j₀ 1
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have := congrFun h j₀
    simp [v₀] at this
  have hpt : ∀ u : {u : Fin n → ZMod 2 // u ≠ 0},
      (hyperplaneAvgOp ℓ (projEqOne ℓ f) (hyperplaneOfNeZero (by omega) u)) ^ 2 ≤
        8 / c ^ 2 * (2 : ℝ) ^ (2 * ℓ) *
          (walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀))) ^ 2 +
        8 * (2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ n - 1)⁻¹ ^ 2 * (expect ⇑f) ^ 2 := fun u ↦ by
    have h9 := walshFourier_bilinLift_rankOne hℓ hℓn u.2 hv₀ ⇑f
    have hEq1 : (WithLp.toLp 2 (⇑f) : Space (ZMod 2) (Fin n → ZMod 2) ℓ) = f := by
      ext L; rfl
    rw [hEq1] at h9
    have hS : hyperplaneAvgOp ℓ (projEqOne ℓ f) (hyperplaneOfNeZero (by omega) u) =
        (c * A)⁻¹ * walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀)) +
          A⁻¹ * ((2 : ℝ) ^ n - 1)⁻¹ * expect ⇑f := by
      have hsub : walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀)) =
          c * A * hyperplaneAvgOp ℓ (projEqOne ℓ f) (hyperplaneOfNeZero (by omega) u) -
            c * (((2 : ℝ) ^ n - 1)⁻¹ * expect ⇑f) := by
        simpa [c, A, mul_assoc, mul_sub] using h9
      have h2n_ne : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
      rw [hsub]
      field_simp [hc_pos.ne', hA_pos.ne', h2n_ne]
      ring
    have hsq2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
      nlinarith [sq_nonneg (x - y)]
    calc (hyperplaneAvgOp ℓ (projEqOne ℓ f) (hyperplaneOfNeZero (by omega) u)) ^ 2
        ≤ 2 * ((c * A)⁻¹ *
            walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀))) ^ 2 +
          2 * (A⁻¹ * ((2 : ℝ) ^ n - 1)⁻¹ * expect ⇑f) ^ 2 := by rw [hS]; exact hsq2 _ _
      _ = 2 / c ^ 2 * A⁻¹ ^ 2 *
            (walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀))) ^ 2 +
          2 * A⁻¹ ^ 2 * ((2 : ℝ) ^ n - 1)⁻¹ ^ 2 * (expect ⇑f) ^ 2 := by
          rw [mul_inv]; ring
      _ ≤ 2 / c ^ 2 * (4 * (2 : ℝ) ^ (2 * ℓ)) *
            (walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀))) ^ 2 +
          2 * (4 * (2 : ℝ) ^ (2 * ℓ)) * ((2 : ℝ) ^ n - 1)⁻¹ ^ 2 * (expect ⇑f) ^ 2 := by
          gcongr
      _ = _ := by ring
  have hsum_pts : ∑ u : {u : Fin n → ZMod 2 // u ≠ 0},
      (hyperplaneAvgOp ℓ (projEqOne ℓ f) (hyperplaneOfNeZero (by omega) u)) ^ 2 =
      ((2 : ℝ) ^ n - 1) * l2NormSq ⇑(hyperplaneAvgOp ℓ (projEqOne ℓ f)) := by
    have heqv := Fintype.sum_equiv (hyperplaneOfNeZero (by omega : 1 ≤ n))
      (fun u ↦ (hyperplaneAvgOp ℓ (projEqOne ℓ f) (hyperplaneOfNeZero (by omega) u)) ^ 2)
      (fun W ↦ (hyperplaneAvgOp ℓ (projEqOne ℓ f) W) ^ 2) (fun _ ↦ rfl)
    have hcard_W : (Fintype.card (Grassmannian (ZMod 2)
        (Module.finrank (ZMod 2) (Fin n → ZMod 2) - 1) (Fin n → ZMod 2)) : ℝ) =
        (2 : ℝ) ^ n - 1 := by
      have hcard := Fintype.card_congr (hyperplaneOfNeZero (by omega : 1 ≤ n))
      rw [← hcard, Fintype.card_subtype,
        show Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ u ≠ 0) = Finset.univ.erase 0 by
          ext u; simp,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        ZMod.card 2, Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow n 2 (by decide))]
      norm_num
    rw [heqv, l2NormSq_def, expect_def, ← mul_assoc, hcard_W, mul_inv_cancel₀ (by linarith),
      one_mul]
  have hsum_wf : ∑ u : {u : Fin n → ZMod 2 // u ≠ 0},
      (walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀))) ^ 2 =
      ((2 : ℝ) ^ ℓ - 1)⁻¹ *
        bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) := by
    have hcard_v : (Fintype.card {v : Fin ℓ → ZMod 2 // v ≠ 0} : ℝ) = (2 : ℝ) ^ ℓ - 1 := by
      rw [Fintype.card_subtype,
        show Finset.univ.filter (fun v : Fin ℓ → ZMod 2 ↦ v ≠ 0) = Finset.univ.erase 0 by
          ext v; simp,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        ZMod.card 2, Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow ℓ 2 (by decide))]
      norm_num
    have hparseval :
        bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) =
          ((2 : ℝ) ^ ℓ - 1) * ∑ u : {u : Fin n → ZMod 2 // u ≠ 0},
            (walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀))) ^ 2 := by
      rw [bilinExpect_bilinearLevelOneProj_sq, sum_rankOne_eq_subtype, Fintype.sum_prod_type]
      have heach : ∀ u : {u : Fin n → ZMod 2 // u ≠ 0},
          (∑ v : {v : Fin ℓ → ZMod 2 // v ≠ 0},
            (walshFourier (bilinLift ⇑f)
              (matrixDotEquiv n ℓ (rankOneMatrix u.1 v.1))) ^ 2) =
            ((2 : ℝ) ^ ℓ - 1) * (walshFourier (bilinLift ⇑f)
              (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀))) ^ 2 := fun u ↦ by
        have hc : ∀ v : {v : Fin ℓ → ZMod 2 // v ≠ 0},
            (walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v.1))) ^ 2 =
              (walshFourier (bilinLift ⇑f) (matrixDotEquiv n ℓ (rankOneMatrix u.1 v₀))) ^ 2 :=
          fun v ↦ by
            rw [walshFourier_rankOne_eq_of_isBasisInvariant (bilinLift_isBasisInvariant ⇑f) u.1
              v.2 hv₀]
        rw [Finset.sum_congr rfl fun v _ ↦ hc v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard_v]
      simp_rw [heach, ← Finset.mul_sum]
    rw [hparseval, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  have hcard_u : (Fintype.card {u : Fin n → ZMod 2 // u ≠ 0} : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [Fintype.card_subtype,
      show Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ u ≠ 0) = Finset.univ.erase 0 by
        ext u; simp,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card 2, Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow n 2 (by decide))]
    norm_num
  have hsum_le := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hpt u
  rw [hsum_pts, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_wf, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard_u] at hsum_le
  have hterm1 : (2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ ℓ - 1)⁻¹ ≤ 2 * (2 : ℝ) ^ ℓ := by
    have hinv : ((2 : ℝ) ^ ℓ - 1)⁻¹ ≤ 2 * ((2 : ℝ) ^ ℓ)⁻¹ := by
      rw [← one_div, div_le_iff₀ (by linarith)]
      calc (1 : ℝ) = (2 * ((2 : ℝ) ^ ℓ)⁻¹) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ℓ) := by field_simp
        _ ≤ (2 * ((2 : ℝ) ^ ℓ)⁻¹) * ((2 : ℝ) ^ ℓ - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ ℓ - 1)⁻¹
        ≤ (2 : ℝ) ^ (2 * ℓ) * (2 * ((2 : ℝ) ^ ℓ)⁻¹) := by gcongr
      _ = 2 * (2 : ℝ) ^ ℓ := by
          rw [show 2 * ℓ = ℓ + ℓ by omega, pow_add]
          field_simp
  have hterm2 : (2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ n - 1)⁻¹ ≤ 2 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) := by
    have hinv : ((2 : ℝ) ^ n - 1)⁻¹ ≤ 2 * ((2 : ℝ) ^ n)⁻¹ := by
      rw [← one_div, div_le_iff₀ (by linarith)]
      calc (1 : ℝ) = (2 * ((2 : ℝ) ^ n)⁻¹) * ((1 / 2 : ℝ) * (2 : ℝ) ^ n) := by field_simp
        _ ≤ (2 * ((2 : ℝ) ^ n)⁻¹) * ((2 : ℝ) ^ n - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ n - 1)⁻¹
        ≤ (2 : ℝ) ^ (2 * ℓ) * (2 * ((2 : ℝ) ^ n)⁻¹) := by gcongr
      _ = 2 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) := by
          rw [sub_eq_add_neg ((2 : ℤ) * ℓ) n, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast,
            show (2 : ℤ) * ℓ = ((2 * ℓ : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          ring
  have h1 : 8 / c ^ 2 * (2 : ℝ) ^ (2 * ℓ) *
      (((2 : ℝ) ^ ℓ - 1)⁻¹ *
        bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2)) ≤
      (16 / c ^ 2) * (2 : ℝ) ^ ℓ *
        bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) := by
    have hnn : 0 ≤ bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) :=
      bilinExpect_nonneg fun _ ↦ sq_nonneg _
    calc 8 / c ^ 2 * (2 : ℝ) ^ (2 * ℓ) *
          (((2 : ℝ) ^ ℓ - 1)⁻¹ *
            bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2))
        = (8 / c ^ 2) * ((2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ ℓ - 1)⁻¹) *
            bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) := by ring
      _ ≤ (8 / c ^ 2) * (2 * (2 : ℝ) ^ ℓ) *
            bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) := by gcongr
      _ = (16 / c ^ 2) * (2 : ℝ) ^ ℓ *
            bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) := by ring
  have h2 : ((2 : ℝ) ^ n - 1) * (8 * (2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ n - 1)⁻¹ ^ 2 *
      (expect ⇑f) ^ 2) ≤ 16 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) * (expect ⇑f) ^ 2 := by
    have heq : ((2 : ℝ) ^ n - 1) * (8 * (2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ n - 1)⁻¹ ^ 2 *
          (expect ⇑f) ^ 2) =
        8 * ((2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ n - 1)⁻¹) * (expect ⇑f) ^ 2 := by
      field_simp [show (2 : ℝ) ^ n - 1 ≠ 0 by linarith]
    rw [heq]
    calc 8 * ((2 : ℝ) ^ (2 * ℓ) * ((2 : ℝ) ^ n - 1)⁻¹) * (expect ⇑f) ^ 2
        ≤ 8 * (2 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n)) * (expect ⇑f) ^ 2 := by gcongr
      _ = 16 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) * (expect ⇑f) ^ 2 := by ring
  exact hsum_le.trans (add_le_add h1 h2)

end CoordinateRankOneAndBilinearEq

section HarmonicComparisonAndEqEight

private lemma probInner_sum_left {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ι : Type*} {k : ℕ} (s : Finset ι) (u : ι → Space (ZMod 2) V k) (v : Space (ZMod 2) V k) :
    probInner (∑ x ∈ s, u x) v = ∑ x ∈ s, probInner (u x) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probInner_def, expect_def]
  | @insert x s hx ih => rw [Finset.sum_insert hx, probInner_add_left, ih, Finset.sum_insert hx]

private lemma probInner_sum_right {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ι : Type*} {k : ℕ} (u : Space (ZMod 2) V k) (s : Finset ι) (v : ι → Space (ZMod 2) V k) :
    probInner u (∑ y ∈ s, v y) = ∑ y ∈ s, probInner u (v y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probInner_def, expect_def]
  | @insert y s hy ih => rw [Finset.sum_insert hy, probInner_add_right, ih, Finset.sum_insert hy]

private lemma probInner_pointIndicator_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank (ZMod 2) V)
    {x : V} (hx : x ≠ 0) :
    probInner (pointIndicator (F := ZMod 2) x k) (pointIndicator (F := ZMod 2) x k) =
      ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) := by
  rw [probInner_def, ← expect_point_indicator hk hkn hx]
  congr 1; ext L
  rcases pointIndicator_zero_or_one (F := ZMod 2) x k L with h | h <;> rw [h] <;> ring

private lemma probInner_pointIndicator_ne {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {k : ℕ} (hk : 1 ≤ k) (hkn : k < Module.finrank (ZMod 2) V)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    probInner (pointIndicator (F := ZMod 2) x k) (pointIndicator (F := ZMod 2) y k) =
      (((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ k - 2)) /
        (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) *
          ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 2)) := by
  classical
  set n := Module.finrank (ZMod 2) V
  by_cases hk1 : k = 1
  · subst hk1
    have h0 : ∀ L : Grassmannian (ZMod 2) 1 V,
        pointIndicator (F := ZMod 2) x 1 L * pointIndicator (F := ZMod 2) y 1 L = 0 := by
      intro L
      by_cases hxL : x ∈ L.submodule
      · have hle : ZMod 2 ∙ x ≤ L.submodule := (Submodule.span_singleton_le_iff_mem _ _).mpr hxL
        have heq := Submodule.eq_of_le_of_finrank_eq hle
          (by rw [finrank_span_singleton hx, L.finrank_submodule])
        have hyL : y ∉ L.submodule := fun hyL ↦ by
          rw [← heq, Submodule.mem_span_singleton] at hyL
          obtain ⟨c, hc⟩ := hyL
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · rw [zero_smul] at hc; exact hy hc.symm
          · rw [one_smul] at hc; exact hxy hc
        rw [pointIndicator_apply_of_notMem hyL, mul_zero]
      · rw [pointIndicator_apply_of_notMem hxL, zero_mul]
    rw [probInner_def]
    simp_rw [h0, expect_def, Finset.sum_const_zero, mul_zero]
    norm_num
  · have hk2 : 2 ≤ k := by omega
    have hprod : ∀ L : Grassmannian (ZMod 2) k V,
        pointIndicator (F := ZMod 2) x k L * pointIndicator (F := ZMod 2) y k L =
          if x ∈ L.submodule ∧ y ∈ L.submodule then (1 : ℝ) else 0 := fun L ↦ by
      rw [pointIndicator_apply_ite, pointIndicator_apply_ite]
      split_ifs <;> simp_all
    rw [probInner_def]
    simp_rw [hprod]
    rw [expect_def, Finset.sum_boole, card_grassmannian_two_mem hk2 hx hy hxy, card_grassmannian,
      ZMod.card 2, mul_comm, ← div_eq_mul_inv]
    have h1 := qBinom_step_ratio (n := n) hk hkn.le
    have h2 : qBinom 2 (n - 1) (k - 1) * (2 ^ (k - 1) - 1) =
        qBinom 2 (n - 2) (k - 2) * (2 ^ (n - 1) - 1) := by
      simpa [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] using
        qBinom_succ_succ_mul_pow_sub_one 2 (a := n - 2) (b := k - 2) (by omega)
    have h2R : ((qBinom 2 (n - 1) (k - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (k - 1) - 1) =
        ((qBinom 2 (n - 2) (k - 2) : ℕ) : ℝ) * ((2 : ℝ) ^ (n - 1) - 1) := by
      have ha1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
      have hb1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by decide)
      have := congrArg (Nat.cast : ℕ → ℝ) h2
      push_cast [ha1, hb1] at this
      exact this
    have hqn : ((qBinom 2 n k : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.qBinom_pos 2 hkn.le)).ne'
    have h2n_ge : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2nm_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hpow_n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    rw [div_eq_div_iff hqn (by linarith)] at h1
    rw [show Module.finrank (ZMod 2) V = n from rfl,
      div_eq_div_iff hqn (mul_ne_zero (by linarith) (by linarith))]
    have hk_sub : (2 : ℝ) ^ k - 2 = 2 * ((2 : ℝ) ^ (k - 1) - 1) := by rw [hpow_k]; ring
    have hn_sub : (2 : ℝ) ^ n - 2 = 2 * ((2 : ℝ) ^ (n - 1) - 1) := by rw [hpow_n]; ring
    rw [hk_sub, hn_sub]
    calc ((qBinom 2 (n - 2) (k - 2) : ℕ) : ℝ) *
          (((2 : ℝ) ^ n - 1) * (2 * ((2 : ℝ) ^ (n - 1) - 1)))
        = 2 * (((qBinom 2 (n - 2) (k - 2) : ℕ) : ℝ) * ((2 : ℝ) ^ (n - 1) - 1)) *
            ((2 : ℝ) ^ n - 1) := by ring
      _ = 2 * (((qBinom 2 (n - 1) (k - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (k - 1) - 1)) *
            ((2 : ℝ) ^ n - 1) := by rw [← h2R]
      _ = 2 * (((qBinom 2 (n - 1) (k - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ n - 1)) *
            ((2 : ℝ) ^ (k - 1) - 1) := by ring
      _ = 2 * (((2 : ℝ) ^ k - 1) * ((qBinom 2 n k : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (k - 1) - 1) := by rw [h1]
      _ = (((2 : ℝ) ^ k - 1) * (2 * ((2 : ℝ) ^ (k - 1) - 1))) *
            ((qBinom 2 n k : ℕ) : ℝ) := by ring

private lemma l2NormSq_sum_pointIndicator {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {k : ℕ} (hk : 1 ≤ k) (hkn : k < Module.finrank (ZMod 2) V)
    (s : Finset V) (hs : ∀ x ∈ s, x ≠ 0) (α : V → ℝ) (hsum : ∑ x ∈ s, α x = 0) :
    l2NormSq ⇑(∑ x ∈ s, α x • pointIndicator (F := ZMod 2) x k) =
      ((((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - (2 : ℝ) ^ k)) /
        (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) *
          ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 2))) *
        ∑ x ∈ s, (α x) ^ 2 := by
  classical
  set n := Module.finrank (ZMod 2) V
  set A := ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1)
  set B := (((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ k - 2)) / (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2))
  rw [l2NormSq_eq_probInner_self, probInner_sum_left]
  simp_rw [probInner_sum_right, probInner_smul_left, probInner_smul_right]
  have hterm : ∀ x ∈ s, ∀ y ∈ s,
      α x * (α y * probInner (pointIndicator (F := ZMod 2) x k)
        (pointIndicator (F := ZMod 2) y k)) =
      (if x = y then (A - B) * (α x) ^ 2 else 0) + B * (α x * α y) := fun x hx y hy ↦ by
    by_cases hxy : x = y
    · subst hxy
      rw [probInner_pointIndicator_self hk hkn.le (hs x hx)]
      simp only [↓reduceIte]
      change α x * (α x * A) = (A - B) * (α x) ^ 2 + B * (α x * α x)
      ring
    · rw [probInner_pointIndicator_ne hk hkn (hs x hx) (hs y hy) hxy, ite_eq_right_iff.mpr
        (fun h ↦ absurd h hxy)]
      change α x * (α y * B) = 0 + B * (α x * α y)
      ring
  have hsum_eq : ∑ x ∈ s, ∑ y ∈ s,
      α x * (α y * probInner (pointIndicator (F := ZMod 2) x k)
        (pointIndicator (F := ZMod 2) y k)) =
      ∑ x ∈ s, ∑ y ∈ s, ((if x = y then (A - B) * (α x) ^ 2 else 0) + B * (α x * α y)) :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hterm x hx y hy
  rw [hsum_eq]
  simp_rw [Finset.sum_add_distrib]
  have hdiag : ∑ x ∈ s, ∑ y ∈ s, (if x = y then (A - B) * (α x) ^ 2 else 0) =
      (A - B) * ∑ x ∈ s, (α x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
  have hoff : ∑ x ∈ s, ∑ y ∈ s, B * (α x * α y) = 0 := by
    have hmul : ∑ x ∈ s, ∑ y ∈ s, B * (α x * α y) =
        B * ((∑ x ∈ s, α x) * (∑ y ∈ s, α y)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hmul, hsum, mul_zero, mul_zero]
  rw [hdiag, hoff, add_zero]
  congr 1
  have h2n_ge : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  dsimp only [A, B]
  field_simp [show (2 : ℝ) ^ n - 1 ≠ 0 by linarith, show (2 : ℝ) ^ n - 2 ≠ 0 by linarith]
  ring

private lemma hyperplaneAvgOp_pointIndicator {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < Module.finrank (ZMod 2) V)
    {x : V} (hx : x ≠ 0) :
    hyperplaneAvgOp ℓ (pointIndicator (F := ZMod 2) x ℓ) =
      (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) - 1)) •
        pointIndicator (F := ZMod 2) x (Module.finrank (ZMod 2) V - 1) := by
  classical
  set n := Module.finrank (ZMod 2) V
  ext W
  rw [hyperplaneAvgOp_apply, PiLp.smul_apply, smul_eq_mul, muHyperplane_def]
  have hW : Module.finrank (ZMod 2) W.submodule + 1 = n := by
    rw [W.finrank_submodule]
    omega
  by_cases hxW : x ∈ W.submodule
  · rw [pointIndicator_apply_of_mem hxW, mul_one]
    have hnum : ∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦
          L.submodule ≤ W.submodule), pointIndicator (F := ZMod 2) x ℓ L =
        ((Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
          x ∈ L.submodule ∧ L.submodule ≤ W.submodule).card : ℝ) := by
      simp_rw [pointIndicator_apply_ite]
      rw [Finset.sum_filter]
      have hite : ∀ L : Grassmannian (ZMod 2) ℓ V,
          (if L.submodule ≤ W.submodule then (if x ∈ L.submodule then (1 : ℝ) else 0) else 0) =
            if x ∈ L.submodule ∧ L.submodule ≤ W.submodule then (1 : ℝ) else 0 := fun L ↦ by
        by_cases h1 : L.submodule ≤ W.submodule <;> by_cases h2 : x ∈ L.submodule <;>
          simp [h1, h2]
      simp_rw [hite]
      rw [Finset.sum_boole]
    rw [hnum, card_grassmannian_mem_and_le_hyperplane hℓ hx hW hxW,
      card_grassmannian_le_hyperplane hW, inv_mul_eq_div,
      show Module.finrank (ZMod 2) V - 2 = (Module.finrank (ZMod 2) V - 1) - 1 by omega]
    exact qBinom_step_ratio (n := Module.finrank (ZMod 2) V - 1) hℓ (by omega)
  · rw [pointIndicator_apply_of_notMem hxW, mul_zero]
    have h0 : ∀ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦
          L.submodule ≤ W.submodule), pointIndicator (F := ZMod 2) x ℓ L = 0 := fun L hL ↦
      pointIndicator_apply_of_notMem fun h ↦ hxW ((Finset.mem_filter.mp hL).2 h)
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, mul_zero]

/-- Comparison between $\|P_{=1} f\|_2^2$ and $\|S(P_{=1} f)\|_2^2$:
$2^\ell \|P_{=1} f\|_2^2 \le 4 (2^n - 1) \|S(P_{=1} f)\|_2^2$. -/
theorem l2NormSq_projEqOne_le_two_pow_mul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < Module.finrank (ZMod 2) V)
    (f : Space (ZMod 2) V ℓ) :
    (2 : ℝ) ^ ℓ * l2NormSq ⇑(projEqOne ℓ f) ≤
      4 * ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) *
        l2NormSq ⇑(hyperplaneAvgOp ℓ (projEqOne ℓ f)) := by
  set n := Module.finrank (ZMod 2) V
  obtain ⟨s, α, hs_ne, _, hsum_α, hg_eq⟩ :=
    exists_eq_sum_pointIndicator_of_mem_harmonicSubspace_one hℓ hℓn.le (projEqOne_mem f)
  have hlhs : l2NormSq ⇑(projEqOne ℓ f) =
      ((((2 : ℝ) ^ ℓ - 1) * ((2 : ℝ) ^ n - (2 : ℝ) ^ ℓ)) /
        (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2))) * ∑ x ∈ s, (α x) ^ 2 := by
    rw [hg_eq]
    exact l2NormSq_sum_pointIndicator hℓ hℓn s hs_ne α hsum_α
  let c := ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (n - 1) - 1)
  have hS_eq : hyperplaneAvgOp ℓ (projEqOne ℓ f) =
      ∑ x ∈ s, (c * α x) • pointIndicator (F := ZMod 2) x (n - 1) := by
    rw [hg_eq, map_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [map_smul, hyperplaneAvgOp_pointIndicator hℓ hℓn (hs_ne x hx), smul_smul, mul_comm]
  have hsum_cα : ∑ x ∈ s, c * α x = 0 := by rw [← Finset.mul_sum, hsum_α, mul_zero]
  have hrhs : l2NormSq ⇑(hyperplaneAvgOp ℓ (projEqOne ℓ f)) =
      ((((2 : ℝ) ^ (n - 1) - 1) * ((2 : ℝ) ^ n - (2 : ℝ) ^ (n - 1))) /
        (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2))) *
        (c ^ 2 * ∑ x ∈ s, (α x) ^ 2) := by
    rw [hS_eq, l2NormSq_sum_pointIndicator (by omega) (by omega) s hs_ne _ hsum_cα]
    congr 1
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [hlhs, hrhs]
  set Sα2 := ∑ x ∈ s, (α x) ^ 2
  have hSα2_nn : 0 ≤ Sα2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2l_ge : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
  have h2nm_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2n_ge : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have h1 : (2 : ℝ) ^ ℓ * ((((2 : ℝ) ^ ℓ - 1) * ((2 : ℝ) ^ n - (2 : ℝ) ^ ℓ)) /
        (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2))) ≤
      4 * ((2 : ℝ) ^ n - 1) *
        ((((2 : ℝ) ^ (n - 1) - 1) * ((2 : ℝ) ^ n - (2 : ℝ) ^ (n - 1))) /
          (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2)) * c ^ 2) := by
    have hcoeff_nn : 0 ≤ ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 2) :=
      div_nonneg (by linarith) (by linarith)
    have h4l : (2 : ℝ) ^ ℓ ≤ 4 * ((2 : ℝ) ^ ℓ - 1) := by linarith
    have hn_l : ((2 : ℝ) ^ n - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ n - 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hnm_rat : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) - 1) :=
      (one_le_div (by linarith)).mpr (by linarith)
    have hpow_le : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hℓn.le
    have hleft : (2 : ℝ) ^ ℓ ≤
        4 * ((2 : ℝ) ^ ℓ - 1) * ((2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) - 1)) :=
      h4l.trans (le_mul_of_one_le_right (by linarith) hnm_rat)
    have hmain : (2 : ℝ) ^ ℓ * (((2 : ℝ) ^ n - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ n - 1)) ≤
        4 * ((2 : ℝ) ^ ℓ - 1) * ((2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) - 1)) :=
      (mul_le_mul hleft hn_l (div_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))).trans_eq (mul_one _)
    have hscaled := mul_le_mul_of_nonneg_left hmain hcoeff_nn
    have hlhs_eq : ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 2) *
          ((2 : ℝ) ^ ℓ * (((2 : ℝ) ^ n - (2 : ℝ) ^ ℓ) / ((2 : ℝ) ^ n - 1))) =
        (2 : ℝ) ^ ℓ * ((((2 : ℝ) ^ ℓ - 1) * ((2 : ℝ) ^ n - (2 : ℝ) ^ ℓ)) /
          (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2))) := by
      field_simp [show (2 : ℝ) ^ n - 1 ≠ 0 by linarith, show (2 : ℝ) ^ n - 2 ≠ 0 by linarith]
    have hrhs_eq : ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 2) *
          (4 * ((2 : ℝ) ^ ℓ - 1) * ((2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) - 1))) =
        4 * ((2 : ℝ) ^ n - 1) *
          ((((2 : ℝ) ^ (n - 1) - 1) * ((2 : ℝ) ^ n - (2 : ℝ) ^ (n - 1))) /
            (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2)) * c ^ 2) := by
      dsimp only [c]
      rw [hpow_n]
      field_simp [show 2 * (2 : ℝ) ^ (n - 1) - 1 ≠ 0 by linarith,
        show 2 * (2 : ℝ) ^ (n - 1) - 2 ≠ 0 by linarith,
        show (2 : ℝ) ^ (n - 1) - 1 ≠ 0 by linarith]
      ring
    rw [hlhs_eq, hrhs_eq] at hscaled
    exact hscaled
  calc (2 : ℝ) ^ ℓ * (((((2 : ℝ) ^ ℓ - 1) * ((2 : ℝ) ^ n - (2 : ℝ) ^ ℓ)) /
          (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2))) * Sα2)
      = ((2 : ℝ) ^ ℓ * ((((2 : ℝ) ^ ℓ - 1) * ((2 : ℝ) ^ n - (2 : ℝ) ^ ℓ)) /
          (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2)))) * Sα2 := by ring
    _ ≤ (4 * ((2 : ℝ) ^ n - 1) *
          ((((2 : ℝ) ^ (n - 1) - 1) * ((2 : ℝ) ^ n - (2 : ℝ) ^ (n - 1))) /
            (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2)) * c ^ 2)) * Sα2 :=
        mul_le_mul_of_nonneg_right h1 hSα2_nn
    _ = _ := by ring

/-- Reduction of Grassmann level-1 energy to the bilinear scheme (`\label{eq:8}`,
`main.tex:730-734`): when $1 \le \ell$ and $\ell + 2 \le n$,
$\|P_{=1} f\|_2^2 \le 128\,\mathbb{E}[(P_{=1} f^\star)^2]
  + 64 \cdot 2^{\ell - n} \mathbb{E}[f]^2$. -/
theorem l2NormSq_projEqOne_le_bilin {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 2 ≤ n)
    (f : Space (ZMod 2) (Fin n → ZMod 2) ℓ) :
    l2NormSq ⇑(projEqOne ℓ f) ≤
      128 * bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) +
        64 * (2 : ℝ) ^ ((ℓ : ℤ) - n) * (expect ⇑f) ^ 2 := by
  have hcmp := l2NormSq_projEqOne_le_two_pow_mul hℓ
    (by rw [Module.finrank_fin_fun]; omega) f
  rw [show (2 : ℝ) ^ Module.finrank (ZMod 2) (Fin n → ZMod 2) - 1 = (2 : ℝ) ^ n - 1 by
    rw [Module.finrank_fin_fun]] at hcmp
  have heq7 := l2NormSq_hyperplaneAvgOp_projEqOne_le hℓ (by omega) f
  have hscaled := mul_le_mul_of_nonneg_left heq7 (by norm_num : (0 : ℝ) ≤ 4)
  have hcomb : (2 : ℝ) ^ ℓ * l2NormSq ⇑(projEqOne ℓ f) ≤
      (64 / (bilinRankDensity n ℓ) ^ 2) * (2 : ℝ) ^ ℓ *
        bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) +
        64 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) * (expect ⇑f) ^ 2 := by
    calc (2 : ℝ) ^ ℓ * l2NormSq ⇑(projEqOne ℓ f)
        ≤ 4 * ((2 : ℝ) ^ n - 1) * l2NormSq ⇑(hyperplaneAvgOp ℓ (projEqOne ℓ f)) := hcmp
      _ = 4 * (((2 : ℝ) ^ n - 1) * l2NormSq ⇑(hyperplaneAvgOp ℓ (projEqOne ℓ f))) := by ring
      _ ≤ 4 * ((16 / (bilinRankDensity n ℓ) ^ 2) * (2 : ℝ) ^ ℓ *
            bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) +
            16 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) * (expect ⇑f) ^ 2) := hscaled
      _ = _ := by ring
  have hdens : (3 : ℝ) / 4 ≤ bilinRankDensity n ℓ := three_fourths_le_bilinRankDensity hℓn
  have hdens_sq : (9 : ℝ) / 16 ≤ (bilinRankDensity n ℓ) ^ 2 := by nlinarith
  have hcoeff : 64 / (bilinRankDensity n ℓ) ^ 2 ≤ 128 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hb_nn : 0 ≤ bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) :=
    bilinExpect_nonneg fun _ ↦ sq_nonneg _
  have hle : (2 : ℝ) ^ ℓ * l2NormSq ⇑(projEqOne ℓ f) ≤
      (2 : ℝ) ^ ℓ * (128 * bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) +
        64 * (2 : ℝ) ^ ((ℓ : ℤ) - n) * (expect ⇑f) ^ 2) := by
    have hpow : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ((ℓ : ℤ) - n) = (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; ring
    calc (2 : ℝ) ^ ℓ * l2NormSq ⇑(projEqOne ℓ f)
        ≤ (64 / (bilinRankDensity n ℓ) ^ 2) * (2 : ℝ) ^ ℓ *
            bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) +
            64 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) * (expect ⇑f) ^ 2 := hcomb
      _ ≤ 128 * (2 : ℝ) ^ ℓ *
            bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) +
            64 * (2 : ℝ) ^ ((2 : ℤ) * ℓ - n) * (expect ⇑f) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ ℓ * (128 *
            bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) +
            64 * (2 : ℝ) ^ ((ℓ : ℤ) - n) * (expect ⇑f) ^ 2) := by rw [mul_add, ← hpow]; ring
  exact le_of_mul_le_mul_left hle h2l_pos

end HarmonicComparisonAndEqEight

section LevelOneGlobalHypercontractivity

private lemma l2NormSq_projLeOne_le_of_isOneGlobal_fin {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 2 ≤ n)
    {η : ℝ} (hη : 0 < η) {f : Space (ZMod 2) (Fin n → ZMod 2) ℓ}
    (hf_bool : ∀ L, f L = 0 ∨ f L = 1) (hf_global : IsOneGlobal η ⇑f) :
    l2NormSq ⇑(projLeOne ℓ f) ≤ (20 : ℝ) ^ 4 * η ^ ((1 : ℝ) / 4) * expect ⇑f := by
  have hexp_nn : 0 ≤ expect ⇑f :=
    expect_nonneg fun L ↦ by rcases hf_bool L with h | h <;> linarith
  by_cases hη1 : 1 ≤ η
  · have h1 : l2NormSq ⇑(projLeOne ℓ f) ≤ expect ⇑f :=
      (l2NormSq_projLeOne_le f).trans_eq (l2NormSq_eq_expect_of_boolean hf_bool)
    have hrpow : 1 ≤ η ^ ((1 : ℝ) / 4) := Real.one_le_rpow hη1 (by norm_num)
    nlinarith
  · have hη_lt : η < 1 := lt_of_not_ge hη1
    have hη_le_rpow : η ≤ η ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow_of_exponent_ge hη hη_lt.le (by norm_num : (1 : ℝ) / 4 ≤ 1)
      simpa [Real.rpow_one] using h
    have hexp_le_η : expect ⇑f ≤ η :=
      expect_le_of_isOneGlobal hℓ (by rw [Module.finrank_fin_fun]; omega) hf_global
    have hexp_sq : (expect ⇑f) ^ 2 ≤ η ^ ((1 : ℝ) / 4) * expect ⇑f := by
      calc (expect ⇑f) ^ 2 = expect ⇑f * expect ⇑f := sq _
        _ ≤ η * expect ⇑f := mul_le_mul_of_nonneg_right hexp_le_η hexp_nn
        _ ≤ η ^ ((1 : ℝ) / 4) * expect ⇑f := mul_le_mul_of_nonneg_right hη_le_rpow hexp_nn
    have hpr : IsLevelOnePseudorandom η (bilinLift ⇑f) :=
      bilinLift_isLevelOnePseudorandom_eta hℓ (by omega) hf_bool hf_global
    have hbilin := bilinear_level_one_ineq hℓ (bilinLift_zero_or_one hf_bool)
      (bilinLift_isBasisInvariant ⇑f) hpr
    have hbilin_exp : bilinExpect (bilinLift ⇑f) ≤ expect ⇑f := by
      rw [bilinExpect_bilinLift]
      exact mul_le_of_le_one_left hexp_nn (bilinRankDensity_le_one n ℓ)
    have hbilin_le : bilinExpect (fun M ↦ (bilinearLevelOneProj (bilinLift ⇑f) M) ^ 2) ≤
        (2 : ℝ) ^ 10 * η ^ ((1 : ℝ) / 4) * expect ⇑f :=
      hbilin.trans (mul_le_mul_of_nonneg_left hbilin_exp (by positivity))
    have h2ln : (2 : ℝ) ^ ((ℓ : ℤ) - n) ≤ 1 / 4 := by
      have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (ℓ : ℤ) - n ≤ -2)
      norm_num at h
      exact h
    have heq8 := l2NormSq_projEqOne_le_bilin hℓ hℓn f
    rw [l2NormSq_projLeOne_eq hℓ (by rw [Module.finrank_fin_fun]; omega) f]
    set M := η ^ ((1 : ℝ) / 4) * expect ⇑f
    have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hη.le _) hexp_nn
    have h128 : 128 * bilinExpect (fun A ↦ (bilinearLevelOneProj (bilinLift ⇑f) A) ^ 2) ≤
        131072 * M := by
      calc 128 * bilinExpect (fun A ↦ (bilinearLevelOneProj (bilinLift ⇑f) A) ^ 2)
          ≤ 128 * ((2 : ℝ) ^ 10 * η ^ ((1 : ℝ) / 4) * expect ⇑f) := by gcongr
        _ = 131072 * M := by ring
    have h64 : 64 * (2 : ℝ) ^ ((ℓ : ℤ) - n) * (expect ⇑f) ^ 2 ≤ 16 * M := by
      calc 64 * (2 : ℝ) ^ ((ℓ : ℤ) - n) * (expect ⇑f) ^ 2
          ≤ 64 * (1 / 4) * (expect ⇑f) ^ 2 := by gcongr
        _ = 16 * (expect ⇑f) ^ 2 := by ring
        _ ≤ 16 * M := by gcongr
    calc (expect ⇑f) ^ 2 + l2NormSq ⇑(projEqOne ℓ f)
        ≤ M + (128 * bilinExpect (fun A ↦ (bilinearLevelOneProj (bilinLift ⇑f) A) ^ 2) +
            64 * (2 : ℝ) ^ ((ℓ : ℤ) - n) * (expect ⇑f) ^ 2) := add_le_add hexp_sq heq8
      _ ≤ M + (131072 * M + 16 * M) := by gcongr
      _ ≤ (20 : ℝ) ^ 4 * M := by linarith
      _ = (20 : ℝ) ^ 4 * η ^ ((1 : ℝ) / 4) * expect ⇑f := by ring

private lemma expect_comp_mapEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] {ℓ : ℕ} (e : V ≃ₗ[ZMod 2] W)
    (f : Grassmannian (ZMod 2) ℓ W → ℝ) :
    expect (fun L ↦ f (Grassmannian.mapEquiv e L)) = expect f := by
  let eqv := Grassmannian.mapEquiv (k := ℓ) e
  rw [expect_def, expect_def, Fintype.card_congr eqv, Fintype.sum_equiv eqv _ f (fun _ ↦ rfl)]

private lemma isOneGlobal_comp_mapEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] {ℓ : ℕ} (e : V ≃ₗ[ZMod 2] W)
    {η : ℝ} {f : Grassmannian (ZMod 2) ℓ W → ℝ} (hf : IsOneGlobal η f) :
    IsOneGlobal η (fun L ↦ f (Grassmannian.mapEquiv e L)) := by
  classical
  let eqv := Grassmannian.mapEquiv (k := ℓ) e
  rw [isOneGlobal_iff]
  constructor
  · intro x hx
    have hex : e x ≠ 0 := fun h ↦ hx (e.injective (h.trans (map_zero e).symm))
    have hmu : muPoint (fun L ↦ f (eqv L)) x = muPoint f (e x) := by
      rw [muPoint_def, muPoint_def]
      have hiff : ∀ L : Grassmannian (ZMod 2) ℓ V, x ∈ L.submodule ↔ e x ∈ (eqv L).submodule :=
        fun L ↦ by
          rw [Grassmannian.mapEquiv_submodule]
          exact ⟨fun h ↦ Submodule.mem_map_of_mem h, fun ⟨y, hy, hyx⟩ ↦ by
            simpa [e.injective hyx] using hy⟩
      have hcard : (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
            x ∈ L.submodule).card =
          (Finset.univ.filter fun L' : Grassmannian (ZMod 2) ℓ W ↦
            e x ∈ L'.submodule).card :=
        Finset.card_bij (fun L _ ↦ eqv L)
          (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff L).mp
            (Finset.mem_filter.mp hL).2⟩)
          (fun _ _ _ _ h ↦ eqv.injective h)
          (fun L' hL' ↦ ⟨eqv.symm L', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hiff (eqv.symm L')).mpr (by rw [eqv.apply_symm_apply]; exact
              (Finset.mem_filter.mp hL').2)⟩, eqv.apply_symm_apply L'⟩)
      have hsum : (∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦
            x ∈ L.submodule), f (eqv L)) =
          ∑ L' ∈ Finset.univ.filter (fun L' : Grassmannian (ZMod 2) ℓ W ↦
            e x ∈ L'.submodule), f L' :=
        Finset.sum_bij (fun L _ ↦ eqv L)
          (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff L).mp
            (Finset.mem_filter.mp hL).2⟩)
          (fun _ _ _ _ h ↦ eqv.injective h)
          (fun L' hL' ↦ ⟨eqv.symm L', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hiff (eqv.symm L')).mpr (by rw [eqv.apply_symm_apply]; exact
              (Finset.mem_filter.mp hL').2)⟩, eqv.apply_symm_apply L'⟩)
          (fun _ _ ↦ rfl)
      rw [hcard, hsum]
    rw [hmu]
    exact (isOneGlobal_iff.mp hf).1 (e x) hex
  · intro H hH
    let HW : Submodule (ZMod 2) W := H.map e.toLinearMap
    have hHW_dim : Module.finrank (ZMod 2) HW + 1 = Module.finrank (ZMod 2) W := by
      have h1 : Module.finrank (ZMod 2) HW = Module.finrank (ZMod 2) H :=
        (H.equivMapOfInjective e.toLinearMap e.injective).symm.finrank_eq
      have h2 : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W := e.finrank_eq
      omega
    have hmu : muHyperplane (fun L ↦ f (eqv L)) H = muHyperplane f HW := by
      rw [muHyperplane_def, muHyperplane_def]
      have hiff : ∀ L : Grassmannian (ZMod 2) ℓ V,
          L.submodule ≤ H ↔ (eqv L).submodule ≤ HW := fun L ↦ by
        rw [Grassmannian.mapEquiv_submodule]
        exact (Submodule.map_le_map_iff_of_injective e.injective L.submodule H).symm
      have hcard : (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
            L.submodule ≤ H).card =
          (Finset.univ.filter fun L' : Grassmannian (ZMod 2) ℓ W ↦
            L'.submodule ≤ HW).card :=
        Finset.card_bij (fun L _ ↦ eqv L) (fun L hL ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hiff L).mp (Finset.mem_filter.mp hL).2⟩)
          (fun _ _ _ _ h ↦ eqv.injective h) (fun L' hL' ↦ ⟨eqv.symm L',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (eqv.symm L')).mpr
              (by rw [eqv.apply_symm_apply]; exact (Finset.mem_filter.mp hL').2)⟩,
            eqv.apply_symm_apply L'⟩)
      have hsum : (∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦
            L.submodule ≤ H), f (eqv L)) =
          ∑ L' ∈ Finset.univ.filter (fun L' : Grassmannian (ZMod 2) ℓ W ↦
            L'.submodule ≤ HW), f L' :=
        Finset.sum_bij (fun L _ ↦ eqv L) (fun L hL ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hiff L).mp (Finset.mem_filter.mp hL).2⟩)
          (fun _ _ _ _ h ↦ eqv.injective h) (fun L' hL' ↦ ⟨eqv.symm L',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (eqv.symm L')).mpr
              (by rw [eqv.apply_symm_apply]; exact (Finset.mem_filter.mp hL').2)⟩,
            eqv.apply_symm_apply L'⟩) (fun _ _ ↦ rfl)
      rw [hcard, hsum]
    rw [hmu]
    exact (isOneGlobal_iff.mp hf).2 HW hHW_dim

private lemma l2NormSq_projLeOne_comp_mapEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] {ℓ : ℕ} (e : V ≃ₗ[ZMod 2] W)
    (f : Space (ZMod 2) W ℓ) :
    l2NormSq ⇑(projLeOne ℓ (WithLp.toLp 2 fun L ↦ f (Grassmannian.mapEquiv e L))) =
      l2NormSq ⇑(projLeOne ℓ f) := by
  let eqv := Grassmannian.mapEquiv (k := ℓ) e
  let eqv₁ := Grassmannian.mapEquiv (k := 1) e
  let f' : Space (ZMod 2) V ℓ := WithLp.toLp 2 fun L ↦ f (eqv L)
  let Φ : Space (ZMod 2) V ℓ ≃ₗ[ℝ] Space (ZMod 2) W ℓ :=
    { toFun := fun g ↦ WithLp.toLp 2 fun L' ↦ g (eqv.symm L')
      invFun := fun h ↦ WithLp.toLp 2 fun L ↦ h (eqv L)
      left_inv := fun g ↦ by ext L; simp
      right_inv := fun h ↦ by ext L'; simp
      map_add' := fun _ _ ↦ by ext L'; rfl
      map_smul' := fun _ _ ↦ by ext L'; rfl }
  let Φ₁ : Space (ZMod 2) V 1 ≃ₗ[ℝ] Space (ZMod 2) W 1 :=
    { toFun := fun y ↦ WithLp.toLp 2 fun S' ↦ y (eqv₁.symm S')
      invFun := fun y' ↦ WithLp.toLp 2 fun S ↦ y' (eqv₁ S)
      left_inv := fun y ↦ by ext S; simp
      right_inv := fun y' ↦ by ext S'; simp
      map_add' := fun _ _ ↦ by ext S'; rfl
      map_smul' := fun _ _ ↦ by ext S'; rfl }
  have hΦ_inner : ∀ g₁ g₂ : Space (ZMod 2) V ℓ,
      @inner ℝ (Space (ZMod 2) W ℓ) _ (Φ g₁) (Φ g₂) = @inner ℝ (Space (ZMod 2) V ℓ) _ g₁ g₂ :=
    fun g₁ g₂ ↦ by
      rw [inner_space_eq_sum, inner_space_eq_sum]
      exact Fintype.sum_equiv eqv.symm (fun L' ↦ Φ g₁ L' * Φ g₂ L') (fun L ↦ g₁ L * g₂ L)
        (fun _ ↦ rfl)
  have hΦ_adj : ∀ y : Space (ZMod 2) V 1, Φ (inclOpAdj 1 ℓ y) = inclOpAdj 1 ℓ (Φ₁ y) := fun y ↦ by
    ext A'
    simp only [Φ, Φ₁, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, inclOpAdj_apply]
    refine Fintype.sum_equiv eqv₁ (fun S ↦
        {B : Submodule (ZMod 2) V | S.submodule ≤ B}.indicator 1 (eqv.symm A').submodule * y S)
      (fun S' ↦ {B : Submodule (ZMod 2) W | S'.submodule ≤ B}.indicator 1 A'.submodule *
        y (eqv₁.symm S')) fun S ↦ ?_
    have hle : S.submodule ≤ (eqv.symm A').submodule ↔ (eqv₁ S).submodule ≤ A'.submodule := by
      have h1 : (eqv₁ S).submodule = S.submodule.map (e : V →ₗ[ZMod 2] W) :=
        Grassmannian.mapEquiv_submodule e S
      have h2 : A'.submodule = (eqv.symm A').submodule.map (e : V →ₗ[ZMod 2] W) := by
        calc A'.submodule = (eqv (eqv.symm A')).submodule :=
            congrArg Grassmannian.submodule (eqv.apply_symm_apply A').symm
          _ = (eqv.symm A').submodule.map (e : V →ₗ[ZMod 2] W) :=
            Grassmannian.mapEquiv_submodule e (eqv.symm A')
      rw [h1, h2]
      exact (Submodule.map_le_map_iff_of_injective e.injective S.submodule
        (eqv.symm A').submodule).symm
    by_cases hS : S.submodule ≤ (eqv.symm A').submodule
    · have hS' := hle.mp hS
      rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hS),
        Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hS'),
        Pi.one_apply, Pi.one_apply, eqv₁.symm_apply_apply]
    · have hS' := mt hle.mpr hS
      rw [Set.indicator_of_notMem (mt Set.mem_ofPred_eq.mp hS),
        Set.indicator_of_notMem (mt Set.mem_ofPred_eq.mp hS'), zero_mul, zero_mul]
  have hΦ_mem : Φ (projLeOne ℓ f') ∈ inclSubspace (F := ZMod 2) (V := W) ℓ 1 := by
    obtain ⟨y, hy⟩ := (mem_inclSubspace_iff).mp (projLeOne_mem f')
    rw [← hy, hΦ_adj]
    exact (mem_inclSubspace_iff).mpr ⟨Φ₁ y, rfl⟩
  have hΦ_orth : f - Φ (projLeOne ℓ f') ∈ (inclSubspace (F := ZMod 2) (V := W) ℓ 1)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨y', hy'⟩ := (mem_inclSubspace_iff).mp hu
    have hpre_mem : Φ.symm u ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1 := by
      refine (mem_inclSubspace_iff).mpr ⟨Φ₁.symm y', ?_⟩
      apply Φ.injective
      rw [Φ.apply_symm_apply, hΦ_adj, Φ₁.apply_symm_apply, hy']
    have hf_eq : f = Φ f' := by
      ext L'
      exact congrArg (⇑f) (eqv.apply_symm_apply L').symm
    rw [hf_eq, ← map_sub, ← Φ.apply_symm_apply u, hΦ_inner]
    have horth : f' - projLeOne ℓ f' ∈ (inclSubspace (F := ZMod 2) (V := V) ℓ 1)ᗮ := by
      rw [projLeOne_def]
      exact Submodule.sub_starProjection_mem_orthogonal f'
    exact (Submodule.mem_orthogonal' _ _).mp horth _ hpre_mem
  have hproj_eq : Φ (projLeOne ℓ f') = projLeOne ℓ f := by
    rw [projLeOne_def (V := W)]
    exact (Submodule.eq_starProjection_of_mem_orthogonal hΦ_mem hΦ_orth).symm
  rw [← hproj_eq, l2NormSq_def, l2NormSq_def]
  change expect (fun L ↦ (projLeOne ℓ f' L) ^ 2) = expect (fun L' ↦ (Φ (projLeOne ℓ f') L') ^ 2)
  rw [expect_def, expect_def, Fintype.card_congr eqv]
  congr 1
  exact (Fintype.sum_equiv eqv.symm (fun L' ↦ (Φ (projLeOne ℓ f') L') ^ 2)
    (fun L ↦ (projLeOne ℓ f' L) ^ 2) (fun _ ↦ rfl)).symm

/-- Explicit level-1 global hypercontractive inequality with uniform threshold `T = 2`:
for any $1 \le \ell$ with $\ell + 2 \le \dim V$, any $\eta > 0$, and any $(1, \eta)$-global
Boolean function $f$, $\|P_{\le 1} f\|_2^2 \le 20^4 \eta^{1/4} \mathbb{E}[f]$. -/
theorem l2NormSq_projLeOne_le_of_isOneGlobal_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 2 ≤ Module.finrank (ZMod 2) V)
    {η : ℝ} (hη : 0 < η) {f : Space (ZMod 2) V ℓ} (hf_bool : ∀ L, f L = 0 ∨ f L = 1)
    (hf_global : IsOneGlobal η ⇑f) :
    l2NormSq ⇑(projLeOne ℓ f) ≤ (20 : ℝ) ^ 4 * η ^ ((1 : ℝ) / 4) * expect ⇑f := by
  let n := Module.finrank (ZMod 2) V
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofFinrankEq (Fin n → ZMod 2) V (Module.finrank_fin_fun (ZMod 2))
  let f' : Space (ZMod 2) (Fin n → ZMod 2) ℓ :=
    WithLp.toLp 2 fun L ↦ f (Grassmannian.mapEquiv e L)
  have hf'_bool : ∀ L, f' L = 0 ∨ f' L = 1 := fun L ↦ hf_bool _
  have hf'_global : IsOneGlobal η ⇑f' := isOneGlobal_comp_mapEquiv e hf_global
  have hfin := l2NormSq_projLeOne_le_of_isOneGlobal_fin hℓ hℓn hη hf'_bool hf'_global
  rwa [l2NormSq_projLeOne_comp_mapEquiv e f, expect_comp_mapEquiv e ⇑f] at hfin

/-- Level-1 global hypercontractive inequality (`\label{thm:lvl_1_ineq}`, `main.tex:369-375`):
there exists $C > 0$ such that for all $\eta > 0$ there exists $T \in \mathbb{N}$ such that
whenever $\ell, \dim V - \ell \ge T$ and $f \colon \sqbinom{V}{\ell} \to \{0, 1\}$ is
$(1, \eta)$-global, $\|P_{\le 1} f\|_2^2 \le C \eta^{1/4} \mathbb{E}[f]$. -/
theorem l2NormSq_projLeOne_le_of_isOneGlobal :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ T : ℕ,
      ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ},
        T ≤ ℓ → T ≤ Module.finrank (ZMod 2) V - ℓ →
        ∀ {f : Space (ZMod 2) V ℓ}, (∀ L, f L = 0 ∨ f L = 1) → IsOneGlobal η ⇑f →
          l2NormSq ⇑(projLeOne ℓ f) ≤ C * η ^ ((1 : ℝ) / 4) * expect ⇑f := by
  refine ⟨(20 : ℝ) ^ 4, by norm_num, fun _ hη ↦ ⟨2, ?_⟩⟩
  intro V _ _ _ ℓ hℓ hℓn f hf_bool hf_global
  exact l2NormSq_projLeOne_le_of_isOneGlobal_two (by omega) (by omega) hη hf_bool hf_global

/-- Globalness of the residual function $h_\eta$ (`\label{claim:h_global}`, `main.tex:391-396`):
when $0 \le \eta$ and $0 \le f$, `hEta f η` is $(1, \eta)$-global. -/
theorem hEta_isOneGlobal {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ}
    {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η : ℝ} (hη : 0 ≤ η) (hf : ∀ L, 0 ≤ f L) :
    IsOneGlobal η ⇑(hEta f η) := by
  classical
  rw [isOneGlobal_iff]
  constructor
  · intro x hx
    by_cases hlt : η < muPoint f x
    · have hx_mem : x ∈ XEta f η := mem_XEta.mpr ⟨hx, hlt⟩
      have h0 : muPoint ⇑(hEta f η) x = 0 := by
        rw [muPoint_def]
        have hsum0 : ∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦
              x ∈ L.submodule), hEta f η L = 0 := by
          refine Finset.sum_eq_zero fun L hL ↦ hEta_apply_of (eventEta_iff.mpr ?_)
          exact Or.inl ⟨x, hx_mem, (Finset.mem_filter.mp hL).2⟩
        rw [hsum0, mul_zero]
      rw [h0]
      exact hη
    · exact (muPoint_mono (hEta_le hf η) x).trans (le_of_not_gt hlt)
  · intro W hW
    by_cases hlt : η < muHyperplane f W
    · have hW_mem : W ∈ WEta f η := mem_WEta.mpr ⟨hW, hlt⟩
      have h0 : muHyperplane ⇑(hEta f η) W = 0 := by
        rw [muHyperplane_def]
        have hsum0 : ∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦
              L.submodule ≤ W), hEta f η L = 0 := by
          refine Finset.sum_eq_zero fun L hL ↦ hEta_apply_of (eventEta_iff.mpr ?_)
          exact Or.inr ⟨W, hW_mem, (Finset.mem_filter.mp hL).2⟩
        rw [hsum0, mul_zero]
      rw [h0]
      exact hη
    · exact (muHyperplane_mono (hEta_le hf η) W).trans (le_of_not_gt hlt)

/-- Residual $L^2$ estimate (`\label{claim:h_close_to_0}`, `main.tex:406-446`): if
$\|f - P_{\le 1} f\|_2 \le \varepsilon \|f\|_2$, then
$\|h_\eta\|_2 \le (\sqrt{\varepsilon} + C \eta^{1/16}) \|f\|_2$. -/
theorem l2Norm_hEta_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∃ T : ℕ,
      ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ},
        T ≤ ℓ → T ≤ Module.finrank (ZMod 2) V - ℓ →
        ∀ {η : ℝ}, 0 < η → ∀ {f : Space (ZMod 2) V ℓ},
          (∀ L, f L = 0 ∨ f L = 1) →
          l2Norm ⇑(f - projLeOne ℓ f) ≤ ε * l2Norm ⇑f →
          l2Norm ⇑(hEta (⇑f) η) ≤ (Real.sqrt ε + C * η ^ ((1 : ℝ) / 16)) * l2Norm ⇑f := by
  refine ⟨20, by norm_num, fun {ε} hε ↦ ⟨2, ?_⟩⟩
  intro V _ _ _ ℓ hℓ hℓn η hη f hf_bool hclose
  have hf_nn : ∀ L, 0 ≤ f L := fun L ↦ by rcases hf_bool L with h | h <;> linarith
  have hη_nn : 0 ≤ η := hη.le
  have hh_bool : ∀ L, hEta (⇑f) η L = 0 ∨ hEta (⇑f) η L = 1 := hEta_zero_or_one hf_bool η
  have hh_global : IsOneGlobal η ⇑(hEta (⇑f) η) := hEta_isOneGlobal hη_nn hf_nn
  have hh_le_f : l2Norm ⇑(hEta (⇑f) η) ≤ l2Norm ⇑f := l2Norm_mono fun L ↦ by
    rw [abs_of_nonneg (hEta_nonneg hf_nn η L), abs_of_nonneg (hf_nn L)]
    exact hEta_le hf_nn η L
  have hP_sq : l2NormSq ⇑(projLeOne ℓ (hEta (⇑f) η)) ≤
      (20 : ℝ) ^ 4 * η ^ ((1 : ℝ) / 4) * expect ⇑(hEta (⇑f) η) :=
    l2NormSq_projLeOne_le_of_isOneGlobal_two (by omega) (by omega) hη hh_bool hh_global
  have hexp_h : expect ⇑(hEta (⇑f) η) ≤ (l2Norm ⇑f) ^ 2 := by
    rw [← l2NormSq_eq_expect_of_boolean hh_bool, l2Norm_sq]
    exact l2NormSq_mono fun L ↦ by
      rw [abs_of_nonneg (hEta_nonneg hf_nn η L), abs_of_nonneg (hf_nn L)]
      exact hEta_le hf_nn η L
  have hP_l2_sq : (l2Norm ⇑(projLeOne ℓ (hEta (⇑f) η))) ^ 2 ≤
      ((20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8) * l2Norm ⇑f) ^ 2 := by
    rw [l2Norm_sq]
    have hpow : ((20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8) * l2Norm ⇑f) ^ 2 =
        (20 : ℝ) ^ 4 * η ^ ((1 : ℝ) / 4) * (l2Norm ⇑f) ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (η ^ ((1 : ℝ) / 8)) 2,
        ← Real.rpow_mul hη_nn]
      norm_num
    rw [hpow]
    exact hP_sq.trans (mul_le_mul_of_nonneg_left hexp_h (by positivity))
  have hP_l2 : l2Norm ⇑(projLeOne ℓ (hEta (⇑f) η)) ≤
      (20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8) * l2Norm ⇑f :=
    le_of_pow_le_pow_left₀ (by decide)
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hη_nn _)) (l2Norm_nonneg _))
      hP_l2_sq
  have hinner_1 : probInner (projLeOne ℓ f) (hEta (⇑f) η) ≤
      (20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8) * (l2Norm ⇑f) ^ 2 := by
    rw [probInner_projLeOne_left]
    calc probInner f (projLeOne ℓ (hEta (⇑f) η))
        ≤ |probInner f (projLeOne ℓ (hEta (⇑f) η))| := le_abs_self _
      _ ≤ l2Norm ⇑f * l2Norm ⇑(projLeOne ℓ (hEta (⇑f) η)) :=
          abs_probInner_le_l2Norm_mul_l2Norm _ _
      _ ≤ l2Norm ⇑f * ((20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8) * l2Norm ⇑f) :=
          mul_le_mul_of_nonneg_left hP_l2 (l2Norm_nonneg _)
      _ = (20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8) * (l2Norm ⇑f) ^ 2 := by ring
  have hinner_f : probInner f (hEta (⇑f) η) = (l2Norm ⇑(hEta (⇑f) η)) ^ 2 := by
    rw [probInner_def, l2Norm_sq, l2NormSq_def]
    congr 1; ext L
    classical
    by_cases hE : eventEta (⇑f) η L
    · rw [hEta_apply_of hE, mul_zero, zero_pow (by decide)]
    · rw [hEta_apply_not hE, sq]
  have hinner_sub : probInner (f - projLeOne ℓ f) (hEta (⇑f) η) ≤ ε * (l2Norm ⇑f) ^ 2 := by
    calc probInner (f - projLeOne ℓ f) (hEta (⇑f) η)
        ≤ |probInner (f - projLeOne ℓ f) (hEta (⇑f) η)| := le_abs_self _
      _ ≤ l2Norm ⇑(f - projLeOne ℓ f) * l2Norm ⇑(hEta (⇑f) η) :=
          abs_probInner_le_l2Norm_mul_l2Norm _ _
      _ ≤ (ε * l2Norm ⇑f) * l2Norm ⇑f :=
          mul_le_mul hclose hh_le_f (l2Norm_nonneg _) (mul_nonneg hε.le (l2Norm_nonneg _))
      _ = ε * (l2Norm ⇑f) ^ 2 := by ring
  have hsq : (l2Norm ⇑(hEta (⇑f) η)) ^ 2 ≤
      (ε + (20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8)) * (l2Norm ⇑f) ^ 2 := by
    have hsub := probInner_sub_left f (projLeOne ℓ f) (hEta (⇑f) η)
    linarith [hinner_f, hinner_1, hinner_sub]
  have hrhs_sq : (ε + (20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8)) * (l2Norm ⇑f) ^ 2 ≤
      ((Real.sqrt ε + 20 * η ^ ((1 : ℝ) / 16)) * l2Norm ⇑f) ^ 2 := by
    have hadd_sq : ε + (20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8) ≤
        (Real.sqrt ε + 20 * η ^ ((1 : ℝ) / 16)) ^ 2 := by
      have hpow16 : (η ^ ((1 : ℝ) / 16)) ^ 2 = η ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast (η ^ ((1 : ℝ) / 16)) 2, ← Real.rpow_mul hη_nn]
        norm_num
      have hcross : 0 ≤ 40 * Real.sqrt ε * η ^ ((1 : ℝ) / 16) := by positivity
      calc ε + (20 : ℝ) ^ 2 * η ^ ((1 : ℝ) / 8)
          = (Real.sqrt ε) ^ 2 + (20 : ℝ) ^ 2 * (η ^ ((1 : ℝ) / 16)) ^ 2 := by
            rw [Real.sq_sqrt hε.le, hpow16]
        _ ≤ (Real.sqrt ε) ^ 2 + (20 : ℝ) ^ 2 * (η ^ ((1 : ℝ) / 16)) ^ 2 +
              40 * Real.sqrt ε * η ^ ((1 : ℝ) / 16) := le_add_of_nonneg_right hcross
        _ = (Real.sqrt ε + 20 * η ^ ((1 : ℝ) / 16)) ^ 2 := by ring
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hadd_sq (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ (by decide) (mul_nonneg (add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg hη_nn _))) (l2Norm_nonneg _))
    (hsq.trans hrhs_sq)

end LevelOneGlobalHypercontractivity

end Papers.arxiv_2608_11320
