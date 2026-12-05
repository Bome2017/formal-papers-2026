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

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannDegreeOne
public import Papers.arxiv_2608_11320.Projections

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Fixed-Dimension Stability, Random Restrictions, and Absolute Constant-Proximity

This module establishes the weak fixed-dimension stability lemma (`stability_weak`,
`expect_le_or_ge_of_near_deg_one`), the dimension-reduction framework of $t$-restrictions
(`TRestriction`, `restrictFun`, `restrictFunSpace`, `restrictFun_mem_inclSubspace_one`), and the
dimension-free constant-proximity lemma (`almost_constant_absolute`) on the binary Grassmann
scheme $\mathcal{G}_\ell(V)$ over $\mathbb{F}_2$, using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_11320.weakStabilityConst`: explicit fixed-dimension stability constant
  $C(n, \ell) \in \mathbb{N}$.
- `Papers.arxiv_2608_11320.stability_weak`: weak $L^1$ stability in fixed dimensions.
- `Papers.arxiv_2608_11320.expect_le_or_ge_of_near_deg_one`: fixed-dimension dichotomy for
  expectation near $0$ or $1$.
- `Papers.arxiv_2608_11320.TRestriction`, `Papers.arxiv_2608_11320.TRestriction.liftSubspace`:
  $t$-restrictions $(A, B, C)$ and subspace lifting $L \mapsto A + L$.
- `Papers.arxiv_2608_11320.restrictFun`, `Papers.arxiv_2608_11320.restrictFunSpace`,
  `Papers.arxiv_2608_11320.restrictFun_mem_inclSubspace_one`: restriction preserves $J_{\le 1}$.
- `Papers.arxiv_2608_11320.restDelta`, `Papers.arxiv_2608_11320.expect_rests_delta_le`,
  `Papers.arxiv_2608_11320.variance_le_of_l1_dist_deg_one`: random restrictions are almost
  constant and bound $\mathrm{var}(f)$.
- `Papers.arxiv_2608_11320.almost_constant_absolute`: dimension-independent constant-proximity
  lemma.

## Source correspondence

- `main.tex` (`arXiv:2608.11320v1`):
  - Section 1.2 (`main.tex:177-183`): `almost_constant_absolute`.
  - Section 3.1 (`main.tex:250-278`): `weakStabilityConst`, `stability_weak`,
    `expect_le_or_ge_of_near_deg_one`.
  - Section 3.2 (`main.tex:286-355`): `TRestriction`, `restrictFun`, `restrictFunSpace`,
    `restrictFun_mem_inclSubspace_one`, `restDelta`,
    `expect_rests_delta_le`,
    `variance_le_of_l1_dist_deg_one`,
    `almost_constant_absolute`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_11320

open scoped BigOperators Finset
open GrassmannScheme

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [left; right] <;> rfl

/-! ### 1. Transport along linear equivalences and weak fixed-dimension stability -/

section WeakStability

private def spaceMapEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (ℓ : ℕ) (e : V ≃ₗ[ZMod 2] W) :
    Space (ZMod 2) V ℓ ≃ₗ[ℝ] Space (ZMod 2) W ℓ where
  toFun f := WithLp.toLp 2 fun B ↦ f ((Grassmannian.mapEquiv e).symm B)
  invFun g := WithLp.toLp 2 fun A ↦ g (Grassmannian.mapEquiv e A)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv f := by ext A; exact congrArg f ((Grassmannian.mapEquiv e).symm_apply_apply A)
  right_inv g := by ext B; exact congrArg g ((Grassmannian.mapEquiv e).apply_symm_apply B)

private lemma spaceMapEquiv_symm_apply {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (ℓ : ℕ) (e : V ≃ₗ[ZMod 2] W)
    (g : Space (ZMod 2) W ℓ) (A : Grassmannian (ZMod 2) ℓ V) :
    (spaceMapEquiv ℓ e).symm g A = g (Grassmannian.mapEquiv e A) :=
  rfl

private lemma l1Norm_spaceMapEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] {ℓ : ℕ} (e : V ≃ₗ[ZMod 2] W)
    (u : Space (ZMod 2) V ℓ) : l1Norm ⇑(spaceMapEquiv ℓ e u) = l1Norm ⇑u := by
  rw [l1Norm_def, l1Norm_def, expect_def, expect_def,
    Fintype.card_congr (Grassmannian.mapEquiv (k := ℓ) e)]
  congr 1
  exact Fintype.sum_equiv (Grassmannian.mapEquiv e).symm _ _ fun _ ↦ rfl

private lemma spaceMapEquiv_mem_inclSubspace_one {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] {ℓ : ℕ}
    (e : V ≃ₗ[ZMod 2] W) {g : Space (ZMod 2) V ℓ}
    (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) :
    spaceMapEquiv ℓ e g ∈ inclSubspace (F := ZMod 2) (V := W) ℓ 1 := by
  classical
  rw [mem_inclSubspace_one_iff] at hg ⊢
  obtain ⟨w, hw⟩ := hg
  refine ⟨fun M ↦ w ((Grassmannian.mapEquiv e).symm M), fun B ↦ ?_⟩
  change g ((Grassmannian.mapEquiv e).symm B) = _
  rw [hw]
  refine Finset.sum_bij (fun L _ ↦ Grassmannian.mapEquiv e L)
    (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Grassmannian.mapEquiv_submodule, Submodule.map_le_iff_le_comap]
      intro v hv
      obtain ⟨u, huB, hue⟩ := Submodule.mem_map.mp ((Finset.mem_filter.mp hL).2 hv)
      change e v ∈ B.submodule; change e.symm u = v at hue
      rwa [← hue, e.apply_symm_apply]⟩)
    (fun _ _ _ _ h ↦ (Grassmannian.mapEquiv e).injective h)
    (fun M hM ↦ ⟨(Grassmannian.mapEquiv e).symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun v hv ↦ by
        obtain ⟨u, huM, rfl⟩ := Submodule.mem_map.mp hv
        exact Submodule.mem_map.mpr ⟨u, (Finset.mem_filter.mp hM).2 huM, rfl⟩⟩,
      (Grassmannian.mapEquiv e).apply_symm_apply M⟩)
    (fun L _ ↦ by dsimp only; rw [(Grassmannian.mapEquiv e).symm_apply_apply])

private lemma spaceMapEquiv_symm_pointIndicator {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] (ℓ : ℕ) (e : V ≃ₗ[ZMod 2] W)
    (x : W) :
    (spaceMapEquiv ℓ e).symm (pointIndicator (F := ZMod 2) x ℓ) =
      pointIndicator (F := ZMod 2) (e.symm x) ℓ := by
  ext A; rw [spaceMapEquiv_symm_apply]
  by_cases hx : x ∈ (Grassmannian.mapEquiv e A).submodule
  · obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    rw [pointIndicator_apply_of_mem hx, pointIndicator_apply_of_mem
      (by change e y = x at hyx; rw [← hyx, e.symm_apply_apply]; exact hy)]
  · rw [pointIndicator_apply_of_notMem hx, pointIndicator_apply_of_notMem fun hm ↦ hx
      (Submodule.mem_map.mpr ⟨e.symm x, hm, e.apply_symm_apply x⟩)]

private lemma spaceMapEquiv_symm_hyperplaneIndicator {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] (ℓ : ℕ) (e : V ≃ₗ[ZMod 2] W)
    (H : Submodule (ZMod 2) W) :
    (spaceMapEquiv ℓ e).symm (hyperplaneIndicator (F := ZMod 2) H ℓ) =
      hyperplaneIndicator (F := ZMod 2) (H.map e.symm.toLinearMap) ℓ := by
  ext A; rw [spaceMapEquiv_symm_apply]
  by_cases hH : (Grassmannian.mapEquiv e A).submodule ≤ H
  · rw [hyperplaneIndicator_apply_of_le hH, hyperplaneIndicator_apply_of_le fun a ha ↦
      Submodule.mem_map.mpr ⟨e a, hH (Submodule.mem_map.mpr ⟨a, ha, rfl⟩), e.symm_apply_apply a⟩]
  · rw [hyperplaneIndicator_apply_of_not_le hH, hyperplaneIndicator_apply_of_not_le]
    intro hle; apply hH
    rw [Grassmannian.mapEquiv_submodule, Submodule.map_le_iff_le_comap]
    intro a ha; obtain ⟨b, hbH, hba⟩ := Submodule.mem_map.mp (hle ha)
    change e a ∈ H; change e.symm b = a at hba; rwa [← hba, e.apply_symm_apply]

private def IsExactDegOne {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ : ℕ}
    (f : Space (ZMod 2) V ℓ) : Prop :=
  ∃ h : Space (ZMod 2) V ℓ,
    (h = f ∨ h = WithLp.toLp 2 fun L ↦ 1 - f L) ∧
    (h = 0 ∨
      (∃ x : V, x ≠ 0 ∧ h = pointIndicator (F := ZMod 2) x ℓ) ∨
      (∃ W : Submodule (ZMod 2) V,
        Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
        h = hyperplaneIndicator (F := ZMod 2) W ℓ) ∨
      (∃ (x : V) (W : Submodule (ZMod 2) V),
        Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
        x ∉ W ∧
        h = pointIndicator (F := ZMod 2) x ℓ + hyperplaneIndicator (F := ZMod 2) W ℓ))

private lemma isExactDegOne_of_spaceMapEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {ℓ : ℕ} (e : V ≃ₗ[ZMod 2] W)
    {f : Space (ZMod 2) V ℓ} (h : IsExactDegOne (spaceMapEquiv ℓ e f)) : IsExactDegOne f := by
  obtain ⟨u, hu_rel, hu_form⟩ := h
  refine ⟨(spaceMapEquiv ℓ e).symm u, ?_, ?_⟩
  · rcases hu_rel with rfl | h1
    · exact Or.inl ((spaceMapEquiv ℓ e).symm_apply_apply f)
    · right; rw [h1]; ext A
      change 1 - f ((Grassmannian.mapEquiv e).symm (Grassmannian.mapEquiv e A)) = 1 - f A
      rw [(Grassmannian.mapEquiv e).symm_apply_apply]
  · rcases hu_form with rfl | ⟨x, hx0, rfl⟩ | ⟨H, hH, rfl⟩ | ⟨x, H, hH, hxH, rfl⟩
    · exact Or.inl (map_zero _)
    · exact Or.inr (Or.inl ⟨e.symm x, fun h0 ↦ hx0 (by simpa using congrArg e h0),
        spaceMapEquiv_symm_pointIndicator ℓ e x⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨H.map e.symm.toLinearMap, ?_,
        spaceMapEquiv_symm_hyperplaneIndicator ℓ e H⟩))
      rw [← LinearEquiv.finrank_eq (H.equivMapOfInjective e.symm.toLinearMap e.symm.injective),
        hH, e.finrank_eq]
    · refine Or.inr (Or.inr (Or.inr ⟨e.symm x, H.map e.symm.toLinearMap, ?_, ?_, ?_⟩))
      · rw [← LinearEquiv.finrank_eq (H.equivMapOfInjective e.symm.toLinearMap e.symm.injective),
          hH, e.finrank_eq]
      · intro hmem; obtain ⟨y, hyH, hyx⟩ := Submodule.mem_map.mp hmem
        exact hxH (by rwa [← e.symm.injective hyx])
      · rw [map_add, spaceMapEquiv_symm_pointIndicator, spaceMapEquiv_symm_hyperplaneIndicator]

private def boolToSpace {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ : ℕ}
    (b : Grassmannian (ZMod 2) ℓ V → Bool) : Space (ZMod 2) V ℓ :=
  WithLp.toLp 2 fun L ↦ if b L then (1 : ℝ) else 0

/-- Explicit fixed-dimension weak stability constant $C(n, \ell) \in \mathbb{N}$ over
$\mathbb{F}_2^n$. -/
def weakStabilityConst (n ℓ : ℕ) : ℕ :=
  let V₀ := Fin n → ZMod 2
  let instFun : Fintype (Grassmannian (ZMod 2) ℓ V₀ → Bool) :=
    @Pi.instFintype _ _ (Classical.decEq _) _ _
  (@Finset.univ (Grassmannian (ZMod 2) ℓ V₀ → Bool) instFun).sup
    (fun b ↦
      @ite ℕ (IsExactDegOne (boolToSpace b)) (Classical.dec _) 0
        (Nat.ceil
          (Real.sqrt (Fintype.card (Grassmannian (ZMod 2) ℓ V₀)) /
            l2Norm ⇑(boolToSpace b - projLeOne ℓ (boolToSpace b))))) + 1

/-- `weakStabilityConst n ℓ` is always strictly positive. -/
theorem weakStabilityConst_pos (n ℓ : ℕ) : 0 < weakStabilityConst n ℓ :=
  Nat.succ_pos _

private lemma l2Norm_le_sqrt_card_mul_l1Norm {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (u : Space (ZMod 2) V ℓ) :
    l2Norm ⇑u ≤ Real.sqrt (Fintype.card (Grassmannian (ZMod 2) ℓ V)) * l1Norm ⇑u := by
  let N : ℝ := Fintype.card (Grassmannian (ZMod 2) ℓ V)
  have hN : 0 < N := card_grassmannian_pos_real hℓn
  have hsum_sq : ∑ L : Grassmannian (ZMod 2) ℓ V, (u L) ^ 2 ≤
      (∑ L : Grassmannian (ZMod 2) ℓ V, |u L|) ^ 2 := by
    calc ∑ L : Grassmannian (ZMod 2) ℓ V, (u L) ^ 2
        = ∑ L : Grassmannian (ZMod 2) ℓ V, |u L| * |u L| :=
          Finset.sum_congr rfl fun L _ ↦ by rw [← sq, sq_abs]
      _ ≤ ∑ L : Grassmannian (ZMod 2) ℓ V, |u L| * ∑ L', |u L'| :=
          Finset.sum_le_sum fun L _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun L' : Grassmannian (ZMod 2) ℓ V ↦ |u L'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ L)) (abs_nonneg _)
      _ = (∑ L : Grassmannian (ZMod 2) ℓ V, |u L|) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hsq : l2NormSq ⇑u ≤ N * (l1Norm ⇑u) ^ 2 := by
    rw [l2NormSq_def, l1Norm_def, expect_def, expect_def]
    calc N⁻¹ * ∑ L, (u L) ^ 2
        ≤ N⁻¹ * (∑ L, |u L|) ^ 2 := mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr hN.le)
      _ = N * (N⁻¹ * ∑ L, |u L|) ^ 2 := by field_simp [hN.ne']
  rw [l2Norm_def]
  calc Real.sqrt (l2NormSq ⇑u) ≤ Real.sqrt (N * (l1Norm ⇑u) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt N * l1Norm ⇑u := by rw [Real.sqrt_mul hN.le, Real.sqrt_sq (l1Norm_nonneg _)]

private lemma l2Norm_sub_projLeOne_pos {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 2 ≤ Module.finrank (ZMod 2) V)
    {f : Space (ZMod 2) V ℓ} (hf : ∀ L, f L = 0 ∨ f L = 1) (hnot : ¬ IsExactDegOne f) :
    0 < l2Norm ⇑(f - projLeOne ℓ f) := by
  refine lt_of_le_of_ne (l2Norm_nonneg _) (fun h0 ↦ hnot ?_)
  have hsq : l2NormSq ⇑(f - projLeOne ℓ f) = 0 := by rw [← l2Norm_sq, ← h0]; norm_num
  rw [l2NormSq_def, expect_def, mul_eq_zero] at hsq
  have hsum := hsq.resolve_left (inv_ne_zero (card_grassmannian_pos_real (by omega)).ne')
  have hfeq : f = projLeOne ℓ f := by
    ext L; exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ sq_nonneg _)).mp hsum L (Finset.mem_univ L)))
  exact GrassmannScheme.boolean_degree_one_classification hℓ hℓn hf (hfeq ▸ projLeOne_mem f)

/-- Fixed-dimension weak $L^1$ stability for Boolean functions near $J_{\le 1}$
(Lemma `lem:weak`, `main.tex:250-257`). -/
theorem stability_weak {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hnℓ : 2 ≤ n - ℓ) (hn : Module.finrank (ZMod 2) V = n)
    {f g : Space (ZMod 2) V ℓ} {ε : ℝ} (hf : ∀ L, f L = 0 ∨ f L = 1)
    (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) (hε : l1Norm ⇑(f - g) ≤ ε) :
    ∃ b h : Space (ZMod 2) V ℓ,
      (b = f ∨ b = WithLp.toLp 2 fun L ↦ 1 - f L) ∧
      (h = 0 ∨
        (∃ x : V, x ≠ 0 ∧ h = pointIndicator (F := ZMod 2) x ℓ) ∨
        (∃ W : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          h = hyperplaneIndicator (F := ZMod 2) W ℓ) ∨
        (∃ (x : V) (W : Submodule (ZMod 2) V),
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          x ∉ W ∧
          h = pointIndicator (F := ZMod 2) x ℓ + hyperplaneIndicator (F := ZMod 2) W ℓ)) ∧
      l1Norm ⇑(b - h) ≤ (weakStabilityConst n ℓ : ℝ) * ε := by
  classical
  have hε0 : 0 ≤ ε := (l1Norm_nonneg _).trans hε
  by_cases hex : IsExactDegOne f
  · obtain ⟨h, hh_rel, hh_form⟩ := hex
    refine ⟨h, h, hh_rel, hh_form, ?_⟩
    rw [sub_self]
    change l1Norm (0 : Grassmannian (ZMod 2) ℓ V → ℝ) ≤ _
    rw [l1Norm_zero]
    positivity
  · refine ⟨f, 0, Or.inl rfl, Or.inl rfl, ?_⟩
    let V₀ := Fin n → ZMod 2
    have hn₀ : Module.finrank (ZMod 2) V₀ = n := Module.finrank_fin_fun (ZMod 2)
    let e : V ≃ₗ[ZMod 2] V₀ := LinearEquiv.ofFinrankEq V V₀ (hn.trans hn₀.symm)
    let f₀ : Space (ZMod 2) V₀ ℓ := spaceMapEquiv ℓ e f
    let g₀ : Space (ZMod 2) V₀ ℓ := spaceMapEquiv ℓ e g
    have hf₀_bool : ∀ L, f₀ L = 0 ∨ f₀ L = 1 := fun L ↦ hf _
    have hnot₀ : ¬ IsExactDegOne f₀ := fun h ↦ hex (isExactDegOne_of_spaceMapEquiv e h)
    let b₀ : Grassmannian (ZMod 2) ℓ V₀ → Bool := fun L ↦ decide (f₀ L = 1)
    have hfb₀ : boolToSpace b₀ = f₀ := by
      ext L; change (if decide (f₀ L = 1) then (1 : ℝ) else 0) = f₀ L
      rcases hf₀_bool L with h | h <;> simp [h]
    have hnot_b₀ : ¬ IsExactDegOne (boolToSpace b₀) := by rwa [hfb₀]
    have hpos : 0 < l2Norm ⇑(f₀ - projLeOne ℓ f₀) :=
      l2Norm_sub_projLeOne_pos hℓ (by omega) hf₀_bool hnot₀
    have hle_l2 : l2Norm ⇑(f₀ - projLeOne ℓ f₀) ≤ l2Norm ⇑(f₀ - g₀) := by
      rw [l2Norm_def, l2Norm_def]
      exact Real.sqrt_le_sqrt
        (l2NormSq_sub_projLeOne_le (spaceMapEquiv_mem_inclSubspace_one e hg))
    have hl1_eq : l1Norm ⇑(f₀ - g₀) = l1Norm ⇑(f - g) := by
      rw [show f₀ - g₀ = spaceMapEquiv ℓ e (f - g) from (map_sub (spaceMapEquiv ℓ e) f g).symm,
        l1Norm_spaceMapEquiv]
    have hbound : l2Norm ⇑(f₀ - projLeOne ℓ f₀) ≤
        Real.sqrt (Fintype.card (Grassmannian (ZMod 2) ℓ V₀)) * ε := by
      calc l2Norm ⇑(f₀ - projLeOne ℓ f₀) ≤ l2Norm ⇑(f₀ - g₀) := hle_l2
        _ ≤ Real.sqrt (Fintype.card (Grassmannian (ZMod 2) ℓ V₀)) * l1Norm ⇑(f₀ - g₀) :=
            l2Norm_le_sqrt_card_mul_l1Norm (by omega) (f₀ - g₀)
        _ ≤ Real.sqrt (Fintype.card (Grassmannian (ZMod 2) ℓ V₀)) * ε :=
            mul_le_mul_of_nonneg_left (hl1_eq ▸ hε) (Real.sqrt_nonneg _)
    have hratio : 1 ≤
        (Real.sqrt (Fintype.card (Grassmannian (ZMod 2) ℓ V₀)) /
          l2Norm ⇑(boolToSpace b₀ - projLeOne ℓ (boolToSpace b₀))) * ε := by
      rw [hfb₀, div_mul_eq_mul_div, one_le_div hpos]; exact hbound
    have hsup : Nat.ceil
        (Real.sqrt (Fintype.card (Grassmannian (ZMod 2) ℓ V₀)) /
          l2Norm ⇑(boolToSpace b₀ - projLeOne ℓ (boolToSpace b₀))) ≤
        weakStabilityConst n ℓ := by
      unfold weakStabilityConst
      refine le_trans ?_ (Nat.le_succ _)
      let instFun : Fintype (Grassmannian (ZMod 2) ℓ V₀ → Bool) :=
        @Pi.instFintype _ _ (Classical.decEq _) _ _
      have hle := Finset.le_sup (f := fun b ↦
        @ite ℕ (IsExactDegOne (boolToSpace b)) (Classical.dec _) 0
          (Nat.ceil
            (Real.sqrt (Fintype.card (Grassmannian (ZMod 2) ℓ V₀)) /
              l2Norm ⇑(boolToSpace b - projLeOne ℓ (boolToSpace b)))))
        (@Finset.mem_univ _ instFun b₀)
      have heq_univ :
          @Finset.univ (Grassmannian (ZMod 2) ℓ V₀ → Bool) instFun =
            @Finset.univ (Grassmannian (ZMod 2) ℓ V₀ → Bool)
              (@Pi.instFintype _ _ (Classical.decEq _) _ _) := by
        congr 1
      rw [← heq_univ]
      rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_b₀)] at hle
    have hconst : (Real.sqrt (Fintype.card (Grassmannian (ZMod 2) ℓ V₀)) /
          l2Norm ⇑(boolToSpace b₀ - projLeOne ℓ (boolToSpace b₀))) ≤
        (weakStabilityConst n ℓ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hsup)
    have hl1_f : l1Norm ⇑(f - (0 : Space (ZMod 2) V ℓ)) ≤ 1 := by
      rw [sub_zero, l1Norm_def]
      exact expect_le_one (by omega) fun L ↦ by rcases hf L with h | h <;> simp [h]
    exact hl1_f.trans (hratio.trans (mul_le_mul_of_nonneg_right hconst hε0))

private lemma div_qBinom_le_zpow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((qBinom 2 (n - 1) (k - 1) : ℕ) : ℝ) / ((qBinom 2 n k : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) := by
  have hrel := qBinom_succ_succ_mul_pow_sub_one 2 (a := n - 1) (b := k - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at hrel
  have hq_pos : (0 : ℝ) < ((qBinom 2 n k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.qBinom_pos 2 hkn)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n)
    linarith
  have hrel_r : ((qBinom 2 n k : ℕ) : ℝ) * ((2 : ℝ) ^ k - 1) =
      ((qBinom 2 (n - 1) (k - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ n - 1) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) hrel
    have h1k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    have h1n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    push_cast [h1k, h1n] at hnat
    exact hnat
  have hdiv : ((qBinom 2 (n - 1) (k - 1) : ℕ) : ℝ) / ((qBinom 2 n k : ℕ) : ℝ) =
      ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1) := by
    field_simp [hq_pos.ne', h2n_pos.ne']; linarith
  rw [hdiv, zpow_neg, zpow_natCast, ← one_div, div_le_div_iff₀ h2n_pos (by positivity), one_mul]
  have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - k) := one_le_pow₀ (by norm_num)
  nlinarith

private lemma expect_pointIndicator_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {x : V} (hx : x ≠ 0) :
    expect ⇑(pointIndicator (F := ZMod 2) x ℓ) ≤
      (2 : ℝ) ^ (-((Module.finrank (ZMod 2) V - ℓ : ℕ) : ℤ)) := by
  classical
  have hsub : (Finset.univ.filter fun A : Grassmannian (ZMod 2) ℓ V ↦
      x ∈ A.submodule).card = qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) := by
    have hflt : (Finset.univ.filter fun A : Grassmannian (ZMod 2) ℓ V ↦ x ∈ A.submodule).card =
        (Finset.univ.filter fun A : Submodule (ZMod 2) V ↦ (ZMod 2 ∙ x) ≤ A ∧ A ≤ ⊤ ∧
          Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) (ZMod 2 ∙ x) + (ℓ - 1)).card :=
      Finset.card_bij (fun A _ ↦ A.submodule)
        (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Submodule.span_singleton_le_iff_mem _ _).mpr (Finset.mem_filter.mp hA).2, le_top,
          by rw [A.finrank_submodule, finrank_span_singleton hx]; omega⟩)
        (fun _ _ _ _ h ↦ Grassmannian.ext h)
        (fun S hS ↦ ⟨⟨S, Module.Finite.of_finite, by
          have h := (Finset.mem_filter.mp hS).2.2.2; rw [finrank_span_singleton hx] at h; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Submodule.span_singleton_le_iff_mem _ _).mp (Finset.mem_filter.mp hS).2.1⟩, rfl⟩)
    rw [hflt, Submodule.card_le_and_le_and_finrank_eq le_top (ℓ - 1), finrank_top,
      finrank_span_singleton hx, ZMod.card 2]
  have hsum : ∑ A : Grassmannian (ZMod 2) ℓ V, pointIndicator (F := ZMod 2) x ℓ A =
      ((qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) : ℕ) : ℝ) := by
    simp_rw [pointIndicator_apply_ite]; rw [Finset.sum_boole, hsub]
  rw [expect_def, hsum, card_grassmannian, ZMod.card 2, inv_mul_eq_div]
  exact div_qBinom_le_zpow hℓ hℓn

private lemma expect_hyperplaneIndicator_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {W : Submodule (ZMod 2) V} (hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) :
    expect ⇑(hyperplaneIndicator (F := ZMod 2) W ℓ) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  classical
  have hsub : (Finset.univ.filter fun A : Grassmannian (ZMod 2) ℓ V ↦
      A.submodule ≤ W).card = qBinom 2 (Module.finrank (ZMod 2) V - 1) ℓ := by
    have hflt : (Finset.univ.filter fun A : Grassmannian (ZMod 2) ℓ V ↦ A.submodule ≤ W).card =
        (Finset.univ.filter fun A : Submodule (ZMod 2) V ↦
          A ≤ W ∧ Module.finrank (ZMod 2) A = ℓ).card :=
      Finset.card_bij (fun A _ ↦ A.submodule)
        (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hA).2, A.finrank_submodule⟩)
        (fun _ _ _ _ h ↦ Grassmannian.ext h)
        (fun S hS ↦ ⟨⟨S, Module.Finite.of_finite, (Finset.mem_filter.mp hS).2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩, rfl⟩)
    rw [hflt, Submodule.card_le_and_finrank_eq W ℓ, ZMod.card 2,
      show Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) V - 1 by omega]
  have hsum : ∑ A : Grassmannian (ZMod 2) ℓ V, hyperplaneIndicator (F := ZMod 2) W ℓ A =
      ((qBinom 2 (Module.finrank (ZMod 2) V - 1) ℓ : ℕ) : ℝ) := by
    simp_rw [hyperplaneIndicator_apply_ite]; rw [Finset.sum_boole, hsub]
  by_cases hln : ℓ = Module.finrank (ZMod 2) V
  · rw [expect_def, hsum, hln, qBinom_eq_zero_of_lt 2 (by omega), Nat.cast_zero, mul_zero]
    positivity
  · have hsymm1 : qBinom 2 (Module.finrank (ZMod 2) V - 1) ℓ =
        qBinom 2 (Module.finrank (ZMod 2) V - 1) (Module.finrank (ZMod 2) V - ℓ - 1) := by
      have h := qBinom_symm 2 (by omega : ℓ ≤ Module.finrank (ZMod 2) V - 1)
      rw [show Module.finrank (ZMod 2) V - 1 - ℓ = Module.finrank (ZMod 2) V - ℓ - 1 by omega]
        at h
      exact h.symm
    rw [expect_def, hsum, card_grassmannian, ZMod.card 2, inv_mul_eq_div, hsymm1,
      ← qBinom_symm 2 hℓn]
    simpa [show Module.finrank (ZMod 2) V - (Module.finrank (ZMod 2) V - ℓ) = ℓ by omega]
      using div_qBinom_le_zpow (n := Module.finrank (ZMod 2) V)
        (k := Module.finrank (ZMod 2) V - ℓ) (by omega) (by omega)

/-- Close-to-constant dichotomy in fixed dimension for Boolean functions near $J_{\le 1}$
(Lemma `lem:close_to_constant`, `main.tex:268-278`). -/
theorem expect_le_or_ge_of_near_deg_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hnℓ : 2 ≤ n - ℓ) (hn : Module.finrank (ZMod 2) V = n)
    {f g : Space (ZMod 2) V ℓ} {ε : ℝ} (hf : ∀ L, f L = 0 ∨ f L = 1)
    (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) (hε : l1Norm ⇑(f - g) ≤ ε) :
    expect ⇑f ≤ (weakStabilityConst n ℓ : ℝ) * ε + (2 : ℝ) ^ (-(ℓ : ℤ)) +
        (2 : ℝ) ^ (-((n - ℓ : ℕ) : ℤ)) ∨
      1 - (weakStabilityConst n ℓ : ℝ) * ε - (2 : ℝ) ^ (-(ℓ : ℤ)) -
        (2 : ℝ) ^ (-((n - ℓ : ℕ) : ℤ)) ≤ expect ⇑f := by
  obtain ⟨b, h, hb_rel, hh_form, hdist⟩ := stability_weak hℓ hnℓ hn hf hg hε
  have hℓn : ℓ ≤ Module.finrank (ZMod 2) V := by omega
  have hdiff : expect ⇑b - expect ⇑h ≤ (weakStabilityConst n ℓ : ℝ) * ε :=
    (le_abs_self _).trans ((abs_expect_sub_le_l1Norm ⇑b ⇑h).trans hdist)
  have hexp_h : expect ⇑h ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) + (2 : ℝ) ^ (-((n - ℓ : ℕ) : ℤ)) := by
    rcases hh_form with rfl | ⟨x, hx0, rfl⟩ | ⟨W, hW, rfl⟩ | ⟨x, W, hW, hxW, rfl⟩
    · change expect (0 : Grassmannian (ZMod 2) ℓ V → ℝ) ≤ _; rw [expect_zero]; positivity
    · have hp := expect_pointIndicator_le (V := V) (by omega) hℓn hx0; rw [hn] at hp
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) by positivity]
    · have hw := expect_hyperplaneIndicator_le (V := V) hℓn hW
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-((n - ℓ : ℕ) : ℤ)) by positivity]
    · have hadd : expect ⇑(pointIndicator (F := ZMod 2) x ℓ +
          hyperplaneIndicator (F := ZMod 2) W ℓ) =
          expect ⇑(pointIndicator (F := ZMod 2) x ℓ) +
            expect ⇑(hyperplaneIndicator (F := ZMod 2) W ℓ) := expect_add _ _
      have hp := expect_pointIndicator_le (V := V) (by omega) hℓn
        (fun (h0 : x = 0) ↦ hxW (h0 ▸ W.zero_mem))
      rw [hn] at hp
      have hw := expect_hyperplaneIndicator_le (V := V) hℓn hW
      linarith
  have hexp_b : expect ⇑b ≤ (weakStabilityConst n ℓ : ℝ) * ε + (2 : ℝ) ^ (-(ℓ : ℤ)) +
      (2 : ℝ) ^ (-((n - ℓ : ℕ) : ℤ)) := by linarith
  rcases hb_rel with rfl | rfl
  · exact Or.inl hexp_b
  · right; have h1sub := expect_one_sub hℓn ⇑f
    change expect ⇑(WithLp.toLp 2 fun L ↦ 1 - f L) = _ at h1sub; linarith

end WeakStability

/-! ### 2. $t$-Restrictions and restriction of degree-$1$ functions -/

section Restrictions

/-- A $t$-restriction on $V$ is a triple of subspaces $(A, B, C)$ such that $V = A \oplus B$,
$C \le B$, $\dim_{\mathbb{F}_2} A = \ell - t$, and $\dim_{\mathbb{F}_2} C = 2t$. -/
@[ext]
structure TRestriction (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (ℓ t : ℕ) where
  /-- First direct summand subspace $A \le V$ of dimension $\ell - t$. -/
  A : Submodule (ZMod 2) V
  /-- Complementary subspace $B \le V$ satisfying $V = A \oplus B$. -/
  B : Submodule (ZMod 2) V
  /-- Ambient $2t$-dimensional subspace $C \le B$. -/
  C : Submodule (ZMod 2) V
  disjoint_AB : Disjoint A B
  sup_AB : A ⊔ B = ⊤
  C_le_B : C ≤ B
  finrank_A : Module.finrank (ZMod 2) A = ℓ - t
  finrank_C : Module.finrank (ZMod 2) C = 2 * t

noncomputable instance instFintypeTRestriction {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ t : ℕ} : Fintype (TRestriction V ℓ t) := by
  classical
  let e : TRestriction V ℓ t ≃
      {p : Submodule (ZMod 2) V × Submodule (ZMod 2) V × Submodule (ZMod 2) V //
        Disjoint p.1 p.2.1 ∧ p.1 ⊔ p.2.1 = ⊤ ∧ p.2.2 ≤ p.2.1 ∧
        Module.finrank (ZMod 2) p.1 = ℓ - t ∧ Module.finrank (ZMod 2) p.2.2 = 2 * t} :=
    { toFun := fun R ↦ ⟨(R.A, R.B, R.C), R.disjoint_AB, R.sup_AB, R.C_le_B,
        R.finrank_A, R.finrank_C⟩
      invFun := fun p ↦ ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2.1,
        p.2.2.2.2.1, p.2.2.2.2.2⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Complementary relation `IsCompl R.A R.B` for a $t$-restriction `R`. -/
theorem TRestriction.isCompl_AB {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ t : ℕ}
    (R : TRestriction V ℓ t) : IsCompl R.A R.B :=
  ⟨R.disjoint_AB, codisjoint_iff.mpr R.sup_AB⟩

/-- Non-vacuity of `TRestriction V ℓ t` whenever $\ell - t \le \dim V$ and
$2t \le \dim V - (\ell - t)$. -/
theorem exists_tRestriction {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (hℓt : ℓ - t ≤ Module.finrank (ZMod 2) V)
    (h2t : 2 * t ≤ Module.finrank (ZMod 2) V - (ℓ - t)) :
    Nonempty (TRestriction V ℓ t) := by
  obtain ⟨A, _, hA_dim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule (ZMod 2) V)
    (h := ℓ - t) (by simpa [finrank_top] using hℓt)
  obtain ⟨B, hAB⟩ := Submodule.exists_isCompl A
  have hsum := Submodule.finrank_add_eq_of_isCompl hAB
  obtain ⟨C, hCB, hC_dim⟩ := Submodule.exists_le_and_finrank_eq B (h := 2 * t) (by omega)
  exact ⟨⟨A, B, C, hAB.disjoint, codisjoint_iff.mp hAB.codisjoint, hCB, hA_dim, hC_dim⟩⟩

/-- Lifting map $L \mapsto A + L$ from $\mathcal{G}_t(R.C)$ to $\mathcal{G}_\ell(V)$. -/
@[expose] def TRestriction.liftSubspace {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (L : Grassmannian (ZMod 2) t R.C) : Grassmannian (ZMod 2) ℓ V :=
  ⟨R.A ⊔ L.submodule.map R.C.subtype, inferInstance, by
    have hLB : L.submodule.map R.C.subtype ≤ R.B := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hv
      exact R.C_le_B u.2
    have hdisj : R.A ⊓ L.submodule.map R.C.subtype = ⊥ :=
      le_bot_iff.mp (R.disjoint_AB.le_bot.trans' (inf_le_inf_left R.A hLB))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq R.A (L.submodule.map R.C.subtype)
    have hmap : Module.finrank (ZMod 2) ↥(L.submodule.map R.C.subtype) = t := by
      rw [← LinearEquiv.finrank_eq (L.submodule.equivMapOfInjective R.C.subtype
        R.C.injective_subtype)]
      exact L.finrank_submodule
    rw [hdisj, finrank_bot, add_zero, R.finrank_A, hmap] at hmod
    omega⟩

@[simp, grind =]
theorem TRestriction.liftSubspace_submodule {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (L : Grassmannian (ZMod 2) t R.C) :
    (R.liftSubspace htℓ L).submodule = R.A ⊔ L.submodule.map R.C.subtype :=
  rfl

/-- `TRestriction.liftSubspace` is injective. -/
theorem TRestriction.liftSubspace_injective {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ) :
    Function.Injective (R.liftSubspace htℓ) := by
  intro L₁ L₂ h
  have hsub := congrArg Grassmannian.submodule h
  simp only [TRestriction.liftSubspace_submodule] at hsub
  have h1B : L₁.submodule.map R.C.subtype ≤ R.B := by
    intro v hv; obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hv; exact R.C_le_B u.2
  have h2B : L₂.submodule.map R.C.subtype ≤ R.B := by
    intro v hv; obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hv; exact R.C_le_B u.2
  have hinf := congrArg (· ⊓ R.B) hsub
  rw [sup_comm R.A, sup_comm R.A, sup_inf_assoc_of_le R.A h1B, sup_inf_assoc_of_le R.A h2B,
    R.disjoint_AB.eq_bot, sup_bot_eq, sup_bot_eq] at hinf
  exact Grassmannian.ext (Submodule.map_injective_of_injective R.C.injective_subtype hinf)

/-- Restricted function $f_{A, B, C}(L) = f(A + L)$ on $\mathcal{G}_t(R.C)$
(`main.tex:295-300`). -/
def restrictFun {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) (L : Grassmannian (ZMod 2) t R.C) : ℝ :=
  f (R.liftSubspace htℓ L)

/-- Definitional unfolding of `restrictFun`. -/
theorem restrictFun_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    restrictFun R htℓ f = fun L ↦ f (R.liftSubspace htℓ L) := by
  rfl

/-- Evaluation of `restrictFun`. -/
@[simp, grind =]
theorem restrictFun_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) (L : Grassmannian (ZMod 2) t R.C) :
    restrictFun R htℓ f L = f (R.liftSubspace htℓ L) := by
  rfl

/-- Euclidean space version of `restrictFun`, mapping `Space (ZMod 2) V ℓ` to
`Space (ZMod 2) R.C t`. -/
def restrictFunSpace {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (f : Space (ZMod 2) V ℓ) : Space (ZMod 2) R.C t :=
  WithLp.toLp 2 (restrictFun R htℓ ⇑f)

/-- Definitional unfolding of `restrictFunSpace`. -/
theorem restrictFunSpace_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (f : Space (ZMod 2) V ℓ) :
    restrictFunSpace R htℓ f = WithLp.toLp 2 (restrictFun R htℓ ⇑f) := by
  rfl

/-- Coordinate evaluation of `restrictFunSpace`. -/
@[simp, grind =]
theorem restrictFunSpace_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (f : Space (ZMod 2) V ℓ) (L : Grassmannian (ZMod 2) t R.C) :
    restrictFunSpace R htℓ f L = f (R.liftSubspace htℓ L) := by
  rfl

private lemma restrictFunSpace_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (f₁ f₂ : Space (ZMod 2) V ℓ) :
    restrictFunSpace R htℓ (f₁ + f₂) = restrictFunSpace R htℓ f₁ + restrictFunSpace R htℓ f₂ := by
  ext L; rfl

private lemma restrictFunSpace_smul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (c : ℝ) (f : Space (ZMod 2) V ℓ) :
    restrictFunSpace R htℓ (c • f) = c • restrictFunSpace R htℓ f := by
  ext L; rfl

private lemma restrictFunSpace_sum {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (s : Finset ι) (f : ι → Space (ZMod 2) V ℓ) :
    restrictFunSpace R htℓ (∑ i ∈ s, f i) = ∑ i ∈ s, restrictFunSpace R htℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext L; rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, restrictFunSpace_add, ih]

private lemma restrictFunSpace_pointIndicator_mem_inclSubspace_one {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t)
    [Fintype R.C] (ht : 1 ≤ t) (htℓ : t ≤ ℓ) (x : V) :
    restrictFunSpace R htℓ (pointIndicator (F := ZMod 2) x ℓ) ∈
      inclSubspace (F := ZMod 2) (V := R.C) t 1 := by
  let e := R.A.prodEquivOfIsCompl R.B R.isCompl_AB
  obtain ⟨a, b, hab⟩ : ∃ a b, e.symm x = (a, b) := ⟨(e.symm x).1, (e.symm x).2, rfl⟩
  have hx_eq : x = (a : V) + (b : V) := by
    have h := (e.apply_symm_apply x).symm; rw [hab] at h; exact h
  have hmem_iff : ∀ L : Grassmannian (ZMod 2) t R.C,
      x ∈ (R.liftSubspace htℓ L).submodule ↔ (b : V) ∈ L.submodule.map R.C.subtype := fun L ↦ by
    rw [TRestriction.liftSubspace_submodule, hx_eq]
    refine ⟨fun h ↦ ?_, fun hb ↦ Submodule.add_mem _ (Submodule.mem_sup_left a.2)
      (Submodule.mem_sup_right hb)⟩
    have hb_in : (b : V) ∈ R.A ⊔ L.submodule.map R.C.subtype := by
      simpa using Submodule.sub_mem _ h (Submodule.mem_sup_left a.2)
    obtain ⟨a', ha', y, hy, hby⟩ := Submodule.mem_sup.mp hb_in
    obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hy
    have haB : a' ∈ R.B := by
      have : a' = (b : V) - R.C.subtype u := by rw [← hby]; abel
      rw [this]; exact Submodule.sub_mem _ b.2 (R.C_le_B u.2)
    rw [Submodule.disjoint_def.mp R.disjoint_AB _ ha' haB, zero_add] at hby; rwa [← hby]
  by_cases hb0 : (b : V) = 0
  · have h1 : restrictFunSpace R htℓ (pointIndicator (F := ZMod 2) x ℓ) =
        WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
      ext L; rw [restrictFunSpace_apply, pointIndicator_apply_of_mem
        ((hmem_iff L).mpr (hb0 ▸ (L.submodule.map R.C.subtype).zero_mem))]
    exact h1 ▸ const_mem_inclSubspace_one ht 1
  · by_cases hbC : (b : V) ∈ R.C
    · let bC : R.C := ⟨(b : V), hbC⟩
      have hbC0 : bC ≠ 0 := fun h ↦ hb0 (congrArg Subtype.val h)
      have hpt : restrictFunSpace R htℓ (pointIndicator (F := ZMod 2) x ℓ) =
          pointIndicator (F := ZMod 2) bC t := by
        ext L; rw [restrictFunSpace_apply]
        by_cases hbL : bC ∈ L.submodule
        · rw [pointIndicator_apply_of_mem
              ((hmem_iff L).mpr (Submodule.mem_map.mpr ⟨bC, hbL, rfl⟩)),
            pointIndicator_apply_of_mem hbL]
        · have hxL : x ∉ (R.liftSubspace htℓ L).submodule := fun hx ↦ hbL (by
            obtain ⟨u, huL, hu⟩ := Submodule.mem_map.mp ((hmem_iff L).mp hx)
            exact (Subtype.ext hu : u = bC) ▸ huL)
          rw [pointIndicator_apply_of_notMem hxL, pointIndicator_apply_of_notMem hbL]
      exact hpt ▸ pointIndicator_mem_inclSubspace_one hbC0 t
    · have h0 : restrictFunSpace R htℓ (pointIndicator (F := ZMod 2) x ℓ) = 0 := by
        ext L; rw [restrictFunSpace_apply, pointIndicator_apply_of_notMem]
        · rfl
        · intro hx; obtain ⟨u, _, hu⟩ := Submodule.mem_map.mp ((hmem_iff L).mp hx)
          exact hbC (hu ▸ u.2)
      exact h0 ▸ Submodule.zero_mem _

/-- Restricting a degree-$1$ function along a $t$-restriction produces a degree-$1$ function on
$\mathcal{G}_t(R.C)$ (Fact `fact:rest_deg_1`, `main.tex:302-304`). -/
theorem restrictFun_mem_inclSubspace_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ t : ℕ} (R : TRestriction V ℓ t) [Fintype R.C]
    (ht : 1 ≤ t) (htℓ : t ≤ ℓ) {g : Space (ZMod 2) V ℓ}
    (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) :
    restrictFunSpace R htℓ g ∈ inclSubspace (F := ZMod 2) (V := R.C) t 1 := by
  classical
  rw [mem_inclSubspace_one_iff] at hg; obtain ⟨w, hw⟩ := hg
  have hrep : ∀ L : Grassmannian (ZMod 2) 1 V, ∃ x : V, x ≠ 0 ∧ L.submodule = ZMod 2 ∙ x := by
    intro L
    obtain ⟨x, hxL, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (L.submodule_ne_bot_of_one_le le_rfl)
    exact ⟨x, hx0, (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
      (by rw [finrank_span_singleton hx0, L.finrank_submodule])).symm⟩
  choose rep _ hrep_eq using hrep
  have hg_sum : g = ∑ L : Grassmannian (ZMod 2) 1 V,
      w L • pointIndicator (F := ZMod 2) (rep L) ℓ := by
    ext A; rw [WithLp.ofLp_sum, Finset.sum_apply, hw A, Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    by_cases hLA : L.submodule ≤ A.submodule
    · have hxA : rep L ∈ A.submodule :=
        hLA (by rw [hrep_eq]; exact Submodule.mem_span_singleton_self _)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hLA h), pointIndicator_apply_of_mem hxA, mul_one]
    · have hxA : rep L ∉ A.submodule := fun h ↦ hLA (by
        rw [hrep_eq]; exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hLA), pointIndicator_apply_of_notMem hxA,
        mul_zero]
  rw [hg_sum, restrictFunSpace_sum]
  refine Submodule.sum_mem _ fun L _ ↦ ?_
  rw [restrictFunSpace_smul]
  exact Submodule.smul_mem _ _
    (restrictFunSpace_pointIndicator_mem_inclSubspace_one R ht htℓ (rep L))

end Restrictions

/-! ### 3. Symmetry averaging, random-restriction constants, and absolute proximity -/

section DimensionReduction

private def TRestriction.map {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ t : ℕ}
    (φ : V ≃ₗ[ZMod 2] V) (R : TRestriction V ℓ t) : TRestriction V ℓ t where
  A := R.A.map φ.toLinearMap
  B := R.B.map φ.toLinearMap
  C := R.C.map φ.toLinearMap
  disjoint_AB := by
    rw [disjoint_iff, ← Submodule.map_inf _ φ.injective, R.disjoint_AB.eq_bot, Submodule.map_bot]
  sup_AB := by rw [← Submodule.map_sup, R.sup_AB, Submodule.map_top, LinearEquiv.range]
  C_le_B := Submodule.map_mono R.C_le_B
  finrank_A := by
    rw [← LinearEquiv.finrank_eq (R.A.equivMapOfInjective φ.toLinearMap φ.injective), R.finrank_A]
  finrank_C := by
    rw [← LinearEquiv.finrank_eq (R.C.equivMapOfInjective φ.toLinearMap φ.injective), R.finrank_C]

private def TRestriction.mapEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ t : ℕ}
    (φ : V ≃ₗ[ZMod 2] V) : TRestriction V ℓ t ≃ TRestriction V ℓ t where
  toFun := TRestriction.map φ
  invFun := TRestriction.map φ.symm
  left_inv R := by ext x <;> simp [TRestriction.map]
  right_inv R := by ext x <;> simp [TRestriction.map]

private def TRestriction.mapC {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ t : ℕ}
    (φ : V ≃ₗ[ZMod 2] V) (R : TRestriction V ℓ t) :
    ↥R.C ≃ₗ[ZMod 2] ↥(TRestriction.mapEquiv φ R).C :=
  (R.C.equivMapOfInjective φ.toLinearMap φ.injective).trans (LinearEquiv.ofEq _ _ rfl)

private lemma TRestriction.liftSubspace_mapEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (φ : V ≃ₗ[ZMod 2] V) (R : TRestriction V ℓ t)
    (htℓ : t ≤ ℓ) (L : Grassmannian (ZMod 2) t R.C) :
    (TRestriction.mapEquiv φ R).liftSubspace htℓ
        (Grassmannian.mapEquiv (TRestriction.mapC φ R) L) =
      Grassmannian.mapEquiv φ (R.liftSubspace htℓ L) := by
  apply Grassmannian.ext
  simp only [TRestriction.liftSubspace_submodule, Grassmannian.mapEquiv_submodule,
    Submodule.map_sup]
  congr 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  rfl

private lemma exists_linearEquiv_map_grassmannian {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {ℓ : ℕ}
    (K₁ K₂ : Grassmannian (ZMod 2) ℓ V) :
    ∃ ψ : V ≃ₗ[ZMod 2] V, Grassmannian.mapEquiv ψ K₁ = K₂ := by
  obtain ⟨B₁, hB₁⟩ := Submodule.exists_isCompl K₁.submodule
  obtain ⟨B₂, hB₂⟩ := Submodule.exists_isCompl K₂.submodule
  have hdimK : Module.finrank (ZMod 2) K₁.submodule = Module.finrank (ZMod 2) K₂.submodule :=
    K₁.finrank_submodule.trans K₂.finrank_submodule.symm
  have hsum1 := Submodule.finrank_add_eq_of_isCompl hB₁
  have hsum2 := Submodule.finrank_add_eq_of_isCompl hB₂
  let eK := LinearEquiv.ofFinrankEq K₁.submodule K₂.submodule hdimK
  let eB : ↥B₁ ≃ₗ[ZMod 2] ↥B₂ := LinearEquiv.ofFinrankEq B₁ B₂ (by omega)
  let ψ : V ≃ₗ[ZMod 2] V :=
    (K₁.submodule.prodEquivOfIsCompl B₁ hB₁).symm.trans
      ((eK.prodCongr eB).trans (K₂.submodule.prodEquivOfIsCompl B₂ hB₂))
  refine ⟨ψ, Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have hsymm : (K₁.submodule.prodEquivOfIsCompl B₁ hB₁).symm x = (⟨x, hx⟩, 0) :=
      (LinearEquiv.symm_apply_eq _).mpr (by change x = (x : V) + 0; exact (add_zero x).symm)
    change (K₂.submodule.prodEquivOfIsCompl B₂ hB₂)
      ((eK.prodCongr eB) ((K₁.submodule.prodEquivOfIsCompl B₁ hB₁).symm x)) ∈ K₂.submodule
    rw [hsymm, LinearEquiv.prodCongr_apply, map_zero]
    change (eK ⟨x, hx⟩ : V) + (0 : V) ∈ K₂.submodule
    rw [add_zero]; exact (eK ⟨x, hx⟩).2
  · rw [Grassmannian.mapEquiv_submodule, ← LinearEquiv.finrank_eq
      (K₁.submodule.equivMapOfInjective ψ.toLinearMap ψ.injective),
      K₁.finrank_submodule, K₂.finrank_submodule]

private abbrev Edge (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] (k : ℕ) : Type _ :=
  {p : Grassmannian (ZMod 2) k W × Grassmannian (ZMod 2) k W //
    Module.finrank (ZMod 2) ↥(p.1.submodule ⊓ p.2.submodule) + 1 = k}

private def edgeMap {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {k : ℕ} (φ : V ≃ₗ[ZMod 2] W) (e : Edge V k) : Edge W k :=
  ⟨(Grassmannian.mapEquiv φ e.1.1, Grassmannian.mapEquiv φ e.1.2), by
    have hinf : (Grassmannian.mapEquiv φ e.1.1).submodule ⊓
        (Grassmannian.mapEquiv φ e.1.2).submodule =
        (e.1.1.submodule ⊓ e.1.2.submodule).map φ.toLinearMap := by
      rw [Grassmannian.mapEquiv_submodule, Grassmannian.mapEquiv_submodule,
        ← Submodule.map_inf _ φ.injective]
    rw [hinf, ← LinearEquiv.finrank_eq ((e.1.1.submodule ⊓ e.1.2.submodule).equivMapOfInjective
      φ.toLinearMap φ.injective)]
    exact e.2⟩

private def edgeMapEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {k : ℕ} (φ : V ≃ₗ[ZMod 2] W) :
    Edge V k ≃ Edge W k where
  toFun := edgeMap φ
  invFun := edgeMap φ.symm
  left_inv e := by ext <;> simp [edgeMap]
  right_inv e := by ext <;> simp [edgeMap]

private lemma edgeMapEquiv_trans {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {k : ℕ}
    (ψ φ : V ≃ₗ[ZMod 2] V) (e : Edge V k) :
    edgeMapEquiv (ψ.trans φ) e = edgeMapEquiv φ (edgeMapEquiv ψ e) := by
  ext <;> simp [edgeMapEquiv, edgeMap, Grassmannian.mapEquiv_trans]

private lemma exists_complement_line {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {I K : Submodule (ZMod 2) V} (hIK : I ≤ K)
    (hdim : Module.finrank (ZMod 2) I + 1 = Module.finrank (ZMod 2) K) :
    ∃ X : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) X = 1 ∧ X ≤ K ∧ Disjoint I X ∧ I ⊔ X = K := by
  have hlt : I < K := lt_of_le_of_ne hIK fun h ↦ by
    have := congrArg (fun S : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) S) h; omega
  obtain ⟨x, hxK, hxI⟩ := IsConcreteLE.exists_of_lt hlt
  have hx0 : x ≠ 0 := fun h0 ↦ hxI (h0 ▸ I.zero_mem)
  let X := ZMod 2 ∙ x
  have hX : Module.finrank (ZMod 2) X = 1 := finrank_span_singleton hx0
  have hXK : X ≤ K := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxK)
  have hd : Disjoint I X := by
    rw [Submodule.disjoint_def]; intro v hvI hvX
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvX
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · rw [one_smul] at hvI; exact absurd hvI hxI
  have hsup : I ⊔ X = K := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le hIK hXK) ?_
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq I X
    rw [hd.eq_bot, finrank_bot, add_zero, hX] at hmod; omega
  exact ⟨X, hX, hXK, hd, hsup⟩

private def fourWayEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (I X₁ K₁ X₂ S B : Submodule (ZMod 2) V)
    (hIK1 : I ≤ K₁) (hXK1 : X₁ ≤ K₁) (hdisj1 : Disjoint I X₁) (hsup1 : I ⊔ X₁ = K₁)
    (hKS : K₁ ≤ S) (hXS : X₂ ≤ S) (hdisj2 : Disjoint K₁ X₂) (hsup2 : K₁ ⊔ X₂ = S)
    (hSB : IsCompl S B) :
    (((↥I × ↥X₁) × ↥X₂) × ↥B) ≃ₗ[ZMod 2] V :=
  LinearEquiv.ofBijective
    ({ toFun := fun p ↦ (p.1.1.1 : V) + (p.1.1.2 : V) + (p.1.2 : V) + (p.2 : V)
       map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
       map_smul' := fun c p ↦ by simp only [smul_add]; rfl } :
      (((↥I × ↥X₁) × ↥X₂) × ↥B) →ₗ[ZMod 2] V)
    ⟨by
      intro p q hpq
      have hdiff : ((p.1.1.1 : V) - q.1.1.1) + ((p.1.1.2 : V) - q.1.1.2) +
          ((p.1.2 : V) - q.1.2) = (q.2 : V) - p.2 := by
        have h : ((p.1.1.1 : V) + p.1.1.2 + p.1.2) + p.2 =
            ((q.1.1.1 : V) + q.1.1.2 + q.1.2) + q.2 := hpq
        calc _ = ((p.1.1.1 : V) + p.1.1.2 + p.1.2) - (q.1.1.1 + q.1.1.2 + q.1.2) := by abel
          _ = (q.2 : V) - p.2 :=
              sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (q.2 : V)]; exact h)
      have hS1 : ((p.1.1.1 : V) - q.1.1.1) + ((p.1.1.2 : V) - q.1.1.2) ∈ K₁ :=
        Submodule.add_mem _ (hIK1 (Submodule.sub_mem _ p.1.1.1.2 q.1.1.1.2))
          (hXK1 (Submodule.sub_mem _ p.1.1.2.2 q.1.1.2.2))
      have hb0 : (q.2 : V) - p.2 = 0 := Submodule.disjoint_def.mp hSB.disjoint _
        (hdiff ▸ Submodule.add_mem _ (hKS hS1) (hXS (Submodule.sub_mem _ p.1.2.2 q.1.2.2)))
        (Submodule.sub_mem _ q.2.2 p.2.2)
      rw [hb0] at hdiff
      have hx2 : (p.1.2 : V) - q.1.2 = 0 := Submodule.disjoint_def.mp hdisj2 _
        (by rw [eq_neg_of_add_eq_zero_right hdiff]; exact Submodule.neg_mem _ hS1)
        (Submodule.sub_mem _ p.1.2.2 q.1.2.2)
      rw [hx2, add_zero] at hdiff
      have hx1 : (p.1.1.2 : V) - q.1.1.2 = 0 := Submodule.disjoint_def.mp hdisj1 _
        (by rw [eq_neg_of_add_eq_zero_right hdiff]
            exact Submodule.neg_mem _ (Submodule.sub_mem _ p.1.1.1.2 q.1.1.1.2))
        (Submodule.sub_mem _ p.1.1.2.2 q.1.1.2.2)
      rw [hx1, add_zero] at hdiff
      exact Prod.ext (Prod.ext (Prod.ext (Subtype.ext (sub_eq_zero.mp hdiff))
        (Subtype.ext (sub_eq_zero.mp hx1))) (Subtype.ext (sub_eq_zero.mp hx2)))
        (Subtype.ext (sub_eq_zero.mp hb0).symm),
    by
      intro v
      have hv_top : v ∈ S ⊔ B := by rw [codisjoint_iff.mp hSB.codisjoint]; trivial
      obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.mp hv_top
      rw [← hsup2] at hs; obtain ⟨k₁, hk₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hs
      rw [← hsup1] at hk₁; obtain ⟨i, hi, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hk₁
      exact ⟨(((⟨i, hi⟩, ⟨x₁, hx₁⟩), ⟨x₂, hx₂⟩), ⟨b, hb⟩), rfl⟩⟩

private lemma exists_linearEquiv_map_edge {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ : ℕ} (e₁ e₂ : Edge V ℓ) :
    ∃ ψ : V ≃ₗ[ZMod 2] V, edgeMapEquiv ψ e₁ = e₂ := by
  let I₁ := e₁.1.1.submodule ⊓ e₁.1.2.submodule
  let I₂ := e₂.1.1.submodule ⊓ e₂.1.2.submodule
  obtain ⟨X₁, hX1, hX1K, hd1, hs1⟩ :=
    exists_complement_line inf_le_left (by rw [e₁.1.1.finrank_submodule]; exact e₁.2)
  obtain ⟨X₂, hX2, hX2K, hd2, hs2⟩ :=
    exists_complement_line inf_le_right (by rw [e₁.1.2.finrank_submodule]; exact e₁.2)
  obtain ⟨X₁', hX1', hX1K', hd1', hs1'⟩ :=
    exists_complement_line inf_le_left (by rw [e₂.1.1.finrank_submodule]; exact e₂.2)
  obtain ⟨X₂', hX2', hX2K', hd2', hs2'⟩ :=
    exists_complement_line inf_le_right (by rw [e₂.1.2.finrank_submodule]; exact e₂.2)
  have hK1X2d : Disjoint e₁.1.1.submodule X₂ := by
    rw [Submodule.disjoint_def]
    exact fun v hv1 hv2 ↦
      Submodule.disjoint_def.mp hd2 v (Submodule.mem_inf.mpr ⟨hv1, hX2K hv2⟩) hv2
  have hK1X2d' : Disjoint e₂.1.1.submodule X₂' := by
    rw [Submodule.disjoint_def]
    exact fun v hv1 hv2 ↦
      Submodule.disjoint_def.mp hd2' v (Submodule.mem_inf.mpr ⟨hv1, hX2K' hv2⟩) hv2
  have hS1_dim : Module.finrank (ZMod 2) ↥(e₁.1.1.submodule ⊔ X₂) = ℓ + 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq e₁.1.1.submodule X₂
    rw [hK1X2d.eq_bot, finrank_bot, add_zero, e₁.1.1.finrank_submodule, hX2] at hmod; exact hmod
  have hS2_dim : Module.finrank (ZMod 2) ↥(e₂.1.1.submodule ⊔ X₂') = ℓ + 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq e₂.1.1.submodule X₂'
    rw [hK1X2d'.eq_bot, finrank_bot, add_zero, e₂.1.1.finrank_submodule, hX2'] at hmod; exact hmod
  obtain ⟨B₁, hSB1⟩ := Submodule.exists_isCompl (e₁.1.1.submodule ⊔ X₂)
  obtain ⟨B₂, hSB2⟩ := Submodule.exists_isCompl (e₂.1.1.submodule ⊔ X₂')
  have hdimI : Module.finrank (ZMod 2) I₁ = Module.finrank (ZMod 2) I₂ := by
    have h1 : Module.finrank (ZMod 2) I₁ + 1 = ℓ := e₁.2
    have h2 : Module.finrank (ZMod 2) I₂ + 1 = ℓ := e₂.2; omega
  have hsum1 := Submodule.finrank_add_eq_of_isCompl hSB1
  have hsum2 := Submodule.finrank_add_eq_of_isCompl hSB2
  rw [hS1_dim] at hsum1; rw [hS2_dim] at hsum2
  let eI := LinearEquiv.ofFinrankEq I₁ I₂ hdimI
  let eX1 := LinearEquiv.ofFinrankEq X₁ X₁' (hX1.trans hX1'.symm)
  let eX2 := LinearEquiv.ofFinrankEq X₂ X₂' (hX2.trans hX2'.symm)
  let eB : ↥B₁ ≃ₗ[ZMod 2] ↥B₂ := LinearEquiv.ofFinrankEq B₁ B₂ (by omega)
  let fw1 := fourWayEquiv I₁ X₁ e₁.1.1.submodule X₂ (e₁.1.1.submodule ⊔ X₂) B₁
    inf_le_left hX1K hd1 hs1 le_sup_left le_sup_right hK1X2d rfl hSB1
  let fw2 := fourWayEquiv I₂ X₁' e₂.1.1.submodule X₂' (e₂.1.1.submodule ⊔ X₂') B₂
    inf_le_left hX1K' hd1' hs1' le_sup_left le_sup_right hK1X2d' rfl hSB2
  let ψ : V ≃ₗ[ZMod 2] V :=
    fw1.symm.trans ((((eI.prodCongr eX1).prodCongr eX2).prodCongr eB).trans fw2)
  refine ⟨ψ, ?_⟩
  have hmap_sub : ∀ (K K' X X' : Submodule (ZMod 2) V) (hIK : I₁ ≤ K) (hXK : X ≤ K)
      (hIK' : I₂ ≤ K') (hXK' : X' ≤ K') (eX : ↥X ≃ₗ[ZMod 2] ↥X')
      (hsupp : I₁ ⊔ X = K) (hdimK : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) K')
      (hfw : ∀ (i : I₁) (x : X), ψ ((i : V) + x) = (eI i : V) + eX x),
      K.map ψ.toLinearMap = K' := by
    intro K K' X X' _ _ hIK' hXK' eX hsupp hdimK hfw
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
      rw [← hsupp] at hv; obtain ⟨i, hi, x, hx, rfl⟩ := Submodule.mem_sup.mp hv
      change ψ ((⟨i, hi⟩ : I₁) + (⟨x, hx⟩ : X)) ∈ K'
      rw [hfw ⟨i, hi⟩ ⟨x, hx⟩]
      exact Submodule.add_mem _ (hIK' (eI ⟨i, hi⟩).2) (hXK' (eX ⟨x, hx⟩).2)
    · rw [← LinearEquiv.finrank_eq (K.equivMapOfInjective ψ.toLinearMap ψ.injective), hdimK]
  ext x <;> simp only [edgeMapEquiv, edgeMap, Equiv.coe_fn_mk, Grassmannian.mapEquiv_submodule]
  · rw [hmap_sub e₁.1.1.submodule e₂.1.1.submodule X₁ X₁' inf_le_left hX1K inf_le_left hX1K'
      eX1 hs1 (e₁.1.1.finrank_submodule.trans e₂.1.1.finrank_submodule.symm)
      (fun i x ↦ by
        have hs : fw1.symm ((i : V) + x) = (((i, x), 0), 0) :=
          (LinearEquiv.symm_apply_eq _).mpr (by
            change (i : V) + x = (i : V) + x + (0 : V) + (0 : V); abel)
        change fw2 ((((eI.prodCongr eX1).prodCongr eX2).prodCongr eB)
          (fw1.symm ((i : V) + x))) = _
        rw [hs, LinearEquiv.prodCongr_apply, LinearEquiv.prodCongr_apply,
          LinearEquiv.prodCongr_apply, map_zero, map_zero]
        change (eI i : V) + eX1 x + (0 : V) + (0 : V) = (eI i : V) + eX1 x; abel)]
  · rw [hmap_sub e₁.1.2.submodule e₂.1.2.submodule X₂ X₂' inf_le_right hX2K inf_le_right hX2K'
      eX2 hs2 (e₁.1.2.finrank_submodule.trans e₂.1.2.finrank_submodule.symm)
      (fun i x ↦ by
        have hs : fw1.symm ((i : V) + x) = (((i, 0), x), 0) :=
          (LinearEquiv.symm_apply_eq _).mpr (by
            change (i : V) + x = (i : V) + (0 : V) + x + (0 : V); abel)
        change fw2 ((((eI.prodCongr eX1).prodCongr eX2).prodCongr eB)
          (fw1.symm ((i : V) + x))) = _
        rw [hs, LinearEquiv.prodCongr_apply, LinearEquiv.prodCongr_apply,
          LinearEquiv.prodCongr_apply, map_zero, map_zero]
        change (eI i : V) + (0 : V) + eX2 x + (0 : V) = (eI i : V) + eX2 x; abel)]

private lemma exists_edge_nonempty {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {k : ℕ} (hk : 1 ≤ k)
    (hk1 : k + 1 ≤ Module.finrank (ZMod 2) W) : Nonempty (Edge W k) := by
  obtain ⟨U, _, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule (ZMod 2) W)
    (h := k + 1) (by simpa [finrank_top] using hk1)
  obtain ⟨K₁s, hK1U, hK1⟩ := Submodule.exists_le_and_finrank_eq U (h := k) (by omega)
  obtain ⟨I, hIK1, hI⟩ := Submodule.exists_le_and_finrank_eq K₁s (h := k - 1) (by omega)
  obtain ⟨X₂, hX2, _, hdK1, _⟩ := exists_complement_line hK1U (by rw [hK1, hU])
  have hdisj : Disjoint I X₂ := hdK1.mono_left hIK1
  have hK2_dim : Module.finrank (ZMod 2) ↥(I ⊔ X₂) = k := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq I X₂
    rw [hdisj.eq_bot, finrank_bot, add_zero, hI, hX2] at hmod; omega
  have hinf : K₁s ⊓ (I ⊔ X₂) = I := by
    rw [inf_comm, sup_inf_assoc_of_le X₂ hIK1, hdK1.symm.eq_bot, sup_bot_eq]
  exact ⟨⟨(⟨K₁s, inferInstance, hK1⟩, ⟨I ⊔ X₂, inferInstance, hK2_dim⟩),
    by change Module.finrank (ZMod 2) ↥(K₁s ⊓ (I ⊔ X₂)) + 1 = k; rw [hinf]; omega⟩⟩

private def edgeSigmaEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (k : ℕ) :
    Edge W k ≃ Σ K₁ : Grassmannian (ZMod 2) k W,
      {K₂ : Grassmannian (ZMod 2) k W //
        Module.finrank (ZMod 2) ↥(K₁.submodule ⊓ K₂.submodule) + 1 = k} where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

private lemma card_edge_eq {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] (k : ℕ) :
    Fintype.card (Edge W k) =
      Fintype.card (Grassmannian (ZMod 2) k W) *
        grassmannGraphDegree 2 (Module.finrank (ZMod 2) W) k := by
  classical
  rw [Fintype.card_congr (edgeSigmaEquiv k), Fintype.card_sigma]
  have hfiber : ∀ K₁ : Grassmannian (ZMod 2) k W,
      Fintype.card {K₂ : Grassmannian (ZMod 2) k W //
        Module.finrank (ZMod 2) ↥(K₁.submodule ⊓ K₂.submodule) + 1 = k} =
        grassmannGraphDegree 2 (Module.finrank (ZMod 2) W) k := fun K₁ ↦ by
    have h := card_filter_adj_eq_grassmannGraphDegree (F := ZMod 2) K₁
    rw [ZMod.card 2] at h; rw [Fintype.card_subtype, h]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma sum_edge_swap {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    {k : ℕ} (F : Grassmannian (ZMod 2) k W → Grassmannian (ZMod 2) k W → ℝ) :
    ∑ e : Edge W k, F e.1.2 e.1.1 = ∑ e : Edge W k, F e.1.1 e.1.2 := by
  classical
  let sw : Edge W k ≃ Edge W k :=
    { toFun := fun p ↦ ⟨(p.1.2, p.1.1), by rw [inf_comm]; exact p.2⟩
      invFun := fun p ↦ ⟨(p.1.2, p.1.1), by rw [inf_comm]; exact p.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  exact Fintype.sum_equiv sw _ _ fun _ ↦ rfl

private def edgeLift {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ)
    (e : Edge R.C t) : Edge V ℓ :=
  ⟨(R.liftSubspace htℓ e.1.1, R.liftSubspace htℓ e.1.2), by
    have hinf_eq : (R.liftSubspace htℓ e.1.1).submodule ⊓
        (R.liftSubspace htℓ e.1.2).submodule =
        R.A ⊔ (e.1.1.submodule ⊓ e.1.2.submodule).map R.C.subtype := by
      simp only [TRestriction.liftSubspace_submodule]
      refine le_antisymm ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
        obtain ⟨a₁, ha₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hx1
        obtain ⟨a₂, ha₂, y₂, hy₂, h₂⟩ := Submodule.mem_sup.mp hx2
        obtain ⟨u₁, hu₁, rfl⟩ := Submodule.mem_map.mp hy₁
        obtain ⟨u₂, hu₂, hy₂_eq⟩ := Submodule.mem_map.mp hy₂
        rw [← hy₂_eq] at h₂
        have hdiff : a₁ - a₂ = (u₂ : V) - u₁ := by
          change a₂ + (u₂ : V) = a₁ + (u₁ : V) at h₂
          calc a₁ - a₂ = (a₁ + (u₁ : V)) - (a₂ + (u₁ : V)) := by abel
            _ = (a₂ + (u₂ : V)) - (a₂ + (u₁ : V)) := by rw [← h₂]
            _ = (u₂ : V) - u₁ := by abel
        have ha0 := Submodule.disjoint_def.mp R.disjoint_AB _ (Submodule.sub_mem _ ha₁ ha₂)
          (hdiff ▸ Submodule.sub_mem _ (R.C_le_B u₂.2) (R.C_le_B u₁.2))
        have hu_eq : u₁ = u₂ := Subtype.ext (sub_eq_zero.mp (hdiff ▸ ha0)).symm
        exact Submodule.mem_sup.mpr ⟨a₁, ha₁, (u₁ : V),
          Submodule.mem_map.mpr ⟨u₁, Submodule.mem_inf.mpr ⟨hu₁, hu_eq ▸ hu₂⟩, rfl⟩, rfl⟩
      · exact le_inf (sup_le le_sup_left (le_sup_of_le_right (Submodule.map_mono inf_le_left)))
          (sup_le le_sup_left (le_sup_of_le_right (Submodule.map_mono inf_le_right)))
    have hdisj : R.A ⊓ (e.1.1.submodule ⊓ e.1.2.submodule).map R.C.subtype = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      obtain ⟨hxA, hxM⟩ := Submodule.mem_inf.mp hx
      obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hxM
      exact Submodule.disjoint_def.mp R.disjoint_AB _ hxA (R.C_le_B u.2)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq R.A
      ((e.1.1.submodule ⊓ e.1.2.submodule).map R.C.subtype)
    have hmap : Module.finrank (ZMod 2) ↥((e.1.1.submodule ⊓ e.1.2.submodule).map R.C.subtype) =
        Module.finrank (ZMod 2) ↥(e.1.1.submodule ⊓ e.1.2.submodule) :=
      (LinearEquiv.finrank_eq ((e.1.1.submodule ⊓ e.1.2.submodule).equivMapOfInjective
        R.C.subtype R.C.injective_subtype)).symm
    dsimp only; rw [hdisj, finrank_bot, add_zero, R.finrank_A, hmap, ← hinf_eq] at hmod
    have he := e.2; omega⟩

private lemma edgeLift_mapEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {ℓ t : ℕ} (φ : V ≃ₗ[ZMod 2] V) (R : TRestriction V ℓ t)
    (htℓ : t ≤ ℓ) (e : Edge R.C t) :
    edgeLift (TRestriction.mapEquiv φ R) htℓ (edgeMapEquiv (TRestriction.mapC φ R) e) =
      edgeMapEquiv φ (edgeLift R htℓ e) :=
  Subtype.ext (Prod.ext (TRestriction.liftSubspace_mapEquiv φ R htℓ _)
    (TRestriction.liftSubspace_mapEquiv φ R htℓ _))

private lemma average_lift_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ t : ℕ} (hℓt : ℓ - t ≤ Module.finrank (ZMod 2) V)
    (h2t : 2 * t ≤ Module.finrank (ZMod 2) V - (ℓ - t))
    {α : Type*} [Fintype α] [Nonempty α]
    (act : (V ≃ₗ[ZMod 2] V) → α ≃ α)
    (hact_trans : ∀ ψ φ a, act (ψ.trans φ) a = act φ (act ψ a))
    (htrans : ∀ a₁ a₂ : α, ∃ ψ : V ≃ₗ[ZMod 2] V, act ψ a₁ = a₂)
    {β : TRestriction V ℓ t → Type*} [∀ R, Fintype (β R)]
    {m : ℕ} (hm_pos : 0 < m) (hcard : ∀ R : TRestriction V ℓ t, Fintype.card (β R) = m)
    (actβ : ∀ (φ : V ≃ₗ[ZMod 2] V) (R : TRestriction V ℓ t), β R ≃ β (TRestriction.mapEquiv φ R))
    (lift : ∀ R : TRestriction V ℓ t, β R → α)
    (hlift : ∀ (φ : V ≃ₗ[ZMod 2] V) (R : TRestriction V ℓ t) (x : β R),
      lift (TRestriction.mapEquiv φ R) (actβ φ R x) = act φ (lift R x))
    (u : α → ℝ) :
    (Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ *
        ∑ R : TRestriction V ℓ t, (m : ℝ)⁻¹ * ∑ x : β R, u (lift R x) =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, u a := by
  classical
  let _ : Finite (V ≃ₗ[ZMod 2] V) :=
    Finite.of_injective (fun φ : V ≃ₗ[ZMod 2] V ↦ (φ : V → V)) DFunLike.coe_injective
  let _ : Fintype (V ≃ₗ[ZMod 2] V) := Fintype.ofFinite _
  have hG_pos : (0 : ℝ) < Fintype.card (V ≃ₗ[ZMod 2] V) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨LinearEquiv.refl (ZMod 2) V⟩)
  have hTR_pos : (0 : ℝ) < Fintype.card (TRestriction V ℓ t) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ (exists_tRestriction hℓt h2t))
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hα_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have htot_sum : ∀ a₀ : α, (Fintype.card α : ℝ) * ∑ φ : V ≃ₗ[ZMod 2] V, u (act φ a₀) =
      (Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) * ∑ a : α, u a := fun a₀ ↦ by
    have hconst : ∀ a : α, ∑ φ : V ≃ₗ[ZMod 2] V, u (act φ a) =
        ∑ φ : V ≃ₗ[ZMod 2] V, u (act φ a₀) := fun a ↦ by
      obtain ⟨ψ, hψ⟩ := htrans a a₀
      let eψ : (V ≃ₗ[ZMod 2] V) ≃ (V ≃ₗ[ZMod 2] V) :=
        { toFun := fun φ ↦ ψ.trans φ, invFun := fun φ ↦ ψ.symm.trans φ
          left_inv := fun φ ↦ by ext x; simp, right_inv := fun φ ↦ by ext x; simp }
      exact (Fintype.sum_equiv eψ (fun φ ↦ u (act φ a₀)) (fun φ ↦ u (act φ a)) fun φ ↦ by
        dsimp [eψ]; rw [hact_trans, hψ]).symm
    calc (Fintype.card α : ℝ) * ∑ φ, u (act φ a₀)
        = ∑ _a : α, ∑ φ : V ≃ₗ[ZMod 2] V, u (act φ a₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ a : α, ∑ φ : V ≃ₗ[ZMod 2] V, u (act φ a) :=
          Finset.sum_congr rfl fun a _ ↦ (hconst a).symm
      _ = ∑ φ : V ≃ₗ[ZMod 2] V, ∑ a : α, u (act φ a) := Finset.sum_comm
      _ = ∑ _φ : V ≃ₗ[ZMod 2] V, ∑ a : α, u a :=
          Finset.sum_congr rfl fun φ _ ↦ Fintype.sum_equiv (act φ) _ _ fun _ ↦ rfl
      _ = (Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) * ∑ a : α, u a := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have horbit : ∀ a₀ : α, ∑ φ : V ≃ₗ[ZMod 2] V, u (act φ a₀) =
      (Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) * (Fintype.card α : ℝ)⁻¹ * ∑ a : α, u a :=
    fun a₀ ↦ by have := htot_sum a₀; field_simp [hα_pos.ne']; linarith
  have hstep : ∀ φ : V ≃ₗ[ZMod 2] V, ∑ R : TRestriction V ℓ t, ∑ x : β R, u (lift R x) =
      ∑ R : TRestriction V ℓ t, ∑ x : β R, u (act φ (lift R x)) := fun φ ↦ by
    calc ∑ R : TRestriction V ℓ t, ∑ x : β R, u (lift R x)
        = ∑ R : TRestriction V ℓ t, ∑ x : β (TRestriction.mapEquiv φ R),
            u (lift (TRestriction.mapEquiv φ R) x) :=
          (Fintype.sum_equiv (TRestriction.mapEquiv φ) _ _ fun _ ↦ rfl).symm
      _ = ∑ R : TRestriction V ℓ t, ∑ x : β R,
            u (lift (TRestriction.mapEquiv φ R) (actβ φ R x)) :=
          Finset.sum_congr rfl fun R _ ↦ (Fintype.sum_equiv (actβ φ R) _ _ fun _ ↦ rfl).symm
      _ = ∑ R : TRestriction V ℓ t, ∑ x : β R, u (act φ (lift R x)) :=
          Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [hlift]
  have hmain : (Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) *
      ∑ R : TRestriction V ℓ t, ∑ x : β R, u (lift R x) =
      (Fintype.card (TRestriction V ℓ t) : ℝ) * (m : ℝ) *
        (Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) * (Fintype.card α : ℝ)⁻¹ * ∑ a : α, u a := by
    calc (Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) * ∑ R : TRestriction V ℓ t, ∑ x : β R, u (lift R x)
        = ∑ _φ : V ≃ₗ[ZMod 2] V, ∑ R : TRestriction V ℓ t, ∑ x : β R, u (lift R x) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ φ : V ≃ₗ[ZMod 2] V, ∑ R : TRestriction V ℓ t, ∑ x : β R, u (act φ (lift R x)) :=
          Finset.sum_congr rfl fun φ _ ↦ hstep φ
      _ = ∑ R : TRestriction V ℓ t, ∑ x : β R, ∑ φ : V ≃ₗ[ZMod 2] V, u (act φ (lift R x)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (Fintype.card (TRestriction V ℓ t) : ℝ) * (m : ℝ) *
            (Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) * (Fintype.card α : ℝ)⁻¹ * ∑ a : α, u a := by
          simp only [horbit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  rw [← Finset.mul_sum]
  have hmul : (Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) *
      ((Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ *
        ((m : ℝ)⁻¹ * ∑ R : TRestriction V ℓ t, ∑ x : β R, u (lift R x))) =
      (Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, u a) := by
    calc _ = (Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ * (m : ℝ)⁻¹ *
          ((Fintype.card (V ≃ₗ[ZMod 2] V) : ℝ) *
            ∑ R : TRestriction V ℓ t, ∑ x : β R, u (lift R x)) := by ring
      _ = _ := by rw [hmain]; field_simp [hTR_pos.ne', hm_r.ne', hα_pos.ne']
  exact mul_left_cancel₀ hG_pos.ne' hmul

/-- Constant-closeness deficit
$\Delta_{A, B, C}(f) = \min(\mathbb{E}[f_{A,B,C}], 1 - \mathbb{E}[f_{A,B,C}])$
on a $t$-restriction (`main.tex:309`). -/
def restDelta {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ t : ℕ}
    (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ) (f : Grassmannian (ZMod 2) ℓ V → ℝ) : ℝ :=
  let _ : Fintype R.C := Fintype.ofFinite R.C
  min (expect (restrictFun R htℓ f)) (1 - expect (restrictFun R htℓ f))

/-- Definitional unfolding of `restDelta`. -/
theorem restDelta_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ t : ℕ}
    (R : TRestriction V ℓ t) (htℓ : t ≤ ℓ) (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    restDelta R htℓ f =
      let _ : Fintype R.C := Fintype.ofFinite R.C
      min (expect (restrictFun R htℓ f)) (1 - expect (restrictFun R htℓ f)) := by
  rfl

private lemma restDelta_eq_min {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ t : ℕ} (R : TRestriction V ℓ t) [inst : Fintype R.C] (htℓ : t ≤ ℓ)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    restDelta R htℓ f =
      min (expect (restrictFun R htℓ f)) (1 - expect (restrictFun R htℓ f)) := by
  rw [restDelta_def]; dsimp only
  have hexp : @expect R.C _ _ (Fintype.ofFinite R.C) _ (restrictFun R htℓ f) =
      @expect R.C _ _ inst _ (restrictFun R htℓ f) := by congr 1; exact Subsingleton.elim _ _
  rw [hexp]

/-- Average constant-closeness deficit over random $t$-restrictions is bounded by
$C(2t, t)\varepsilon + 2^{1 - t}$ (Lemma `lem:rests_are_constants`, `main.tex:310-317`). -/
theorem expect_rests_delta_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ t : ℕ} (ht : 2 ≤ t) (htℓ : t ≤ ℓ) (htnℓ : t ≤ Module.finrank (ZMod 2) V - ℓ)
    {f g : Space (ZMod 2) V ℓ} {ε : ℝ}
    (hf : ∀ L, f L = 0 ∨ f L = 1) (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1)
    (hε : l1Norm ⇑(f - g) ≤ ε) :
    (Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ *
        ∑ R : TRestriction V ℓ t, restDelta R htℓ ⇑f ≤
      (weakStabilityConst (2 * t) t : ℝ) * ε + (2 : ℝ) ^ (1 - (t : ℤ)) := by
  classical
  have hℓt : ℓ - t ≤ Module.finrank (ZMod 2) V := by omega
  have h2t : 2 * t ≤ Module.finrank (ZMod 2) V - (ℓ - t) := by omega
  have : Nonempty (Grassmannian (ZMod 2) ℓ V) := by
    obtain ⟨U, _, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule (ZMod 2) V)
      (h := ℓ) (by simpa [finrank_top] using (by omega : ℓ ≤ Module.finrank (ZMod 2) V))
    exact ⟨⟨U, inferInstance, hU⟩⟩
  let _ : ∀ R : TRestriction V ℓ t, Fintype R.C := fun R ↦ Fintype.ofFinite R.C
  have hcard : ∀ R : TRestriction V ℓ t,
      Fintype.card (Grassmannian (ZMod 2) t R.C) = qBinom 2 (2 * t) t := fun R ↦ by
    rw [card_grassmannian, R.finrank_C, ZMod.card 2]
  have hm_pos : 0 < qBinom 2 (2 * t) t := Nat.qBinom_pos 2 (by omega)
  have hl1_sub : ∀ R : TRestriction V ℓ t,
      l1Norm ⇑(restrictFunSpace R htℓ f - restrictFunSpace R htℓ g) =
        ((qBinom 2 (2 * t) t : ℕ) : ℝ)⁻¹ *
          ∑ L : Grassmannian (ZMod 2) t R.C, |(f - g) (R.liftSubspace htℓ L)| := fun R ↦ by
    rw [l1Norm_def, expect_def, hcard R]; rfl
  have havg_l1 : (Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ *
      ∑ R : TRestriction V ℓ t, l1Norm ⇑(restrictFunSpace R htℓ f - restrictFunSpace R htℓ g) =
      l1Norm ⇑(f - g) := by
    simp_rw [hl1_sub]; rw [l1Norm_def, expect_def]
    exact average_lift_eq hℓt h2t (Grassmannian.mapEquiv (k := ℓ))
      (fun ψ φ K ↦ by rw [Grassmannian.mapEquiv_trans]; rfl)
      exists_linearEquiv_map_grassmannian hm_pos hcard
      (fun φ R ↦ Grassmannian.mapEquiv (TRestriction.mapC φ R))
      (fun R L ↦ R.liftSubspace htℓ L)
      (fun φ R L ↦ TRestriction.liftSubspace_mapEquiv φ R htℓ L) (fun K ↦ |(f - g) K|)
  have hpt : ∀ R : TRestriction V ℓ t,
      restDelta R htℓ ⇑f ≤ (weakStabilityConst (2 * t) t : ℝ) *
        l1Norm ⇑(restrictFunSpace R htℓ f - restrictFunSpace R htℓ g) +
        (2 : ℝ) ^ (1 - (t : ℤ)) := fun R ↦ by
    have hclose := expect_le_or_ge_of_near_deg_one (V := R.C) (n := 2 * t) (ℓ := t)
      ht (by omega) R.finrank_C (f := restrictFunSpace R htℓ f)
      (fun L ↦ by simpa using hf (R.liftSubspace htℓ L))
      (restrictFun_mem_inclSubspace_one R (by omega) htℓ hg) (le_refl _)
    have hpow : (2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-((2 * t - t : ℕ) : ℤ)) =
        (2 : ℝ) ^ (1 - (t : ℤ)) := by
      rw [show 2 * t - t = t by omega, ← two_mul, show (1 - (t : ℤ)) = 1 + -(t : ℤ) by ring,
        zpow_add₀ (by norm_num), zpow_one]
    have hexp_eq : expect ⇑(restrictFunSpace R htℓ f) = expect (restrictFun R htℓ ⇑f) := rfl
    rw [hexp_eq] at hclose; rw [restDelta_eq_min, min_le_iff]
    rcases hclose with hle | hge
    · left; linarith
    · right; linarith
  calc (Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ * ∑ R : TRestriction V ℓ t, restDelta R htℓ ⇑f
      ≤ (Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ * ∑ R : TRestriction V ℓ t,
          ((weakStabilityConst (2 * t) t : ℝ) *
            l1Norm ⇑(restrictFunSpace R htℓ f - restrictFunSpace R htℓ g) +
            (2 : ℝ) ^ (1 - (t : ℤ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun R _ ↦ hpt R)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (weakStabilityConst (2 * t) t : ℝ) * l1Norm ⇑(f - g) + (2 : ℝ) ^ (1 - (t : ℤ)) := by
        have hTR_pos : (0 : ℝ) < Fintype.card (TRestriction V ℓ t) :=
          Nat.cast_pos.mpr (@Fintype.card_pos _ _ (exists_tRestriction hℓt h2t))
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm, havg_l1,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hTR_pos.ne', one_mul]
    _ ≤ (weakStabilityConst (2 * t) t : ℝ) * ε + (2 : ℝ) ^ (1 - (t : ℤ)) := by gcongr

/-- Variance bound via random $t$-restrictions and the Grassmann Poincaré inequality
(Lemma `lem:almost_constant`, `main.tex:326-331`). -/
theorem variance_le_of_l1_dist_deg_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ t : ℕ} (ht : 2 ≤ t) (htℓ : t ≤ ℓ)
    (htnℓ : t ≤ Module.finrank (ZMod 2) V - ℓ) {f g : Space (ZMod 2) V ℓ} {ε : ℝ}
    (hf : ∀ L, f L = 0 ∨ f L = 1) (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1)
    (hε : l1Norm ⇑(f - g) ≤ ε) :
    variance ⇑f ≤ 2 * (weakStabilityConst (2 * t) t : ℝ) * ε + (2 : ℝ) ^ (2 - (t : ℤ)) := by
  classical
  have hℓn : ℓ ≤ Module.finrank (ZMod 2) V := by omega
  have hℓt : ℓ - t ≤ Module.finrank (ZMod 2) V := by omega
  have h2t : 2 * t ≤ Module.finrank (ZMod 2) V - (ℓ - t) := by omega
  have hnon_edge : Nonempty (Edge V ℓ) := exists_edge_nonempty (by omega) (by omega)
  let _ : ∀ R : TRestriction V ℓ t, Fintype R.C := fun R ↦ Fintype.ofFinite R.C
  have hdegC_pos : 0 < grassmannGraphDegree 2 (2 * t) t := by
    obtain ⟨R⟩ := exists_tRestriction hℓt h2t
    have hpos := @Fintype.card_pos _ _ (exists_edge_nonempty (W := R.C) (k := t) (by omega)
      (by rw [R.finrank_C]; omega))
    rw [card_edge_eq, card_grassmannian, R.finrank_C, ZMod.card 2] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  let mC : ℕ := qBinom 2 (2 * t) t * grassmannGraphDegree 2 (2 * t) t
  have hm_pos : 0 < mC := Nat.mul_pos (Nat.qBinom_pos 2 (by omega)) hdegC_pos
  have hcard_edge : ∀ R : TRestriction V ℓ t, Fintype.card (Edge R.C t) = mC := fun R ↦ by
    rw [card_edge_eq, card_grassmannian, R.finrank_C, ZMod.card 2]
  let disc : Grassmannian (ZMod 2) ℓ V × Grassmannian (ZMod 2) ℓ V → ℝ :=
    fun p ↦ if f p.1 ≠ f p.2 then 1 else 0
  have havg_edge : (Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ *
      ∑ R : TRestriction V ℓ t, (mC : ℝ)⁻¹ * ∑ e : Edge R.C t, disc (edgeLift R htℓ e).1 =
      (Fintype.card (Edge V ℓ) : ℝ)⁻¹ * ∑ e : Edge V ℓ, disc e.1 :=
    average_lift_eq hℓt h2t edgeMapEquiv edgeMapEquiv_trans exists_linearEquiv_map_edge
      hm_pos hcard_edge (fun φ R ↦ edgeMapEquiv (TRestriction.mapC φ R))
      (fun R e ↦ edgeLift R htℓ e) (fun φ R e ↦ edgeLift_mapEquiv φ R htℓ e)
      (fun e ↦ disc e.1)
  have hrest_ub : ∀ R : TRestriction V ℓ t,
      (mC : ℝ)⁻¹ * ∑ e : Edge R.C t, disc (edgeLift R htℓ e).1 ≤ 2 * restDelta R htℓ ⇑f := by
    intro R; let fR := restrictFun R htℓ ⇑f
    have hmarg : ∀ u : Grassmannian (ZMod 2) t R.C → ℝ,
        (mC : ℝ)⁻¹ * ∑ e : Edge R.C t, u e.1.1 = expect u := fun u ↦ by
      have hsum_eq : ∑ e : Edge R.C t, u e.1.1 =
          (grassmannGraphDegree 2 (2 * t) t : ℝ) * ∑ L₁ : Grassmannian (ZMod 2) t R.C, u L₁ := by
        rw [Fintype.sum_equiv (edgeSigmaEquiv t) (fun e ↦ u e.1.1) (fun p ↦ u p.1) fun _ ↦ rfl,
          Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L₁ _ ↦ ?_
        have hc := card_filter_adj_eq_grassmannGraphDegree (F := ZMod 2) L₁
        rw [ZMod.card 2, R.finrank_C] at hc
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype, hc]
      rw [hsum_eq, expect_def, card_grassmannian, R.finrank_C, ZMod.card 2]
      have hd_ne : (grassmannGraphDegree 2 (2 * t) t : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdegC_pos).ne'
      have hq_ne : ((qBinom 2 (2 * t) t : ℕ) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.qBinom_pos 2 (by omega))).ne'
      dsimp [mC]; rw [Nat.cast_mul]; field_simp [hd_ne, hq_ne]
    have hdisc_two : ∀ (gR : Grassmannian (ZMod 2) t R.C → ℝ),
        (∀ e : Edge R.C t, disc (edgeLift R htℓ e).1 ≤ gR e.1.1 + gR e.1.2) →
        (mC : ℝ)⁻¹ * ∑ e : Edge R.C t, disc (edgeLift R htℓ e).1 ≤ 2 * expect gR := by
      intro gR hbound
      calc _ ≤ (mC : ℝ)⁻¹ * ∑ e : Edge R.C t, (gR e.1.1 + gR e.1.2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ hbound e)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = 2 * ((mC : ℝ)⁻¹ * ∑ e : Edge R.C t, gR e.1.1) := by
            rw [Finset.sum_add_distrib, sum_edge_swap (fun a _ ↦ gR a), ← two_mul]; ring
        _ = 2 * expect gR := by rw [hmarg gR]
    have hle1 : _ ≤ 2 * expect fR := hdisc_two fR fun ⟨⟨L₁, L₂⟩, _⟩ ↦ by
      change (if f (R.liftSubspace htℓ L₁) ≠ f (R.liftSubspace htℓ L₂) then (1 : ℝ) else 0) ≤
        f (R.liftSubspace htℓ L₁) + f (R.liftSubspace htℓ L₂)
      rcases hf (R.liftSubspace htℓ L₁) with h1 | h1 <;>
        rcases hf (R.liftSubspace htℓ L₂) with h2 | h2 <;> simp [h1, h2]
    have hle2 := hdisc_two (fun L ↦ 1 - fR L) fun ⟨⟨L₁, L₂⟩, _⟩ ↦ by
      change (if f (R.liftSubspace htℓ L₁) ≠ f (R.liftSubspace htℓ L₂) then (1 : ℝ) else 0) ≤
        (1 - f (R.liftSubspace htℓ L₁)) + (1 - f (R.liftSubspace htℓ L₂))
      rcases hf (R.liftSubspace htℓ L₁) with h1 | h1 <;>
        rcases hf (R.liftSubspace htℓ L₂) with h2 | h2 <;> simp [h1, h2]
    rw [expect_one_sub (by rw [R.finrank_C]; omega)] at hle2
    rw [restDelta_eq_min]
    exact (le_min hle1 hle2).trans_eq
      (mul_min_of_nonneg (expect fR) (1 - expect fR) (by norm_num)).symm
  have hedge_eq : (Fintype.card (Edge V ℓ) : ℝ)⁻¹ * ∑ e : Edge V ℓ, disc e.1 =
      2 * probInner f (f - normAdjOp (F := ZMod 2) (V := V) ℓ f) := by
    have hdegV_pos : 0 < grassmannGraphDegree 2 (Module.finrank (ZMod 2) V) ℓ := by
      have hpos := @Fintype.card_pos _ _ hnon_edge
      rw [card_edge_eq, mul_pos_iff_of_pos_left (card_grassmannian_pos hℓn)] at hpos; exact hpos
    have hsum_disc : ∑ e : Edge V ℓ, disc e.1 =
        2 * ∑ e : Edge V ℓ, f e.1.1 * (f e.1.1 - f e.1.2) := by
      calc ∑ e : Edge V ℓ, disc e.1
          = ∑ e : Edge V ℓ, (f e.1.1 * (f e.1.1 - f e.1.2) + f e.1.2 * (f e.1.2 - f e.1.1)) := by
            refine Finset.sum_congr rfl fun ⟨⟨K₁, K₂⟩, _⟩ _ ↦ ?_
            dsimp [disc]
            rcases hf K₁ with h1 | h1 <;> rcases hf K₂ with h2 | h2 <;> simp [h1, h2]
        _ = 2 * ∑ e : Edge V ℓ, f e.1.1 * (f e.1.1 - f e.1.2) := by
            rw [Finset.sum_add_distrib, sum_edge_swap (fun a b ↦ f a * (f a - f b)), ← two_mul]
    have hfib_sum : ∑ e : Edge V ℓ, f e.1.1 * (f e.1.1 - f e.1.2) =
        (grassmannGraphDegree 2 (Module.finrank (ZMod 2) V) ℓ : ℝ) *
          ∑ K₁ : Grassmannian (ZMod 2) ℓ V,
            f K₁ * (f K₁ - normAdjOp (F := ZMod 2) (V := V) ℓ f K₁) := by
      rw [Fintype.sum_equiv (edgeSigmaEquiv ℓ) (fun e ↦ f e.1.1 * (f e.1.1 - f e.1.2))
          (fun p ↦ f p.1 * (f p.1 - f p.2.1)) fun _ ↦ rfl,
        Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K₁ _ ↦ ?_
      have hcardK := card_filter_adj_eq_grassmannGraphDegree (F := ZMod 2) K₁
      rw [ZMod.card 2] at hcardK
      have hnorm : normAdjOp (F := ZMod 2) (V := V) ℓ f K₁ =
          (grassmannGraphDegree 2 (Module.finrank (ZMod 2) V) ℓ : ℝ)⁻¹ *
            adjOp (F := ZMod 2) ℓ f K₁ := by rw [normAdjOp_apply, ZMod.card 2]; rfl
      have hd_ne : (grassmannGraphDegree 2 (Module.finrank (ZMod 2) V) ℓ : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr hdegV_pos).ne'
      have h1 : ∑ K₂ : {K₂ : Grassmannian (ZMod 2) ℓ V //
          Module.finrank (ZMod 2) ↥(K₁.submodule ⊓ K₂.submodule) + 1 = ℓ}, (f K₁ - f K₂.1) =
          (grassmannGraphDegree 2 (Module.finrank (ZMod 2) V) ℓ : ℝ) *
            (f K₁ - normAdjOp (F := ZMod 2) (V := V) ℓ f K₁) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_subtype, hcardK]
        have hsum_flt : ∑ K₂ : {K₂ : Grassmannian (ZMod 2) ℓ V //
            Module.finrank (ZMod 2) ↥(K₁.submodule ⊓ K₂.submodule) + 1 = ℓ}, f K₂.1 =
            adjOp (F := ZMod 2) ℓ f K₁ := by
          rw [adjOp_apply_filter (F := ZMod 2) ℓ f K₁]
          exact (Finset.sum_subtype (Finset.univ.filter _)
            (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _).symm
        rw [hsum_flt, hnorm]; field_simp [hd_ne]
      dsimp only; rw [← Finset.mul_sum, h1]; ring
    rw [hsum_disc, hfib_sum, card_edge_eq, probInner_def, expect_def, Nat.cast_mul]
    have hd_ne : (grassmannGraphDegree 2 (Module.finrank (ZMod 2) V) ℓ : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr hdegV_pos).ne'
    have hg_ne : (Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ) ≠ 0 :=
      (card_grassmannian_pos_real hℓn).ne'
    simp only [PiLp.sub_apply]; field_simp [hd_ne, hg_ne]
  have hpo := poincare_grassmann hℓn f
  have hrests := expect_rests_delta_le ht htℓ htnℓ hf hg hε
  calc variance ⇑f
      ≤ 2 * probInner f (f - normAdjOp (F := ZMod 2) (V := V) ℓ f) := by linarith
    _ = (Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ * ∑ R : TRestriction V ℓ t,
          (mC : ℝ)⁻¹ * ∑ e : Edge R.C t, disc (edgeLift R htℓ e).1 := by
        rw [← hedge_eq, ← havg_edge]
    _ ≤ 2 * ((Fintype.card (TRestriction V ℓ t) : ℝ)⁻¹ *
          ∑ R : TRestriction V ℓ t, restDelta R htℓ ⇑f) := by
        rw [mul_left_comm (2 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
        calc ∑ R : TRestriction V ℓ t,
              (mC : ℝ)⁻¹ * ∑ e : Edge R.C t, disc (edgeLift R htℓ e).1
            ≤ ∑ R : TRestriction V ℓ t, 2 * restDelta R htℓ ⇑f :=
              Finset.sum_le_sum fun R _ ↦ hrest_ub R
          _ = 2 * ∑ R : TRestriction V ℓ t, restDelta R htℓ ⇑f := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ((weakStabilityConst (2 * t) t : ℝ) * ε + (2 : ℝ) ^ (1 - (t : ℤ))) :=
        mul_le_mul_of_nonneg_left hrests (by norm_num)
    _ = 2 * (weakStabilityConst (2 * t) t : ℝ) * ε + (2 : ℝ) ^ (2 - (t : ℤ)) := by
        have hpow : (2 : ℝ) * (2 : ℝ) ^ (1 - (t : ℤ)) = (2 : ℝ) ^ (2 - (t : ℤ)) := by
          rw [show (2 - (t : ℤ)) = 1 + (1 - (t : ℤ)) by ring, zpow_add₀ (by norm_num), zpow_one]
        linarith

/-- Dimension-independent constant-proximity lemma for Boolean functions close in $L^1$ to
$J_{\le 1}$ (Lemma `lem:almost_constnat_absolute`, `main.tex:177-183`). -/
theorem almost_constant_absolute :
    ∀ {δ : ℝ}, 0 < δ → ∃ ε > 0, ∃ T : ℕ,
      ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ},
        T ≤ ℓ → T ≤ Module.finrank (ZMod 2) V - ℓ →
        ∀ {f g : Space (ZMod 2) V ℓ}, (∀ L, f L = 0 ∨ f L = 1) →
          g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1 →
          l1Norm ⇑(f - g) ≤ ε → expect ⇑f ≤ δ ∨ 1 - δ ≤ expect ⇑f := by
  intro δ hδ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / δ) (one_lt_two : (1 : ℝ) < 2)
  let t : ℕ := m + 4
  have h2t : (2 : ℝ) ^ (3 - (t : ℤ)) ≤ δ / 2 := by
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (t - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv : ((2 : ℝ) ^ (t - 3))⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := inv_anti₀ (by positivity) hpow
    have hm_inv : ((2 : ℝ) ^ m)⁻¹ ≤ δ / 2 := by
      simpa [inv_div] using (inv_strictAnti₀ (by positivity) hm).le
    rw [show (3 - (t : ℤ)) = -((t - 3 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact hinv.trans hm_inv
  let C := (weakStabilityConst (2 * t) t : ℝ)
  have hC : 0 < C := Nat.cast_pos.mpr (weakStabilityConst_pos (2 * t) t)
  let ε : ℝ := δ / (8 * C)
  refine ⟨ε, by positivity, t + 2, fun {V} _ _ _ {ℓ} hTℓ hTnℓ {f g} hf hg hε ↦ ?_⟩
  have hvar := variance_le_of_l1_dist_deg_one (by omega : 2 ≤ t) (by omega : t ≤ ℓ)
    (by omega : t ≤ Module.finrank (ZMod 2) V - ℓ) hf hg hε
  have hvar_half : variance ⇑f ≤ δ / 2 := by
    have h1 : 2 * C * ε = δ / 4 := by dsimp [ε]; field_simp [hC.ne']; norm_num
    have h2 : (2 : ℝ) ^ (2 - (t : ℤ)) ≤ δ / 4 := by
      have hpow : (2 : ℝ) ^ (2 - (t : ℤ)) = (2 : ℝ) ^ (3 - (t : ℤ)) / 2 := by
        rw [show (3 - (t : ℤ)) = (2 - (t : ℤ)) + 1 by ring, zpow_add₀ (by norm_num), zpow_one]
        ring
      rw [hpow]; linarith
    linarith
  simpa [show 2 * (δ / 2) = δ by ring] using
    expect_le_or_ge_of_variance_le (by omega : ℓ ≤ Module.finrank (ZMod 2) V) hf hvar_half

end DimensionReduction

end Papers.arxiv_2608_11320
