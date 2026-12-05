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

public import Papers.arxiv_2608_11320.Counting

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Positivity

/-!
# Point/Hyperplane Conditional Measures, $(1, \eta)$-Globalness, and Heavy Sets

This module develops the Section 3.3 conditional point and hyperplane measures $\mu_x(f)$ and
$\mu_W(f)$ (`muPoint`, `muHyperplane`), the $(1, \eta)$-globalness predicate (`IsOneGlobal`),
heavy point and hyperplane sets $\mathcal{X}_\eta(f)$ and $\mathcal{W}_\eta(f)$ (`XEta`, `WEta`),
the covering event $E_\eta$ (`eventEta`), and the residual function $h_\eta$ (`hEta`) on
$\mathcal{G}_\ell(V)$ over $\mathbb{F}_2$.

## Main declarations

- `Papers.arxiv_2608_11320.muPoint`, `Papers.arxiv_2608_11320.muHyperplane`: conditional
  expectations $\mathbb{E}_{L \ni x}[f(L)]$ and $\mathbb{E}_{L \le W}[f(L)]$.
- `Papers.arxiv_2608_11320.IsOneGlobal`, `Papers.arxiv_2608_11320.expect_le_of_isOneGlobal`:
  $(1, \eta)$-globalness and global expectation bound $\mathbb{E}[f] \le \eta$.
- `Papers.arxiv_2608_11320.XEta`, `Papers.arxiv_2608_11320.WEta`,
  `Papers.arxiv_2608_11320.eventEta`, `Papers.arxiv_2608_11320.hEta`: heavy point/hyperplane
  sets, covering event $E_\eta$, and residual function $h_\eta = f \mathbf{1}_{\overline{E_\eta}}$.

## Source correspondence

- `main.tex` (`arXiv:2608.11320v1`):
  - Section 3.3 (`main.tex:359-390`): `muPoint`, `muHyperplane`, `IsOneGlobal`, `XEta`, `WEta`,
    `eventEta`, `hEta`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_11320

open scoped BigOperators Finset
open GrassmannScheme

section GlobalMeasuresAndSets

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- Conditional expectation $\mu_x(f) = \mathbb{E}_{L \ni x}[f(L)]$ over $\ell$-subspaces
containing $x \in V$. -/
def muPoint {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (x : V) : ℝ :=
  let s := @Finset.filter (Grassmannian (ZMod 2) ℓ V) (fun L ↦ x ∈ L.submodule)
    (Classical.decPred _) Finset.univ
  (s.card : ℝ)⁻¹ * ∑ L ∈ s, f L

/-- Definitional unfolding of `muPoint`. -/
theorem muPoint_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (x : V)
    [DecidablePred fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule] :
    muPoint f x =
      ((Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule).card : ℝ)⁻¹ *
        ∑ L ∈ Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule, f L := by
  classical
  unfold muPoint
  rw [Finset.filter_congr_decidable]

/-- Conditional expectation $\mu_W(f) = \mathbb{E}_{L \le W}[f(L)]$ over $\ell$-subspaces
contained in a subspace $W \le V$. -/
def muHyperplane {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (W : Submodule (ZMod 2) V) : ℝ :=
  let s := @Finset.filter (Grassmannian (ZMod 2) ℓ V) (fun L ↦ L.submodule ≤ W)
    (Classical.decPred _) Finset.univ
  (s.card : ℝ)⁻¹ * ∑ L ∈ s, f L

/-- Definitional unfolding of `muHyperplane`. -/
theorem muHyperplane_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (W : Submodule (ZMod 2) V)
    [DecidablePred fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W] :
    muHyperplane f W =
      ((Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W).card : ℝ)⁻¹ *
        ∑ L ∈ Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W, f L := by
  classical
  unfold muHyperplane
  rw [Finset.filter_congr_decidable]

/-- Nonnegativity of `muPoint`. -/
theorem muPoint_nonneg {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hf : ∀ L, 0 ≤ f L) (x : V) : 0 ≤ muPoint f x := by
  classical
  rw [muPoint_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun L _ ↦ hf L)

/-- Nonnegativity of `muHyperplane`. -/
theorem muHyperplane_nonneg {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hf : ∀ L, 0 ≤ f L) (W : Submodule (ZMod 2) V) : 0 ≤ muHyperplane f W := by
  classical
  rw [muHyperplane_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun L _ ↦ hf L)

/-- Pointwise monotonicity of `muPoint`. -/
theorem muPoint_mono {ℓ : ℕ} {f g : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hfg : ∀ L, f L ≤ g L) (x : V) : muPoint f x ≤ muPoint g x := by
  classical
  rw [muPoint_def, muPoint_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ ↦ hfg L)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Pointwise monotonicity of `muHyperplane`. -/
theorem muHyperplane_mono {ℓ : ℕ} {f g : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hfg : ∀ L, f L ≤ g L) (W : Submodule (ZMod 2) V) : muHyperplane f W ≤ muHyperplane g W := by
  classical
  rw [muHyperplane_def, muHyperplane_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ ↦ hfg L)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

@[simp]
theorem muPoint_zero {ℓ : ℕ} (x : V) :
    muPoint (0 : Grassmannian (ZMod 2) ℓ V → ℝ) x = 0 := by
  classical
  rw [muPoint_def]
  simp

@[simp]
theorem muHyperplane_zero {ℓ : ℕ} (W : Submodule (ZMod 2) V) :
    muHyperplane (0 : Grassmannian (ZMod 2) ℓ V → ℝ) W = 0 := by
  classical
  rw [muHyperplane_def]
  simp

/-- Upper bound `muPoint f x ≤ 1` when `f ≤ 1`. -/
theorem muPoint_le_one {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, f L ≤ 1) (x : V) :
    muPoint f x ≤ 1 := by
  classical
  rw [muPoint_def]
  set s := Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule
  by_cases hs : s.card = 0
  · simp [hs]
  · calc (s.card : ℝ)⁻¹ * ∑ L ∈ s, f L ≤ (s.card : ℝ)⁻¹ * ∑ _L ∈ s, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ ↦ hf L)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs)]

/-- Upper bound `muHyperplane f W ≤ 1` when `f ≤ 1`. -/
theorem muHyperplane_le_one {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, f L ≤ 1)
    (W : Submodule (ZMod 2) V) : muHyperplane f W ≤ 1 := by
  classical
  rw [muHyperplane_def]
  set s := Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W
  by_cases hs : s.card = 0
  · simp [hs]
  · calc (s.card : ℝ)⁻¹ * ∑ L ∈ s, f L ≤ (s.card : ℝ)⁻¹ * ∑ _L ∈ s, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ ↦ hf L)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs)]

/-- Complement formula $\mu_x(1 - f) = 1 - \mu_x(f)$ when $1 \le \ell \le \dim V$ and $x \ne 0$. -/
theorem muPoint_one_sub {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) {x : V} (hx : x ≠ 0) :
    muPoint (fun L ↦ 1 - f L) x = 1 - muPoint f x := by
  classical
  rw [muPoint_def, muPoint_def]
  set s := Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule
  have hs_pos : (s.card : ℝ) ≠ 0 := by
    have hc : s.card = qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) :=
      card_grassmannian_mem hℓ hx
    rw [hc]
    exact (Nat.cast_pos.mpr (Nat.qBinom_pos 2 (by omega))).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
    inv_mul_cancel₀ hs_pos]

/-- Complement formula $\mu_W(1 - f) = 1 - \mu_W(f)$ when $\ell < \dim V$ and $W$ is a
hyperplane. -/
theorem muHyperplane_one_sub {ℓ : ℕ} (hℓn : ℓ < Module.finrank (ZMod 2) V)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) {W : Submodule (ZMod 2) V}
    (hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) :
    muHyperplane (fun L ↦ 1 - f L) W = 1 - muHyperplane f W := by
  classical
  rw [muHyperplane_def, muHyperplane_def]
  set s := Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W
  have hs_pos : (s.card : ℝ) ≠ 0 := by
    have hc : s.card = qBinom 2 (Module.finrank (ZMod 2) V - 1) ℓ :=
      card_grassmannian_le_hyperplane hW
    rw [hc]
    exact (Nat.cast_pos.mpr (Nat.qBinom_pos 2 (by omega))).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
    inv_mul_cancel₀ hs_pos]

/-- Exact relation between $\mathbb{E}_L[f(L) \mathbf{1}_{x \in L}]$ and $\mu_x(f)$ for $x \neq 0$
when $1 \le \ell \le \dim V$. -/
theorem expect_mul_pointIndicator {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) {x : V} (hx : x ≠ 0) :
    expect (fun L : Grassmannian (ZMod 2) ℓ V ↦ f L * pointIndicator (F := ZMod 2) x ℓ L) =
      (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) * muPoint f x := by
  classical
  have hsum : (∑ L : Grassmannian (ZMod 2) ℓ V, f L * pointIndicator (F := ZMod 2) x ℓ L) =
      ∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule), f L := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [pointIndicator_apply_ite]
    split_ifs <;> simp
  rw [expect_def, hsum, muPoint_def, card_grassmannian_mem hℓ hx, card_grassmannian, ZMod.card 2]
  have hpos : (0 : ℝ) < ((qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) : ℕ) : ℝ) :=
    (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 (by omega))
  have heq := qBinom_step_ratio hℓ hℓn
  have hden : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hq : ((qBinom 2 (Module.finrank (ZMod 2) V) ℓ : ℕ) : ℝ) ≠ 0 :=
    ((Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hℓn)).ne'
  rw [div_eq_div_iff hq hden.ne'] at heq
  field_simp [hpos.ne', hden.ne', hq]
  linear_combination (∑ L ∈ Finset.univ.filter
    (fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule), f L) * heq

/-- Exact relation between $\mathbb{E}_L[f(L) \mathbf{1}_{L \le W}]$ and $\mu_W(f)$ for a
hyperplane $W$ when $\ell \le \dim V$. -/
theorem expect_mul_hyperplaneIndicator {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) {W : Submodule (ZMod 2) V}
    (hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) :
    expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
        f L * hyperplaneIndicator (F := ZMod 2) W ℓ L) =
      (((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
        ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) * muHyperplane f W := by
  classical
  by_cases hℓ_eq : ℓ = Module.finrank (ZMod 2) V
  · subst hℓ_eq
    have hzero : ∀ L : Grassmannian (ZMod 2) (Module.finrank (ZMod 2) V) V,
        ¬ L.submodule ≤ W := fun L hle ↦ by
      have := Submodule.finrank_mono hle
      rw [L.finrank_submodule] at this; omega
    have hpt : ∀ L : Grassmannian (ZMod 2) (Module.finrank (ZMod 2) V) V,
        f L * hyperplaneIndicator (F := ZMod 2) W (Module.finrank (ZMod 2) V) L = 0 := fun L ↦ by
      rw [hyperplaneIndicator_apply_of_not_le (hzero L), mul_zero]
    simp_rw [hpt, expect_def, Finset.sum_const_zero, mul_zero, Nat.sub_self, pow_zero, sub_self,
      zero_div, zero_mul]
  have hℓ_lt : ℓ < Module.finrank (ZMod 2) V := lt_of_le_of_ne hℓn hℓ_eq
  have hsum : (∑ L : Grassmannian (ZMod 2) ℓ V,
      f L * hyperplaneIndicator (F := ZMod 2) W ℓ L) =
      ∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W), f L := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [hyperplaneIndicator_apply_ite]
    split_ifs <;> simp
  rw [expect_def, hsum, muHyperplane_def, card_grassmannian_le_hyperplane hW, card_grassmannian,
    ZMod.card 2]
  have hpos : (0 : ℝ) < ((qBinom 2 (Module.finrank (ZMod 2) V - 1) ℓ : ℕ) : ℝ) :=
    (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 (by omega))
  have heq := qBinom_le_hyperplane_ratio hℓn (by omega : 1 ≤ Module.finrank (ZMod 2) V)
  have hden : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hq : ((qBinom 2 (Module.finrank (ZMod 2) V) ℓ : ℕ) : ℝ) ≠ 0 :=
    ((Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hℓn)).ne'
  rw [div_eq_div_iff hq hden.ne'] at heq
  field_simp [hpos.ne', hden.ne', hq]
  linear_combination (∑ L ∈ Finset.univ.filter
    (fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W), f L) * heq

/-- A function $f \colon \sqbinom{V}{\ell} \to \mathbb{R}$ is $(1, \eta)$-global if
$\mu_x(f) \le \eta$ for all nonzero points $x \in V$ and $\mu_W(f) \le \eta$ for all hyperplanes
$W \le V$. -/
def IsOneGlobal {ℓ : ℕ} (η : ℝ) (f : Grassmannian (ZMod 2) ℓ V → ℝ) : Prop :=
  (∀ x : V, x ≠ 0 → muPoint f x ≤ η) ∧
  (∀ W : Submodule (ZMod 2) V,
    Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V → muHyperplane f W ≤ η)

/-- Definitional unfolding of `IsOneGlobal`. -/
theorem isOneGlobal_def {ℓ : ℕ} (η : ℝ) (f : Grassmannian (ZMod 2) ℓ V → ℝ) :
    IsOneGlobal η f =
      ((∀ x : V, x ≠ 0 → muPoint f x ≤ η) ∧
       (∀ W : Submodule (ZMod 2) V,
         Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V → muHyperplane f W ≤ η)) := by
  rfl

/-- Equivalence form of `IsOneGlobal`. -/
@[simp, grind =]
theorem isOneGlobal_iff {ℓ : ℕ} {η : ℝ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} :
    IsOneGlobal η f ↔
      (∀ x : V, x ≠ 0 → muPoint f x ≤ η) ∧
      (∀ W : Submodule (ZMod 2) V,
        Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V → muHyperplane f W ≤ η) := by
  rfl

/-- Every $(1, \eta)$-global function has global expectation $\mathbb{E}[f] \le \eta$ whenever
$1 \le \ell \le \dim V$. -/
theorem expect_le_of_isOneGlobal {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {η : ℝ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : IsOneGlobal η f) : expect f ≤ η := by
  classical
  let nz : Finset V := Finset.univ.erase 0
  have hnz_card : nz.card = 2 ^ Module.finrank (ZMod 2) V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  have hsum_pts : ∑ x ∈ nz, expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
      f L * pointIndicator (F := ZMod 2) x ℓ L) = ((2 : ℝ) ^ ℓ - 1) * expect f := by
    rw [← expect_sum_finset]
    have heach : ∀ L : Grassmannian (ZMod 2) ℓ V,
        (∑ x ∈ nz, f L * pointIndicator (F := ZMod 2) x ℓ L) = ((2 : ℝ) ^ ℓ - 1) * f L :=
      fun L ↦ by
        rw [← Finset.mul_sum]
        have hcardL : (nz.filter fun x ↦ x ∈ L.submodule).card = 2 ^ ℓ - 1 := by
          have heq : nz.filter (fun x ↦ x ∈ L.submodule) =
              (Finset.univ.image (Submodule.subtype L.submodule)).erase 0 := by
            ext x; simp [nz, and_comm]
          rw [heq, Finset.card_erase_of_mem (by simp),
            Finset.card_image_of_injective _ L.submodule.injective_subtype, Finset.card_univ,
            Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, L.finrank_submodule]
        have hsum_ind : (∑ x ∈ nz, pointIndicator (F := ZMod 2) x ℓ L) = (2 : ℝ) ^ ℓ - 1 := by
          simp_rw [pointIndicator_apply_ite]
          rw [Finset.sum_boole, hcardL, Nat.cast_sub (Nat.one_le_pow ℓ 2 (by decide)),
            Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [hsum_ind, mul_comm]
    simp_rw [heach, expect_smul]
  have hsum_mu : ∑ x ∈ nz, expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
      f L * pointIndicator (F := ZMod 2) x ℓ L) =
      (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) *
        ∑ x ∈ nz, muPoint f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦
      expect_mul_pointIndicator hℓ hℓn f (Finset.mem_erase.mp hx).1
  have hsum_le : ∑ x ∈ nz, muPoint f x ≤ (nz.card : ℝ) * η := by
    calc ∑ x ∈ nz, muPoint f x ≤ ∑ _x ∈ nz, η :=
          Finset.sum_le_sum fun x hx ↦ hf.1 x (Finset.mem_erase.mp hx).1
      _ = (nz.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
    linarith
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hnzR : (nz.card : ℝ) = (2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1 := by
    rw [hnz_card, Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
  rw [hsum_mu] at hsum_pts
  have hineq : ((2 : ℝ) ^ ℓ - 1) * expect f ≤
      (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) *
        ((nz.card : ℝ) * η) := by
    rw [← hsum_pts]
    exact mul_le_mul_of_nonneg_left hsum_le (div_nonneg h2l_pos.le h2n_pos.le)
  have hcancel : (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) *
      ((nz.card : ℝ) * η) = ((2 : ℝ) ^ ℓ - 1) * η := by
    rw [hnzR]
    field_simp [h2n_pos.ne']
  rw [hcancel] at hineq
  exact le_of_mul_le_mul_left hineq h2l_pos

/-- Heavy point set $\mathcal{X}_\eta(f) = \{x \in V \setminus \{0\} : \mu_x(f) > \eta\}$. -/
def XEta {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η : ℝ) : Finset V :=
  @Finset.filter V (fun x ↦ x ≠ 0 ∧ η < muPoint f x) (Classical.decPred _) Finset.univ

/-- Definitional membership in `XEta`. -/
@[simp, grind =]
theorem mem_XEta {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η : ℝ} {x : V} :
    x ∈ XEta f η ↔ x ≠ 0 ∧ η < muPoint f x := by
  classical
  unfold XEta
  rw [Finset.filter_congr_decidable, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

/-- Every element of `XEta f η` is nonzero. -/
theorem XEta_ne_zero {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η : ℝ} {x : V}
    (hx : x ∈ XEta f η) : x ≠ 0 :=
  (mem_XEta.mp hx).1

/-- Heavy hyperplane set
$\mathcal{W}_\eta(f) = \{W \le V \text{ hyperplane} : \mu_W(f) > \eta\}$. -/
def WEta {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η : ℝ) : Finset (Submodule (ZMod 2) V) :=
  @Finset.filter (Submodule (ZMod 2) V)
    (fun W ↦ Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧ η < muHyperplane f W)
    (Classical.decPred _) Finset.univ

/-- Definitional membership in `WEta`. -/
@[simp, grind =]
theorem mem_WEta {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η : ℝ} {W : Submodule (ZMod 2) V} :
    W ∈ WEta f η ↔
      Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧ η < muHyperplane f W := by
  classical
  unfold WEta
  rw [Finset.filter_congr_decidable, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ W)

/-- Every element of `WEta f η` is a hyperplane. -/
theorem WEta_finrank {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η : ℝ}
    {W : Submodule (ZMod 2) V} (hW : W ∈ WEta f η) :
    Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V :=
  (mem_WEta.mp hW).1

/-- Covering event $E_\eta(L)$: some $x \in \mathcal{X}_\eta(f)$ satisfies $x \in L$, or some
$W \in \mathcal{W}_\eta(f)$ satisfies $L \le W$. -/
def eventEta {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η : ℝ)
    (L : Grassmannian (ZMod 2) ℓ V) : Prop :=
  (∃ x ∈ XEta f η, x ∈ L.submodule) ∨ (∃ W ∈ WEta f η, L.submodule ≤ W)

/-- Definitional unfolding of `eventEta`. -/
theorem eventEta_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η : ℝ)
    (L : Grassmannian (ZMod 2) ℓ V) :
    eventEta f η L =
      ((∃ x ∈ XEta f η, x ∈ L.submodule) ∨ (∃ W ∈ WEta f η, L.submodule ≤ W)) := by
  rfl

/-- Equivalence form of `eventEta`. -/
@[simp, grind =]
theorem eventEta_iff {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η : ℝ}
    {L : Grassmannian (ZMod 2) ℓ V} :
    eventEta f η L ↔
      (∃ x ∈ XEta f η, x ∈ L.submodule) ∨ (∃ W ∈ WEta f η, L.submodule ≤ W) := by
  rfl

/-- Monotonicity of `eventEta` in `η`: larger threshold implies smaller event. -/
theorem eventEta_mono {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    {L : Grassmannian (ZMod 2) ℓ V} (h : eventEta f η₂ L) : eventEta f η₁ L := by
  rcases h with ⟨x, hx, hxL⟩ | ⟨W, hW, hLW⟩
  · left
    obtain ⟨hx0, hmu⟩ := mem_XEta.mp hx
    exact ⟨x, mem_XEta.mpr ⟨hx0, lt_of_le_of_lt hη hmu⟩, hxL⟩
  · right
    obtain ⟨hWdim, hmu⟩ := mem_WEta.mp hW
    exact ⟨W, mem_WEta.mpr ⟨hWdim, lt_of_le_of_lt hη hmu⟩, hLW⟩

/-- Residual function $h_\eta(L) = f(L) \cdot \mathbf{1}_{\overline{E_\eta}}(L)$. -/
def hEta {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η : ℝ) : Space (ZMod 2) V ℓ :=
  WithLp.toLp 2 fun L ↦ @ite ℝ (eventEta f η L) (Classical.dec _) 0 (f L)

/-- Definitional unfolding of `hEta`. -/
theorem hEta_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η : ℝ) :
    hEta f η =
      WithLp.toLp 2 fun L ↦ @ite ℝ (eventEta f η L) (Classical.dec _) 0 (f L) := by
  rfl

/-- Coordinate evaluation of `hEta`. -/
@[simp, grind =]
theorem hEta_apply {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η : ℝ)
    (L : Grassmannian (ZMod 2) ℓ V) [Decidable (eventEta f η L)] :
    hEta f η L = if eventEta f η L then 0 else f L := by
  classical
  rw [hEta_def]
  change @ite ℝ (eventEta f η L) (Classical.dec _) 0 (f L) = _
  split_ifs <;> rfl

/-- Evaluation of `hEta` when `eventEta` holds. -/
theorem hEta_apply_of {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η : ℝ}
    {L : Grassmannian (ZMod 2) ℓ V} (h : eventEta f η L) : hEta f η L = 0 := by
  classical
  rw [hEta_apply, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Evaluation of `hEta` when `eventEta` fails. -/
theorem hEta_apply_not {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η : ℝ}
    {L : Grassmannian (ZMod 2) ℓ V} (h : ¬ eventEta f η L) : hEta f η L = f L := by
  classical
  rw [hEta_apply, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- When `f` is $\{0, 1\}$-valued, `hEta f η` is $\{0, 1\}$-valued. -/
theorem hEta_zero_or_one {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ}
    (hf : ∀ L, f L = 0 ∨ f L = 1) (η : ℝ) (L : Grassmannian (ZMod 2) ℓ V) :
    hEta f η L = 0 ∨ hEta f η L = 1 := by
  classical
  rw [hEta_apply]
  split_ifs
  · exact Or.inl rfl
  · exact hf L

/-- Pointwise dominance `hEta f η L ≤ f L` when `0 ≤ f L`. -/
theorem hEta_le {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, 0 ≤ f L) (η : ℝ)
    (L : Grassmannian (ZMod 2) ℓ V) : hEta f η L ≤ f L := by
  classical
  rw [hEta_apply]
  split_ifs
  · exact hf L
  · exact le_rfl

/-- Nonnegativity of `hEta f η` when `0 ≤ f`. -/
theorem hEta_nonneg {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} (hf : ∀ L, 0 ≤ f L) (η : ℝ)
    (L : Grassmannian (ZMod 2) ℓ V) : 0 ≤ hEta f η L := by
  classical
  rw [hEta_apply]
  split_ifs
  · exact le_rfl
  · exact hf L

end GlobalMeasuresAndSets

end Papers.arxiv_2608_11320
