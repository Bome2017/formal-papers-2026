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

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannDuality
public import Papers.arxiv_2608_11320.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases

/-!
# Subspace Incidence Counting and Second-Moment Bounds for arXiv:2608.11320v1

This module establishes the point and hyperplane incidence enumeration lemmas on
$\mathcal{G}_\ell(V)$ over $\mathbb{F}_2$, the point and hyperplane multiplicity functions
$Z_{\mathcal{X}}(L) = |\mathcal{X} \cap L|$ (`zPoints`) and
$Z_{\mathcal{W}}(L) = |\{W \in \mathcal{W} : L \le W\}|$ (`zHyperplanes`), and the second-moment
bounds (`second_moment_points`, `second_moment_hyperplanes`).

## Main declarations

- `Papers.arxiv_2608_11320.card_grassmannian_mem`,
  `Papers.arxiv_2608_11320.card_grassmannian_two_mem`,
  `Papers.arxiv_2608_11320.card_grassmannian_le_hyperplane`,
  `Papers.arxiv_2608_11320.card_grassmannian_le_two_hyperplanes`,
  `Papers.arxiv_2608_11320.card_grassmannian_mem_and_le_hyperplane`: subspace incidence counts.
- `Papers.arxiv_2608_11320.expect_point_indicator`,
  `Papers.arxiv_2608_11320.expect_hyperplane_indicator`: single-point and single-hyperplane
  containment probabilities.
- `Papers.arxiv_2608_11320.zPoints`, `Papers.arxiv_2608_11320.zHyperplanes`: incidence counting
  functions $Z_{\mathcal{X}}$ and $Z_{\mathcal{W}}$.
- `Papers.arxiv_2608_11320.second_moment_points`,
  `Papers.arxiv_2608_11320.second_moment_hyperplanes`: second-moment inequalities.

## Source correspondence

- `main.tex` (`arXiv:2608.11320v1`):
  - Section 2 (`main.tex:209-244`): `zPoints`, `zHyperplanes`, `second_moment_points`,
    `second_moment_hyperplanes`.
  - Section 3.4 (`main.tex:635-638`): `card_grassmannian_mem_and_le_hyperplane`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_11320

open scoped BigOperators Finset
open GrassmannScheme

section CountingAndSecondMoment

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [left; right] <;> rfl

lemma qBinom_step_ratio {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((qBinom 2 (n - 1) (k - 1) : ℕ) : ℝ) / ((qBinom 2 n k : ℕ) : ℝ) =
      ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1) := by
  have h1 : qBinom 2 n k * (2 ^ k - 1) = qBinom 2 (n - 1) (k - 1) * (2 ^ n - 1) := by
    simpa [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] using
      qBinom_succ_succ_mul_pow_sub_one 2 (a := n - 1) (b := k - 1) (by omega)
  have hn1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hR : ((qBinom 2 n k : ℕ) : ℝ) * ((2 : ℝ) ^ k - 1) =
      ((qBinom 2 (n - 1) (k - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ n - 1) := by
    have h1R : ((qBinom 2 n k * (2 ^ k - 1) : ℕ) : ℝ) =
        ((qBinom 2 (n - 1) (k - 1) * (2 ^ n - 1) : ℕ) : ℝ) := congrArg Nat.cast h1
    push_cast [hk1, hn1] at h1R
    exact h1R
  have hqn : (0 : ℝ) < ((qBinom 2 n k : ℕ) : ℝ) :=
    (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hkn)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [div_eq_div_iff hqn.ne' h2n.ne']
  linarith

lemma qBinom_le_hyperplane_ratio {n k : ℕ} (hkn : k ≤ n) (hn : 1 ≤ n) :
    ((qBinom 2 (n - 1) k : ℕ) : ℝ) / ((qBinom 2 n k : ℕ) : ℝ) =
      ((2 : ℝ) ^ (n - k) - 1) / ((2 : ℝ) ^ n - 1) := by
  by_cases hkn_eq : k = n
  · subst hkn_eq
    have hq0 : qBinom 2 (k - 1) k = 0 := by
      by_cases hk0 : k = 0
      · omega
      · exact qBinom_eq_zero_of_lt 2 (by omega)
    rw [hq0, Nat.cast_zero, zero_div, Nat.sub_self, pow_zero, sub_self, zero_div]
  · have hkl : k ≤ n - 1 := by omega
    have hsym1 : qBinom 2 n k = qBinom 2 n (n - k) := (qBinom_symm 2 hkn).symm
    have hsym2 : qBinom 2 (n - 1) k = qBinom 2 (n - 1) (n - k - 1) := by
      simpa [show n - 1 - k = n - k - 1 by omega] using (qBinom_symm 2 hkl).symm
    rw [hsym1, hsym2]
    exact qBinom_step_ratio (k := n - k) (by omega) (by omega)

section IncidenceCounts

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- Number of $\ell$-subspaces of $V$ containing a nonzero point $x \in V$. -/
theorem card_grassmannian_mem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : V} (hx : x ≠ 0)
    [DecidablePred fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule] :
    (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule).card =
      qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hbij :
      (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule).card =
        (Finset.univ.filter fun L : Submodule (ZMod 2) V ↦
          (ZMod 2 ∙ x) ≤ L ∧ L ≤ ⊤ ∧
            Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) (ZMod 2 ∙ x) + (ℓ - 1)).card := by
    refine Finset.card_bij (fun L _ ↦ L.submodule)
      (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Submodule.span_singleton_le_iff_mem _ _).mpr (Finset.mem_filter.mp hL).2, le_top,
        by rw [L.finrank_submodule, finrank_span_singleton hx]; omega⟩)
      (fun _ _ _ _ h ↦ Grassmannian.ext h)
      (fun S hS ↦ ⟨⟨S, Module.Finite.of_finite, by
        have h := (Finset.mem_filter.mp hS).2.2.2
        rw [finrank_span_singleton hx] at h; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Submodule.span_singleton_le_iff_mem _ _).mp (Finset.mem_filter.mp hS).2.1⟩, rfl⟩)
  rw [hbij, Submodule.card_le_and_le_and_finrank_eq le_top (ℓ - 1), finrank_top,
    finrank_span_singleton hx, ZMod.card 2]

/-- Number of $\ell$-subspaces of $V$ containing two distinct nonzero points $x \neq y$. -/
theorem card_grassmannian_two_mem {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y)
    [DecidablePred fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule ∧ y ∈ L.submodule] :
    (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
        x ∈ L.submodule ∧ y ∈ L.submodule).card =
      qBinom 2 (Module.finrank (ZMod 2) V - 2) (ℓ - 2) := by
  classical
  rw [Finset.filter_congr_decidable]
  let U := (ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y)
  have hy_not : y ∉ (ZMod 2 ∙ x) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc; exact hy hc.symm
    · rw [one_smul] at hc; exact hxy hc
  have hU_dim : Module.finrank (ZMod 2) U = 2 := by
    rw [Submodule.finrank_sup_span_singleton hy_not, finrank_span_singleton hx]
  have hbij :
      (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
          x ∈ L.submodule ∧ y ∈ L.submodule).card =
        (Finset.univ.filter fun L : Submodule (ZMod 2) V ↦
          U ≤ L ∧ L ≤ ⊤ ∧
            Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) U + (ℓ - 2)).card := by
    refine Finset.card_bij (fun L _ ↦ L.submodule)
      (fun L hL ↦ by
        have h := (Finset.mem_filter.mp hL).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, sup_le
          ((Submodule.span_singleton_le_iff_mem _ _).mpr h.1)
          ((Submodule.span_singleton_le_iff_mem _ _).mpr h.2), le_top, ?_⟩
        rw [L.finrank_submodule, hU_dim]; omega)
      (fun _ _ _ _ h ↦ Grassmannian.ext h)
      (fun S hS ↦ by
        have h := (Finset.mem_filter.mp hS).2
        refine ⟨⟨S, Module.Finite.of_finite, by rw [h.2.2, hU_dim]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h.1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)),
            h.1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))⟩, rfl⟩)
  rw [hbij, Submodule.card_le_and_le_and_finrank_eq le_top (ℓ - 2), finrank_top, hU_dim,
    ZMod.card 2]

/-- Number of $\ell$-subspaces of $V$ contained in a hyperplane $W$. -/
theorem card_grassmannian_le_hyperplane {ℓ : ℕ} {W : Submodule (ZMod 2) V}
    (hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V)
    [DecidablePred fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W] :
    (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W).card =
      qBinom 2 (Module.finrank (ZMod 2) V - 1) ℓ := by
  classical
  rw [Finset.filter_congr_decidable]
  have hbij :
      (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W).card =
        (Finset.univ.filter fun L : Submodule (ZMod 2) V ↦
          L ≤ W ∧ Module.finrank (ZMod 2) L = ℓ).card := by
    refine Finset.card_bij (fun L _ ↦ L.submodule)
      (fun L hL ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2, L.finrank_submodule⟩)
      (fun _ _ _ _ h ↦ Grassmannian.ext h)
      (fun S hS ↦ ⟨⟨S, Module.Finite.of_finite, (Finset.mem_filter.mp hS).2.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩, rfl⟩)
  rw [hbij, Submodule.card_le_and_finrank_eq W ℓ, ZMod.card 2, show Module.finrank (ZMod 2) W =
    Module.finrank (ZMod 2) V - 1 by omega]

/-- Number of $\ell$-subspaces of $V$ contained in two distinct hyperplanes $W_1 \neq W_2$. -/
theorem card_grassmannian_le_two_hyperplanes {ℓ : ℕ} {W₁ W₂ : Submodule (ZMod 2) V}
    (hW₁ : Module.finrank (ZMod 2) W₁ + 1 = Module.finrank (ZMod 2) V)
    (hW₂ : Module.finrank (ZMod 2) W₂ + 1 = Module.finrank (ZMod 2) V)
    (hne : W₁ ≠ W₂)
    [DecidablePred fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W₁ ∧ L.submodule ≤ W₂] :
    (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
        L.submodule ≤ W₁ ∧ L.submodule ≤ W₂).card =
      qBinom 2 (Module.finrank (ZMod 2) V - 2) ℓ := by
  classical
  rw [Finset.filter_congr_decidable]
  have hsup : W₁ ⊔ W₂ = ⊤ := by
    have hlt : W₁ < W₁ ⊔ W₂ := lt_of_le_of_ne le_sup_left fun heq ↦
      hne (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right : W₂ ≤ W₁) (by omega)).symm
    exact Submodule.eq_top_of_finrank_eq (by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := Submodule.finrank_le (W₁ ⊔ W₂)
      omega)
  have hinf_dim : Module.finrank (ZMod 2) ↥(W₁ ⊓ W₂) = Module.finrank (ZMod 2) V - 2 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hsup, finrank_top] at hmod
    omega
  have hbij :
      (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
          L.submodule ≤ W₁ ∧ L.submodule ≤ W₂).card =
        (Finset.univ.filter fun L : Submodule (ZMod 2) V ↦
          L ≤ W₁ ⊓ W₂ ∧ Module.finrank (ZMod 2) L = ℓ).card := by
    refine Finset.card_bij (fun L _ ↦ L.submodule)
      (fun L hL ↦ by
        have h := (Finset.mem_filter.mp hL).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_inf h.1 h.2, L.finrank_submodule⟩)
      (fun _ _ _ _ h ↦ Grassmannian.ext h)
      (fun S hS ↦ by
        have h := (Finset.mem_filter.mp hS).2
        exact ⟨⟨S, Module.Finite.of_finite, h.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.trans inf_le_left, h.1.trans inf_le_right⟩,
          rfl⟩)
  rw [hbij, Submodule.card_le_and_finrank_eq (W₁ ⊓ W₂) ℓ, hinf_dim, ZMod.card 2]

/-- Number of $\ell$-subspaces containing $x \in W$ ($x \neq 0$) and contained in hyperplane $W$. -/
theorem card_grassmannian_mem_and_le_hyperplane {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : V} (hx : x ≠ 0)
    {W : Submodule (ZMod 2) V} (hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V)
    (hxW : x ∈ W)
    [DecidablePred fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule ∧ L.submodule ≤ W] :
    (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
        x ∈ L.submodule ∧ L.submodule ≤ W).card =
      qBinom 2 (Module.finrank (ZMod 2) V - 2) (ℓ - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hbij :
      (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
          x ∈ L.submodule ∧ L.submodule ≤ W).card =
        (Finset.univ.filter fun L : Submodule (ZMod 2) V ↦
          (ZMod 2 ∙ x) ≤ L ∧ L ≤ W ∧
            Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) (ZMod 2 ∙ x) + (ℓ - 1)).card := by
    refine Finset.card_bij (fun L _ ↦ L.submodule)
      (fun L hL ↦ by
        have h := (Finset.mem_filter.mp hL).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Submodule.span_singleton_le_iff_mem _ _).mpr h.1, h.2,
          by rw [L.finrank_submodule, finrank_span_singleton hx]; omega⟩)
      (fun _ _ _ _ h ↦ Grassmannian.ext h)
      (fun S hS ↦ by
        have h := (Finset.mem_filter.mp hS).2
        exact ⟨⟨S, Module.Finite.of_finite, by
          rw [h.2.2, finrank_span_singleton hx]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Submodule.span_singleton_le_iff_mem _ _).mp h.1, h.2.1⟩, rfl⟩)
  rw [hbij, Submodule.card_le_and_le_and_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hxW)
    (ℓ - 1), finrank_span_singleton hx, ZMod.card 2,
    show Module.finrank (ZMod 2) W - 1 = Module.finrank (ZMod 2) V - 2 by omega]

/-- Probability $\mathbb{P}_L[x \in L] = \frac{2^\ell - 1}{2^n - 1}$ for $x \ne 0$,
$1 \le \ell \le \dim V$. -/
theorem expect_point_indicator {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {x : V} (hx : x ≠ 0) :
    expect (fun L : Grassmannian (ZMod 2) ℓ V ↦ pointIndicator (F := ZMod 2) x ℓ L) =
      ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) := by
  classical
  have hsum : (∑ L : Grassmannian (ZMod 2) ℓ V, pointIndicator (F := ZMod 2) x ℓ L) =
      ((Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule).card : ℝ) := by
    simp_rw [pointIndicator_apply_ite]
    rw [Finset.sum_boole]
  rw [expect_def, hsum, card_grassmannian_mem hℓ hx, card_grassmannian, ZMod.card 2, mul_comm,
    ← div_eq_mul_inv]
  exact qBinom_step_ratio hℓ hℓn

/-- Probability $\mathbb{P}_L[L \le W] = \frac{2^{n - \ell} - 1}{2^n - 1}$ for a hyperplane $W$
when $\ell \le \dim V$. -/
theorem expect_hyperplane_indicator {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    {W : Submodule (ZMod 2) V} (hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) :
    expect (fun L : Grassmannian (ZMod 2) ℓ V ↦ hyperplaneIndicator (F := ZMod 2) W ℓ L) =
      ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
        ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) := by
  classical
  have hsum : (∑ L : Grassmannian (ZMod 2) ℓ V, hyperplaneIndicator (F := ZMod 2) W ℓ L) =
      ((Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W).card : ℝ) := by
    simp_rw [hyperplaneIndicator_apply_ite]
    rw [Finset.sum_boole]
  rw [expect_def, hsum, card_grassmannian_le_hyperplane hW, card_grassmannian, ZMod.card 2,
    mul_comm, ← div_eq_mul_inv]
  exact qBinom_le_hyperplane_ratio hℓn (by omega)

end IncidenceCounts

section MultiplicityAndSecondMoment

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Number of points of $\mathcal{X}$ lying in $L$, $Z_{\mathcal{X}}(L) = |\mathcal{X} \cap L|$. -/
def zPoints {ℓ : ℕ} (𝒳 : Finset V) (L : Grassmannian (ZMod 2) ℓ V) : ℝ :=
  ∑ x ∈ 𝒳, pointIndicator (F := ZMod 2) x ℓ L

/-- Number of hyperplanes in $\mathcal{W}$ containing $L$,
$Z_{\mathcal{W}}(L) = |\{W \in \mathcal{W} : L \le W\}|$. -/
def zHyperplanes {ℓ : ℕ} (𝒲 : Finset (Submodule (ZMod 2) V))
    (L : Grassmannian (ZMod 2) ℓ V) : ℝ :=
  ∑ W ∈ 𝒲, hyperplaneIndicator (F := ZMod 2) W ℓ L

/-- Definitional unfolding of `zPoints`. -/
theorem zPoints_def {ℓ : ℕ} (𝒳 : Finset V) (L : Grassmannian (ZMod 2) ℓ V) :
    zPoints 𝒳 L = ∑ x ∈ 𝒳, pointIndicator (F := ZMod 2) x ℓ L := by
  rfl

/-- Definitional unfolding of `zHyperplanes`. -/
theorem zHyperplanes_def {ℓ : ℕ} (𝒲 : Finset (Submodule (ZMod 2) V))
    (L : Grassmannian (ZMod 2) ℓ V) :
    zHyperplanes 𝒲 L = ∑ W ∈ 𝒲, hyperplaneIndicator (F := ZMod 2) W ℓ L := by
  rfl

/-- Filtered-cardinality form of `zPoints`. -/
theorem zPoints_eq_card_filter {ℓ : ℕ} (𝒳 : Finset V) (L : Grassmannian (ZMod 2) ℓ V)
    [DecidablePred fun x ↦ x ∈ L.submodule] :
    zPoints 𝒳 L = ((𝒳.filter fun x ↦ x ∈ L.submodule).card : ℝ) := by
  rw [zPoints_def]
  simp_rw [pointIndicator_apply_ite, Finset.sum_boole]

/-- Filtered-cardinality form of `zHyperplanes`. -/
theorem zHyperplanes_eq_card_filter {ℓ : ℕ} (𝒲 : Finset (Submodule (ZMod 2) V))
    (L : Grassmannian (ZMod 2) ℓ V) [DecidablePred fun W ↦ L.submodule ≤ W] :
    zHyperplanes 𝒲 L = ((𝒲.filter fun W ↦ L.submodule ≤ W).card : ℝ) := by
  rw [zHyperplanes_def]
  simp_rw [hyperplaneIndicator_apply_ite, Finset.sum_boole]

/-- Nonnegativity of `zPoints`. -/
theorem zPoints_nonneg {ℓ : ℕ} (𝒳 : Finset V) (L : Grassmannian (ZMod 2) ℓ V) :
    0 ≤ zPoints 𝒳 L :=
  Finset.sum_nonneg fun x _ ↦ by
    rcases pointIndicator_zero_or_one (F := ZMod 2) x ℓ L with h | h <;> linarith

/-- Nonnegativity of `zHyperplanes`. -/
theorem zHyperplanes_nonneg {ℓ : ℕ} (𝒲 : Finset (Submodule (ZMod 2) V))
    (L : Grassmannian (ZMod 2) ℓ V) : 0 ≤ zHyperplanes 𝒲 L :=
  Finset.sum_nonneg fun W _ ↦ by
    rcases hyperplaneIndicator_zero_or_one (F := ZMod 2) W ℓ L with h | h <;> linarith

end MultiplicityAndSecondMoment

section ExpectationAndSecondMoment

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- Expectation of `zPoints 𝒳` for nonzero points $\mathcal{X} \subseteq V \setminus \{0\}$. -/
theorem expect_zPoints {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (𝒳 : Finset V) (hX : ∀ x ∈ 𝒳, x ≠ 0) :
    expect (zPoints (ℓ := ℓ) 𝒳) =
      (𝒳.card : ℝ) * (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) := by
  have heq : zPoints (ℓ := ℓ) 𝒳 = fun L ↦ ∑ x ∈ 𝒳, pointIndicator (F := ZMod 2) x ℓ L :=
    funext fun L ↦ zPoints_def 𝒳 L
  rw [heq, expect_sum_finset]
  have hconst : ∑ x ∈ 𝒳, expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
      pointIndicator (F := ZMod 2) x ℓ L) =
      ∑ _x ∈ 𝒳, ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) :=
    Finset.sum_congr rfl fun x hx ↦ expect_point_indicator hℓ hℓn (hX x hx)
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-- Expectation of `zHyperplanes 𝒲` for hyperplanes $\mathcal{W}$. -/
theorem expect_zHyperplanes {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (𝒲 : Finset (Submodule (ZMod 2) V))
    (hW : ∀ W ∈ 𝒲, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) :
    expect (zHyperplanes (ℓ := ℓ) 𝒲) =
      (𝒲.card : ℝ) *
        (((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
          ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) := by
  have heq : zHyperplanes (ℓ := ℓ) 𝒲 = fun L ↦ ∑ W ∈ 𝒲, hyperplaneIndicator (F := ZMod 2) W ℓ L :=
    funext fun L ↦ zHyperplanes_def 𝒲 L
  rw [heq, expect_sum_finset]
  have hconst : ∑ W ∈ 𝒲, expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
      hyperplaneIndicator (F := ZMod 2) W ℓ L) =
      ∑ _W ∈ 𝒲, ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
        ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) :=
    Finset.sum_congr rfl fun W hWm ↦ expect_hyperplane_indicator hℓn (hW W hWm)
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

private lemma pair_prob_le_sq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ n - 1)) * (((2 : ℝ) ^ m - 2) / ((2 : ℝ) ^ n - 2)) ≤
      ((((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ n - 1))) ^ 2 := by
  have hm2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hmn_pow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hmn
  by_cases hn1 : n = 1
  · subst hn1; have hm1 : m = 1 := by omega
    subst hm1; norm_num
  · have hn2 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp : 0 ≤ ((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ n - 1) := div_nonneg (by linarith) (by linarith)
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ hp
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Second-moment bound for points (`\label{claim:second-moment-bounds}`, first inequality):
$\mathbb{E}[Z_{\mathcal{X}}(L)^2] \le \mathbb{E}[Z_{\mathcal{X}}(L)] +
\mathbb{E}[Z_{\mathcal{X}}(L)]^2$. -/
theorem second_moment_points {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (𝒳 : Finset V) (hX : ∀ x ∈ 𝒳, x ≠ 0) :
    expect (fun L : Grassmannian (ZMod 2) ℓ V ↦ (zPoints (ℓ := ℓ) 𝒳 L) ^ 2) ≤
      expect (zPoints (ℓ := ℓ) 𝒳) + (expect (zPoints (ℓ := ℓ) 𝒳)) ^ 2 := by
  classical
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hz : ∀ L : Grassmannian (ZMod 2) 0 V, zPoints (ℓ := 0) 𝒳 L = 0 := fun L ↦ by
      rw [zPoints_eq_card_filter, Nat.cast_eq_zero, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hbot : L.submodule = ⊥ := L.submodule_eq_bot_iff.mpr rfl
      have hmem := Finset.mem_filter.mp hx
      have hx0 : x = 0 := by
        rw [← Submodule.mem_bot (ZMod 2), ← hbot]
        exact hmem.2
      exact hX x hmem.1 hx0
    simp [hz, expect_def]
  have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
  set p := ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)
  have hex_Z : expect (zPoints (ℓ := ℓ) 𝒳) = (𝒳.card : ℝ) * p :=
    expect_zPoints hℓ hℓn 𝒳 hX
  have hsq : ∀ L : Grassmannian (ZMod 2) ℓ V,
      (zPoints (ℓ := ℓ) 𝒳 L) ^ 2 =
        zPoints (ℓ := ℓ) 𝒳 L +
          ∑ x ∈ 𝒳, ∑ y ∈ 𝒳.erase x,
            (if x ∈ L.submodule ∧ y ∈ L.submodule then (1 : ℝ) else 0) := fun L ↦ by
    rw [zPoints_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp only [Nat.cast_one]
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ x ∈ 𝒳,
        (if x ∈ L.submodule then (1 : ℝ) else 0) * (∑ y ∈ 𝒳, if y ∈ L.submodule then 1 else 0) =
          (if x ∈ L.submodule then (1 : ℝ) else 0) +
            ∑ y ∈ 𝒳.erase x, (if x ∈ L.submodule ∧ y ∈ L.submodule then (1 : ℝ) else 0) :=
      fun x hx ↦ by
        rw [← Finset.add_sum_erase 𝒳 _ hx, mul_add, Finset.mul_sum]
        congr 1
        · by_cases h : x ∈ L.submodule <;> simp [h]
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hxL : x ∈ L.submodule <;> by_cases hyL : y ∈ L.submodule <;> simp [hxL, hyL]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hpair : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳.erase x,
      expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
        if x ∈ L.submodule ∧ y ∈ L.submodule then (1 : ℝ) else 0) ≤ p ^ 2 := by
    intro x hx y hy
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      have hzero : ∀ L : Grassmannian (ZMod 2) 1 V, ¬ (x ∈ L.submodule ∧ y ∈ L.submodule) := by
        intro L ⟨hxL, hyL⟩
        have hle : ZMod 2 ∙ x ≤ L.submodule := (Submodule.span_singleton_le_iff_mem _ _).mpr hxL
        have heq := Submodule.eq_of_le_of_finrank_eq hle
          (by rw [finrank_span_singleton (hX x hx), L.finrank_submodule])
        rw [← heq, Submodule.mem_span_singleton] at hyL
        obtain ⟨c, hc⟩ := hyL
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul] at hc; exact hX y (Finset.mem_erase.mp hy).2 hc.symm
        · rw [one_smul] at hc; exact hxy hc
      have he0 : expect (fun L : Grassmannian (ZMod 2) 1 V ↦
          if x ∈ L.submodule ∧ y ∈ L.submodule then (1 : ℝ) else 0) = 0 := by
        have hpt : ∀ L : Grassmannian (ZMod 2) 1 V,
            (if x ∈ L.submodule ∧ y ∈ L.submodule then (1 : ℝ) else 0) = 0 :=
          fun L ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hzero L)
        simp_rw [hpt, expect_def, Finset.sum_const_zero, mul_zero]
      rw [he0]; exact sq_nonneg _
    · have hℓ2 : 2 ≤ ℓ := by omega
      have hx0 : x ≠ 0 := hX x hx
      have hy0 : y ≠ 0 := hX y (Finset.mem_erase.mp hy).2
      rw [expect_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_grassmannian_two_mem hℓ2 hx0 hy0 hxy, card_grassmannian, ZMod.card 2, mul_comm,
        ← div_eq_mul_inv]
      have hn : Module.finrank (ZMod 2) V ≥ 2 := by omega
      have hr1 := qBinom_step_ratio hℓ hℓn
      have hnum : ((qBinom 2 (Module.finrank (ZMod 2) V - 2) (ℓ - 2) : ℕ) : ℝ) /
          ((qBinom 2 (Module.finrank (ZMod 2) V) ℓ : ℕ) : ℝ) =
          p * (((2 : ℝ) ^ (ℓ - 1) - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) - 1)) := by
        have h2 : qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) * (2 ^ (ℓ - 1) - 1) =
            qBinom 2 (Module.finrank (ZMod 2) V - 2) (ℓ - 2) *
              (2 ^ (Module.finrank (ZMod 2) V - 1) - 1) := by
          simpa [show Module.finrank (ZMod 2) V - 2 + 1 = Module.finrank (ZMod 2) V - 1 by omega,
            show ℓ - 2 + 1 = ℓ - 1 by omega] using
            qBinom_succ_succ_mul_pow_sub_one 2 (a := Module.finrank (ZMod 2) V - 2)
              (b := ℓ - 2) (by omega)
        have ha1 : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_pow _ 2 (by decide)
        have hb1 : 1 ≤ 2 ^ (Module.finrank (ZMod 2) V - 1) := Nat.one_le_pow _ 2 (by decide)
        have h2R : ((qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) : ℕ) : ℝ) *
            ((2 : ℝ) ^ (ℓ - 1) - 1) =
            ((qBinom 2 (Module.finrank (ZMod 2) V - 2) (ℓ - 2) : ℕ) : ℝ) *
              ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) - 1) := by
          have := congrArg (Nat.cast : ℕ → ℝ) h2
          push_cast [ha1, hb1] at this
          exact this
        have hq_pos : (0 : ℝ) < ((qBinom 2 (Module.finrank (ZMod 2) V) ℓ : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.qBinom_pos 2 hℓn)
        have hqp_pos : (0 : ℝ) < ((qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.qBinom_pos 2 (by omega))
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) - 1 := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        dsimp only [p]
        rw [← hr1]
        field_simp
        nlinarith
      rw [hnum]
      have hfactor : ((2 : ℝ) ^ (ℓ - 1) - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) - 1) =
          ((2 : ℝ) ^ ℓ - 2) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 2) := by
        have hpow_l : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
          rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega]
        have hpow_n : (2 : ℝ) ^ (Module.finrank (ZMod 2) V) =
            2 * (2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) := by
          rw [← pow_succ', show Module.finrank (ZMod 2) V - 1 + 1 = Module.finrank (ZMod 2) V by
            omega]
        rw [hpow_l, hpow_n]
        have hden1 : (2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        field_simp
      rw [hfactor]
      exact pair_prob_le_sq hℓ hℓn
  have hexp_sq : expect (fun L : Grassmannian (ZMod 2) ℓ V ↦ (zPoints (ℓ := ℓ) 𝒳 L) ^ 2) =
      expect (zPoints (ℓ := ℓ) 𝒳) +
        ∑ x ∈ 𝒳, ∑ y ∈ 𝒳.erase x,
          expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
            if x ∈ L.submodule ∧ y ∈ L.submodule then (1 : ℝ) else 0) := by
    have hsum_eq : (fun L : Grassmannian (ZMod 2) ℓ V ↦ (zPoints (ℓ := ℓ) 𝒳 L) ^ 2) =
        fun L ↦ zPoints (ℓ := ℓ) 𝒳 L +
          ∑ x ∈ 𝒳, ∑ y ∈ 𝒳.erase x,
            if x ∈ L.submodule ∧ y ∈ L.submodule then (1 : ℝ) else 0 :=
      funext hsq
    rw [hsum_eq, expect_add, expect_sum_finset]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ expect_sum_finset (𝒳.erase x) _
  rw [hexp_sq, hex_Z]
  have hbound : ∑ x ∈ 𝒳, ∑ y ∈ 𝒳.erase x,
      expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
        if x ∈ L.submodule ∧ y ∈ L.submodule then (1 : ℝ) else 0) ≤
      (𝒳.card : ℝ) * (((𝒳.card : ℝ) - 1) * p ^ 2) := by
    calc ∑ x ∈ 𝒳, ∑ y ∈ 𝒳.erase x, _
        ≤ ∑ x ∈ 𝒳, ∑ _y ∈ 𝒳.erase x, p ^ 2 :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpair x hx y hy
      _ = ∑ x ∈ 𝒳, ((𝒳.erase x).card : ℝ) * p ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ _x ∈ 𝒳, ((𝒳.card : ℝ) - 1) * p ^ 2 := Finset.sum_congr rfl fun x hx ↦ by
          rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
      _ = (𝒳.card : ℝ) * (((𝒳.card : ℝ) - 1) * p ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hle_sq : (𝒳.card : ℝ) * (((𝒳.card : ℝ) - 1) * p ^ 2) ≤ ((𝒳.card : ℝ) * p) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) 𝒳.card, sq_nonneg p]
  linarith

/-- Second-moment bound for hyperplanes (`\label{claim:second-moment-bounds}`, second inequality):
$\mathbb{E}[Z_{\mathcal{W}}(L)^2] \le \mathbb{E}[Z_{\mathcal{W}}(L)] +
\mathbb{E}[Z_{\mathcal{W}}(L)]^2$. -/
theorem second_moment_hyperplanes {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (𝒲 : Finset (Submodule (ZMod 2) V))
    (hW : ∀ W ∈ 𝒲, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) :
    expect (fun L : Grassmannian (ZMod 2) ℓ V ↦ (zHyperplanes (ℓ := ℓ) 𝒲 L) ^ 2) ≤
      expect (zHyperplanes (ℓ := ℓ) 𝒲) + (expect (zHyperplanes (ℓ := ℓ) 𝒲)) ^ 2 := by
  classical
  by_cases hn0 : Module.finrank (ZMod 2) V = 0
  · have h𝒲0 : 𝒲 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun W hWm ↦ by
      have := hW W hWm; omega
    subst h𝒲0
    simp [zHyperplanes_def, expect_def]
  have hn : 1 ≤ Module.finrank (ZMod 2) V := Nat.pos_of_ne_zero hn0
  set q := ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
    ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)
  have hex_Z : expect (zHyperplanes (ℓ := ℓ) 𝒲) = (𝒲.card : ℝ) * q :=
    expect_zHyperplanes hℓn 𝒲 hW
  have hsq : ∀ L : Grassmannian (ZMod 2) ℓ V,
      (zHyperplanes (ℓ := ℓ) 𝒲 L) ^ 2 =
        zHyperplanes (ℓ := ℓ) 𝒲 L +
          ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲.erase W₁,
            (if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) :=
    fun L ↦ by
      rw [zHyperplanes_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp only [Nat.cast_one]
      rw [sq, Finset.sum_mul]
      have hsplit : ∀ W₁ ∈ 𝒲,
          (if L.submodule ≤ W₁ then (1 : ℝ) else 0) *
              (∑ W₂ ∈ 𝒲, if L.submodule ≤ W₂ then 1 else 0) =
            (if L.submodule ≤ W₁ then (1 : ℝ) else 0) +
              ∑ W₂ ∈ 𝒲.erase W₁,
                (if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) :=
        fun W₁ hW₁ ↦ by
          rw [← Finset.add_sum_erase 𝒲 _ hW₁, mul_add, Finset.mul_sum]
          congr 1
          · by_cases h : L.submodule ≤ W₁ <;> simp [h]
          · refine Finset.sum_congr rfl fun W₂ _ ↦ ?_
            by_cases h1 : L.submodule ≤ W₁ <;> by_cases h2 : L.submodule ≤ W₂ <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hpair : ∀ W₁ ∈ 𝒲, ∀ W₂ ∈ 𝒲.erase W₁,
      expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
        if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) ≤ q ^ 2 := by
    intro W₁ hW₁ W₂ hW₂
    have hne : W₁ ≠ W₂ := (Finset.mem_erase.mp hW₂).1.symm
    have hW₁' := hW W₁ hW₁
    have hW₂' := hW W₂ (Finset.mem_erase.mp hW₂).2
    by_cases hm0 : Module.finrank (ZMod 2) V - ℓ = 0
    · have hℓ_eq : ℓ = Module.finrank (ZMod 2) V := by omega
      have hzero : ∀ L : Grassmannian (ZMod 2) ℓ V, ¬ (L.submodule ≤ W₁ ∧ L.submodule ≤ W₂) := by
        intro L ⟨hle, _⟩
        have := Submodule.finrank_mono hle
        rw [L.finrank_submodule, hℓ_eq] at this
        omega
      have he0 : expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
          if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) = 0 := by
        have hpt : ∀ L : Grassmannian (ZMod 2) ℓ V,
            (if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) = 0 :=
          fun L ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hzero L)
        simp_rw [hpt, expect_def, Finset.sum_const_zero, mul_zero]
      rw [he0]; exact sq_nonneg _
    · by_cases hm1 : Module.finrank (ZMod 2) V - ℓ = 1
      · have hzero : ∀ L : Grassmannian (ZMod 2) ℓ V, ¬ (L.submodule ≤ W₁ ∧ L.submodule ≤ W₂) := by
          intro L ⟨hle₁, hle₂⟩
          have e1 := Submodule.eq_of_le_of_finrank_eq hle₁
            (by rw [L.finrank_submodule]; omega)
          have e2 := Submodule.eq_of_le_of_finrank_eq hle₂
            (by rw [L.finrank_submodule]; omega)
          exact hne (e1.symm.trans e2)
        have he0 : expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
            if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) = 0 := by
          have hpt : ∀ L : Grassmannian (ZMod 2) ℓ V,
              (if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) = 0 :=
            fun L ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hzero L)
          simp_rw [hpt, expect_def, Finset.sum_const_zero, mul_zero]
        rw [he0]; exact sq_nonneg _
      · have hm2 : 2 ≤ Module.finrank (ZMod 2) V - ℓ := by omega
        have hlt2 : ℓ ≤ Module.finrank (ZMod 2) V - 2 := by omega
        have heq_card : (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
            L.submodule ≤ W₁ ∧ L.submodule ≤ W₂).card =
            qBinom 2 (Module.finrank (ZMod 2) V - 2) ℓ :=
          card_grassmannian_le_two_hyperplanes hW₁' hW₂' hne
        have hval : expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
            if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) =
            ((qBinom 2 (Module.finrank (ZMod 2) V - 2) ℓ : ℕ) : ℝ) /
              ((qBinom 2 (Module.finrank (ZMod 2) V) ℓ : ℕ) : ℝ) := by
          rw [expect_def]
          have hf1 : ∑ L : Grassmannian (ZMod 2) ℓ V,
              (if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦
                L.submodule ≤ W₁ ∧ L.submodule ≤ W₂).card : ℝ) := by
            rw [Finset.sum_boole]
          rw [hf1, heq_card, card_grassmannian, ZMod.card 2, mul_comm, div_eq_mul_inv]
        rw [hval]
        set m := Module.finrank (ZMod 2) V - ℓ
        set n := Module.finrank (ZMod 2) V
        have hq_sym2 : qBinom 2 (n - 2) ℓ = qBinom 2 (n - 2) (m - 2) := by
          simpa [show n - 2 - ℓ = m - 2 by omega] using (qBinom_symm 2 hlt2).symm
        have hq_sym3 : qBinom 2 (n - 1) ℓ = qBinom 2 (n - 1) (m - 1) := by
          simpa [show n - 1 - ℓ = m - 1 by omega] using
            (qBinom_symm 2 (show ℓ ≤ n - 1 by omega)).symm
        have h2 : qBinom 2 (n - 1) (m - 1) * (2 ^ (m - 1) - 1) =
            qBinom 2 (n - 2) (m - 2) * (2 ^ (n - 1) - 1) := by
          simpa [show n - 2 + 1 = n - 1 by omega, show m - 2 + 1 = m - 1 by omega] using
            qBinom_succ_succ_mul_pow_sub_one 2 (a := n - 2) (b := m - 2) (by omega)
        have ha1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by decide)
        have hb1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by decide)
        have h2R : ((qBinom 2 (n - 1) (m - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) - 1) =
            ((qBinom 2 (n - 2) (m - 2) : ℕ) : ℝ) * ((2 : ℝ) ^ (n - 1) - 1) := by
          have := congrArg (Nat.cast : ℕ → ℝ) h2
          push_cast [ha1, hb1] at this
          exact this
        have hqn : (0 : ℝ) < ((qBinom 2 n ℓ : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.qBinom_pos 2 hℓn)
        have hqm : (0 : ℝ) < ((qBinom 2 (n - 1) (m - 1) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.qBinom_pos 2 (by omega))
        have hr_eq := qBinom_le_hyperplane_ratio hℓn hn
        rw [hq_sym3] at hr_eq
        have hnum : ((qBinom 2 (n - 2) ℓ : ℕ) : ℝ) / ((qBinom 2 n ℓ : ℕ) : ℝ) =
            q * (((2 : ℝ) ^ (m - 1) - 1) / ((2 : ℝ) ^ (n - 1) - 1)) := by
          dsimp only [q]
          rw [hq_sym2, ← hr_eq]
          have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) - 1 := by
            have : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          field_simp
          nlinarith
        rw [hnum]
        have hfactor : ((2 : ℝ) ^ (m - 1) - 1) / ((2 : ℝ) ^ (n - 1) - 1) =
            ((2 : ℝ) ^ m - 2) / ((2 : ℝ) ^ n - 2) := by
          have hpow_m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            rw [← pow_succ', show m - 1 + 1 = m by omega]
          have hpow_n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
            rw [← pow_succ', show n - 1 + 1 = n by omega]
          rw [hpow_m, hpow_n]
          have hden1 : (2 : ℝ) ^ (n - 1) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          field_simp
        rw [hfactor]
        exact pair_prob_le_sq (by omega) (by omega)
  have hexp_sq : expect (fun L : Grassmannian (ZMod 2) ℓ V ↦ (zHyperplanes (ℓ := ℓ) 𝒲 L) ^ 2) =
      expect (zHyperplanes (ℓ := ℓ) 𝒲) +
        ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲.erase W₁,
          expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
            if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) := by
    have hsum_eq : (fun L : Grassmannian (ZMod 2) ℓ V ↦ (zHyperplanes (ℓ := ℓ) 𝒲 L) ^ 2) =
        fun L ↦ zHyperplanes (ℓ := ℓ) 𝒲 L +
          ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲.erase W₁,
            if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0 :=
      funext hsq
    rw [hsum_eq, expect_add, expect_sum_finset]
    congr 1
    exact Finset.sum_congr rfl fun W₁ _ ↦ expect_sum_finset (𝒲.erase W₁) _
  rw [hexp_sq, hex_Z]
  have hbound : ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲.erase W₁,
      expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
        if L.submodule ≤ W₁ ∧ L.submodule ≤ W₂ then (1 : ℝ) else 0) ≤
      (𝒲.card : ℝ) * (((𝒲.card : ℝ) - 1) * q ^ 2) := by
    calc ∑ W₁ ∈ 𝒲, ∑ W₂ ∈ 𝒲.erase W₁, _
        ≤ ∑ W₁ ∈ 𝒲, ∑ _W₂ ∈ 𝒲.erase W₁, q ^ 2 :=
          Finset.sum_le_sum fun W₁ hW₁ ↦ Finset.sum_le_sum fun W₂ hW₂ ↦ hpair W₁ hW₁ W₂ hW₂
      _ = ∑ W₁ ∈ 𝒲, ((𝒲.erase W₁).card : ℝ) * q ^ 2 :=
          Finset.sum_congr rfl fun W₁ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ _W₁ ∈ 𝒲, ((𝒲.card : ℝ) - 1) * q ^ 2 := Finset.sum_congr rfl fun W₁ hW₁ ↦ by
          rw [Finset.card_erase_of_mem hW₁, Nat.cast_sub (Finset.card_pos.mpr ⟨W₁, hW₁⟩),
            Nat.cast_one]
      _ = (𝒲.card : ℝ) * (((𝒲.card : ℝ) - 1) * q ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hle_sq : (𝒲.card : ℝ) * (((𝒲.card : ℝ) - 1) * q ^ 2) ≤ ((𝒲.card : ℝ) * q) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) 𝒲.card, sq_nonneg q]
  linarith

end ExpectationAndSecondMoment

end CountingAndSecondMoment

end Papers.arxiv_2608_11320
