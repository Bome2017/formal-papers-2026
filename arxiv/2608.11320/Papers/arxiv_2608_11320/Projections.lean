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

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannAdjacency
public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannDuality
public import Papers.arxiv_2608_11320.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases

/-!
# Degree-1 Orthogonal Projections, Harmonic Basis, and Grassmann Poincaré Inequality

This module develops the degree-$\le 1$, degree-$1$, and degree-$0$ orthogonal projections on the
binary Grassmann scheme $\mathcal{G}_\ell(V)$ (`projLeOne`, `projEqOne`, `projEqZero`), the
zero-sum point-indicator spanning characterization of $J_{= 1}$, and the Grassmann Poincaré
inequality (`poincare_grassmann`, corresponding to `\label{fact:poincare}`).

## Main declarations

- `Papers.arxiv_2608_11320.projLeOne`, `Papers.arxiv_2608_11320.projEqOne`,
  `Papers.arxiv_2608_11320.projEqZero`: orthogonal projections onto $J_{\le 1}$, $J_{= 1}$, and
  $J_{= 0}$.
- `Papers.arxiv_2608_11320.exists_eq_sum_pointIndicator_of_mem_harmonicSubspace_one`: every
  element of $J_{= 1}$ is a zero-sum linear combination of nonzero point indicators.
- `Papers.arxiv_2608_11320.poincare_grassmann`: Grassmann Poincaré inequality
  $\frac{1}{2}\mathrm{var}(f) \le \langle f, (I - T_{\mathsf{Gr}}) f \rangle$.

## Source correspondence

- `main.tex` (`arXiv:2608.11320v1`):
  - Section 1.1 (`main.tex:119-121`): `projLeOne`.
  - Section 2 (`main.tex:199-207`): `projEqZero`, `projEqOne`, `poincare_grassmann`.
  - Appendix A.1 (`main.tex:805-808`):
    `exists_eq_sum_pointIndicator_of_mem_harmonicSubspace_one`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_11320

open scoped BigOperators Finset
open GrassmannScheme

section ProjectionsAndPoincare

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [left; right] <;> rfl

/-- Orthogonal projection $P_{\le 1}$ onto the degree-$\le 1$ inclusion subspace
`GrassmannScheme.inclSubspace ℓ 1`. -/
def projLeOne (ℓ : ℕ) : Space (ZMod 2) V ℓ →ₗ[ℝ] Space (ZMod 2) V ℓ :=
  (inclSubspace (F := ZMod 2) (V := V) ℓ 1).starProjection

/-- Orthogonal projection $P_{= 1}$ onto the degree-$1$ harmonic subspace
`GrassmannScheme.harmonicSubspace ℓ 1`. -/
def projEqOne (ℓ : ℕ) : Space (ZMod 2) V ℓ →ₗ[ℝ] Space (ZMod 2) V ℓ :=
  (harmonicSubspace (F := ZMod 2) (V := V) ℓ 1).starProjection

/-- Orthogonal projection $P_{= 0}$ onto the constant subspace
`GrassmannScheme.harmonicSubspace ℓ 0`. -/
def projEqZero (ℓ : ℕ) : Space (ZMod 2) V ℓ →ₗ[ℝ] Space (ZMod 2) V ℓ :=
  (harmonicSubspace (F := ZMod 2) (V := V) ℓ 0).starProjection

/-- Definitional unfolding of `projLeOne`. -/
theorem projLeOne_def (ℓ : ℕ) :
    projLeOne (V := V) ℓ = (inclSubspace (F := ZMod 2) (V := V) ℓ 1).starProjection := by
  rfl

/-- Definitional unfolding of `projEqOne`. -/
theorem projEqOne_def (ℓ : ℕ) :
    projEqOne (V := V) ℓ = (harmonicSubspace (F := ZMod 2) (V := V) ℓ 1).starProjection := by
  rfl

/-- Definitional unfolding of `projEqZero`. -/
theorem projEqZero_def (ℓ : ℕ) :
    projEqZero (V := V) ℓ = (harmonicSubspace (F := ZMod 2) (V := V) ℓ 0).starProjection := by
  rfl

/-- `projLeOne ℓ f` belongs to `inclSubspace ℓ 1`. -/
theorem projLeOne_mem {ℓ : ℕ} (f : Space (ZMod 2) V ℓ) :
    projLeOne ℓ f ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1 :=
  (inclSubspace (F := ZMod 2) (V := V) ℓ 1).starProjection_apply_mem f

/-- `projEqOne ℓ f` belongs to `harmonicSubspace ℓ 1`. -/
theorem projEqOne_mem {ℓ : ℕ} (f : Space (ZMod 2) V ℓ) :
    projEqOne ℓ f ∈ harmonicSubspace (F := ZMod 2) (V := V) ℓ 1 :=
  (harmonicSubspace (F := ZMod 2) (V := V) ℓ 1).starProjection_apply_mem f

/-- `projEqZero ℓ f` belongs to `harmonicSubspace ℓ 0`. -/
theorem projEqZero_mem {ℓ : ℕ} (f : Space (ZMod 2) V ℓ) :
    projEqZero ℓ f ∈ harmonicSubspace (F := ZMod 2) (V := V) ℓ 0 :=
  (harmonicSubspace (F := ZMod 2) (V := V) ℓ 0).starProjection_apply_mem f

/-- `projLeOne ℓ` acts as the identity on `inclSubspace ℓ 1`. -/
theorem projLeOne_eq_self_of_mem {ℓ : ℕ} {g : Space (ZMod 2) V ℓ}
    (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) : projLeOne ℓ g = g :=
  Submodule.starProjection_eq_self_iff.mpr hg

/-- Self-adjointness of `projLeOne ℓ` under `probInner`. -/
theorem probInner_projLeOne_left {ℓ : ℕ} (f g : Space (ZMod 2) V ℓ) :
    probInner (projLeOne ℓ f) g = probInner f (projLeOne ℓ g) := by
  rw [probInner_eq_card_inv_mul_inner, probInner_eq_card_inv_mul_inner]
  congr 1
  exact Submodule.inner_starProjection_left_eq_right _ f g

/-- `projLeOne ℓ` commutes with Boolean complementation $f \mapsto \mathbf{1} - f$ for
`1 ≤ ℓ`. -/
theorem projLeOne_one_sub {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (f : Space (ZMod 2) V ℓ) :
    projLeOne ℓ (WithLp.toLp 2 fun L ↦ 1 - f L) =
      WithLp.toLp 2 fun L ↦ 1 - projLeOne ℓ f L := by
  let ones : Space (ZMod 2) V ℓ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have heq : (WithLp.toLp 2 fun L ↦ 1 - f L) = ones - f := by ext L; rfl
  have h1 : ones ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1 :=
    const_mem_inclSubspace_one hℓ 1
  rw [heq, map_sub, projLeOne_eq_self_of_mem h1]
  ext L; rfl

/-- Explicit constant form of `projEqZero ℓ f` when $\ell \le \dim V$. -/
theorem projEqZero_eq_const {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Space (ZMod 2) V ℓ) :
    projEqZero ℓ f = WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ V ↦ expect ⇑f := by
  let cvec : Space (ZMod 2) V ℓ := WithLp.toLp 2 fun _ ↦ expect ⇑f
  have hc_mem : cvec ∈ harmonicSubspace (F := ZMod 2) (V := V) ℓ 0 := by
    rw [harmonicSubspace_zero, mem_inclSubspace_zero_iff]
    exact ⟨expect ⇑f, fun _ ↦ rfl⟩
  have horth : f - cvec ∈ (harmonicSubspace (F := ZMod 2) (V := V) ℓ 0)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [harmonicSubspace_zero, mem_inclSubspace_zero_iff] at hu
    obtain ⟨c, hc⟩ := hu
    rw [inner_space_eq_sum]
    have hsum : ∑ L : Grassmannian (ZMod 2) ℓ V, (f - cvec) L * u L =
        c * ∑ L : Grassmannian (ZMod 2) ℓ V, (f L - expect ⇑f) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [PiLp.sub_apply, hc L]
      change (f L - expect ⇑f) * c = c * (f L - expect ⇑f)
      ring
    have hzero : ∑ L : Grassmannian (ZMod 2) ℓ V, (f L - expect ⇑f) = 0 := by
      have hexp : expect (fun L ↦ f L - expect ⇑f) = 0 := by
        rw [expect_sub, expect_const hℓn, sub_self]
      rw [expect_def, mul_eq_zero] at hexp
      exact hexp.resolve_left (inv_ne_zero (card_grassmannian_pos_real hℓn).ne')
    rw [hsum, hzero, mul_zero]
  exact Submodule.eq_starProjection_of_mem_orthogonal hc_mem horth

/-- Variance identity $\|f - P_{= 0} f\|_2^2 = \mathrm{var}(f)$ for $\ell \le \dim V$. -/
theorem l2NormSq_sub_projEqZero {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Space (ZMod 2) V ℓ) :
    l2NormSq ⇑(f - projEqZero ℓ f) = variance ⇑f := by
  rw [projEqZero_eq_const hℓn f, variance_def, l2NormSq_def]
  congr 1

/-- Orthogonal decomposition $P_{\le 1} f = P_{= 0} f + P_{= 1} f$ for $1 \le \ell$. -/
theorem projLeOne_eq_projEqZero_add_projEqOne {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (f : Space (ZMod 2) V ℓ) :
    projLeOne ℓ f = projEqZero ℓ f + projEqOne ℓ f := by
  have hmem : projEqZero ℓ f + projEqOne ℓ f ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1 := by
    refine Submodule.add_mem _ ?_ (harmonicSubspace_le_inclSubspace ℓ 1 (projEqOne_mem f))
    exact inclSubspace_mono (Nat.zero_le 1) hℓ
      (harmonicSubspace_zero (F := ZMod 2) (V := V) ℓ ▸ projEqZero_mem f)
  have horth : f - (projEqZero ℓ f + projEqOne ℓ f) ∈
      (inclSubspace (F := ZMod 2) (V := V) ℓ 1)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨g, hg_mem, hg_sum⟩ := exists_harmonic_sum_of_mem_inclSubspace hℓ hu
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hg_sum
    have hg0 : g 0 ∈ harmonicSubspace (F := ZMod 2) (V := V) ℓ 0 := hg_mem 0 (Nat.zero_le 1)
    have hg1 : g 1 ∈ harmonicSubspace (F := ZMod 2) (V := V) ℓ 1 := hg_mem 1 le_rfl
    have h00 : @inner ℝ (Space (ZMod 2) V ℓ) _ (f - projEqZero ℓ f) (g 0) = 0 :=
      (Submodule.mem_orthogonal' _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal f) _ hg0
    have h11 : @inner ℝ (Space (ZMod 2) V ℓ) _ (f - projEqOne ℓ f) (g 1) = 0 :=
      (Submodule.mem_orthogonal' _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal f) _ hg1
    have h01 : @inner ℝ (Space (ZMod 2) V ℓ) _ (projEqZero ℓ f) (g 1) = 0 :=
      harmonicSubspace_orthogonal (Nat.zero_le ℓ) hℓ (by decide) (projEqZero_mem f) hg1
    have h10 : @inner ℝ (Space (ZMod 2) V ℓ) _ (projEqOne ℓ f) (g 0) = 0 :=
      harmonicSubspace_orthogonal hℓ (Nat.zero_le ℓ) (by decide) (projEqOne_mem f) hg0
    rw [hg_sum, inner_add_right]
    have hl :
        @inner ℝ (Space (ZMod 2) V ℓ) _ (f - (projEqZero ℓ f + projEqOne ℓ f)) (g 0) = 0 := by
      have : f - (projEqZero ℓ f + projEqOne ℓ f) = (f - projEqZero ℓ f) - projEqOne ℓ f := by
        abel
      rw [this, inner_sub_left, h00, h10, sub_zero]
    have hr :
        @inner ℝ (Space (ZMod 2) V ℓ) _ (f - (projEqZero ℓ f + projEqOne ℓ f)) (g 1) = 0 := by
      have : f - (projEqZero ℓ f + projEqOne ℓ f) = (f - projEqOne ℓ f) - projEqZero ℓ f := by
        abel
      rw [this, inner_sub_left, h11, h01, sub_zero]
    rw [hl, hr, add_zero]
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

/-- Orthogonality of $P_{\le 1} f$: $\|P_{\le 1} f\|_2^2 = \mathbb{E}[f]^2 + \|P_{= 1} f\|_2^2$. -/
theorem l2NormSq_projLeOne_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Space (ZMod 2) V ℓ) :
    l2NormSq ⇑(projLeOne ℓ f) = (expect ⇑f) ^ 2 + l2NormSq ⇑(projEqOne ℓ f) := by
  rw [projLeOne_eq_projEqZero_add_projEqOne hℓ f, l2NormSq_eq_probInner_self, probInner_add_left,
    probInner_add_right, probInner_add_right]
  have horth : probInner (projEqZero ℓ f) (projEqOne ℓ f) = 0 := by
    have hor := harmonicSubspace_orthogonal (Nat.zero_le ℓ) hℓ (by decide)
      (projEqZero_mem f) (projEqOne_mem f)
    rw [probInner_eq_card_inv_mul_inner, hor, mul_zero]
  have hcomm : probInner (projEqOne ℓ f) (projEqZero ℓ f) = 0 := by
    rw [probInner_comm, horth]
  have hp0 : probInner (projEqZero ℓ f) (projEqZero ℓ f) = (expect ⇑f) ^ 2 := by
    rw [probInner_def, projEqZero_eq_const hℓn f]
    have heq : (fun L : Grassmannian (ZMod 2) ℓ V ↦
        (WithLp.toLp 2 fun _ ↦ expect ⇑f) L * (WithLp.toLp 2 fun _ ↦ expect ⇑f) L) =
        fun _ ↦ (expect ⇑f) ^ 2 := by
      ext L; change expect ⇑f * expect ⇑f = (expect ⇑f) ^ 2; ring
    rw [heq, expect_const hℓn]
  rw [horth, hcomm, hp0, ← l2NormSq_eq_probInner_self]
  ring

/-- Projection energy bound: $\|P_{\le 1} f\|_2^2 \le \|f\|_2^2$. -/
theorem l2NormSq_projLeOne_le {ℓ : ℕ} (f : Space (ZMod 2) V ℓ) :
    l2NormSq ⇑(projLeOne ℓ f) ≤ l2NormSq ⇑f := by
  rw [l2NormSq_eq_card_inv_mul_norm_sq, l2NormSq_eq_card_inv_mul_norm_sq]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hnorm : ‖projLeOne ℓ f‖ ≤ ‖f‖ := Submodule.norm_starProjection_apply_le _ f
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Best $L^2$ approximation in $J_{\le 1}$: $\|f - P_{\le 1} f\|_2^2 \le \|f - g\|_2^2$ for
every $g \in J_{\le 1}$. -/
theorem l2NormSq_sub_projLeOne_le {ℓ : ℕ} {f g : Space (ZMod 2) V ℓ}
    (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) :
    l2NormSq ⇑(f - projLeOne ℓ f) ≤ l2NormSq ⇑(f - g) := by
  rw [l2NormSq_eq_card_inv_mul_norm_sq, l2NormSq_eq_card_inv_mul_norm_sq]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hmin := Submodule.dist_starProjection_eq_infDist
    (inclSubspace (F := ZMod 2) (V := V) ℓ 1) f
  have hle : Metric.infDist f (inclSubspace (F := ZMod 2) (V := V) ℓ 1 : Set _) ≤ dist f g :=
    Metric.infDist_le_dist_of_mem hg
  rw [← hmin, dist_eq_norm, dist_eq_norm] at hle
  rw [projLeOne_def]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Every element $g \in J_{= 1}$ ($1 \le \ell \le \dim V$) is a zero-sum linear combination of
nonzero point indicators $\sum_{x \in s} \alpha_x \mathbf{1}_{x \in \cdot}$ over a finite set
$s \subseteq V \setminus \{0\}$. -/
theorem exists_eq_sum_pointIndicator_of_mem_harmonicSubspace_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓn : ℓ ≤ Module.finrank (ZMod 2) V) {g : Space (ZMod 2) V ℓ}
    (hg : g ∈ harmonicSubspace (F := ZMod 2) (V := V) ℓ 1) :
    ∃ (s : Finset V) (α : V → ℝ),
      (∀ x ∈ s, x ≠ 0) ∧
      (∀ x : V, x ≠ 0 → x ∈ s) ∧
      (∑ x ∈ s, α x = 0) ∧
      g = ∑ x ∈ s, α x • pointIndicator (F := ZMod 2) x ℓ := by
  classical
  have hg1 : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1 :=
    harmonicSubspace_le_inclSubspace ℓ 1 hg
  obtain ⟨w, hw⟩ := mem_inclSubspace_iff.mp hg1
  let s : Finset V := Finset.univ.erase 0
  have hs_ne : ∀ x ∈ s, x ≠ 0 := fun x hx ↦ (Finset.mem_erase.mp hx).1
  have hs_all : ∀ x : V, x ≠ 0 → x ∈ s := fun x hx ↦ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
  let lineOf : {x : V // x ≠ 0} → Grassmannian (ZMod 2) 1 V := fun x ↦
    ⟨ZMod 2 ∙ x.1, Module.Finite.of_finite, finrank_span_singleton x.2⟩
  have hbij : Function.Bijective lineOf := by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun L ↦ ?_⟩
    · have hmem : x.1 ∈ (lineOf y).submodule := by
        rw [← hxy]; exact Submodule.mem_span_singleton_self x.1
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [zero_smul] at hc; exact absurd hc.symm x.2
      · rw [one_smul] at hc; exact hc.symm
    · obtain ⟨v, hvL, hv0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (L.submodule_ne_bot_of_one_le le_rfl)
      refine ⟨⟨v, hv0⟩, Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL))
        (by rw [(lineOf ⟨v, hv0⟩).finrank_submodule, L.finrank_submodule]))⟩
  let eqv : {x : V // x ≠ 0} ≃ Grassmannian (ZMod 2) 1 V := Equiv.ofBijective lineOf hbij
  let α : V → ℝ := fun x ↦ if hx : x ≠ 0 then w (eqv ⟨x, hx⟩) else 0
  have hattach : ∀ (k : ℕ) (f : V → Space (ZMod 2) V k),
      (∑ x ∈ s, f x) = ∑ x : {x : V // x ≠ 0}, f x.1 := fun k f ↦ by
    refine Finset.sum_bij (fun x hx ↦ ⟨x, hs_ne x hx⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x _ ↦ ⟨x.1, hs_all x.1 x.2, rfl⟩) (fun _ _ ↦ rfl)
  have hw_eq : w = ∑ x ∈ s, α x • pointIndicator (F := ZMod 2) x 1 := by
    rw [hattach 1 (fun x ↦ α x • pointIndicator (F := ZMod 2) x 1)]
    ext L
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← eqv.apply_symm_apply L, Finset.sum_eq_single (eqv.symm L)]
    · rw [pointIndicator_apply_of_mem]
      · simp [α, (eqv.symm L).2]
      · exact Submodule.mem_span_singleton_self _
    · intro x _ hxne
      rw [pointIndicator_apply_of_notMem, mul_zero]
      intro hmem
      apply hxne
      apply eqv.injective
      apply Grassmannian.ext
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        (by rw [Grassmannian.finrank_submodule, Grassmannian.finrank_submodule])
    · intro h; exact absurd (Finset.mem_univ _) h
  have hg_sum : g = ∑ x ∈ s, α x • pointIndicator (F := ZMod 2) x ℓ := by
    rw [← hw, hw_eq, map_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [map_smul, pointIndicator_eq_inclOpAdj (hs_ne x hx) ℓ]
  have hsum_alpha : ∑ x ∈ s, α x = 0 := by
    have horth : @inner ℝ (Space (ZMod 2) V ℓ) _ g
        (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ V ↦ (1 : ℝ)) = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hg.2 _ (mem_inclSubspace_zero_iff.mpr ⟨1, fun _ ↦ rfl⟩)
    rw [inner_space_eq_sum] at horth
    have hinner_pt : ∀ x ∈ s,
        ∑ A : Grassmannian (ZMod 2) ℓ V, pointIndicator (F := ZMod 2) x ℓ A =
          ((qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) : ℕ) : ℝ) := fun x hx ↦ by
      have hx0 := hs_ne x hx
      have hsub : (Finset.univ.filter fun A : Grassmannian (ZMod 2) ℓ V ↦
          x ∈ A.submodule).card = qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) := by
        have hflt : (Finset.univ.filter fun A : Grassmannian (ZMod 2) ℓ V ↦
            x ∈ A.submodule).card =
            (Finset.univ.filter fun A : Submodule (ZMod 2) V ↦
              (ZMod 2 ∙ x) ≤ A ∧ A ≤ ⊤ ∧ Module.finrank (ZMod 2) A =
                Module.finrank (ZMod 2) (ZMod 2 ∙ x) + (ℓ - 1)).card := by
          refine Finset.card_bij (fun A _ ↦ A.submodule)
            (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Submodule.span_singleton_le_iff_mem _ _).mpr (Finset.mem_filter.mp hA).2, le_top,
              by rw [A.finrank_submodule, finrank_span_singleton hx0]; omega⟩)
            (fun _ _ _ _ h ↦ Grassmannian.ext h)
            (fun S hS ↦ ⟨⟨S, Module.Finite.of_finite, by
              have h := (Finset.mem_filter.mp hS).2.2.2
              rw [finrank_span_singleton hx0] at h; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Submodule.span_singleton_le_iff_mem _ _).mp (Finset.mem_filter.mp hS).2.1⟩, rfl⟩)
        rw [hflt, Submodule.card_le_and_le_and_finrank_eq le_top (ℓ - 1), finrank_top,
          finrank_span_singleton hx0, ZMod.card 2]
      calc ∑ A : Grassmannian (ZMod 2) ℓ V, pointIndicator (F := ZMod 2) x ℓ A
          = ∑ A ∈ Finset.univ.filter (fun A : Grassmannian (ZMod 2) ℓ V ↦ x ∈ A.submodule),
              (1 : ℝ) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun A _ ↦ by rw [pointIndicator_apply_ite]
        _ = ((Finset.univ.filter fun A : Grassmannian (ZMod 2) ℓ V ↦
              x ∈ A.submodule).card : ℝ) := by simp
        _ = ((qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) : ℕ) : ℝ) := by rw [hsub]
    have hq_pos : (0 : ℝ) < ((qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.qBinom_pos 2 (by omega))
    have hcalc : ∑ A : Grassmannian (ZMod 2) ℓ V,
        g A * (WithLp.toLp 2 fun _ : Grassmannian (ZMod 2) ℓ V ↦ (1 : ℝ)) A =
        ((qBinom 2 (Module.finrank (ZMod 2) V - 1) (ℓ - 1) : ℕ) : ℝ) * ∑ x ∈ s, α x := by
      rw [hg_sum]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
      change ∑ A : Grassmannian (ZMod 2) ℓ V,
        ∑ x ∈ s, α x * pointIndicator (F := ZMod 2) x ℓ A = _
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Finset.mul_sum, hinner_pt x hx, mul_comm]
    rw [hcalc, mul_eq_zero] at horth
    exact horth.resolve_left hq_pos.ne'
  exact ⟨s, α, hs_ne, hs_all, hsum_alpha, hg_sum⟩

/-- Grassmann Poincaré inequality: $\langle f, (I - T) f \rangle \ge \frac{1}{2} \mathrm{var}(f)$.
Corresponds to Fact `fact:poincare` (`main.tex:204-207`). -/
theorem poincare_grassmann {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V)
    (f : Space (ZMod 2) V ℓ) :
    (1 / 2 : ℝ) * variance ⇑f ≤ probInner f (f - normAdjOp (F := ZMod 2) (V := V) ℓ f) := by
  have hpo := poincare_normAdjOp (F := ZMod 2) (V := V) ℓ f
  have hproj : (harmonicSubspace (F := ZMod 2) (V := V) ℓ 0).starProjection f =
      projEqZero ℓ f := rfl
  have hnorm_sub : (Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ *
      ‖f - projEqZero ℓ f‖ ^ 2 = variance ⇑f := by
    rw [← l2NormSq_eq_card_inv_mul_norm_sq, l2NormSq_sub_projEqZero hℓn]
  have hinner_eq : (Fintype.card (Grassmannian (ZMod 2) ℓ V) : ℝ)⁻¹ *
      @inner ℝ (Space (ZMod 2) V ℓ) _ f (f - normAdjOp ℓ f) =
      probInner f (f - normAdjOp ℓ f) :=
    (probInner_eq_card_inv_mul_inner f (f - normAdjOp ℓ f)).symm
  rw [hproj] at hpo
  have hscaled := mul_le_mul_of_nonneg_left hpo
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (Grassmannian (ZMod 2) ℓ V))))
  rw [← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, hnorm_sub, hinner_eq] at hscaled
  exact hscaled

end ProjectionsAndPoincare

end Papers.arxiv_2608_11320
