module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Bec, Thomas Le Corre, Aurélien
   Garivier, "On Minimum Divergence for Distribution Reconstruction", arXiv:2610.21872,
   https://arxiv.org/abs/2610.21872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21872.Defs

import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Non-Degenerate Anchors, Anchored Lagrange Identity, and Affine Relation

Formalization of Section 4 (`\label{s:Proof}`, lines 749–967) of Justin Bec, Thomas Le Corre,
and Aurélien Garivier, *On Minimum Divergence for Distribution Reconstruction* (`arXiv:2610.21872`).

## Main declarations

* `AnchoredConfig`: anchored configuration `(X, λ, θ*)` with derived probabilities `p`,
  reference anchor weights `ν*`, curvature weights `w`, total weight `W`, barycenter `τ`,
  translation centering `AnchoredConfig.center`, and trivial anchor `AnchoredConfig.trivial`.
* `exists_nondegenerate_anchor`, `AnchoredConfig.ofNondegenerateAnchor`: existence of a
  non-degenerate parameter `θ*` and continuous positive weights `(λ_κ, λ_Λ)` via 1D Sard
  nullity.
* `AnchoredConfig.inAffineMomentSet`, `AnchoredConfig.inPosMomentSet`,
  `AnchoredConfig.inMomentTangentSet`: affine moment manifold `A(ν*)`, positive slice `R(ν*)`,
  and tangent subspace `V(ν*)`.
* `anchored_lagrange_identity`: Lagrange multiplier identity `\label{step:lagrange,eq:anchored}`
  via the implicit function theorem on a product domain.
* `anchored_affine_relation`, `klGen_zeta_mem_finiteMomentSpan`: anchored affine relation
  `\label{step:affine}` and Kullback–Leibler consistency check `\label{rem:KLcheck}`.

## Source correspondence

* `preprint.tex`: `\label{s:Proof}` (lines 749–866),
  `\label{lem:anchor}` (lines 764–820), `\label{rem:trivialanchor}` (lines 822–828),
  `\label{step:lagrange,eq:anchored}` (lines 867–927), `\label{step:affine}` (lines 931–957),
  and `\label{rem:KLcheck}` (lines 959–966).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory Real Set
open scoped Topology

namespace Papers.arxiv_2610_21872

/-! ### 1. Anchored configurations, derived weights, centering, and trivial anchors -/

section AnchoredConfigDefs

/-- An anchored configuration `(X, λ, θ*)` for a generator `f` and moment family `T`:
a finite support `X ⊂ ℝ`, positive normalized weights `λ`, and a parameter `θ* ∈ ℝ^{k+1}`
such that every `m(x) = ∑ j, θ*_j T^j(x)` lies in the non-critical derivative range
`f'((0, ∞)) \ f'(Z)` and `∑ x, λ(x) (f')⁻¹(m(x)) = 1`. -/
structure AnchoredConfig {k : ℕ} (f : ℝ → ℝ) (T : Fin (k + 1) → ℝ → ℝ) where
  /-- Finite support $X \subset \mathbb{R}$ of the anchor distribution. -/
  X : Finset ℝ
  /-- Positive normalized weights $\lambda : X \to (0, \infty)$ summing to $1$. -/
  lam : ↥X → ℝ
  hlam_pos : ∀ x : ↥X, 0 < lam x
  hlam_sum : ∑ x : ↥X, lam x = 1
  /-- Anchor natural parameter $\theta^* \in \mathbb{R}^{k+1}$. -/
  theta : Fin (k + 1) → ℝ
  hm_mem : ∀ x : ↥X,
    ∑ j : Fin (k + 1), theta j * T j x.1 ∈ fDerivRange f \ (deriv f '' fCriticalSet f)
  hp_sum : ∑ x : ↥X, lam x * invFDeriv f (∑ j : Fin (k + 1), theta j * T j x.1) = 1

namespace AnchoredConfig

variable {k : ℕ} {f : ℝ → ℝ} {T : Fin (k + 1) → ℝ → ℝ} (c : AnchoredConfig f T)

/-- Anchor likelihood ratio `p(x) = (f')⁻¹(∑ j, θ*_j T^j(x))`. -/
noncomputable def p (x : ↥c.X) : ℝ :=
  invFDeriv f (∑ j : Fin (k + 1), c.theta j * T j x.1)

theorem p_def (x : ↥c.X) :
    c.p x = invFDeriv f (∑ j : Fin (k + 1), c.theta j * T j x.1) := by
  unfold p; rfl

theorem p_mem_fDerivRange (x : ↥c.X) :
    (∑ j : Fin (k + 1), c.theta j * T j x.1) ∈ fDerivRange f :=
  (c.hm_mem x).1

theorem p_pos (x : ↥c.X) : 0 < c.p x :=
  invFDeriv_pos (c.p_mem_fDerivRange x)

theorem deriv2_p_pos (hf : IsC2FDivergenceGenerator f) (x : ↥c.X) :
    0 < deriv (deriv f) (c.p x) :=
  ((mem_fDerivRange_sdiff_image_fCriticalSet_iff hf).mp (c.hm_mem x)).2

theorem sum_lam_mul_p : ∑ x : ↥c.X, c.lam x * c.p x = 1 :=
  c.hp_sum

/-- Anchor probability weights `ν*(x) = λ(x) p(x)`. -/
noncomputable def nuStar (x : ↥c.X) : ℝ := c.lam x * c.p x

theorem nuStar_def (x : ↥c.X) : c.nuStar x = c.lam x * c.p x := by
  unfold nuStar; rfl

theorem nuStar_pos (x : ↥c.X) : 0 < c.nuStar x :=
  mul_pos (c.hlam_pos x) (c.p_pos x)

theorem nuStar_sum : ∑ x : ↥c.X, c.nuStar x = 1 :=
  c.hp_sum

theorem nonempty_X : c.X.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∑ x : ↥c.X, c.lam x = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ False.elim ?_
    have hx : x.1 ∈ (∅ : Finset ℝ) := hemp ▸ x.2
    exact Finset.notMem_empty x.1 hx
  linarith [c.hlam_sum]

/-- Curvature weights `w(x) = (p(x) f''(p(x)))⁻¹ = -1 / h'(p(x))`. -/
noncomputable def w (x : ↥c.X) : ℝ := (c.p x * deriv (deriv f) (c.p x))⁻¹

theorem w_def (x : ↥c.X) : c.w x = (c.p x * deriv (deriv f) (c.p x))⁻¹ := by
  unfold w; rfl

theorem w_pos (hf : IsC2FDivergenceGenerator f) (x : ↥c.X) : 0 < c.w x :=
  inv_pos.mpr (mul_pos (c.p_pos x) (c.deriv2_p_pos hf x))

theorem neg_deriv_aux_mul_w (hf : IsC2FDivergenceGenerator f) (x : ↥c.X) :
    -deriv (fLegendreDualAux f) (c.p x) * c.w x = 1 := by
  rw [deriv_fLegendreDualAux hf (c.p_pos x), w_def]
  have hpos := mul_pos (c.p_pos x) (c.deriv2_p_pos hf x)
  have h1 : -(-c.p x * deriv (deriv f) (c.p x)) * (c.p x * deriv (deriv f) (c.p x))⁻¹ =
      (c.p x * deriv (deriv f) (c.p x)) / (c.p x * deriv (deriv f) (c.p x)) := by ring
  rw [h1, div_self hpos.ne']

theorem nuStar_mul_w (x : ↥c.X) :
    c.nuStar x * c.w x = c.lam x * (deriv (deriv f) (c.p x))⁻¹ := by
  rw [nuStar_def, w_def, mul_inv]
  have hp : c.p x ≠ 0 := (c.p_pos x).ne'
  calc c.lam x * c.p x * ((c.p x)⁻¹ * (deriv (deriv f) (c.p x))⁻¹)
      = c.lam x * (c.p x * (c.p x)⁻¹) * (deriv (deriv f) (c.p x))⁻¹ := by ring
    _ = c.lam x * (deriv (deriv f) (c.p x))⁻¹ := by rw [mul_inv_cancel₀ hp, mul_one]

/-- Total curvature-weighted mass `W = ∑ x, ν*(x) w(x)`. -/
noncomputable def totalWeight : ℝ := ∑ x : ↥c.X, c.nuStar x * c.w x

theorem totalWeight_def : c.totalWeight = ∑ x : ↥c.X, c.nuStar x * c.w x := by
  unfold totalWeight; rfl

theorem totalWeight_pos (hf : IsC2FDivergenceGenerator f) : 0 < c.totalWeight := by
  obtain ⟨x₀, hx₀⟩ := c.nonempty_X
  exact Finset.sum_pos (fun x _ ↦ mul_pos (c.nuStar_pos x) (c.w_pos hf x))
    ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩

/-- Curvature-weighted barycenter `τ_j = (∑ x, ν*(x) w(x) T^j(x)) / W`. -/
noncomputable def barycenter (j : Fin k) : ℝ :=
  (∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1) / c.totalWeight

theorem barycenter_def (j : Fin k) :
    c.barycenter j = (∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1) / c.totalWeight := by
  unfold barycenter; rfl

theorem barycenter_eq_zero_iff (hf : IsC2FDivergenceGenerator f) (j : Fin k) :
    c.barycenter j = 0 ↔ ∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1 = 0 := by
  rw [barycenter_def, div_eq_zero_iff]
  exact or_iff_left (c.totalWeight_pos hf).ne'

/-- Translation-centered anchored configuration on `translateMomentFamily T c.barycenter`,
shifting `θ*_0` by `∑ j, θ*_j τ_j` so every `m(x)`, `p(x)`, `ν*(x)`, and `w(x)` is unchanged
while the new barycenter vanishes. -/
@[expose] noncomputable def center (hT0 : ∀ x, T 0 x = 1) :
    AnchoredConfig f (translateMomentFamily T c.barycenter) where
  X := c.X
  lam := c.lam
  hlam_pos := c.hlam_pos
  hlam_sum := c.hlam_sum
  theta := Fin.cons (c.theta 0 + ∑ j : Fin k, c.theta j.succ * c.barycenter j)
    (fun j ↦ c.theta j.succ)
  hm_mem x := by
    let theta' : Fin (k + 1) → ℝ :=
      Fin.cons (c.theta 0 + ∑ j : Fin k, c.theta j.succ * c.barycenter j) (fun j ↦ c.theta j.succ)
    have heq :
        ∑ i : Fin (k + 1), theta' i * translateMomentFamily T c.barycenter i x.1 =
        ∑ i : Fin (k + 1), c.theta i * T i x.1 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [theta', Fin.cons_zero, Fin.cons_succ, translateMomentFamily_zero,
        translateMomentFamily_succ, hT0 x.1, mul_one, mul_sub, Finset.sum_sub_distrib]
      ring
    change ∑ i : Fin (k + 1), theta' i * translateMomentFamily T c.barycenter i x.1 ∈ _
    rw [heq]
    exact c.hm_mem x
  hp_sum := by
    let theta' : Fin (k + 1) → ℝ :=
      Fin.cons (c.theta 0 + ∑ j : Fin k, c.theta j.succ * c.barycenter j) (fun j ↦ c.theta j.succ)
    have heq : ∀ x : ↥c.X,
        ∑ i : Fin (k + 1), theta' i * translateMomentFamily T c.barycenter i x.1 =
        ∑ i : Fin (k + 1), c.theta i * T i x.1 := fun x ↦ by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [theta', Fin.cons_zero, Fin.cons_succ, translateMomentFamily_zero,
        translateMomentFamily_succ, hT0 x.1, mul_one, mul_sub, Finset.sum_sub_distrib]
      ring
    change ∑ x : ↥c.X, c.lam x * invFDeriv f
      (∑ i : Fin (k + 1), theta' i * translateMomentFamily T c.barycenter i x.1) = 1
    simp_rw [heq]
    exact c.hp_sum

@[simp] theorem center_X (hT0 : ∀ x, T 0 x = 1) : (c.center hT0).X = c.X := rfl

@[simp] theorem center_lam (hT0 : ∀ x, T 0 x = 1) : (c.center hT0).lam = c.lam := rfl

@[simp] theorem center_p (hT0 : ∀ x, T 0 x = 1) (x : ↥c.X) :
    (c.center hT0).p x = c.p x := by
  dsimp [p, center]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, translateMomentFamily_zero,
    translateMomentFamily_succ, hT0 x.1, mul_one, mul_sub, Finset.sum_sub_distrib]
  ring

@[simp] theorem center_nuStar (hT0 : ∀ x, T 0 x = 1) (x : ↥c.X) :
    (c.center hT0).nuStar x = c.nuStar x := by
  dsimp [nuStar]
  rw [center_p]

@[simp] theorem center_w (hT0 : ∀ x, T 0 x = 1) (x : ↥c.X) :
    (c.center hT0).w x = c.w x := by
  dsimp [w]
  rw [center_p]

@[simp] theorem center_totalWeight (hT0 : ∀ x, T 0 x = 1) :
    (c.center hT0).totalWeight = c.totalWeight := by
  dsimp [totalWeight]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [center_nuStar, center_w]

theorem center_barycenter (hf : IsC2FDivergenceGenerator f) (hT0 : ∀ x, T 0 x = 1) :
    (c.center hT0).barycenter = 0 := by
  ext j
  simp only [Pi.zero_apply]
  rw [barycenter_def, center_totalWeight, div_eq_zero_iff]
  left
  have hsum_eq :
      (∑ x : ↥(c.center hT0).X, (c.center hT0).nuStar x * (c.center hT0).w x *
        translateMomentFamily T c.barycenter j.succ x.1) =
      ∑ x : ↥c.X, c.nuStar x * c.w x * (T j.succ x.1 - c.barycenter j) := by
    refine Finset.sum_congr rfl fun (x : ↥c.X) _ ↦ ?_
    have hnu : (c.center hT0).nuStar x = c.nuStar x := c.center_nuStar hT0 x
    have hw : (c.center hT0).w x = c.w x := c.center_w hT0 x
    rw [hnu, hw, translateMomentFamily_succ]
  rw [hsum_eq]
  have hsplit :
      (∑ x : ↥c.X, c.nuStar x * c.w x * (T j.succ x.1 - c.barycenter j)) =
      (∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1) -
        c.totalWeight * c.barycenter j := by
    calc (∑ x : ↥c.X, c.nuStar x * c.w x * (T j.succ x.1 - c.barycenter j))
        = ∑ x : ↥c.X, (c.nuStar x * c.w x * T j.succ x.1 -
            c.nuStar x * c.w x * c.barycenter j) :=
          Finset.sum_congr rfl fun x _ ↦ mul_sub _ _ _
      _ = (∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1) -
            ∑ x : ↥c.X, c.nuStar x * c.w x * c.barycenter j := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1) -
            c.totalWeight * c.barycenter j := by
          rw [← Finset.sum_mul, totalWeight_def]
  rw [hsplit, barycenter_def, mul_div_cancel₀ _ (c.totalWeight_pos hf).ne', sub_self]

/-- Remark 9: when `f''(1) ≠ 0`, setting `θ* = 0` turns any finite
support `X` with arbitrary positive normalized weights `λ` into an anchored configuration with
`p ≡ 1`, `ν* = λ`, and `w ≡ (f''(1))⁻¹`. -/
@[expose] noncomputable def trivial (T : Fin (k + 1) → ℝ → ℝ)
    (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0) (hf2 : deriv (deriv f) 1 ≠ 0)
    (X : Finset ℝ) (lam : ↥X → ℝ)
    (hlam_pos : ∀ x : ↥X, 0 < lam x) (hlam_sum : ∑ x : ↥X, lam x = 1) :
    AnchoredConfig f T where
  X := X
  lam := lam
  hlam_pos := hlam_pos
  hlam_sum := hlam_sum
  theta := 0
  hm_mem x := by
    have h0 : (0 : ℝ) ∈ fDerivRange f := hf1 ▸ deriv_mem_fDerivRange zero_lt_one
    have hinv : invFDeriv f 0 = 1 := hf1 ▸ invFDeriv_deriv hf zero_lt_one
    have hpos : 0 < deriv (deriv f) (invFDeriv f 0) := by
      rw [hinv]
      exact lt_of_le_of_ne' (hf.deriv2_nonneg zero_lt_one) hf2
    simpa using (mem_fDerivRange_sdiff_image_fCriticalSet_iff hf).mpr ⟨h0, hpos⟩
  hp_sum := by
    have hinv : invFDeriv f 0 = 1 := hf1 ▸ invFDeriv_deriv hf zero_lt_one
    simpa [hinv] using hlam_sum

@[simp] theorem trivial_theta (T : Fin (k + 1) → ℝ → ℝ)
    (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0) (hf2 : deriv (deriv f) 1 ≠ 0)
    (X : Finset ℝ) (lam : ↥X → ℝ)
    (hlam_pos : ∀ x : ↥X, 0 < lam x) (hlam_sum : ∑ x : ↥X, lam x = 1) :
    (trivial T hf hf1 hf2 X lam hlam_pos hlam_sum).theta = 0 := rfl

@[simp] theorem trivial_p (T : Fin (k + 1) → ℝ → ℝ)
    (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0) (hf2 : deriv (deriv f) 1 ≠ 0)
    (X : Finset ℝ) (lam : ↥X → ℝ)
    (hlam_pos : ∀ x : ↥X, 0 < lam x) (hlam_sum : ∑ x : ↥X, lam x = 1) (x : ↥X) :
    (trivial T hf hf1 hf2 X lam hlam_pos hlam_sum).p x = 1 := by
  have hinv : invFDeriv f 0 = 1 := hf1 ▸ invFDeriv_deriv hf zero_lt_one
  dsimp [p, trivial]
  simp only [zero_mul, Finset.sum_const_zero]
  exact hinv

@[simp] theorem trivial_nuStar (T : Fin (k + 1) → ℝ → ℝ)
    (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0) (hf2 : deriv (deriv f) 1 ≠ 0)
    (X : Finset ℝ) (lam : ↥X → ℝ)
    (hlam_pos : ∀ x : ↥X, 0 < lam x) (hlam_sum : ∑ x : ↥X, lam x = 1) (x : ↥X) :
    (trivial T hf hf1 hf2 X lam hlam_pos hlam_sum).nuStar x = lam x := by
  have hinv : invFDeriv f 0 = 1 := hf1 ▸ invFDeriv_deriv hf zero_lt_one
  dsimp [nuStar, p, trivial]
  simp only [zero_mul, Finset.sum_const_zero]
  rw [hinv, mul_one]

@[simp] theorem trivial_w (T : Fin (k + 1) → ℝ → ℝ)
    (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0) (hf2 : deriv (deriv f) 1 ≠ 0)
    (X : Finset ℝ) (lam : ↥X → ℝ)
    (hlam_pos : ∀ x : ↥X, 0 < lam x) (hlam_sum : ∑ x : ↥X, lam x = 1) (x : ↥X) :
    (trivial T hf hf1 hf2 X lam hlam_pos hlam_sum).w x = (deriv (deriv f) 1)⁻¹ := by
  have hinv : invFDeriv f 0 = 1 := hf1 ▸ invFDeriv_deriv hf zero_lt_one
  dsimp [w, p, trivial]
  simp only [zero_mul, Finset.sum_const_zero]
  rw [hinv, one_mul]

end AnchoredConfig
end AnchoredConfigDefs

/-! ### 2. Lemma 8: Existence of a non-degenerate anchor -/

section NondegenerateAnchor

private lemma sum_univ_four_parts {X : Finset ℝ} {xκ xΛ : ↥X} (hne : xκ ≠ xΛ)
    {A B : Finset ↥X} (hdisj : Disjoint A B)
    (hunion : A ∪ B = (Finset.univ.erase xκ).erase xΛ) (g : ↥X → ℝ) :
    (∑ x : ↥X, g x) = g xκ + g xΛ + (∑ x ∈ A, g x) + (∑ x ∈ B, g x) := by
  have hxκ_mem : xκ ∈ (Finset.univ : Finset ↥X) := Finset.mem_univ xκ
  have hxΛ_mem : xΛ ∈ (Finset.univ.erase xκ : Finset ↥X) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ xΛ⟩
  have h1 : (∑ x : ↥X, g x) = g xκ + ∑ x ∈ Finset.univ.erase xκ, g x :=
    (Finset.add_sum_erase Finset.univ g hxκ_mem).symm
  have h2 : (∑ x ∈ Finset.univ.erase xκ, g x) =
      g xΛ + ∑ x ∈ (Finset.univ.erase xκ).erase xΛ, g x :=
    (Finset.add_sum_erase (Finset.univ.erase xκ) g hxΛ_mem).symm
  rw [h1, h2, ← hunion, Finset.sum_union hdisj]
  ring

/-- Helper packaging a parameter `θ` and continuous weight functions `(lamK, lamL)` on
`(0, δ]^2` into an `AnchoredConfig f T` on `X`. -/
@[expose] noncomputable def AnchoredConfig.ofNondegenerateAnchor {k N : ℕ} {f : ℝ → ℝ}
    {T : Fin (k + 1) → ℝ → ℝ} (θ : Fin (k + 1) → ℝ)
    (X : Finset ℝ) (y : Fin N → ℝ) (κ Λ : Fin N)
    (hyκ : y κ ∈ X) (hyΛ : y Λ ∈ X) (hy_ne : y κ ≠ y Λ)
    (A B : Finset ↥X) (hAB_disj : Disjoint A B)
    (hAB_union : A ∪ B = (Finset.univ.erase ⟨y κ, hyκ⟩).erase ⟨y Λ, hyΛ⟩)
    (hm_X : ∀ x : ↥X,
      ∑ l : Fin (k + 1), θ l * T l x.1 ∈ fDerivRange f \ (deriv f '' fCriticalSet f))
    (lamK lamL : ℝ × ℝ → ℝ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hK_pos : 0 < lamK (ε, η)) (hL_pos : 0 < lamL (ε, η))
    (hsum1 : lamK (ε, η) + lamL (ε, η) + ε * A.card + η * B.card = 1)
    (hsump :
      lamK (ε, η) * invFDeriv f (∑ l, θ l * T l (y κ)) +
      lamL (ε, η) * invFDeriv f (∑ l, θ l * T l (y Λ)) +
      ε * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
      η * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1) :
    AnchoredConfig f T where
  X := X
  lam x :=
    if x.1 = y κ then lamK (ε, η)
    else if x.1 = y Λ then lamL (ε, η)
    else if x ∈ A then ε else η
  hlam_pos x := by
    split_ifs <;> assumption
  hlam_sum := by
    let xκ : ↥X := ⟨y κ, hyκ⟩
    let xΛ : ↥X := ⟨y Λ, hyΛ⟩
    have hx_ne : xκ ≠ xΛ := fun h ↦ hy_ne (congrArg Subtype.val h)
    have hxκ_notA : xκ ∉ A := by
      intro h; have hmem : xκ ∈ A ∪ B := Finset.mem_union_left _ h
      rw [hAB_union] at hmem; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl
    have hxκ_notB : xκ ∉ B := by
      intro h; have hmem : xκ ∈ A ∪ B := Finset.mem_union_right _ h
      rw [hAB_union] at hmem; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl
    have hxΛ_notA : xΛ ∉ A := by
      intro h; have hmem : xΛ ∈ A ∪ B := Finset.mem_union_left _ h
      rw [hAB_union] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    have hxΛ_notB : xΛ ∉ B := by
      intro h; have hmem : xΛ ∈ A ∪ B := Finset.mem_union_right _ h
      rw [hAB_union] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    rw [sum_univ_four_parts hx_ne hAB_disj hAB_union]
    have hA_sum : (∑ x ∈ A, if x.1 = y κ then lamK (ε, η)
        else if x.1 = y Λ then lamL (ε, η) else if x ∈ A then ε else η) = ε * A.card := by
      have hterm : ∀ x ∈ A, (if x.1 = y κ then lamK (ε, η)
          else if x.1 = y Λ then lamL (ε, η) else if x ∈ A then ε else η) = ε := by
        intro x hx
        have h1 : x.1 ≠ y κ := fun h ↦ hxκ_notA ((Subtype.ext h : x = xκ) ▸ hx)
        have h2 : x.1 ≠ y Λ := fun h ↦ hxΛ_notA ((Subtype.ext h : x = xΛ) ▸ hx)
        simp [h1, h2, hx]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hB_sum : (∑ x ∈ B, if x.1 = y κ then lamK (ε, η)
        else if x.1 = y Λ then lamL (ε, η) else if x ∈ A then ε else η) = η * B.card := by
      have hterm : ∀ x ∈ B, (if x.1 = y κ then lamK (ε, η)
          else if x.1 = y Λ then lamL (ε, η) else if x ∈ A then ε else η) = η := by
        intro x hx
        have h1 : x.1 ≠ y κ := fun h ↦ hxκ_notB ((Subtype.ext h : x = xκ) ▸ hx)
        have h2 : x.1 ≠ y Λ := fun h ↦ hxΛ_notB ((Subtype.ext h : x = xΛ) ▸ hx)
        have h3 : x ∉ A := Finset.disjoint_right.mp hAB_disj hx
        simp [h1, h2, h3]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp only [xκ, xΛ, ↓reduceIte, hy_ne.symm, hA_sum, hB_sum]
    exact hsum1
  theta := θ
  hm_mem := hm_X
  hp_sum := by
    let xκ : ↥X := ⟨y κ, hyκ⟩
    let xΛ : ↥X := ⟨y Λ, hyΛ⟩
    have hx_ne : xκ ≠ xΛ := fun h ↦ hy_ne (congrArg Subtype.val h)
    have hxκ_notA : xκ ∉ A := by
      intro h; have hmem : xκ ∈ A ∪ B := Finset.mem_union_left _ h
      rw [hAB_union] at hmem; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl
    have hxκ_notB : xκ ∉ B := by
      intro h; have hmem : xκ ∈ A ∪ B := Finset.mem_union_right _ h
      rw [hAB_union] at hmem; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl
    have hxΛ_notA : xΛ ∉ A := by
      intro h; have hmem : xΛ ∈ A ∪ B := Finset.mem_union_left _ h
      rw [hAB_union] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    have hxΛ_notB : xΛ ∉ B := by
      intro h; have hmem : xΛ ∈ A ∪ B := Finset.mem_union_right _ h
      rw [hAB_union] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    rw [sum_univ_four_parts hx_ne hAB_disj hAB_union]
    have hA_sum : (∑ x ∈ A, (if x.1 = y κ then lamK (ε, η)
        else if x.1 = y Λ then lamL (ε, η) else if x ∈ A then ε else η) *
        invFDeriv f (∑ l, θ l * T l x.1)) =
        ε * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have h1 : x.1 ≠ y κ := fun h ↦ hxκ_notA ((Subtype.ext h : x = xκ) ▸ hx)
      have h2 : x.1 ≠ y Λ := fun h ↦ hxΛ_notA ((Subtype.ext h : x = xΛ) ▸ hx)
      simp [h1, h2, hx]
    have hB_sum : (∑ x ∈ B, (if x.1 = y κ then lamK (ε, η)
        else if x.1 = y Λ then lamL (ε, η) else if x ∈ A then ε else η) *
        invFDeriv f (∑ l, θ l * T l x.1)) =
        η * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have h1 : x.1 ≠ y κ := fun h ↦ hxκ_notB ((Subtype.ext h : x = xκ) ▸ hx)
      have h2 : x.1 ≠ y Λ := fun h ↦ hxΛ_notB ((Subtype.ext h : x = xΛ) ▸ hx)
      have h3 : x ∉ A := Finset.disjoint_right.mp hAB_disj hx
      simp [h1, h2, h3]
    simp only [xκ, xΛ, ↓reduceIte, hy_ne.symm, hA_sum, hB_sum]
    exact hsump

@[simp] theorem AnchoredConfig.ofNondegenerateAnchor_X {k N : ℕ} {f : ℝ → ℝ}
    {T : Fin (k + 1) → ℝ → ℝ} (θ : Fin (k + 1) → ℝ)
    (X : Finset ℝ) (y : Fin N → ℝ) (κ Λ : Fin N)
    (hyκ : y κ ∈ X) (hyΛ : y Λ ∈ X) (hy_ne : y κ ≠ y Λ)
    (A B : Finset ↥X) (hAB_disj : Disjoint A B)
    (hAB_union : A ∪ B = (Finset.univ.erase ⟨y κ, hyκ⟩).erase ⟨y Λ, hyΛ⟩)
    (hm_X : ∀ x : ↥X,
      ∑ l : Fin (k + 1), θ l * T l x.1 ∈ fDerivRange f \ (deriv f '' fCriticalSet f))
    (lamK lamL : ℝ × ℝ → ℝ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hK_pos : 0 < lamK (ε, η)) (hL_pos : 0 < lamL (ε, η))
    (hsum1 : lamK (ε, η) + lamL (ε, η) + ε * A.card + η * B.card = 1)
    (hsump :
      lamK (ε, η) * invFDeriv f (∑ l, θ l * T l (y κ)) +
      lamL (ε, η) * invFDeriv f (∑ l, θ l * T l (y Λ)) +
      ε * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
      η * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1) :
    (AnchoredConfig.ofNondegenerateAnchor θ X y κ Λ hyκ hyΛ hy_ne A B
      hAB_disj hAB_union hm_X lamK lamL ε η hε hη hK_pos hL_pos hsum1 hsump).X = X := rfl

@[simp] theorem AnchoredConfig.ofNondegenerateAnchor_theta {k N : ℕ} {f : ℝ → ℝ}
    {T : Fin (k + 1) → ℝ → ℝ} (θ : Fin (k + 1) → ℝ)
    (X : Finset ℝ) (y : Fin N → ℝ) (κ Λ : Fin N)
    (hyκ : y κ ∈ X) (hyΛ : y Λ ∈ X) (hy_ne : y κ ≠ y Λ)
    (A B : Finset ↥X) (hAB_disj : Disjoint A B)
    (hAB_union : A ∪ B = (Finset.univ.erase ⟨y κ, hyκ⟩).erase ⟨y Λ, hyΛ⟩)
    (hm_X : ∀ x : ↥X,
      ∑ l : Fin (k + 1), θ l * T l x.1 ∈ fDerivRange f \ (deriv f '' fCriticalSet f))
    (lamK lamL : ℝ × ℝ → ℝ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hK_pos : 0 < lamK (ε, η)) (hL_pos : 0 < lamL (ε, η))
    (hsum1 : lamK (ε, η) + lamL (ε, η) + ε * A.card + η * B.card = 1)
    (hsump :
      lamK (ε, η) * invFDeriv f (∑ l, θ l * T l (y κ)) +
      lamL (ε, η) * invFDeriv f (∑ l, θ l * T l (y Λ)) +
      ε * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
      η * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1) :
    (AnchoredConfig.ofNondegenerateAnchor θ X y κ Λ hyκ hyΛ hy_ne A B
      hAB_disj hAB_union hm_X lamK lamL ε η hε hη hK_pos hL_pos hsum1 hsump).theta = θ := rfl

@[simp] theorem AnchoredConfig.ofNondegenerateAnchor_lam {k N : ℕ} {f : ℝ → ℝ}
    {T : Fin (k + 1) → ℝ → ℝ} (θ : Fin (k + 1) → ℝ)
    (X : Finset ℝ) (y : Fin N → ℝ) (κ Λ : Fin N)
    (hyκ : y κ ∈ X) (hyΛ : y Λ ∈ X) (hy_ne : y κ ≠ y Λ)
    (A B : Finset ↥X) (hAB_disj : Disjoint A B)
    (hAB_union : A ∪ B = (Finset.univ.erase ⟨y κ, hyκ⟩).erase ⟨y Λ, hyΛ⟩)
    (hm_X : ∀ x : ↥X,
      ∑ l : Fin (k + 1), θ l * T l x.1 ∈ fDerivRange f \ (deriv f '' fCriticalSet f))
    (lamK lamL : ℝ × ℝ → ℝ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hK_pos : 0 < lamK (ε, η)) (hL_pos : 0 < lamL (ε, η))
    (hsum1 : lamK (ε, η) + lamL (ε, η) + ε * A.card + η * B.card = 1)
    (hsump :
      lamK (ε, η) * invFDeriv f (∑ l, θ l * T l (y κ)) +
      lamL (ε, η) * invFDeriv f (∑ l, θ l * T l (y Λ)) +
      ε * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
      η * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1) (x : ↥X) :
    (AnchoredConfig.ofNondegenerateAnchor θ X y κ Λ hyκ hyΛ hy_ne A B
      hAB_disj hAB_union hm_X lamK lamL ε η hε hη hK_pos hL_pos hsum1 hsump).lam x =
      if x.1 = y κ then lamK (ε, η)
      else if x.1 = y Λ then lamL (ε, η)
      else if x ∈ A then ε else η := rfl

/-- Lemma 8 (`\label{lem:anchor}`, existence of a non-degenerate anchor): given distinct points
`y_1, …, y_N ∈ ℝ`, a coordinate `j`, and indices `κ, Λ` with `T^j(y_κ) < T^j(y_Λ)`, there exist
`θ_0 ∈ ℝ` and `θ_1 > 0` supported on `{0, j.succ}` such that every `m_i = θ_0 + θ_1 T^j(y_i)`
lies in `f'((0, ∞)) \ f'(Z)`, `p_κ < 1 < p_Λ`, and for every subset `X ⊆ {y_1, …, y_N}`
containing `y_κ, y_Λ` partitioned into `{y_κ}, {y_Λ}, A, B`, the linear system for `(λ_κ, λ_Λ)`
has positive continuous solutions on `[0, δ]^2` for some `δ > 0`. -/
theorem exists_nondegenerate_anchor {k N : ℕ} {f : ℝ → ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0)
    (y : Fin N → ℝ) (j : Fin k) (κ Λ : Fin N)
    (hT_lt : T j.succ (y κ) < T j.succ (y Λ)) :
    ∃ (θ₀ : ℝ) (θ₁ : ℝ), 0 < θ₁ ∧
      let θ : Fin (k + 1) → ℝ := Fin.cons θ₀ (Pi.single j θ₁)
      let m : Fin N → ℝ := fun i ↦ θ₀ + θ₁ * T j.succ (y i)
      let p : Fin N → ℝ := fun i ↦ invFDeriv f (m i)
      (∀ i : Fin N, m i ∈ fDerivRange f \ (deriv f '' fCriticalSet f)) ∧
      (p κ < 1 ∧ 1 < p Λ) ∧
      (∀ (X : Finset ℝ) (_ : ∀ x ∈ X, x ∈ Set.range y)
        (hyκ : y κ ∈ X) (hyΛ : y Λ ∈ X)
        (A B : Finset ↥X) (_ : Disjoint A B)
        (_ : A ∪ B = (Finset.univ.erase ⟨y κ, hyκ⟩).erase ⟨y Λ, hyΛ⟩),
        ∃ (δ : ℝ) (lamK lamL : ℝ × ℝ → ℝ),
          0 < δ ∧ Continuous lamK ∧ Continuous lamL ∧
          ∀ q ∈ Set.Icc 0 δ ×ˢ Set.Icc 0 δ,
            0 < lamK q ∧ 0 < lamL q ∧
            lamK q + lamL q + q.1 * A.card + q.2 * B.card = 1 ∧
            lamK q * p κ + lamL q * p Λ +
              q.1 * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
              q.2 * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1) := by
  have h0_mem : (0 : ℝ) ∈ fDerivRange f := hf1 ▸ deriv_mem_fDerivRange zero_lt_one
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_fDerivRange hf) 0 h0_mem
  let M : ℝ :=
    max (|T j.succ (y κ)|) (|T j.succ (y Λ)|) + (∑ i : Fin N, |T j.succ (y i)|) + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ max (|T j.succ (y κ)|) (|T j.succ (y Λ)|) :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    have h2 : 0 ≤ ∑ i : Fin N, |T j.succ (y i)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  set θ₁ : ℝ := r / (2 * M)
  have hθ₁_pos : 0 < θ₁ := div_pos hr_pos (by linarith)
  let a : ℝ := -θ₁ * T j.succ (y Λ)
  let b : ℝ := -θ₁ * T j.succ (y κ)
  have hab : a < b := by
    dsimp [a, b]
    nlinarith
  let J : Set ℝ := Set.Ioo a b
  let E : Set ℝ :=
    ⋃ i : Fin N, (fun z : ℝ ↦ z + (-θ₁ * T j.succ (y i))) '' (deriv f '' fCriticalSet f)
  have hE_null : MeasureTheory.volume E = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have hcrit0 : MeasureTheory.volume (deriv f '' fCriticalSet f) = 0 :=
      volume_image_fCriticalSet_eq_zero hf
    have heq_pre :
        ((fun z : ℝ ↦ z + (-θ₁ * T j.succ (y i))) '' (deriv f '' fCriticalSet f)) =
        (fun z : ℝ ↦ z + (θ₁ * T j.succ (y i))) ⁻¹' (deriv f '' fCriticalSet f) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [add_assoc] using hw
      · intro hz
        refine ⟨z + θ₁ * T j.succ (y i), hz, ?_⟩
        ring
    rw [heq_pre, MeasureTheory.measure_preimage_add_right (μ := MeasureTheory.volume), hcrit0]
  have hJ_pos : 0 < MeasureTheory.volume J := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hnot_sub : ¬ J ⊆ E := fun hsub ↦ by
    have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [hE_null, nonpos_iff_eq_zero] at hle
    exact hJ_pos.ne' hle
  obtain ⟨θ₀, hθ₀_J, hθ₀_notE⟩ := Set.not_subset.mp hnot_sub
  refine ⟨θ₀, θ₁, hθ₁_pos, ?_⟩
  dsimp only
  have hmκ_neg : θ₀ + θ₁ * T j.succ (y κ) < 0 := by
    have hlt := hθ₀_J.2
    dsimp [b] at hlt
    linarith
  have hmΛ_pos : 0 < θ₀ + θ₁ * T j.succ (y Λ) := by
    have hgt := hθ₀_J.1
    dsimp [a] at hgt
    linarith
  have hm_mem_all : ∀ i : Fin N,
      θ₀ + θ₁ * T j.succ (y i) ∈ fDerivRange f \ (deriv f '' fCriticalSet f) := by
    intro i
    refine ⟨hr_ball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have habs_θ₀ : |θ₀| ≤ θ₁ * max (|T j.succ (y κ)|) (|T j.succ (y Λ)|) := by
        rw [abs_le]
        constructor
        · have h1 : -|T j.succ (y Λ)| ≤ T j.succ (y Λ) := neg_abs_le _
          have h2 : T j.succ (y Λ) ≤ max (|T j.succ (y κ)|) (|T j.succ (y Λ)|) :=
            le_trans (le_abs_self _) (le_max_right _ _)
          have h3 := hθ₀_J.1.le
          dsimp [a] at h3
          nlinarith
        · have h1 : -|T j.succ (y κ)| ≤ T j.succ (y κ) := neg_abs_le _
          have h2 : |T j.succ (y κ)| ≤ max (|T j.succ (y κ)|) (|T j.succ (y Λ)|) :=
            le_max_left _ _
          have h3 := hθ₀_J.2.le
          dsimp [b] at h3
          nlinarith
      have hTi_le : |T j.succ (y i)| ≤ ∑ l : Fin N, |T j.succ (y l)| :=
        Finset.single_le_sum (fun l _ ↦ abs_nonneg (T j.succ (y l))) (Finset.mem_univ i)
      have htri : |θ₀ + θ₁ * T j.succ (y i)| ≤ |θ₀| + θ₁ * |T j.succ (y i)| := by
        calc |θ₀ + θ₁ * T j.succ (y i)|
            ≤ |θ₀| + |θ₁ * T j.succ (y i)| := abs_add_le _ _
          _ = |θ₀| + θ₁ * |T j.succ (y i)| := by rw [abs_mul, abs_of_pos hθ₁_pos]
      have hsum_le :
          θ₁ * max (|T j.succ (y κ)|) (|T j.succ (y Λ)|) + θ₁ * |T j.succ (y i)| ≤
            θ₁ * M := by
        have hM_ge : max (|T j.succ (y κ)|) (|T j.succ (y Λ)|) + |T j.succ (y i)| ≤ M := by
          dsimp [M]; linarith
        nlinarith
      have hθ₁M : θ₁ * M = r / 2 := by
        dsimp [θ₁]
        field_simp [hM_pos.ne']
      linarith
    · intro hcrit
      apply hθ₀_notE
      refine Set.mem_iUnion.mpr ⟨i, θ₀ + θ₁ * T j.succ (y i), hcrit, ?_⟩
      ring
  have hinv0 : invFDeriv f 0 = 1 := hf1 ▸ invFDeriv_deriv hf zero_lt_one
  have hpκ_lt : invFDeriv f (θ₀ + θ₁ * T j.succ (y κ)) < 1 := by
    rw [← hinv0]
    exact strictMonoOn_invFDeriv hf (hm_mem_all κ).1 h0_mem hmκ_neg
  have hpΛ_gt : 1 < invFDeriv f (θ₀ + θ₁ * T j.succ (y Λ)) := by
    rw [← hinv0]
    exact strictMonoOn_invFDeriv hf h0_mem (hm_mem_all Λ).1 hmΛ_pos
  refine ⟨hm_mem_all, ⟨hpκ_lt, hpΛ_gt⟩, ?_⟩
  intro X _ hyκ hyΛ A B _ _
  let θ : Fin (k + 1) → ℝ := Fin.cons θ₀ (Pi.single j θ₁)
  let pκ : ℝ := invFDeriv f (θ₀ + θ₁ * T j.succ (y κ))
  let pΛ : ℝ := invFDeriv f (θ₀ + θ₁ * T j.succ (y Λ))
  let SA : ℝ := ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1)
  let SB : ℝ := ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1)
  have hdenom_pos : 0 < pΛ - pκ := by linarith
  let lamK : ℝ × ℝ → ℝ := fun q ↦
    (pΛ * (1 - q.1 * A.card - q.2 * B.card) - (1 - q.1 * SA - q.2 * SB)) / (pΛ - pκ)
  let lamL : ℝ × ℝ → ℝ := fun q ↦
    ((1 - q.1 * SA - q.2 * SB) - pκ * (1 - q.1 * A.card - q.2 * B.card)) / (pΛ - pκ)
  have hcontK : Continuous lamK := by
    dsimp [lamK]; fun_prop
  have hcontL : Continuous lamL := by
    dsimp [lamL]; fun_prop
  have hK0 : 0 < lamK (0, 0) := by
    simp only [lamK, zero_mul, sub_zero, mul_one]
    exact div_pos (sub_pos.mpr hpΛ_gt) hdenom_pos
  have hL0 : 0 < lamL (0, 0) := by
    simp only [lamL, zero_mul, sub_zero, mul_one]
    exact div_pos (sub_pos.mpr hpκ_lt) hdenom_pos
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), 0 < lamK q ∧ 0 < lamL q :=
    ((hcontK.tendsto (0, 0)).eventually (Ioi_mem_nhds hK0)).and
      ((hcontL.tendsto (0, 0)).eventually (Ioi_mem_nhds hL0))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hQ
  set δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨δ, lamK, lamL, hδ_pos, hcontK, hcontL, fun q hq ↦ ?_⟩
  have hq1_ball : q.1 ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq.1.1]
    have hle1 : δ < δ₁ := by
      have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
      dsimp [δ]; linarith
    exact lt_of_le_of_lt hq.1.2 hle1
  have hq2_ball : q.2 ∈ Metric.ball (0 : ℝ) δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq.2.1]
    have hle2 : δ < δ₂ := by
      have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
      dsimp [δ]; linarith
    exact lt_of_le_of_lt hq.2.2 hle2
  obtain ⟨hKq, hLq⟩ := hPQ (hδ₁_sub hq1_ball) (hδ₂_sub hq2_ball)
  have hne : pΛ - pκ ≠ 0 := hdenom_pos.ne'
  refine ⟨hKq, hLq, ?_, ?_⟩
  · calc lamK q + lamL q + q.1 * A.card + q.2 * B.card
        = ((pΛ - pκ) * (1 - q.1 * A.card - q.2 * B.card)) / (pΛ - pκ) +
            q.1 * A.card + q.2 * B.card := by
          simp only [lamK, lamL]
          rw [← add_div]
          congr 2
          ring
      _ = (1 - q.1 * A.card - q.2 * B.card) + q.1 * A.card + q.2 * B.card := by
          rw [mul_div_cancel_left₀ _ hne]
      _ = 1 := by ring
  · change lamK q * pκ + lamL q * pΛ + q.1 * SA + q.2 * SB = 1
    calc lamK q * pκ + lamL q * pΛ + q.1 * SA + q.2 * SB
        = ((pΛ - pκ) * (1 - q.1 * SA - q.2 * SB)) / (pΛ - pκ) + q.1 * SA + q.2 * SB := by
          simp only [lamK, lamL]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
          congr 2
          ring
      _ = (1 - q.1 * SA - q.2 * SB) + q.1 * SA + q.2 * SB := by
          rw [mul_div_cancel_left₀ _ hne]
      _ = 1 := by ring

end NondegenerateAnchor

/-! ### 3. Affine moment manifold, tangent subspace, and Step 1 (Lagrange identity) -/

section LagrangeIdentity

namespace AnchoredConfig

variable {k : ℕ} {f : ℝ → ℝ} {T : Fin (k + 1) → ℝ → ℝ} (c : AnchoredConfig f T)

/-- The affine moment-matching manifold `A(ν*) = {r : ∑ x, ν*(x) r(x) g(x) = ∑ x, ν*(x) g(x)
for all g ∈ S_X}`. -/
def inAffineMomentSet (r : ↥c.X → ℝ) : Prop :=
  ∀ g ∈ finiteMomentSpan T c.X, ∑ x : ↥c.X, c.nuStar x * r x * g x = ∑ x : ↥c.X, c.nuStar x * g x

theorem inAffineMomentSet_def (r : ↥c.X → ℝ) :
    c.inAffineMomentSet r =
      ∀ g ∈ finiteMomentSpan T c.X,
        ∑ x : ↥c.X, c.nuStar x * r x * g x = ∑ x : ↥c.X, c.nuStar x * g x := by
  unfold inAffineMomentSet; rfl

@[simp, grind =] theorem inAffineMomentSet_iff {r : ↥c.X → ℝ} :
    c.inAffineMomentSet r ↔
      ∀ g ∈ finiteMomentSpan T c.X,
        ∑ x : ↥c.X, c.nuStar x * r x * g x = ∑ x : ↥c.X, c.nuStar x * g x := by
  unfold inAffineMomentSet; rfl

/-- The positive moment-matching slice `R(ν*) = A(ν*) ∩ (0, ∞)^X`. -/
def inPosMomentSet (r : ↥c.X → ℝ) : Prop :=
  c.inAffineMomentSet r ∧ ∀ x : ↥c.X, 0 < r x

theorem inPosMomentSet_def (r : ↥c.X → ℝ) :
    c.inPosMomentSet r = (c.inAffineMomentSet r ∧ ∀ x : ↥c.X, 0 < r x) := by
  unfold inPosMomentSet; rfl

@[simp, grind =] theorem inPosMomentSet_iff {r : ↥c.X → ℝ} :
    c.inPosMomentSet r ↔ c.inAffineMomentSet r ∧ ∀ x : ↥c.X, 0 < r x := by
  unfold inPosMomentSet; rfl

/-- The moment tangent subspace `V(ν*) = {v : ∑ x, ν*(x) v(x) g(x) = 0 for all g ∈ S_X}`. -/
def inMomentTangentSet (v : ↥c.X → ℝ) : Prop :=
  ∀ g ∈ finiteMomentSpan T c.X, ∑ x : ↥c.X, c.nuStar x * v x * g x = 0

theorem inMomentTangentSet_def (v : ↥c.X → ℝ) :
    c.inMomentTangentSet v =
      ∀ g ∈ finiteMomentSpan T c.X, ∑ x : ↥c.X, c.nuStar x * v x * g x = 0 := by
  unfold inMomentTangentSet; rfl

@[simp, grind =] theorem inMomentTangentSet_iff {v : ↥c.X → ℝ} :
    c.inMomentTangentSet v ↔
      ∀ g ∈ finiteMomentSpan T c.X, ∑ x : ↥c.X, c.nuStar x * v x * g x = 0 := by
  unfold inMomentTangentSet; rfl

end AnchoredConfig

private noncomputable def measureOfWeights {α : Type*} [MeasurableSpace α] [Fintype α]
    (u : α → ℝ) : Measure α :=
  ∑ x : α, ENNReal.ofReal (u x) • Measure.dirac x

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (μ : ι → Measure α) (s : Set α) :
    (∑ i ∈ S, μ i) s = ∑ i ∈ S, μ i s := by
  classical
  refine Finset.induction_on S (by simp) fun a T ha ih ↦ ?_
  simp [Finset.sum_insert ha, ih]

private lemma measureOfWeights_singleton {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (u : α → ℝ) (x : α) :
    measureOfWeights u {x} = ENNReal.ofReal (u x) := by
  rw [measureOfWeights, finset_sum_measure_apply, Finset.sum_eq_single x]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton x)]
  · intro y _ hyx
    simp [Measure.dirac_apply' _ (measurableSet_singleton x), hyx]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

private lemma measureOfWeights_real_singleton {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] {u : α → ℝ} (hu : ∀ x, 0 ≤ u x) (x : α) :
    (measureOfWeights u).real {x} = u x := by
  rw [Measure.real, measureOfWeights_singleton, ENNReal.toReal_ofReal (hu x)]

private lemma isProbabilityMeasure_measureOfWeights {α : Type*} [MeasurableSpace α] [Fintype α]
    {u : α → ℝ} (hu : ∀ x, 0 ≤ u x) (hsum : ∑ x : α, u x = 1) :
    IsProbabilityMeasure (measureOfWeights u) := by
  refine ⟨?_⟩
  rw [measureOfWeights, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hu x, hsum, ENNReal.ofReal_one]

private lemma isFullSupportFintype_measureOfWeights {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] {u : α → ℝ} (hu : ∀ x, 0 < u x) :
    IsFullSupportFintype (measureOfWeights u) :=
  isFullSupportFintype_iff.mpr fun x ↦ by
    rw [measureOfWeights_singleton]
    exact (ENNReal.ofReal_pos.mpr (hu x)).ne'

private lemma clm_real_isInvertible_of_apply_one_ne_zero (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  have hlin : ∀ y : ℝ, L y = L 1 * y := fun y ↦ by
    have := L.map_smul y (1 : ℝ)
    simpa [smul_eq_mul, mul_comm] using this
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := L
      invFun := fun y ↦ (L 1)⁻¹ * y
      left_inv := fun y ↦ by dsimp; rw [hlin y, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]
      right_inv := fun y ↦ by dsimp; rw [hlin, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
      map_add' := L.map_add
      map_smul' := L.map_smul
      continuous_toFun := L.continuous
      continuous_invFun := continuous_const.mul continuous_id }
  exact ⟨e, rfl⟩

/-- Step 1: for a centered anchored configuration
(`c.barycenter = 0`) and any `r ∈ R(ν*)`, the weighted Legendre auxiliary sum vanishes:
`∑ x, ν*(x) w(x) T^j(x) h(r(x)) = 0`. -/
theorem anchored_lagrange_identity {k : ℕ} {f : ℝ → ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0)
    (hT0 : ∀ x, T 0 x = 1) (hadapt : IsEntropyAdapted f T)
    (c : AnchoredConfig f T) (hc_center : c.barycenter = 0)
    {r : ↥c.X → ℝ} (hr : c.inPosMomentSet r) (j : Fin k) :
    ∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1 * fLegendreDualAux f (r x) = 0 := by
  have _ := hf1
  let θ_st : ℝ → ℝ → Fin (k + 1) → ℝ := fun s t ↦
    c.theta + t • Pi.single 0 1 + s • Pi.single j.succ 1
  let m_st : ℝ → ℝ → ↥c.X → ℝ := fun s t x ↦ ∑ l : Fin (k + 1), θ_st s t l * T l x.1
  let p_st : ℝ → ℝ → ↥c.X → ℝ := fun s t x ↦ invFDeriv f (m_st s t x)
  have hm_eq : ∀ s t (x : ↥c.X),
      m_st s t x = (∑ l : Fin (k + 1), c.theta l * T l x.1) + t + s * T j.succ x.1 := by
    intro s t x
    simp [m_st, θ_st, add_mul, Finset.sum_add_distrib, Pi.single_apply, hT0 x.1]
  have hm00 : ∀ x : ↥c.X, m_st 0 0 x = ∑ l : Fin (k + 1), c.theta l * T l x.1 := fun x ↦ by
    simp [hm_eq]
  have hp00 : ∀ x : ↥c.X, p_st 0 0 x = c.p x := fun x ↦ by
    dsimp [p_st, AnchoredConfig.p]
    rw [hm00]
  let Dm : ↥c.X → (ℝ × ℝ →L[ℝ] ℝ) := fun x ↦
    ContinuousLinearMap.snd ℝ ℝ ℝ + (T j.succ x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hDm : ∀ x : ↥c.X, HasStrictFDerivAt (fun q : ℝ × ℝ ↦ m_st q.1 q.2 x) (Dm x) (0, 0) := by
    intro x
    have hf_fst :
        HasStrictFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasStrictFDerivAt_fst
    have h1 := ((hasStrictFDerivAt_const (∑ l : Fin (k + 1), c.theta l * T l x.1)
      ((0 : ℝ), (0 : ℝ))).add hasStrictFDerivAt_snd).add (hf_fst.const_smul (T j.succ x.1))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
    · simp [hm_eq, mul_comm]
    · ext
      all_goals simp [Dm]
  let Dp : ↥c.X → (ℝ × ℝ →L[ℝ] ℝ) := fun x ↦
    (deriv (deriv f) (c.p x))⁻¹ • Dm x
  have hDp : ∀ x : ↥c.X, HasStrictFDerivAt (fun q : ℝ × ℝ ↦ p_st q.1 q.2 x) (Dp x) (0, 0) := by
    intro x
    have hinv_d : HasStrictDerivAt (invFDeriv f) (deriv (deriv f) (c.p x))⁻¹ (m_st 0 0 x) := by
      rw [hm00 x]
      exact hasStrictDerivAt_invFDeriv hf (c.p_mem_fDerivRange x) (c.deriv2_p_pos hf x).ne'
    exact hinv_d.comp_hasStrictFDerivAt (0, 0) (hDm x)
  let G : ℝ × ℝ → ℝ := fun q ↦ (∑ x : ↥c.X, c.lam x * p_st q.1 q.2 x) - 1
  let DG : ℝ × ℝ →L[ℝ] ℝ := ∑ x : ↥c.X, c.lam x • Dp x
  have hDG : HasStrictFDerivAt G DG (0, 0) := by
    have hsum :
        HasStrictFDerivAt (fun q : ℝ × ℝ ↦ ∑ x : ↥c.X, c.lam x * p_st q.1 q.2 x) DG (0, 0) :=
      (HasStrictFDerivAt.sum fun x _ ↦ (hDp x).const_smul (c.lam x)).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by simp [Finset.sum_apply])
    exact hsum.sub_const (1 : ℝ)
  have hG00 : G (0, 0) = 0 := by
    change (∑ x : ↥c.X, c.lam x * p_st 0 0 x) - 1 = 0
    have hsum_p : ∑ x : ↥c.X, c.lam x * p_st 0 0 x = ∑ x : ↥c.X, c.lam x * c.p x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hp00 x]
    rw [hsum_p, c.sum_lam_mul_p, sub_self]
  let Dt : ℝ := ∑ x : ↥c.X, c.lam x * (deriv (deriv f) (c.p x))⁻¹
  have hDt_pos : 0 < Dt := by
    obtain ⟨x₀, hx₀⟩ := c.nonempty_X
    exact Finset.sum_pos
      (fun x _ ↦ mul_pos (c.hlam_pos x) (inv_pos.mpr (c.deriv2_p_pos hf x)))
      ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩
  have hDG_inr1 : (DG ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = Dt := by
    simp [DG, Dp, Dm, Dt, smul_eq_mul]
  have hInv : (DG ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    clm_real_isInvertible_of_apply_one_ne_zero _ (hDG_inr1 ▸ hDt_pos.ne')
  let Ds : ℝ := ∑ x : ↥c.X, c.lam x * (deriv (deriv f) (c.p x))⁻¹ * T j.succ x.1
  have hDs_eq_zero : Ds = 0 := by
    have hDs_rw : Ds = ∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [c.nuStar_mul_w x]
    rw [hDs_rw]
    exact (c.barycenter_eq_zero_iff hf j).mp (congr_fun hc_center j)
  have hDG_inl1 : (DG ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) 1 = Ds := by
    simp [DG, Dp, Dm, Ds, smul_eq_mul, mul_assoc]
  let α : ℝ → ℝ := hDG.implicitFunctionOfProdDomain hInv
  have hα0 : α 0 = 0 :=
    (hDG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hInv).self_of_nhds.mp rfl
  have hG_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ∑ x : ↥c.X, c.lam x * p_st s (α s) x = 1 := by
    filter_upwards [hDG.eventually_apply_implicitFunctionOfProdDomain hInv] with s hs
    rw [hG00] at hs
    change (∑ x : ↥c.X, c.lam x * p_st s (α s) x) - 1 = 0 at hs
    linarith
  have hα_fderiv : HasStrictFDerivAt α
      (-(DG ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L (DG ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)) 0 :=
    hDG.hasStrictFDerivAt_implicitFunctionOfProdDomain hInv
  have hα_deriv : HasStrictDerivAt α 0 0 := by
    have hd := hα_fderiv.hasStrictDerivAt
    have hval :
        (-(DG ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L
          (DG ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 = 0 := by
      simp only [neg_apply, ContinuousLinearMap.comp_apply,
        hDG_inl1, hDs_eq_zero, map_zero, neg_zero]
    rwa [hval] at hd
  have hp_curve_deriv : ∀ x : ↥c.X,
      HasStrictDerivAt (fun s ↦ p_st s (α s) x) ((deriv (deriv f) (c.p x))⁻¹ * T j.succ x.1) 0 := by
    intro x
    have hm_curve :
        HasStrictDerivAt (fun s ↦ m_st s (α s) x) (T j.succ x.1) 0 := by
      have h1 : HasStrictDerivAt
          (fun s ↦ (∑ l : Fin (k + 1), c.theta l * T l x.1) + α s + s * T j.succ x.1)
          (0 + 0 + 1 * T j.succ x.1) 0 :=
        ((hasStrictDerivAt_const (0 : ℝ) _).add hα_deriv).add
          ((hasStrictDerivAt_id (0 : ℝ)).mul_const (T j.succ x.1))
      refine (h1.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (hm_eq s (α s) x).symm)).congr_deriv ?_
      ring
    have hinv_d : HasStrictDerivAt (invFDeriv f) (deriv (deriv f) (c.p x))⁻¹ (m_st 0 (α 0) x) := by
      rw [hα0, hm00 x]
      exact hasStrictDerivAt_invFDeriv hf (c.p_mem_fDerivRange x) (c.deriv2_p_pos hf x).ne'
    exact hinv_d.comp 0 hm_curve
  -- Local optimality at `s = 0` via `hadapt`
  let lamM : Measure ↥c.X := measureOfWeights c.lam
  let nuM : Measure ↥c.X := measureOfWeights c.nuStar
  have : IsProbabilityMeasure lamM :=
    isProbabilityMeasure_measureOfWeights (fun x ↦ (c.hlam_pos x).le) c.hlam_sum
  have : IsProbabilityMeasure nuM :=
    isProbabilityMeasure_measureOfWeights (fun x ↦ (c.nuStar_pos x).le) c.nuStar_sum
  have hlamM_full : IsFullSupportFintype lamM := isFullSupportFintype_measureOfWeights c.hlam_pos
  have hnuM_full : IsFullSupportFintype nuM := isFullSupportFintype_measureOfWeights c.nuStar_pos
  have hnuM_exp : IsInFExpFamily f T c.X lamM nuM :=
    isInFExpFamily_iff.mpr ⟨inferInstance, c.theta, fun x ↦ c.p_mem_fDerivRange x, fun x ↦ by
      rw [measureOfWeights_real_singleton (fun y ↦ (c.nuStar_pos y).le) x,
        measureOfWeights_real_singleton (fun y ↦ (c.hlam_pos y).le) x,
        AnchoredConfig.nuStar_def, fExpFamilyDensity_def, AnchoredConfig.p_def]⟩
  let q : ↥c.X → ℝ := fun x ↦ r x * c.nuStar x
  have hq_pos : ∀ x : ↥c.X, 0 < q x := fun x ↦ mul_pos (hr.2 x) (c.nuStar_pos x)
  have hq_mom : ∀ l : Fin (k + 1),
      ∑ x : ↥c.X, q x * T l x.1 = ∑ x : ↥c.X, c.nuStar x * T l x.1 := by
    intro l
    have hmem : (fun x : ↥c.X ↦ T l x.1) ∈ finiteMomentSpan T c.X :=
      restrict_mem_finiteMomentSpan (moment_mem_momentSpan T l) c.X
    have haff := (AnchoredConfig.inAffineMomentSet_iff c).mp hr.1 (fun x : ↥c.X ↦ T l x.1) hmem
    refine Eq.trans ?_ haff
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [q]; ring
  have hq_sum : ∑ x : ↥c.X, q x = 1 := by
    have h0 := hq_mom 0
    have h0' : ∑ x : ↥c.X, q x = ∑ x : ↥c.X, c.nuStar x := by
      simpa [hT0] using h0
    exact h0'.trans c.nuStar_sum
  let muM : Measure ↥c.X := measureOfWeights q
  have : IsProbabilityMeasure muM :=
    isProbabilityMeasure_measureOfWeights (fun x ↦ (hq_pos x).le) hq_sum
  have hmuM_full : IsFullSupportFintype muM := isFullSupportFintype_measureOfWeights hq_pos
  have hmuM_mom : ∀ l : Fin (k + 1),
      ∑ x : ↥c.X, muM.real {x} * T l x.1 = ∑ x : ↥c.X, nuM.real {x} * T l x.1 := by
    intro l
    refine Eq.trans ?_ (Eq.trans (hq_mom l) ?_)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [measureOfWeights_real_singleton (fun y ↦ (hq_pos y).le) x]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [measureOfWeights_real_singleton (fun y ↦ (c.nuStar_pos y).le) x]
  have hm_range_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x : ↥c.X, m_st s (α s) x ∈ fDerivRange f := by
    rw [Filter.eventually_all]
    intro x
    have hcont_m : ContinuousAt (fun s ↦ m_st s (α s) x) 0 := by
      have : ContinuousAt
          (fun s ↦ (∑ l : Fin (k + 1), c.theta l * T l x.1) + α s + s * T j.succ x.1) 0 :=
        (continuousAt_const.add hα_deriv.hasDerivAt.continuousAt).add (continuousAt_id.mul_const _)
      exact this.congr (Eventually.of_forall fun s ↦ (hm_eq s (α s) x).symm)
    have h0x : m_st 0 (α 0) x ∈ fDerivRange f := by
      rw [hα0, hm00 x]
      exact c.p_mem_fDerivRange x
    exact hcont_m ((isOpen_fDerivRange hf).mem_nhds h0x)
  let Φ : ℝ → ℝ := fun s ↦
    ∑ x : ↥c.X, (c.lam x * p_st s (α s) x) * f (q x / (c.lam x * p_st s (α s) x))
  have hΦ0 : Φ 0 = (fDiv f muM nuM).toReal := by
    rw [toReal_fDiv_fintype_of_fullSupport hf.convexOn hf.apply_one
      (isFullSupportFintype_iff.mp hmuM_full) (isFullSupportFintype_iff.mp hnuM_full)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureOfWeights_real_singleton (fun y ↦ (hq_pos y).le) x,
      measureOfWeights_real_singleton (fun y ↦ (c.nuStar_pos y).le) x]
    rw [hα0, hp00 x, AnchoredConfig.nuStar_def]
  have hΦ_min : IsLocalMin Φ 0 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hG_ev, hm_range_ev] with s hs_sum hs_mem
    have hp_pos_s : ∀ x : ↥c.X, 0 < c.lam x * p_st s (α s) x := fun x ↦
      mul_pos (c.hlam_pos x) (invFDeriv_pos (hs_mem x))
    let nu_s : Measure ↥c.X := measureOfWeights (fun x ↦ c.lam x * p_st s (α s) x)
    have : IsProbabilityMeasure nu_s :=
      isProbabilityMeasure_measureOfWeights (fun x ↦ (hp_pos_s x).le) hs_sum
    have hnu_s_full : IsFullSupportFintype nu_s := isFullSupportFintype_measureOfWeights hp_pos_s
    have hnu_s_exp : IsInFExpFamily f T c.X lamM nu_s :=
      isInFExpFamily_iff.mpr ⟨inferInstance, θ_st s (α s), hs_mem, fun x ↦ by
        rw [measureOfWeights_real_singleton (fun y ↦ (hp_pos_s y).le) x,
          measureOfWeights_real_singleton (fun y ↦ (c.hlam_pos y).le) x,
          fExpFamilyDensity_def]⟩
    have hadapt' := (isEntropyAdapted_def f T).mp hadapt
    have hle_enn : fDiv f muM nuM ≤ fDiv f muM nu_s :=
      hadapt' c.X lamM nuM nuM hlamM_full hnuM_full hnuM_exp (fun _ ↦ rfl)
        muM nu_s hmuM_full hmuM_mom hnu_s_exp
    have hne_top : fDiv f muM nu_s ≠ ⊤ :=
      fDiv_ne_top_of_fintype_fullSupport hf.convexOn hf.apply_one
        (isFullSupportFintype_iff.mp hmuM_full) (isFullSupportFintype_iff.mp hnu_s_full)
    have hle_real : (fDiv f muM nuM).toReal ≤ (fDiv f muM nu_s).toReal :=
      ENNReal.toReal_mono hne_top hle_enn
    rw [toReal_fDiv_fintype_of_fullSupport hf.convexOn hf.apply_one
      (isFullSupportFintype_iff.mp hmuM_full) (isFullSupportFintype_iff.mp hnu_s_full)] at hle_real
    have heq_Φ : Φ s = ∑ x : ↥c.X, nu_s.real {x} * f (muM.real {x} / nu_s.real {x}) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [measureOfWeights_real_singleton (fun y ↦ (hq_pos y).le) x,
        measureOfWeights_real_singleton (fun y ↦ (hp_pos_s y).le) x]
    rw [hΦ0, heq_Φ]
    exact hle_real
  -- Differentiate `Φ` at `s = 0`
  have hΦ_deriv : HasDerivAt Φ
      (∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1 * fLegendreDualAux f (r x)) 0 := by
    have hterm : ∀ x : ↥c.X,
        HasDerivAt (fun s ↦ (c.lam x * p_st s (α s) x) * f (q x / (c.lam x * p_st s (α s) x)))
          (c.nuStar x * c.w x * T j.succ x.1 * fLegendreDualAux f (r x)) 0 := by
      intro x
      have hdenom_s :
          HasStrictDerivAt (fun s ↦ c.lam x * p_st s (α s) x)
            (c.lam x * ((deriv (deriv f) (c.p x))⁻¹ * T j.succ x.1)) 0 :=
        (hp_curve_deriv x).const_mul (c.lam x)
      have hval0 : c.lam x * p_st 0 (α 0) x = c.nuStar x := by
        rw [hα0, hp00 x, AnchoredConfig.nuStar_def]
      have hpersp : HasStrictDerivAt (fun t ↦ f (q x / t) * t)
          (fLegendreDualAux f (q x / (c.lam x * p_st 0 (α 0) x))) (c.lam x * p_st 0 (α 0) x) := by
        rw [hval0]
        exact hasStrictDerivAt_perspective_fDiv hf (hq_pos x) (c.nuStar_pos x)
      have hcomp := (hpersp.comp 0 hdenom_s).hasDerivAt
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_apply]; ring)).congr_deriv ?_
      have hdiv_r : q x / (c.lam x * p_st 0 (α 0) x) = r x := by
        rw [hval0]
        dsimp [q]
        exact mul_div_cancel_right₀ (r x) (c.nuStar_pos x).ne'
      rw [hdiv_r, ← mul_assoc (c.lam x), ← c.nuStar_mul_w x]
      ring
    exact (HasDerivAt.sum fun x _ ↦ hterm x).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [Φ, Finset.sum_apply])
  exact hΦ_min.hasDerivAt_eq_zero hΦ_deriv

end LagrangeIdentity

/-! ### 4. Step 2 (Anchored affine relation) and Remark 10 (KL consistency check) -/

section AffineRelation

private def weightedDualMap {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (W : Submodule ℝ (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] Module.Dual ℝ W where
  toFun u :=
    { toFun := fun g ↦ ∑ i : ι, w i * u i * g.1 i
      map_add' := fun g₁ g₂ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a g ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  map_add' u₁ u₂ := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, LinearMap.add_apply,
      mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a u := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, LinearMap.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma finrank_add_finrank_ker_weightedDualMap {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (W : Submodule ℝ (ι → ℝ)) :
    Module.finrank ℝ W + Module.finrank ℝ (LinearMap.ker (weightedDualMap w W)) =
      Fintype.card ι := by
  let Φ := weightedDualMap w W
  have hΦW_inj : Function.Injective (Φ.comp W.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hg0 : ∑ i : ι, w i * g.1 i * g.1 i = 0 := congr_arg (fun φ ↦ φ g) hg
    have hall : ∀ i ∈ (Finset.univ : Finset ι), w i * g.1 i * g.1 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
        have : 0 ≤ w i * (g.1 i * g.1 i) := mul_nonneg (hw i).le (mul_self_nonneg _)
        linarith).mp hg0
    ext i
    have hi := hall i (Finset.mem_univ i)
    have hsq : g.1 i * g.1 i = 0 := (mul_eq_zero.mp (by linarith)).resolve_left (hw i).ne'
    exact mul_self_eq_zero.mp hsq
  have hΦ_surj : Function.Surjective Φ := by
    have h := LinearMap.finrank_range_add_finrank_ker (Φ.comp W.subtype)
    rw [LinearMap.ker_eq_bot.mpr hΦW_inj, finrank_bot, add_zero] at h
    have hsub_surj : Function.Surjective (Φ.comp W.subtype) := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (h.trans (Subspace.dual_finrank_eq).symm)
    intro φ
    obtain ⟨g, hg⟩ := hsub_surj φ
    exact ⟨g.1, hg⟩
  have h := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_pi] at h
  exact h

private lemma mem_of_forall_orthogonal_mem {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (ι → ℝ)) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {ζ : ι → ℝ}
    (horth : ∀ v : ι → ℝ, (∀ g ∈ S, ∑ i : ι, w i * v i * g i = 0) →
      ∑ i : ι, w i * ζ i * v i = 0) :
    ζ ∈ S := by
  let V : Submodule ℝ (ι → ℝ) := LinearMap.ker (weightedDualMap w S)
  let Ψ := weightedDualMap w V
  have hrank_S := finrank_add_finrank_ker_weightedDualMap hw S
  have hrank_V := finrank_add_finrank_ker_weightedDualMap hw V
  have hV_eq : Module.finrank ℝ V = Module.finrank ℝ (LinearMap.ker (weightedDualMap w S)) := rfl
  have hΨ_eq :
      Module.finrank ℝ (LinearMap.ker Ψ) =
        Module.finrank ℝ (LinearMap.ker (weightedDualMap w V)) := rfl
  rw [← hV_eq] at hrank_S
  rw [← hΨ_eq] at hrank_V
  have hS_le : S ≤ LinearMap.ker Ψ := by
    intro g hg
    rw [LinearMap.mem_ker]
    ext v
    have hv_g : ∑ i : ι, w i * v.1 i * g i = 0 := congr_arg (fun φ ↦ φ ⟨g, hg⟩) v.2
    simp only [Ψ, weightedDualMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    calc ∑ i : ι, w i * g i * v.1 i
        = ∑ i : ι, w i * v.1 i * g i := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := hv_g
  have hS_eq : S = LinearMap.ker Ψ := by
    refine Submodule.eq_of_le_of_finrank_eq hS_le ?_
    change Module.finrank ℝ S = Module.finrank ℝ (LinearMap.ker Ψ)
    omega
  rw [hS_eq, LinearMap.mem_ker]
  ext v
  have hv_orth : ∀ g ∈ S, ∑ i : ι, w i * v.1 i * g i = 0 := fun g hg ↦
    congr_arg (fun φ ↦ φ ⟨g, hg⟩) v.2
  exact horth v.1 hv_orth

/-- Step 2 (`\label{step:affine}`, anchored affine relation): for a centered anchored
configuration (`c.barycenter = 0`) and any `r ∈ R(ν*)`, the vector
`ζ^j(r) = (w(x) T^j(x) h'(r(x)))_{x ∈ X}` belongs to `finiteMomentSpan T c.X`. -/
theorem anchored_affine_relation {k : ℕ} {f : ℝ → ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0)
    (hT0 : ∀ x, T 0 x = 1) (hadapt : IsEntropyAdapted f T)
    (c : AnchoredConfig f T) (hc_center : c.barycenter = 0)
    {r : ↥c.X → ℝ} (hr : c.inPosMomentSet r) (j : Fin k) :
    (fun x : ↥c.X ↦ c.w x * T j.succ x.1 * deriv (fLegendreDualAux f) (r x)) ∈
      finiteMomentSpan T c.X := by
  classical
  refine mem_of_forall_orthogonal_mem (finiteMomentSpan T c.X) c.nuStar_pos fun v hv ↦ ?_
  have hpos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : ↥c.X, 0 < r x + t * v x := by
    rw [Filter.eventually_all]
    intro x
    have hcont : ContinuousAt (fun t : ℝ ↦ r x + t * v x) 0 :=
      continuousAt_const.add (continuousAt_id.mul_const _)
    exact hcont (Ioi_mem_nhds (by simpa using hr.2 x))
  let ψ : ℝ → ℝ := fun t ↦
    ∑ x : ↥c.X, c.nuStar x * c.w x * T j.succ x.1 * fLegendreDualAux f (r x + t * v x)
  have hψ_zero : ψ =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hpos_ev] with t ht_pos
    have hrt : c.inPosMomentSet (fun x ↦ r x + t * v x) := by
      refine ⟨fun g hg ↦ ?_, ht_pos⟩
      have hsplit :
          (∑ x : ↥c.X, c.nuStar x * (r x + t * v x) * g x) =
          (∑ x : ↥c.X, c.nuStar x * r x * g x) + t * (∑ x : ↥c.X, c.nuStar x * v x * g x) := by
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ by ring)
      have hv_g : ∑ x : ↥c.X, c.nuStar x * v x * g x = 0 := hv g hg
      have hr_g : ∑ x : ↥c.X, c.nuStar x * r x * g x = ∑ x : ↥c.X, c.nuStar x * g x := hr.1 g hg
      rw [hsplit, hv_g, mul_zero, add_zero, hr_g]
    exact anchored_lagrange_identity hf hf1 hT0 hadapt c hc_center hrt j
  have hψ_deriv : HasDerivAt ψ
      (∑ x : ↥c.X, c.nuStar x * (c.w x * T j.succ x.1 * deriv (fLegendreDualAux f) (r x)) * v x)
      0 := by
    have hterm : ∀ x : ↥c.X,
        HasDerivAt
          (fun t : ℝ ↦ c.nuStar x * c.w x * T j.succ x.1 * fLegendreDualAux f (r x + t * v x))
          (c.nuStar x * (c.w x * T j.succ x.1 * deriv (fLegendreDualAux f) (r x)) * v x) 0 := by
      intro x
      have hlin0 : HasDerivAt (fun t : ℝ ↦ r x + t * v x) (0 + 1 * v x) 0 :=
        (hasDerivAt_const (0 : ℝ) (r x)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v x))
      have hlin : HasDerivAt (fun t : ℝ ↦ r x + t * v x) (v x) 0 := by
        simpa using hlin0
      have hh : HasDerivAt (fLegendreDualAux f) (deriv (fLegendreDualAux f) (r x))
          (r x + 0 * v x) := by
        rw [zero_mul, add_zero, deriv_fLegendreDualAux hf (hr.2 x)]
        exact hasDerivAt_fLegendreDualAux hf (hr.2 x)
      have hcomp : HasDerivAt (fun t : ℝ ↦ fLegendreDualAux f (r x + t * v x))
          (deriv (fLegendreDualAux f) (r x) * v x) 0 :=
        hh.comp 0 hlin
      exact (hcomp.const_mul (c.nuStar x * c.w x * T j.succ x.1)).congr_deriv (by ring)
    exact (HasDerivAt.sum fun x _ ↦ hterm x).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [ψ, Finset.sum_apply])
  have hderiv0 : deriv ψ 0 = 0 := by
    rw [hψ_zero.deriv_eq]
    simp
  rw [← hderiv0]
  exact hψ_deriv.deriv.symm

/-- Remark 10: for the Kullback–Leibler generator `klGen`, `w ≡ 1` and
`h' ≡ -1`, so `ζ^j(r) = -T^j|_X ∈ S_X` identically for every `r ∈ (0, ∞)^X`. -/
theorem klGen_zeta_mem_finiteMomentSpan {k : ℕ} {T : Fin (k + 1) → ℝ → ℝ}
    (c : AnchoredConfig klGen T) (j : Fin k) {r : ↥c.X → ℝ} (hr : ∀ x : ↥c.X, 0 < r x) :
    (fun x : ↥c.X ↦
      ((invFDeriv klGen (∑ l, c.theta l * T l x.1)) *
        deriv (deriv klGen) (invFDeriv klGen (∑ l, c.theta l * T l x.1)))⁻¹ *
        T j.succ x.1 * deriv (fLegendreDualAux klGen) (r x)) ∈
      finiteMomentSpan T c.X := by
  have heq :
      (fun x : ↥c.X ↦
        ((invFDeriv klGen (∑ l, c.theta l * T l x.1)) *
          deriv (deriv klGen) (invFDeriv klGen (∑ l, c.theta l * T l x.1)))⁻¹ *
          T j.succ x.1 * deriv (fLegendreDualAux klGen) (r x)) =
      -(fun x : ↥c.X ↦ T j.succ x.1) := by
    ext x
    simp only [invFDeriv_klGen, deriv_deriv_klGen_of_pos (Real.exp_pos _),
      mul_inv_cancel₀ (Real.exp_pos _).ne', inv_one, one_mul,
      deriv_fLegendreDualAux_klGen_of_pos (hr x), Pi.neg_apply]
    ring
  rw [heq]
  exact (finiteMomentSpan T c.X).neg_mem
    (restrict_mem_finiteMomentSpan (moment_mem_momentSpan T j.succ) c.X)

end AffineRelation

end Papers.arxiv_2610_21872
