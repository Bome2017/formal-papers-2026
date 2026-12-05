module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Feik, Nicolas Lanzetti, Saverio
   Bolognani, Florian Dörfler, Dario Paccagnan, "Strategically Robust Aggregative Games",
   arXiv:2604.23669 (v1), https://arxiv.org/abs/2604.23669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23669.Existence
public import PaperLib.Analysis.Convex.NormPowerConjugate
public import PaperLib.Optimization.Convex.FenchelRockafellar

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Convex Conjugate Reformulation of the Augmented Game (Corollary 1 & Appendix C)

This module formalizes Corollary 1 and Appendix C
of *Strategically Robust Aggregative Games* (`arXiv:2604.23669v1`) on general real normed spaces
using canonical `TauCeti` Fenchel conjugates (`TauCeti.fenchelConjugate`,
`TauCeti.strongDualPairing`), closed extended-real perspectives via `TauCeti.recessionFun`, and
dual norm-power penalties via `TauCeti.dualNormPerspective`:

1. **Dual conjugates, closed perspective, and norm-power penalty**:
   - `AggregativeGame.partialCostConjugate`: partial Fenchel conjugate $(-J^i)^{*,2}(x^i, v)$ on
     `StrongDual ℝ E`.
   - `convexConstraintAggregateSpace`: $\mathcal{X}_\sigma = \{\sigma \in E : f_k(\sigma) \le 0
     \;\forall k\}$ for extended-real constraints $f_k : E \to \mathbb{R} \cup \{+\infty\}$.
   - `perspectiveConjugateEReal`: exact closed perspective of $f_k^*$ at $(\tau_k, z_k)$,
     evaluating to $\tau_k f_k^*(z_k / \tau_k)$ for $\tau_k > 0$, the recession function
     $(f_k^*)^\infty(z_k)$ at $\tau_k = 0$, and $\top$ for $\tau_k < 0$.
   - `dualNormOptPenalty`: unified extended-real penalty $\lambda^i \psi_p(w / \lambda^i)$
     valid for all $p \ge 1$ and $\lambda^i \ge 0$ (including $\lambda^i = 0$ and $p = 1$).
2. **Weak duality and Case-1 source erratum without constraint qualification**:
   - `augmentedCost_le_corollary1DualObjective`: unconditional weak duality on arbitrary real
     normed spaces for all $p \ge 1$ and $\lambda^i \ge 0$.
   - `corollary1_not_attained_without_slater` (**Case-1 source erratum**): without a constraint
     qualification, the infimum in Corollary 1 need not be attained even for smooth quadratic
     constraints on $\mathbb{R}^1$.

For sharp repairs proving strong `sInf` duality unconditionally in finite dimensions and exact dual
attainment (`\min`) on general normed spaces under Slater's condition, see
`Papers.arxiv_2604_23669.FiniteDimDuality` and
`Papers.arxiv_2604_23669.ConvexDualAttainment`.

## Main declarations

- `AggregativeGame.partialCostConjugate`, `convexConstraintAggregateSpace`,
  `perspectiveConjugateEReal`, `dualNormOptPenalty`, `corollary1DualObjective`.
- `augmentedCost_le_corollary1DualObjective`.
- `corollary1_not_attained_without_slater`.

## Source correspondence

- `chapters/2_theory.tex`,
  `\label{eq:equivalent_game1:computational}` (Corollary 1, lines 186–210) and
  `chapters/appendix_proofs.tex` (Appendix C, lines 77–80).

## Formalization Notes

See `README.md#formalization-notes`: `2_theory.tex:186-210` states `\min` without a constraint
qualification; formalized in `corollary1_not_attained_without_slater` with sharp repairs in
`FiniteDimDuality.lean` and `ConvexDualAttainment.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2604_23669

/-! ### 1. Private Extended-Real Sum Helpers -/

section Helpers

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, ((g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_le_sum {ι : Type*} (s : Finset ι) {f g : ι → EReal}
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma inv_smul_add_combo {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x₁ x₂ : V} {t₁ t₂ a b : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht : 0 < a * t₁ + b * t₂) :
    (a * t₁ + b * t₂)⁻¹ • (a • x₁ + b • x₂) =
      (a * t₁ / (a * t₁ + b * t₂)) • (t₁⁻¹ • x₁) +
        (b * t₂ / (a * t₁ + b * t₂)) • (t₂⁻¹ • x₂) := by
  simp only [div_eq_inv_mul]
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp [ht₁.ne', ht₂.ne', ht.ne']

end Helpers

/-! ### 2. Conjugates, Closed Perspectives, and Dual Norm-Power Penalties -/

section DualCarriers

variable {N : ℕ} {E : Type*}

namespace AggregativeGame

/-- Player $i$'s partial Fenchel conjugate $(-J^i)^{*,2}(x^i, v) =
\sup_{\sigma \in E} (\langle v, \sigma \rangle + J^i(x^i, \sigma))$ with respect to the
aggregate variable, defined via `TauCeti.fenchelConjugate TauCeti.strongDualPairing`. -/
def partialCostConjugate [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : AggregativeGame N E) (i : Fin N) (x_i : E) (v : StrongDual ℝ E) : EReal :=
  TauCeti.fenchelConjugate TauCeti.strongDualPairing (fun σ : E ↦ (-G.cost i x_i σ : EReal)) v

/-- Defining formula for `partialCostConjugate`. -/
theorem partialCostConjugate_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : AggregativeGame N E) (i : Fin N) (x_i : E) (v : StrongDual ℝ E) :
    G.partialCostConjugate i x_i v =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (fun σ : E ↦ (-G.cost i x_i σ : EReal)) v := (rfl)

/-- Fenchel--Young inequality for the partial cost conjugate:
$v(\sigma) + J^i(x^i, \sigma) \le (-J^i)^{*,2}(x^i, v)$. -/
theorem apply_add_cost_le_partialCostConjugate [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : AggregativeGame N E) (i : Fin N) (x_i : E) (v : StrongDual ℝ E) (σ : E) :
    ((v σ + G.cost i x_i σ : ℝ) : EReal) ≤ G.partialCostConjugate i x_i v := by
  have h := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
    (fun s : E ↦ (-G.cost i x_i s : EReal)) σ v
  rw [TauCeti.strongDualPairing_apply, ← EReal.coe_neg, ← EReal.coe_sub, sub_neg_eq_add] at h
  exact h.trans_eq (partialCostConjugate_def G i x_i v).symm

end AggregativeGame

/-- The aggregate constraint set $\mathcal{X}_\sigma = \{\sigma \in E : f_k(\sigma) \le 0
\;\forall k\}$ defined by extended-real constraint functions $f_k : E \to \mathbb{R} \cup
\{+\infty\}$. -/
def convexConstraintAggregateSpace {K : ℕ} (f : Fin K → E → EReal) : Set E :=
  {σ : E | ∀ k : Fin K, f k σ ≤ 0}

/-- Defining set-comprehension of `convexConstraintAggregateSpace`. -/
theorem convexConstraintAggregateSpace_def {K : ℕ} (f : Fin K → E → EReal) :
    convexConstraintAggregateSpace f = {σ : E | ∀ k : Fin K, f k σ ≤ 0} := (rfl)

@[simp, grind =]
theorem mem_convexConstraintAggregateSpace_iff {K : ℕ} {f : Fin K → E → EReal} {σ : E} :
    σ ∈ convexConstraintAggregateSpace f ↔ ∀ k : Fin K, f k σ ≤ 0 := (Iff.rfl)

/-- The closed extended-real perspective of $f_k^*$ with respect to `TauCeti.strongDualPairing`:
- $\tau f_k^*(\tau^{-1} z)$ when $\tau > 0$,
- the recession function $(f_k^*)^\infty(z)$ (`TauCeti.recessionFun`) when $\tau = 0$,
- $\top$ when $\tau < 0$. -/
def perspectiveConjugateEReal [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fk : E → EReal) (τ : ℝ) (z : StrongDual ℝ E) : EReal :=
  if 0 < τ then
    (τ : EReal) * TauCeti.fenchelConjugate TauCeti.strongDualPairing fk (τ⁻¹ • z)
  else if τ = 0 then
    TauCeti.recessionFun (TauCeti.fenchelConjugate TauCeti.strongDualPairing fk) z
  else ⊤

/-- Defining formula for `perspectiveConjugateEReal`. -/
theorem perspectiveConjugateEReal_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fk : E → EReal) (τ : ℝ) (z : StrongDual ℝ E) :
    perspectiveConjugateEReal fk τ z =
      if 0 < τ then
        (τ : EReal) * TauCeti.fenchelConjugate TauCeti.strongDualPairing fk (τ⁻¹ • z)
      else if τ = 0 then
        TauCeti.recessionFun (TauCeti.fenchelConjugate TauCeti.strongDualPairing fk) z
      else ⊤ := (rfl)

@[simp]
theorem perspectiveConjugateEReal_of_pos [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fk : E → EReal) {τ : ℝ} (hτ : 0 < τ) (z : StrongDual ℝ E) :
    perspectiveConjugateEReal fk τ z =
      (τ : EReal) * TauCeti.fenchelConjugate TauCeti.strongDualPairing fk (τ⁻¹ • z) := by
  rw [perspectiveConjugateEReal_def, ite_eq_left hτ]

@[simp]
theorem perspectiveConjugateEReal_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fk : E → EReal) (z : StrongDual ℝ E) :
    perspectiveConjugateEReal fk 0 z =
      TauCeti.recessionFun (TauCeti.fenchelConjugate TauCeti.strongDualPairing fk) z := by
  rw [perspectiveConjugateEReal_def, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]

@[simp]
theorem perspectiveConjugateEReal_of_neg [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fk : E → EReal) {τ : ℝ} (hτ : τ < 0) (z : StrongDual ℝ E) :
    perspectiveConjugateEReal fk τ z = ⊤ := by
  rw [perspectiveConjugateEReal_def, ite_eq_right (not_lt.2 hτ.le), ite_eq_right hτ.ne]

/-- Properness of the Fenchel conjugate of a proper convex LSC function. -/
theorem fenchelConjugate_isProper [NormedAddCommGroup E] [NormedSpace ℝ E] {fk : E → EReal}
    (hfk_bot : ∀ s, fk s ≠ ⊥) (hfk_conv : Convex ℝ {q : E × ℝ | fk q.1 ≤ q.2})
    (hfk_lsc : LowerSemicontinuous fk) (hfk_top : ∃ σ₀, fk σ₀ ≠ ⊤) :
    TauCeti.IsProper (TauCeti.fenchelConjugate TauCeti.strongDualPairing fk) := by
  obtain ⟨σ₀, hσ₀⟩ := hfk_top
  have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
    (B := TauCeti.strongDualPairing (E := E))
    (fun ℓ ↦ ⟨ℓ, fun _ ↦ TauCeti.strongDualPairing_apply _ ℓ⟩)
    hfk_conv hfk_lsc hfk_bot
  have hex : ∃ w₀ : StrongDual ℝ E,
      TauCeti.fenchelConjugate TauCeti.strongDualPairing fk w₀ ≠ ⊤ := by
    by_contra! hall
    have h1 := congrFun hbiconj σ₀
    rw [show TauCeti.fenchelConjugate TauCeti.strongDualPairing fk = ⊤ from funext hall,
      TauCeti.fenchelConjugate_top] at h1
    exact hfk_bot σ₀ h1.symm
  obtain ⟨w₀, hw₀⟩ := hex
  exact TauCeti.isProper_iff.2 ⟨fun w ↦ TauCeti.fenchelConjugate_ne_bot _ hσ₀ w, w₀, hw₀⟩

theorem perspectiveConjugateEReal_zero_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fk : E → EReal} (hfk_prop : TauCeti.IsProper fk)
    (hfk_conv : Convex ℝ {p : E × ℝ | fk p.1 ≤ p.2}) (hfk_lsc : LowerSemicontinuous fk) :
    perspectiveConjugateEReal fk 0 0 = 0 := by
  rw [perspectiveConjugateEReal_zero]
  exact TauCeti.recessionFun_zero
    (fenchelConjugate_isProper hfk_prop.ne_bot hfk_conv hfk_lsc hfk_prop.exists_ne_top)

theorem perspectiveConjugateEReal_ne_bot [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fk : E → EReal} (hfk_prop : TauCeti.IsProper fk)
    (hfk_conv : Convex ℝ {p : E × ℝ | fk p.1 ≤ p.2}) (hfk_lsc : LowerSemicontinuous fk)
    (τ : ℝ) (z : StrongDual ℝ E) : perspectiveConjugateEReal fk τ z ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hfk_prop.exists_ne_top
  rcases lt_trichotomy 0 τ with hpos | rfl | hneg
  · rw [perspectiveConjugateEReal_of_pos fk hpos]
    exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _),
      .inr (TauCeti.fenchelConjugate_ne_bot _ hx₀ _),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hpos.le)⟩
  · rw [perspectiveConjugateEReal_zero]
    exact (fenchelConjugate_isProper hfk_prop.ne_bot hfk_conv hfk_lsc
      ⟨x₀, hx₀⟩).recessionFun_ne_bot z
  · rw [perspectiveConjugateEReal_of_neg fk hneg]; exact top_ne_bot

/-- Positive homogeneity of degree $1$ of `perspectiveConjugateEReal`. -/
theorem perspectiveConjugateEReal_smul_of_pos [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fk : E → EReal) {t : ℝ} (ht : 0 < t) (τ : ℝ) (z : StrongDual ℝ E) :
    perspectiveConjugateEReal fk (t * τ) (t • z) =
      (t : EReal) * perspectiveConjugateEReal fk τ z := by
  rcases lt_trichotomy 0 τ with hτ | rfl | hτ
  · have htτ : 0 < t * τ := mul_pos ht hτ
    rw [perspectiveConjugateEReal_of_pos fk htτ, perspectiveConjugateEReal_of_pos fk hτ,
      ← mul_assoc, ← EReal.coe_mul]
    congr 2
    rw [mul_inv_rev, mul_smul, inv_smul_smul₀ ht.ne']
  · rw [mul_zero, perspectiveConjugateEReal_zero, perspectiveConjugateEReal_zero,
      TauCeti.recessionFun_smul_of_pos ht z]
  · have htτ : t * τ < 0 := mul_neg_of_pos_of_neg ht hτ
    rw [perspectiveConjugateEReal_of_neg fk htτ, perspectiveConjugateEReal_of_neg fk hτ,
      EReal.coe_mul_top_of_pos ht]

/-- Convexity of the real epigraph of `perspectiveConjugateEReal fk` on
`(ℝ × StrongDual ℝ E) × ℝ`. -/
theorem convex_epigraph_perspectiveConjugateEReal [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fk : E → EReal} (hfk_bot : ∀ s, fk s ≠ ⊥)
    (hfk_conv : Convex ℝ {q : E × ℝ | fk q.1 ≤ q.2}) (hfk_lsc : LowerSemicontinuous fk)
    (hfk_top : ∃ σ₀, fk σ₀ ≠ ⊤) :
    Convex ℝ {q : (ℝ × StrongDual ℝ E) × ℝ | perspectiveConjugateEReal fk q.1.1 q.1.2 ≤ q.2} := by
  let φ := TauCeti.fenchelConjugate TauCeti.strongDualPairing fk
  have hφ_prop : TauCeti.IsProper φ :=
    fenchelConjugate_isProper hfk_bot hfk_conv hfk_lsc hfk_top
  have hφ_conv : Convex ℝ {p : StrongDual ℝ E × ℝ | φ p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate TauCeti.strongDualPairing fk
  rintro ⟨⟨τ₁, z₁⟩, s₁⟩ hs₁ ⟨⟨τ₂, z₂⟩, s₂⟩ hs₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hs₁ hs₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hs₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hs₁
  have hτ₁_nn : 0 ≤ τ₁ := by
    by_contra! hlt
    rw [perspectiveConjugateEReal_of_neg fk hlt, top_le_iff] at hs₁
    exact EReal.coe_ne_top s₁ hs₁
  have hτ₂_nn : 0 ≤ τ₂ := by
    by_contra! hlt
    rw [perspectiveConjugateEReal_of_neg fk hlt, top_le_iff] at hs₂
    exact EReal.coe_ne_top s₂ hs₂
  change perspectiveConjugateEReal fk (a * τ₁ + b * τ₂) (a • z₁ + b • z₂) ≤
    ((a * s₁ + b * s₂ : ℝ) : EReal)
  rcases eq_or_lt_of_le hτ₁_nn with rfl | hτ₁_pos <;>
    rcases eq_or_lt_of_le hτ₂_nn with rfl | hτ₂_pos
  · simp only [mul_zero, add_zero, perspectiveConjugateEReal_zero] at hs₁ hs₂ ⊢
    have hadd := TauCeti.recessionFun_add_le_of_isProper hφ_prop (a • z₁) (b • z₂)
    rw [TauCeti.recessionFun_smul_of_pos ha_pos, TauCeti.recessionFun_smul_of_pos hb_pos] at hadd
    have hmul₁ := mul_le_mul_of_nonneg_left hs₁ (EReal.coe_nonneg.2 ha)
    have hmul₂ := mul_le_mul_of_nonneg_left hs₂ (EReal.coe_nonneg.2 hb)
    exact hadd.trans ((add_le_add hmul₁ hmul₂).trans_eq (by
      simp [← EReal.coe_mul, ← EReal.coe_add]))
  · rw [perspectiveConjugateEReal_zero] at hs₁
    rw [perspectiveConjugateEReal_of_pos fk hτ₂_pos] at hs₂
    change (τ₂ : EReal) * φ (τ₂⁻¹ • z₂) ≤ (s₂ : EReal) at hs₂
    have hτ_pos : 0 < a * 0 + b * τ₂ := by
      rw [mul_zero, zero_add]; exact mul_pos hb_pos hτ₂_pos
    rw [perspectiveConjugateEReal_of_pos fk hτ_pos]
    have hφ₂_top : φ (τ₂⁻¹ • z₂) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_mul_top_of_pos hτ₂_pos, top_le_iff] at hs₂
      exact EReal.coe_ne_top s₂ hs₂
    have hrec₁_top : TauCeti.recessionFun φ z₁ ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top s₁) hs₁
    have hrec₁_bot : TauCeti.recessionFun φ z₁ ≠ ⊥ := hφ_prop.recessionFun_ne_bot z₁
    have harg : (a * 0 + b * τ₂)⁻¹ • (a • z₁ + b • z₂) =
        τ₂⁻¹ • z₂ + (a / (b * τ₂)) • z₁ := by
      rw [mul_zero, zero_add, smul_add, smul_smul, smul_smul, add_comm]
      congr 2 <;> field_simp [hb_pos.ne', hτ₂_pos.ne']
    rw [harg]
    have hrec := hφ_prop.apply_add_le_add_recessionFun hφ₂_top (d := (a / (b * τ₂)) • z₁)
    rw [TauCeti.recessionFun_smul_of_pos (div_pos ha_pos (mul_pos hb_pos hτ₂_pos))] at hrec
    change φ (τ₂⁻¹ • z₂ + (a / (b * τ₂)) • z₁) ≤
      φ (τ₂⁻¹ • z₂) + ((a / (b * τ₂) : ℝ) : EReal) * TauCeti.recessionFun φ z₁ at hrec
    rw [← EReal.coe_toReal hφ₂_top (hφ_prop.ne_bot _)] at hs₂
    rw [← EReal.coe_toReal hrec₁_top hrec₁_bot] at hs₁
    rw [← EReal.coe_toReal hφ₂_top (hφ_prop.ne_bot _),
      ← EReal.coe_toReal hrec₁_top hrec₁_bot] at hrec
    rw [← EReal.coe_mul, ← EReal.coe_add] at hrec
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hs₂
    rw [EReal.coe_le_coe_iff] at hs₁
    have hcomb : (a * 0 + b * τ₂) *
        ((φ (τ₂⁻¹ • z₂)).toReal + a / (b * τ₂) * (TauCeti.recessionFun φ z₁).toReal) ≤
        a * s₁ + b * s₂ := by
      have hid : (a * 0 + b * τ₂) *
          ((φ (τ₂⁻¹ • z₂)).toReal + a / (b * τ₂) * (TauCeti.recessionFun φ z₁).toReal) =
          b * (τ₂ * (φ (τ₂⁻¹ • z₂)).toReal) + a * (TauCeti.recessionFun φ z₁).toReal := by
        field_simp [hb_pos.ne', hτ₂_pos.ne']; ring
      rw [hid]; nlinarith
    exact (mul_le_mul_of_nonneg_left hrec (EReal.coe_nonneg.2 hτ_pos.le)).trans
      (by rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact hcomb)
  · rw [perspectiveConjugateEReal_of_pos fk hτ₁_pos] at hs₁
    change (τ₁ : EReal) * φ (τ₁⁻¹ • z₁) ≤ (s₁ : EReal) at hs₁
    rw [perspectiveConjugateEReal_zero] at hs₂
    have hτ_pos : 0 < a * τ₁ + b * 0 := by
      rw [mul_zero, add_zero]; exact mul_pos ha_pos hτ₁_pos
    rw [perspectiveConjugateEReal_of_pos fk hτ_pos]
    have hφ₁_top : φ (τ₁⁻¹ • z₁) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_mul_top_of_pos hτ₁_pos, top_le_iff] at hs₁
      exact EReal.coe_ne_top s₁ hs₁
    have hrec₂_top : TauCeti.recessionFun φ z₂ ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top s₂) hs₂
    have hrec₂_bot : TauCeti.recessionFun φ z₂ ≠ ⊥ := hφ_prop.recessionFun_ne_bot z₂
    have harg : (a * τ₁ + b * 0)⁻¹ • (a • z₁ + b • z₂) =
        τ₁⁻¹ • z₁ + (b / (a * τ₁)) • z₂ := by
      rw [mul_zero, add_zero, smul_add, smul_smul, smul_smul]
      congr 2 <;> field_simp [ha_pos.ne', hτ₁_pos.ne']
    rw [harg]
    have hrec := hφ_prop.apply_add_le_add_recessionFun hφ₁_top (d := (b / (a * τ₁)) • z₂)
    rw [TauCeti.recessionFun_smul_of_pos (div_pos hb_pos (mul_pos ha_pos hτ₁_pos))] at hrec
    change φ (τ₁⁻¹ • z₁ + (b / (a * τ₁)) • z₂) ≤
      φ (τ₁⁻¹ • z₁) + ((b / (a * τ₁) : ℝ) : EReal) * TauCeti.recessionFun φ z₂ at hrec
    rw [← EReal.coe_toReal hφ₁_top (hφ_prop.ne_bot _)] at hs₁
    rw [← EReal.coe_toReal hrec₂_top hrec₂_bot] at hs₂
    rw [← EReal.coe_toReal hφ₁_top (hφ_prop.ne_bot _),
      ← EReal.coe_toReal hrec₂_top hrec₂_bot] at hrec
    rw [← EReal.coe_mul, ← EReal.coe_add] at hrec
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hs₁
    rw [EReal.coe_le_coe_iff] at hs₂
    have hcomb : (a * τ₁ + b * 0) *
        ((φ (τ₁⁻¹ • z₁)).toReal + b / (a * τ₁) * (TauCeti.recessionFun φ z₂).toReal) ≤
        a * s₁ + b * s₂ := by
      have hid : (a * τ₁ + b * 0) *
          ((φ (τ₁⁻¹ • z₁)).toReal + b / (a * τ₁) * (TauCeti.recessionFun φ z₂).toReal) =
          a * (τ₁ * (φ (τ₁⁻¹ • z₁)).toReal) + b * (TauCeti.recessionFun φ z₂).toReal := by
        field_simp [ha_pos.ne', hτ₁_pos.ne']; ring
      rw [hid]; nlinarith
    exact (mul_le_mul_of_nonneg_left hrec (EReal.coe_nonneg.2 hτ_pos.le)).trans
      (by rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact hcomb)
  · rw [perspectiveConjugateEReal_of_pos fk hτ₁_pos] at hs₁
    rw [perspectiveConjugateEReal_of_pos fk hτ₂_pos] at hs₂
    change (τ₁ : EReal) * φ (τ₁⁻¹ • z₁) ≤ (s₁ : EReal) at hs₁
    change (τ₂ : EReal) * φ (τ₂⁻¹ • z₂) ≤ (s₂ : EReal) at hs₂
    have hτ_pos : 0 < a * τ₁ + b * τ₂ :=
      add_pos (mul_pos ha_pos hτ₁_pos) (mul_pos hb_pos hτ₂_pos)
    rw [perspectiveConjugateEReal_of_pos fk hτ_pos, inv_smul_add_combo hτ₁_pos hτ₂_pos hτ_pos]
    have hφ₁_top : φ (τ₁⁻¹ • z₁) ≠ ⊤ := fun htop ↦ EReal.coe_ne_top s₁
      (top_le_iff.1 ((htop ▸ hs₁).trans_eq' (EReal.coe_mul_top_of_pos hτ₁_pos)))
    have hφ₂_top : φ (τ₂⁻¹ • z₂) ≠ ⊤ := fun htop ↦ EReal.coe_ne_top s₂
      (top_le_iff.1 ((htop ▸ hs₂).trans_eq' (EReal.coe_mul_top_of_pos hτ₂_pos)))
    let α₁ : ℝ := a * τ₁ / (a * τ₁ + b * τ₂)
    let α₂ : ℝ := b * τ₂ / (a * τ₁ + b * τ₂)
    have hα₁ : 0 ≤ α₁ := div_nonneg (mul_nonneg ha hτ₁_pos.le) hτ_pos.le
    have hα₂ : 0 ≤ α₂ := div_nonneg (mul_nonneg hb hτ₂_pos.le) hτ_pos.le
    have hα_sum : α₁ + α₂ = 1 := by simp only [α₁, α₂, ← add_div, div_self hτ_pos.ne']
    have hconv := TauCeti.le_coe_of_convex_epigraph hφ_conv hφ₁_top hφ₂_top hα₁ hα₂ hα_sum
    have hmul := mul_le_mul_of_nonneg_left hconv (EReal.coe_nonneg.2 hτ_pos.le)
    rw [← EReal.coe_mul] at hmul
    have hs₁' : τ₁ * (φ (τ₁⁻¹ • z₁)).toReal ≤ s₁ := by
      have h := hs₁
      rw [← EReal.coe_toReal hφ₁_top (hφ_prop.ne_bot _), ← EReal.coe_mul,
        EReal.coe_le_coe_iff] at h
      exact h
    have hs₂' : τ₂ * (φ (τ₂⁻¹ • z₂)).toReal ≤ s₂ := by
      have h := hs₂
      rw [← EReal.coe_toReal hφ₂_top (hφ_prop.ne_bot _), ← EReal.coe_mul,
        EReal.coe_le_coe_iff] at h
      exact h
    refine hmul.trans (EReal.coe_le_coe_iff.2 ?_)
    have hid : (a * τ₁ + b * τ₂) *
        (α₁ * (φ (τ₁⁻¹ • z₁)).toReal + α₂ * (φ (τ₂⁻¹ • z₂)).toReal) =
        a * (τ₁ * (φ (τ₁⁻¹ • z₁)).toReal) + b * (τ₂ * (φ (τ₂⁻¹ • z₂)).toReal) := by
      simp only [α₁, α₂]; field_simp [hτ_pos.ne']
    rw [hid]; nlinarith

/-- For a real-valued convex LSC function $f_k : E \to \mathbb{R}$, the recession function of
$f_k^*$ at any nonzero dual vector is $\top$. -/
theorem perspectiveConjugateEReal_zero_of_ne_zero_coe [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fk : E → ℝ} (hfk_conv : Convex ℝ {p : E × ℝ | (fk p.1 : EReal) ≤ p.2})
    (hfk_lsc : LowerSemicontinuous (fun σ : E ↦ (fk σ : EReal)))
    {z : StrongDual ℝ E} (hz : z ≠ 0) :
    perspectiveConjugateEReal (fun σ : E ↦ (fk σ : EReal)) 0 z = ⊤ := by
  have hprop : TauCeti.IsProper (fun σ : E ↦ (fk σ : EReal)) := TauCeti.isProper_coe fk
  rw [perspectiveConjugateEReal_zero]
  have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
    (B := TauCeti.strongDualPairing (E := E))
    (fun ℓ ↦ ⟨ℓ, fun _ ↦ TauCeti.strongDualPairing_apply _ ℓ⟩)
    hfk_conv hfk_lsc hprop.ne_bot
  have hex_dom : ∃ w₀ : StrongDual ℝ E,
      TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (fun σ : E ↦ (fk σ : EReal)) w₀ ≠ ⊤ := by
    by_contra! hall
    have h1 := congrFun hbiconj 0
    rw [show TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (fun σ : E ↦ (fk σ : EReal)) = ⊤ from funext hall,
      TauCeti.fenchelConjugate_top] at h1
    exact EReal.coe_ne_bot (fk 0) h1.symm
  obtain ⟨w₀, hw₀_top⟩ := hex_dom
  have hw₀_bot : TauCeti.fenchelConjugate TauCeti.strongDualPairing
      (fun σ : E ↦ (fk σ : EReal)) w₀ ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (f := fun σ : E ↦ (fk σ : EReal))
      (EReal.coe_ne_top (fk 0)) w₀
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : E, z σ₀ ≠ 0 := by
    by_contra! hall; exact hz (ContinuousLinearMap.ext hall)
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : E, 0 < z σ₁ :=
    (lt_or_gt_of_ne hσ₀).elim (fun hlt ↦ ⟨-σ₀, by simp [hlt]⟩) (fun hgt ↦ ⟨σ₀, hgt⟩)
  refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun M _ ↦ ?_)
  let R : ℝ := (max M 0 + 1) / z σ₁
  have hR : 0 < R := div_pos (by linarith [le_max_right M 0]) hσ₁
  let σR : E := R • σ₁
  let c : ℝ := w₀ σR - fk σR -
    (TauCeti.fenchelConjugate TauCeti.strongDualPairing
      (fun σ : E ↦ (fk σ : EReal)) w₀).toReal
  let t : ℝ := max 1 (|c| + 1)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfy := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
    (fun σ : E ↦ (fk σ : EReal)) σR (w₀ + t • z)
  have hq := TauCeti.mul_sub_toReal_le_recessionFun (d := z) hw₀_top hw₀_bot ht
  have hsub : ((z σR + t⁻¹ * c : ℝ) : EReal) ≤
      ((t⁻¹ : ℝ) : EReal) * (TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (fun σ : E ↦ (fk σ : EReal)) (w₀ + t • z) -
        (TauCeti.fenchelConjugate TauCeti.strongDualPairing
          (fun σ : E ↦ (fk σ : EReal)) w₀).toReal) := by
    have h1 : ((w₀ σR + t * z σR - fk σR : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate TauCeti.strongDualPairing
          (fun σ : E ↦ (fk σ : EReal)) (w₀ + t • z) := by
      rw [TauCeti.strongDualPairing_apply, add_apply, smul_apply, smul_eq_mul,
        ← EReal.coe_sub] at hfy
      exact hfy
    have h2 := EReal.sub_le_sub h1 (le_refl ((TauCeti.fenchelConjugate TauCeti.strongDualPairing
      (fun σ : E ↦ (fk σ : EReal)) w₀).toReal : EReal))
    have hmul := mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.2 (inv_pos.2 ht).le)
    rw [← EReal.coe_sub, ← EReal.coe_mul] at hmul
    refine le_trans (le_of_eq ?_) hmul
    rw [EReal.coe_eq_coe_iff]; dsimp only [c]; field_simp [ht.ne']; ring
  have hz_R : M ≤ z σR + t⁻¹ * c := by
    have hval : z σR = max M 0 + 1 := by
      dsimp only [σR, R]; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hσ₁.ne']
    have htc : -1 ≤ t⁻¹ * c := by
      have hle : |c| ≤ t := by linarith [le_max_right (1 : ℝ) (|c| + 1)]
      have hdiv : |t⁻¹ * c| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 ht)]
        exact (inv_mul_le_one₀ ht).2 hle
      linarith [(abs_le.1 hdiv).1]
    linarith [le_max_left M 0]
  exact (EReal.coe_le_coe_iff.2 hz_R).trans (hsub.trans hq)

/-- Fundamental weak-duality bound for `perspectiveConjugateEReal` on
$\mathcal{X}_\sigma = \{\sigma \mid f_k(\sigma) \le 0\}$: whenever $f_k$ is proper, convex, and
lower semicontinuous with $f_k(\sigma) \le 0$ and $\tau \ge 0$, we have
$z(\sigma) \le \mathrm{perspectiveConjugateEReal}(f_k, \tau, z)$. -/
theorem apply_le_perspectiveConjugateEReal [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fk : E → EReal} (hfk_bot : ∀ s, fk s ≠ ⊥)
    (hfk_conv : Convex ℝ {p : E × ℝ | fk p.1 ≤ p.2}) (hfk_lsc : LowerSemicontinuous fk)
    {σ : E} (hσ : fk σ ≤ 0) {τ : ℝ} (hτ : 0 ≤ τ) (z : StrongDual ℝ E) :
    (z σ : EReal) ≤ perspectiveConjugateEReal fk τ z := by
  have hfk_top : fk σ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hσ
  have hfk_prop : TauCeti.IsProper fk := TauCeti.isProper_iff.2 ⟨hfk_bot, σ, hfk_top⟩
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [perspectiveConjugateEReal_zero]
    have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      (B := TauCeti.strongDualPairing (E := E))
      (fun ℓ ↦ ⟨ℓ, fun _ ↦ TauCeti.strongDualPairing_apply _ ℓ⟩)
      hfk_conv hfk_lsc hfk_bot
    have hex_dom : ∃ w₀ : StrongDual ℝ E,
        TauCeti.fenchelConjugate TauCeti.strongDualPairing fk w₀ ≠ ⊤ := by
      by_contra! hall
      have h1 := congrFun hbiconj σ
      rw [show TauCeti.fenchelConjugate TauCeti.strongDualPairing fk = ⊤ from funext hall,
        TauCeti.fenchelConjugate_top] at h1
      exact hfk_bot σ h1.symm
    obtain ⟨w₀, hw₀_top⟩ := hex_dom
    have hw₀_bot : TauCeti.fenchelConjugate TauCeti.strongDualPairing fk w₀ ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing hfk_top w₀
    refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hr
    have hgap : 0 < z σ - r := sub_pos.2 hr
    let c : ℝ := w₀ σ - (fk σ).toReal -
      (TauCeti.fenchelConjugate TauCeti.strongDualPairing fk w₀).toReal
    let t : ℝ := max 1 ((|c| + 1) / (z σ - r))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hfy := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing fk σ (w₀ + t • z)
    have hq := TauCeti.mul_sub_toReal_le_recessionFun (d := z) hw₀_top hw₀_bot ht_pos
    have hfy_coe : ((w₀ σ + t * z σ - (fk σ).toReal : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate TauCeti.strongDualPairing fk (w₀ + t • z) := by
      rw [← EReal.coe_toReal hfk_top (hfk_bot σ), TauCeti.strongDualPairing_apply,
        add_apply, smul_apply, smul_eq_mul, ← EReal.coe_sub] at hfy
      exact hfy
    have hsub := EReal.sub_le_sub hfy_coe (le_refl ((TauCeti.fenchelConjugate
      TauCeti.strongDualPairing fk w₀).toReal : EReal))
    have hmul := mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.2 (inv_pos.2 ht_pos).le)
    rw [← EReal.coe_sub, ← EReal.coe_mul] at hmul
    refine (EReal.coe_le_coe_iff.2 ?_).trans (hmul.trans hq)
    have hm := mul_le_mul_of_nonneg_right (le_max_right 1 ((|c| + 1) / (z σ - r))) hgap.le
    rw [div_mul_cancel₀ _ hgap.ne'] at hm
    have hlin : t * r ≤ c + t * z σ := by linarith [neg_abs_le c]
    calc r = t⁻¹ * (t * r) := by rw [inv_mul_cancel_left₀ ht_pos.ne']
      _ ≤ t⁻¹ * (w₀ σ + t * z σ - (fk σ).toReal -
          (TauCeti.fenchelConjugate TauCeti.strongDualPairing fk w₀).toReal) :=
        mul_le_mul_of_nonneg_left (by dsimp only [c] at hlin; linarith) (inv_pos.2 ht_pos).le
  · rw [perspectiveConjugateEReal_of_pos fk hτ_pos]
    have hfy := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing fk σ (τ⁻¹ • z)
    rw [TauCeti.strongDualPairing_apply] at hfy
    have hmul := mul_le_mul_of_nonneg_left hfy (EReal.coe_nonneg.2 hτ_pos.le)
    have hle1 : ((z σ : ℝ) : EReal) ≤ (τ : EReal) * ((((τ⁻¹ • z) σ : ℝ) : EReal) - fk σ) := by
      have hfk_nonpos_r : (fk σ).toReal ≤ 0 := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hfk_top (hfk_bot σ), EReal.coe_zero]
        exact hσ
      rw [← EReal.coe_toReal hfk_top (hfk_bot σ), ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.coe_le_coe_iff, smul_apply, smul_eq_mul, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hτ_pos.ne', one_mul]
      nlinarith
    exact hle1.trans hmul

/-- The extended-real dual norm-power penalty $\lambda \psi_p(w / \lambda)$ on `StrongDual ℝ E`:
for $1 < p$, uses `TauCeti.dualNormPerspective (p / (p - 1)) lam w`; for $p = 1$, uses
`TauCeti.erealIndicator {ψ | ‖ψ‖ ≤ lam} w`; and $\top$ otherwise. Valid for all $\lambda \ge 0$
(including $\lambda = 0$). -/
def dualNormOptPenalty [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p lam : ℝ) (w : StrongDual ℝ E) : EReal :=
  if 1 < p then TauCeti.dualNormPerspective (p / (p - 1)) lam w
  else if p = 1 then TauCeti.erealIndicator {ψ : StrongDual ℝ E | ‖ψ‖ ≤ lam} w
  else ⊤

/-- Defining formula for `dualNormOptPenalty`. -/
theorem dualNormOptPenalty_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p lam : ℝ) (w : StrongDual ℝ E) :
    dualNormOptPenalty p lam w =
      if 1 < p then TauCeti.dualNormPerspective (p / (p - 1)) lam w
      else if p = 1 then TauCeti.erealIndicator {ψ : StrongDual ℝ E | ‖ψ‖ ≤ lam} w
      else ⊤ := (rfl)

@[simp]
theorem dualNormOptPenalty_of_one_lt [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (lam : ℝ) (w : StrongDual ℝ E) :
    dualNormOptPenalty p lam w = TauCeti.dualNormPerspective (p / (p - 1)) lam w := by
  rw [dualNormOptPenalty_def, ite_eq_left hp]

@[simp]
theorem dualNormOptPenalty_one [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (w : StrongDual ℝ E) :
    dualNormOptPenalty 1 lam w = TauCeti.erealIndicator {ψ : StrongDual ℝ E | ‖ψ‖ ≤ lam} w := by
  rw [dualNormOptPenalty_def, ite_eq_right (lt_irrefl 1), ite_eq_left rfl]

theorem dualNormOptPenalty_two [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : 0 < lam) (w : StrongDual ℝ E) :
    dualNormOptPenalty 2 lam w = ((‖w‖ ^ 2 / (4 * lam) : ℝ) : EReal) := by
  rw [dualNormOptPenalty_of_one_lt one_lt_two, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
    TauCeti.dualNormPerspective_of_pos _ hlam, TauCeti.normConjCoeff_two, EReal.coe_eq_coe_iff,
    Real.rpow_two]
  field_simp [hlam.ne']

theorem dualNormOptPenalty_ne_bot [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p lam : ℝ) (w : StrongDual ℝ E) : dualNormOptPenalty p lam w ≠ ⊥ := by
  rw [dualNormOptPenalty_def]
  split_ifs
  · exact TauCeti.dualNormPerspective_ne_bot _ _ _
  · exact TauCeti.erealIndicator_ne_bot _ _
  · exact top_ne_bot

theorem dualNormOptPenalty_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 ≤ p) (lam : ℝ) (w : StrongDual ℝ E) :
    0 ≤ dualNormOptPenalty p lam w := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [dualNormOptPenalty_one]; exact TauCeti.erealIndicator_nonneg _ _
  · rw [dualNormOptPenalty_of_one_lt hp1]
    exact TauCeti.dualNormPerspective_nonneg
      ((Real.HolderConjugate.conjExponent hp1).symm.lt) lam w

/-- Exact Fenchel conjugate of $\hat\sigma \mapsto \lambda \|\hat\sigma - \sigma\|^p$ on any real
normed space $E$, valid for all $p \ge 1$ and $\lambda \ge 0$. -/
theorem fenchelConjugate_mul_norm_sub_eq_dualNormOptPenalty
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 ≤ lam)
    (σ : E) (w : StrongDual ℝ E) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (fun σ_hat : E ↦ ((lam * ‖σ_hat - σ‖ ^ p : ℝ) : EReal)) w =
      (w σ : EReal) + dualNormOptPenalty p lam w := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [dualNormOptPenalty_one]
    have h := TauCeti.fenchelConjugate_mul_norm_sub hlam σ w
    simp_rw [Real.rpow_one]
    rwa [← TauCeti.strongDualPairing_def] at h
  · rw [dualNormOptPenalty_of_one_lt hp1, TauCeti.strongDualPairing_def]
    have hpq := Real.HolderConjugate.conjExponent hp1
    rw [← hpq.conjugate_eq]
    exact TauCeti.fenchelConjugate_mul_norm_sub_rpow hpq hlam σ w

end DualCarriers

/-! ### 3. Corollary 1 Dual Program, Weak Duality, and Case-1 Source Erratum -/

section Corollary1

variable {N K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real Fenchel--Lagrangian dual objective of Corollary 1 over $v \in E^*$, $z :
\mathrm{Fin}\ K \to E^*$,
and $\tau : \mathrm{Fin}\ K \to \mathbb{R}_{\ge 0}$, valid for all $p \ge 1$ and $\lambda \ge 0$:
$$(-J^i)^{*,2}(x^i, v) + \sum_{k=1}^K \mathrm{persp}(f_k^*)(\tau_k, z_k)
+ \left\langle -\!\left(v + \sum_{k=1}^K z_k\right), \sigma \right\rangle
+ \lambda \psi_p\!\left(-\frac{v + \sum_{k=1}^K z_k}{\lambda}\right) + \lambda \varepsilon^p.$$ -/
def corollary1DualObjective (G : AggregativeGame N E) (f : Fin K → E → EReal)
    (p ε : ℝ) (i : Fin N) (x_i : E) (lam : ℝ) (σ : E) (v : StrongDual ℝ E)
    (z : Fin K → StrongDual ℝ E) (τ : Fin K → ℝ) : EReal :=
  G.partialCostConjugate i x_i v +
    (∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)) +
    ((-(v + ∑ k : Fin K, z k) σ : ℝ) : EReal) +
    dualNormOptPenalty p lam (-(v + ∑ k : Fin K, z k)) +
    ((lam * ε ^ p : ℝ) : EReal)

/-- Defining formula for `corollary1DualObjective`. -/
theorem corollary1DualObjective_def (G : AggregativeGame N E) (f : Fin K → E → EReal)
    (p ε : ℝ) (i : Fin N) (x_i : E) (lam : ℝ) (σ : E) (v : StrongDual ℝ E)
    (z : Fin K → StrongDual ℝ E) (τ : Fin K → ℝ) :
    corollary1DualObjective G f p ε i x_i lam σ v z τ =
      G.partialCostConjugate i x_i v +
        (∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)) +
        ((-(v + ∑ k : Fin K, z k) σ : ℝ) : EReal) +
        dualNormOptPenalty p lam (-(v + ∑ k : Fin K, z k)) +
        ((lam * ε ^ p : ℝ) : EReal) := (rfl)

/-- **Weak duality for Corollary 1**: on any real normed space $E$, for all $p \ge 1$,
$\lambda \ge 0$, proper LSC convex constraints $f_k : E \to \mathbb{R} \cup \{+\infty\}$ with
nonempty $\mathcal{X}_\sigma = \{\sigma : f_k(\sigma) \le 0\}$, and arbitrary dual variables
$(v, z, \tau)$, the augmented cost is bounded above by `corollary1DualObjective`. -/
theorem augmentedCost_le_corollary1DualObjective
    (G : AggregativeGame N E) (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hXσ_ne : (convexConstraintAggregateSpace f).Nonempty)
    {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) (i : Fin N) (x_i : E) {lam : ℝ} (hlam : 0 ≤ lam) (σ : E)
    (v : StrongDual ℝ E) (z : Fin K → StrongDual ℝ E) (τ : Fin K → ℝ) :
    (G.augmentedCost (convexConstraintAggregateSpace f) p ε i (x_i, lam) σ : EReal) ≤
      corollary1DualObjective G f p ε i x_i lam σ v z τ := by
  by_cases hτ : ∀ k, 0 ≤ τ k
  · have hpoint (σ_hat : E) (hσ_hat : σ_hat ∈ convexConstraintAggregateSpace f) :
        ((G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p + lam * ε ^ p : ℝ) : EReal) ≤
          corollary1DualObjective G f p ε i x_i lam σ v z τ := by
      let w : StrongDual ℝ E := -(v + ∑ k : Fin K, z k)
      have h1 : ((v σ_hat + G.cost i x_i σ_hat : ℝ) : EReal) ≤ G.partialCostConjugate i x_i v :=
        G.apply_add_cost_le_partialCostConjugate i x_i v σ_hat
      have h2 : ((∑ k : Fin K, z k σ_hat : ℝ) : EReal) ≤
          ∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k) := by
        rw [ereal_coe_finset_sum]
        exact ereal_sum_le_sum Finset.univ fun k _ ↦
          apply_le_perspectiveConjugateEReal (hf_bot k) (hf_conv k) (hf_lsc k)
            (hσ_hat k) (hτ k) (z k)
      have h3 : ((w σ_hat - lam * ‖σ - σ_hat‖ ^ p : ℝ) : EReal) ≤
          (w σ : EReal) + dualNormOptPenalty p lam w := by
        rw [← fenchelConjugate_mul_norm_sub_eq_dualNormOptPenalty hp hlam σ w]
        have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
          (fun s : E ↦ ((lam * ‖s - σ‖ ^ p : ℝ) : EReal)) σ_hat w
        rw [TauCeti.strongDualPairing_apply, norm_sub_rev, ← EReal.coe_sub] at hsub
        exact hsub
      have hsum := add_le_add (add_le_add h1 h2)
        (add_le_add h3 (le_refl ((lam * ε ^ p : ℝ) : EReal)))
      have hLHS :
          ((v σ_hat + G.cost i x_i σ_hat : ℝ) : EReal) + ((∑ k : Fin K, z k σ_hat : ℝ) : EReal) +
            (((w σ_hat - lam * ‖σ - σ_hat‖ ^ p : ℝ) : EReal) + ((lam * ε ^ p : ℝ) : EReal)) =
          ((G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p + lam * ε ^ p : ℝ) : EReal) := by
        simp only [← EReal.coe_add, w, neg_apply, add_apply, sum_apply]
        congr 1; ring
      have hRHS :
          G.partialCostConjugate i x_i v +
              (∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)) +
              (((w σ : EReal) + dualNormOptPenalty p lam w) + ((lam * ε ^ p : ℝ) : EReal)) =
            corollary1DualObjective G f p ε i x_i lam σ v z τ := by
        rw [corollary1DualObjective_def]
        dsimp only [w]
        simp only [add_assoc, neg_apply]
      rwa [hLHS, hRHS] at hsum
    rw [AggregativeGame.augmentedCost_def]
    induction hD : corollary1DualObjective G f p ε i x_i lam σ v z τ with
    | bot =>
      obtain ⟨σ₀, hσ₀⟩ := hXσ_ne
      exact False.elim (not_lt_bot (hD ▸ (EReal.bot_lt_coe _).trans_le (hpoint σ₀ hσ₀)))
    | top => exact le_top
    | coe M =>
      rw [EReal.coe_le_coe_iff]
      have hsup : sSup ((fun σ_hat : E ↦ G.cost i x_i σ_hat - lam * ‖σ - σ_hat‖ ^ p) ''
          convexConstraintAggregateSpace f) ≤ M - lam * ε ^ p := by
        refine csSup_le (hXσ_ne.image _) ?_
        rintro _ ⟨σ_hat, hσ_hat, rfl⟩
        have hle := hpoint σ_hat hσ_hat
        rw [hD, EReal.coe_le_coe_iff] at hle
        linarith
      linarith
  · push Not at hτ; obtain ⟨k₀, hk₀⟩ := hτ
    have hbot_k (k : Fin K) : perspectiveConjugateEReal (f k) (τ k) (z k) ≠ ⊥ := by
      obtain ⟨σ₀, hσ₀⟩ := hXσ_ne
      exact perspectiveConjugateEReal_ne_bot
        (TauCeti.isProper_iff.2 ⟨hf_bot k, σ₀, ne_top_of_le_ne_top (EReal.coe_ne_top 0) (hσ₀ k)⟩)
        (hf_conv k) (hf_lsc k) (τ k) (z k)
    have hsum_top : ∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        perspectiveConjugateEReal_of_neg (f k₀) hk₀]
      exact EReal.top_add_of_ne_bot
        (ereal_sum_ne_bot _ fun k _ ↦ hbot_k k)
    have hp_bot : G.partialCostConjugate i x_i v ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing
        (f := fun σ' : E ↦ (-G.cost i x_i σ' : EReal)) (EReal.coe_ne_top (-G.cost i x_i 0)) v
    have hd_bot : dualNormOptPenalty p lam (-(v + ∑ k : Fin K, z k)) ≠ ⊥ :=
      dualNormOptPenalty_ne_bot _ _ _
    have htop : corollary1DualObjective G f p ε i x_i lam σ v z τ = ⊤ := by
      rw [corollary1DualObjective_def, hsum_top, EReal.add_top_of_ne_bot hp_bot,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot hd_bot,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [htop]; exact le_top

/-! #### 3a. Case-1 Source Erratum: Non-Attainment Without Slater's Condition -/

/-- **Case-1 source erratum in Corollary 1 (`2_theory.tex:186-210`)**:
Corollary 1 asserts `\min` over $(v, z, \tau \ge 0)$ without stating a constraint qualification.
Even for $N = 1$, $E = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 1)$, linear objective
$J^0(x, \sigma) = \sigma_0 + 1$, smooth quadratic constraint $f_0(\sigma) = \sigma_0^2 \le 0$
(giving compact nonempty $\mathcal{X}_\sigma = \{0\}$), $p = 2$, $\varepsilon = 1$, $\lambda = 1$,
$\sigma = 0$, the augmented cost is $2$ while `corollary1DualObjective` is strictly greater than $2$
at every $(v, z, \tau \ge 0)$. -/
theorem corollary1_not_attained_without_slater :
    let E := EuclideanSpace ℝ (Fin 1)
    let G : AggregativeGame 1 E :=
      { actionSet := fun _ ↦ {0}
        aggregate := fun _ ↦ 0
        cost := fun _ _ σ ↦ σ 0 + 1 }
    let f : Fin 1 → E → EReal := fun _ σ ↦ ((σ 0 ^ 2 : ℝ) : EReal)
    IsConvexAggregativeGame G ∧
      IsCompactAggregateSpace G (convexConstraintAggregateSpace f) ∧
      (∀ k σ', f k σ' ≠ ⊥) ∧
      (∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2}) ∧
      (∀ k, LowerSemicontinuous (f k)) ∧
      ConcaveOn ℝ Set.univ (fun σ' : E ↦ G.cost 0 0 σ') ∧
      G.augmentedCost (convexConstraintAggregateSpace f) 2 1 0 (0, 1) 0 = 2 ∧
      ∀ (v : StrongDual ℝ E) (z : Fin 1 → StrongDual ℝ E) (τ : Fin 1 → ℝ),
        (∀ k, 0 ≤ τ k) →
        (2 : EReal) < corollary1DualObjective G f 2 1 0 0 1 0 v z τ := by
  intro E G f
  let e₀ : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he₀_0 : e₀ 0 = 1 := rfl
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have hcoord_eq (s : E) : s = (s 0) • e₀ := by
    ext j; rw [Fin.eq_zero j, PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
  have hXσ_eq : convexConstraintAggregateSpace f = ({0} : Set E) := by
    ext s
    simp only [mem_convexConstraintAggregateSpace_iff, Fin.forall_fin_one, f, ← EReal.coe_zero,
      EReal.coe_le_coe_iff, Set.mem_singleton_iff]
    constructor
    · intro hs; ext j; fin_cases j
      exact sq_eq_zero_iff.1 (le_antisymm hs (sq_nonneg _))
    · rintro rfl; simp
  have hG : IsConvexAggregativeGame G :=
    { actionSet_nonempty := fun _ ↦ ⟨0, Set.mem_singleton 0⟩
      actionSet_compact := fun _ ↦ isCompact_singleton
      actionSet_convex := fun _ ↦ convex_singleton 0
      cost_convex := fun _ σ' ↦ convexOn_const _ (convex_singleton 0)
      aggregate_continuousOn := continuousOn_const
      cost_continuous := fun _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd).add continuous_const }
  have hXσ_comp : IsCompactAggregateSpace G (convexConstraintAggregateSpace f) := by
    refine ⟨hXσ_eq ▸ isCompact_singleton, fun _ ⟨_, _, hσ⟩ ↦ ?_⟩
    rw [hXσ_eq, ← hσ]; exact Set.mem_singleton (0 : E)
  have hf_bot : ∀ k σ', f k σ' ≠ ⊥ := fun _ _ ↦ EReal.coe_ne_bot _
  have hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2} := by
    intro _ q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, f, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    change (a * q₁.1 0 + b * q₂.1 0) ^ 2 ≤ a * q₁.2 + b * q₂.2
    have hdiff : a * q₁.1 0 ^ 2 + b * q₂.1 0 ^ 2 - (a * q₁.1 0 + b * q₂.1 0) ^ 2 =
        a * b * (q₁.1 0 - q₂.1 0) ^ 2 := by
      conv_lhs => rw [← mul_one (a * q₁.1 0 ^ 2), ← mul_one (b * q₂.1 0 ^ 2), ← hab]
      ring
    have hq₁' : q₁.1 0 ^ 2 ≤ q₁.2 := hq₁
    have hq₂' : q₂.1 0 ^ 2 ≤ q₂.2 := hq₂
    nlinarith [sq_nonneg (q₁.1 0 - q₂.1 0), mul_nonneg ha hb]
  have hf_lsc : ∀ k, LowerSemicontinuous (f k) := fun _ ↦
    (continuous_coe_real_ereal.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).pow 2)).lowerSemicontinuous
  have hJ_conc : ConcaveOn ℝ Set.univ (fun σ' : E ↦ G.cost 0 0 σ') :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      dsimp only [G]
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp only [smul_eq_mul]
      linarith⟩
  have haug_eq : G.augmentedCost (convexConstraintAggregateSpace f) 2 1 0 (0, 1) 0 = 2 := by
    rw [AggregativeGame.augmentedCost_def, hXσ_eq, Set.image_singleton, csSup_singleton]
    dsimp only [G]
    simp only [PiLp.zero_apply]
    norm_num
  refine ⟨hG, hXσ_comp, hf_bot, hf_conv, hf_lsc, hJ_conc, haug_eq, fun v z τ hτ ↦ ?_⟩
  have hp_bot : G.partialCostConjugate 0 0 v ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing
      (f := fun σ' : E ↦ (-G.cost 0 0 σ' : EReal)) (EReal.coe_ne_top (-G.cost 0 0 0)) v
  have hpersp_bot :
      (∑ k : Fin 1, perspectiveConjugateEReal (f k) (τ k) (z k)) ≠ ⊥ := by
    rw [Fin.sum_univ_one]
    exact perspectiveConjugateEReal_ne_bot (TauCeti.isProper_coe _) (hf_conv 0) (hf_lsc 0) _ _
  have hd_bot : dualNormOptPenalty 2 1 (-(v + ∑ k : Fin 1, z k)) ≠ ⊥ :=
    dualNormOptPenalty_ne_bot _ _ _
  by_cases hv : v e₀ = -1
  · have hpart : G.partialCostConjugate 0 0 v = (1 : EReal) := by
      refine le_antisymm (TauCeti.fenchelConjugate_le _ fun s ↦ ?_) ?_
      · rw [TauCeti.strongDualPairing_apply, hcoord_eq s, map_smul, smul_eq_mul, hv]
        dsimp only [G]
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, he₀_0, mul_one, ← EReal.coe_neg,
          ← EReal.coe_sub, ← EReal.coe_one, EReal.coe_le_coe_iff]
        linarith
      · simpa [G] using G.apply_add_cost_le_partialCostConjugate 0 0 v 0
    let w : StrongDual ℝ E := -(v + ∑ k : Fin 1, z k)
    let ζ : ℝ := z 0 e₀
    have hw_eval : |w e₀| ≤ ‖w‖ := by
      simpa [he₀_norm] using w.le_opNorm e₀
    have hw_e₀ : w e₀ = 1 - ζ := by
      simp only [w, Fin.sum_univ_one, neg_apply, add_apply, hv, ζ]
      ring
    have hnorm_sq : (1 - ζ) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs (1 - ζ), ← hw_e₀, ← sq_abs ‖w‖, abs_norm]
      exact sq_le_sq' (by linarith [abs_nonneg (w e₀)]) hw_eval
    have hdual_pen :
        (((1 - ζ) ^ 2 / 4 : ℝ) : EReal) ≤ dualNormOptPenalty 2 1 w := by
      rw [dualNormOptPenalty_two zero_lt_one, mul_one, EReal.coe_le_coe_iff]
      linarith
    have hzero_term : ((-(v + ∑ k : Fin 1, z k) (0 : E) : ℝ) : EReal) = 0 := by simp
    have hlam_term : (((1 : ℝ) * (1 : ℝ) ^ (2 : ℝ) : ℝ) : EReal) = 1 := by norm_num
    rcases eq_or_lt_of_le (hτ 0) with hτ0 | hτ_pos
    · by_cases hz0 : z 0 = 0
      · have hζ0 : ζ = 0 := by simp [ζ, hz0]
        have hpersp0 : perspectiveConjugateEReal (f 0) (τ 0) (z 0) = 0 := by
          rw [← hτ0, hz0, perspectiveConjugateEReal_zero_zero (TauCeti.isProper_coe _)
            (hf_conv 0) (hf_lsc 0)]
        rw [corollary1DualObjective_def, hpart, Fin.sum_univ_one, hpersp0, hzero_term, hlam_term]
        have hpen9 : (((1 : ℝ) / 4 : ℝ) : EReal) ≤ dualNormOptPenalty 2 1 w := by
          simpa [hζ0] using hdual_pen
        rw [add_zero, add_zero]
        have hs := add_le_add (add_le_add (le_refl (1 : EReal)) hpen9) (le_refl (1 : EReal))
        refine (EReal.coe_lt_coe_iff.2 (by norm_num : (2 : ℝ) < 1 + 1 / 4 + 1)).trans_le ?_
        refine le_trans ?_ hs
        rw [← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_add]
      · have htop_p : perspectiveConjugateEReal (f 0) (τ 0) (z 0) = ⊤ := by
          rw [← hτ0]
          exact perspectiveConjugateEReal_zero_of_ne_zero_coe (hf_conv 0) (hf_lsc 0) hz0
        rw [corollary1DualObjective_def, Fin.sum_univ_one, htop_p,
          EReal.add_top_of_ne_bot hp_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot hd_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact EReal.coe_lt_top 2
    · let r : ℝ := ζ / (2 * τ 0)
      have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (f 0)
        (r • e₀) ((τ 0)⁻¹ • z 0)
      have hconj_lb : ((ζ ^ 2 / (4 * τ 0 ^ 2) : ℝ) : EReal) ≤
          TauCeti.fenchelConjugate TauCeti.strongDualPairing (f 0) ((τ 0)⁻¹ • z 0) := by
        have hfz : f 0 (r • e₀) = ((r ^ 2 : ℝ) : EReal) := by
          dsimp only [f]; rw [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
        rw [TauCeti.strongDualPairing_apply, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hfz,
          ← EReal.coe_sub] at hsub
        refine le_trans (le_of_eq ?_) hsub
        rw [EReal.coe_eq_coe_iff]
        change ζ ^ 2 / (4 * τ 0 ^ 2) = (τ 0)⁻¹ * (r * ζ) - r ^ 2
        dsimp only [r]; field_simp [hτ_pos.ne']; ring
      have hpersp_lb : ((ζ ^ 2 / (4 * τ 0) : ℝ) : EReal) ≤
          perspectiveConjugateEReal (f 0) (τ 0) (z 0) := by
        rw [perspectiveConjugateEReal_of_pos (f 0) hτ_pos]
        have hm := mul_le_mul_of_nonneg_left hconj_lb (EReal.coe_nonneg.2 hτ_pos.le)
        rw [← EReal.coe_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [EReal.coe_eq_coe_iff]; field_simp [hτ_pos.ne']
      have hstrict : (2 : ℝ) < 1 + ζ ^ 2 / (4 * τ 0) + (1 - ζ) ^ 2 / 4 + 1 := by
        by_cases hζ : ζ = 0
        · rw [hζ]; norm_num
        · have hpos1 : 0 < ζ ^ 2 / (4 * τ 0) := div_pos (sq_pos_of_ne_zero hζ) (by linarith)
          have hnn2 : 0 ≤ (1 - ζ) ^ 2 / 4 := by positivity
          linarith
      have hsum_lb : ((1 + ζ ^ 2 / (4 * τ 0) + (1 - ζ) ^ 2 / 4 + 1 : ℝ) : EReal) ≤
          corollary1DualObjective G f 2 1 0 0 1 0 v z τ := by
        rw [corollary1DualObjective_def, hpart, Fin.sum_univ_one, hzero_term, hlam_term, add_zero]
        have hs := add_le_add (add_le_add (add_le_add (le_refl (1 : EReal)) hpersp_lb) hdual_pen)
          (le_refl (1 : EReal))
        refine le_trans ?_ hs
        rw [← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
      exact (EReal.coe_lt_coe_iff.2 hstrict).trans_le hsum_lb
  · have htop_part : G.partialCostConjugate 0 0 v = ⊤ := by
      refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun M _ ↦ ?_)
      have hv1 : v e₀ + 1 ≠ 0 := by intro h; exact hv (by linarith)
      let t : ℝ := M / (v e₀ + 1)
      have hle := G.apply_add_cost_le_partialCostConjugate 0 0 v (t • e₀)
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) hle
      change M ≤ v (t • e₀) + ((t • e₀) 0 + 1)
      rw [map_smul, smul_eq_mul, PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one]
      have hmul : M / (v e₀ + 1) * v e₀ + (M / (v e₀ + 1) + 1) =
          M / (v e₀ + 1) * (v e₀ + 1) + 1 := by ring
      dsimp only [t]
      rw [hmul, div_mul_cancel₀ _ hv1]; linarith
    rw [corollary1DualObjective_def, htop_part, EReal.top_add_of_ne_bot hpersp_bot,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot hd_bot,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact EReal.coe_lt_top 2

end Corollary1

end Papers.arxiv_2604_23669

end

end
