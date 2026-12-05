module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyu Lu, Zijun Chen, Nian Si,
   "Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees
   under Weak Communication", arXiv:2609.32727 (v1), https://arxiv.org/abs/2609.32727v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32727.BellmanComparison
public import Papers.arxiv_2609_32727.DualFk

import Mathlib.Analysis.MeanInequalities

/-!
# Coupled `f_k`-Divergence Dual Interpolation Setup and Compact-Box Reduction

This module formalizes the coupled `f_k`-divergence dual interpolation setup and the uniform
compact-box supremum reduction (Lemma 14) from Appendix C
(`appendices/PerturbationBounds.tex`, lines 217–379) of `arXiv:2609.32727v1`:

- **Coupled interpolated dual setup**: `fkDualCoeff`, `fkConjExp`, `interpDist`, `fkInterpMoment`,
  `fkInterpObj`, `fkInterpVal`, `fkUnionSupport`, `fkSupportMin`, `fkSupportMax`, `fkCompactBox`,
  and `fkMaximizers`.
- **Lemma 14 (`lem_s_rec_fk_compact_reduction`)**: uniform compact-box reduction of the supremum
  defining `fkInterpVal` across `t ∈ [0, 1]`, together with joint continuity, compactness, and
  global maximizer attainment (`exists_fkMaximizers_and_global_le`).

## Main declarations

- `Papers.arxiv_2609_32727.fkDualCoeff`, `Papers.arxiv_2609_32727.fkConjExp`,
  `Papers.arxiv_2609_32727.interpDist`, `Papers.arxiv_2609_32727.fkInterpMoment`,
  `Papers.arxiv_2609_32727.fkInterpObj`, `Papers.arxiv_2609_32727.fkInterpVal`,
  `Papers.arxiv_2609_32727.fkUnionSupport`, `Papers.arxiv_2609_32727.fkSupportMin`,
  `Papers.arxiv_2609_32727.fkSupportMax`, `Papers.arxiv_2609_32727.fkCompactBox`,
  `Papers.arxiv_2609_32727.fkMaximizers`
- `Papers.arxiv_2609_32727.exists_fkMaximizers_and_global_le`,
  `Papers.arxiv_2609_32727.fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers`,
  `Papers.arxiv_2609_32727.lem_s_rec_fk_compact_reduction`

## Source correspondence

- `appendices/PerturbationBounds.tex` (`arXiv:2609.32727v1`, lines 217–379):
  - `\label{lem:s-rec-fk-compact-reduction}`: `lem_s_rec_fk_compact_reduction`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Coupled Interpolated `f_k`-Dual Objective and Compact Optimizer Box -/

section Setup

variable {S A : Type*}

/-- Coupled `f_k`-dual coefficient `c := |A|^{1/k} (1 + k (k - 1) δ)^{1/k}`
(`appendices/PerturbationBounds.tex`, line 255). -/
def fkDualCoeff (A : Type*) [Fintype A] (k δ : ℝ) : ℝ :=
  (Fintype.card A : ℝ) ^ (1 / k) * (1 + k * (k - 1) * δ) ^ (1 / k)

/-- Definitional unfolding of `fkDualCoeff`. -/
lemma fkDualCoeff_def (A : Type*) [Fintype A] (k δ : ℝ) :
    fkDualCoeff A k δ = (Fintype.card A : ℝ) ^ (1 / k) * (1 + k * (k - 1) * δ) ^ (1 / k) := by
  unfold fkDualCoeff
  rfl

/-- Hölder conjugate exponent `k^* := k / (k - 1)` for `k > 1`
(`appendices/PerturbationBounds.tex`, line 252). -/
def fkConjExp (k : ℝ) : ℝ :=
  k / (k - 1)

/-- Definitional unfolding of `fkConjExp`. -/
lemma fkConjExp_def (k : ℝ) : fkConjExp k = k / (k - 1) := by
  unfold fkConjExp
  rfl

/-- Linearly interpolated transition distribution `p_{t,a}(x) := t p̂_a(x) + (1 - t) p_a(x)`
(`appendices/PerturbationBounds.tex`, line 259). -/
def interpDist (p p_hat : A → S → ℝ) (t : ℝ) (a : A) (x : S) : ℝ :=
  t * p_hat a x + (1 - t) * p a x

/-- Definitional unfolding of `interpDist`. -/
lemma interpDist_def (p p_hat : A → S → ℝ) (t : ℝ) (a : A) (x : S) :
    interpDist p p_hat t a x = t * p_hat a x + (1 - t) * p a x := by
  unfold interpDist
  rfl

/-- Pointwise evaluation of `interpDist`. -/
@[simp]
lemma interpDist_apply (p p_hat : A → S → ℝ) (t : ℝ) (a : A) (x : S) :
    interpDist p p_hat t a x = t * p_hat a x + (1 - t) * p a x := by
  unfold interpDist
  rfl

/-- Interpolated `k^*`-moment `B_θ(t) := ∑_{a ∈ A} p_{t,a}[(θ_a - φ(a) z_a)_+^{k^*}]`
(`appendices/PerturbationBounds.tex`, line 394). -/
def fkInterpMoment [Fintype S] [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ)
    (k : ℝ) (θ : A → ℝ) (t : ℝ) : ℝ :=
  ∑ a : A, expect (interpDist p p_hat t a) (fun x ↦ max (θ a - φ a * z a x) 0 ^ fkConjExp k)

/-- Definitional unfolding of `fkInterpMoment`. -/
lemma fkInterpMoment_def [Fintype S] [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ)
    (z : A → S → ℝ) (k : ℝ) (θ : A → ℝ) (t : ℝ) :
    fkInterpMoment p p_hat φ z k θ t =
      ∑ a : A, expect (interpDist p p_hat t a)
        (fun x ↦ max (θ a - φ a * z a x) 0 ^ fkConjExp k) := by
  unfold fkInterpMoment
  rfl

/-- Coupled `f_k`-dual objective `f(θ, t) := ∑_{a ∈ A} θ_a - c B_θ(t)^{1 / k^*}`
(`appendices/PerturbationBounds.tex`, line 269). -/
def fkInterpObj [Fintype S] [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ)
    (k δ : ℝ) (θ : A → ℝ) (t : ℝ) : ℝ :=
  (∑ a : A, θ a) - fkDualCoeff A k δ * fkInterpMoment p p_hat φ z k θ t ^ (1 / fkConjExp k)

/-- Definitional unfolding of `fkInterpObj`. -/
lemma fkInterpObj_def [Fintype S] [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ)
    (k δ : ℝ) (θ : A → ℝ) (t : ℝ) :
    fkInterpObj p p_hat φ z k δ θ t =
      (∑ a : A, θ a) -
        fkDualCoeff A k δ * fkInterpMoment p p_hat φ z k θ t ^ (1 / fkConjExp k) := by
  unfold fkInterpObj
  rfl

/-- Interpolated `f_k`-dual value `G(t) := sup_{θ ∈ ℝ^{|A|}} f(θ, t)`
(`appendices/PerturbationBounds.tex`, line 278). -/
def fkInterpVal [Fintype S] [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ)
    (k δ : ℝ) (t : ℝ) : ℝ :=
  sSup ((fun θ : A → ℝ ↦ fkInterpObj p p_hat φ z k δ θ t) '' Set.univ)

/-- Definitional unfolding of `fkInterpVal`. -/
lemma fkInterpVal_def [Fintype S] [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ)
    (k δ : ℝ) (t : ℝ) :
    fkInterpVal p p_hat φ z k δ t =
      sSup ((fun θ : A → ℝ ↦ fkInterpObj p p_hat φ z k δ θ t) '' Set.univ) := by
  unfold fkInterpVal
  rfl

/-- Combined transition support `X_{s,a} := supp(p̂_a) ∪ supp(p_a)`
(`appendices/PerturbationBounds.tex`, line 286). -/
def fkUnionSupport (p p_hat : A → S → ℝ) (a : A) : Set S :=
  {x : S | 0 < p_hat a x ∨ 0 < p a x}

/-- Definitional unfolding of `fkUnionSupport`. -/
lemma fkUnionSupport_def (p p_hat : A → S → ℝ) (a : A) :
    fkUnionSupport p p_hat a = {x : S | 0 < p_hat a x ∨ 0 < p a x} := by
  unfold fkUnionSupport
  rfl

/-- Membership characterization for `fkUnionSupport`. -/
@[simp]
lemma mem_fkUnionSupport_iff {p p_hat : A → S → ℝ} {a : A} {x : S} :
    x ∈ fkUnionSupport p p_hat a ↔ 0 < p_hat a x ∨ 0 < p a x := by
  unfold fkUnionSupport
  rfl

/-- Minimum scaled payoff `L_a := inf_{x ∈ X_{s,a}} φ(a) z_a(x)` over `fkUnionSupport`
(`appendices/PerturbationBounds.tex`, line 289). -/
def fkSupportMin (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ) (a : A) : ℝ :=
  sInf ((fun x ↦ φ a * z a x) '' fkUnionSupport p p_hat a)

/-- Definitional unfolding of `fkSupportMin`. -/
lemma fkSupportMin_def (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ) (a : A) :
    fkSupportMin p p_hat φ z a = sInf ((fun x ↦ φ a * z a x) '' fkUnionSupport p p_hat a) := by
  unfold fkSupportMin
  rfl

/-- Maximum scaled payoff `M_a := sup_{x ∈ X_{s,a}} φ(a) z_a(x)` over `fkUnionSupport`
(`appendices/PerturbationBounds.tex`, line 291). -/
def fkSupportMax (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ) (a : A) : ℝ :=
  sSup ((fun x ↦ φ a * z a x) '' fkUnionSupport p p_hat a)

/-- Definitional unfolding of `fkSupportMax`. -/
lemma fkSupportMax_def (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ) (a : A) :
    fkSupportMax p p_hat φ z a = sSup ((fun x ↦ φ a * z a x) '' fkUnionSupport p p_hat a) := by
  unfold fkSupportMax
  rfl

/-- Uniform compact optimizer box
`X := ∏_{a ∈ A} [L_a, M_a + (∑_{b ∈ A} (M_b - L_b)) / (c - |A|^{1/k})]`
(`appendices/PerturbationBounds.tex`, line 297). -/
def fkCompactBox [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ) (k δ : ℝ) :
    Set (A → ℝ) :=
  Set.univ.pi fun a : A ↦ Set.Icc (fkSupportMin p p_hat φ z a)
    (fkSupportMax p p_hat φ z a +
      (∑ b : A, (fkSupportMax p p_hat φ z b - fkSupportMin p p_hat φ z b)) /
        (fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k)))

/-- Definitional unfolding of `fkCompactBox`. -/
lemma fkCompactBox_def [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ) (k δ : ℝ) :
    fkCompactBox p p_hat φ z k δ =
      Set.univ.pi fun a : A ↦ Set.Icc (fkSupportMin p p_hat φ z a)
        (fkSupportMax p p_hat φ z a +
          (∑ b : A, (fkSupportMax p p_hat φ z b - fkSupportMin p p_hat φ z b)) /
            (fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k))) := by
  unfold fkCompactBox
  rfl

/-- Compact-box maximizer correspondence `X^*(t) := argmax_{θ ∈ X} f(θ, t)`
(`appendices/PerturbationBounds.tex`, line 401). -/
def fkMaximizers [Fintype S] [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ)
    (k δ : ℝ) (t : ℝ) : Set (A → ℝ) :=
  {θ ∈ fkCompactBox p p_hat φ z k δ |
    ∀ θ' ∈ fkCompactBox p p_hat φ z k δ,
      fkInterpObj p p_hat φ z k δ θ' t ≤ fkInterpObj p p_hat φ z k δ θ t}

/-- Definitional unfolding of `fkMaximizers`. -/
lemma fkMaximizers_def [Fintype S] [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ)
    (k δ : ℝ) (t : ℝ) :
    fkMaximizers p p_hat φ z k δ t =
      {θ ∈ fkCompactBox p p_hat φ z k δ |
        ∀ θ' ∈ fkCompactBox p p_hat φ z k δ,
          fkInterpObj p p_hat φ z k δ θ' t ≤ fkInterpObj p p_hat φ z k δ θ t} := by
  unfold fkMaximizers
  rfl

/-- Membership characterization for `fkMaximizers`. -/
@[simp]
lemma mem_fkMaximizers_iff [Fintype S] [Fintype A] {p p_hat : A → S → ℝ} {φ : A → ℝ}
    {z : A → S → ℝ} {k δ t : ℝ} {θ : A → ℝ} :
    θ ∈ fkMaximizers p p_hat φ z k δ t ↔
      θ ∈ fkCompactBox p p_hat φ z k δ ∧
        ∀ θ' ∈ fkCompactBox p p_hat φ z k δ,
          fkInterpObj p p_hat φ z k δ θ' t ≤ fkInterpObj p p_hat φ z k δ θ t := by
  unfold fkMaximizers
  rfl

/-- At `t = 0`, `interpDist p p_hat 0` equals the nominal transition family `p`. -/
lemma interpDist_zero (p p_hat : A → S → ℝ) : interpDist p p_hat 0 = p := by
  ext a x; simp [interpDist_apply]

/-- At `t = 1`, `interpDist p p_hat 1` equals the empirical transition family `p_hat`. -/
lemma interpDist_one (p p_hat : A → S → ℝ) : interpDist p p_hat 1 = p_hat := by
  ext a x; simp [interpDist_apply]

end Setup

/-! ### 2. Lemma 14: Uniform Compact-Box Reduction -/

section CompactReduction

variable {S A : Type*}

private lemma continuous_sum_finset_fk {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For `k > 1`, the conjugate exponent `fkConjExp k` strictly exceeds `1`. -/
lemma fkConjExp_gt_one {k : ℝ} (hk : 1 < k) : 1 < fkConjExp k := by
  rw [fkConjExp_def, one_lt_div (by linarith)]
  linarith

/-- For `k > 1`, `fkConjExp k` is strictly positive. -/
lemma fkConjExp_pos {k : ℝ} (hk : 1 < k) : 0 < fkConjExp k :=
  zero_lt_one.trans (fkConjExp_gt_one hk)

/-- Reciprocal sum identity `1 / k + 1 / fkConjExp k = 1` for `k > 1`. -/
lemma one_div_add_one_div_fkConjExp {k : ℝ} (hk : 1 < k) :
    1 / k + 1 / fkConjExp k = 1 := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  rw [fkConjExp_def]
  field_simp
  ring

/-- `k` and `fkConjExp k` form a `Real.HolderConjugate` pair for `k > 1`. -/
lemma holderConjugate_fkConjExp {k : ℝ} (hk : 1 < k) :
    Real.HolderConjugate k (fkConjExp k) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hk, ?_⟩
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  rw [fkConjExp_def]
  field_simp
  ring

/-- For `k > 1` and `δ > 0` on a nonempty action space `A`, `|A|^{1/k} < fkDualCoeff A k δ`. -/
lemma card_rpow_lt_fkDualCoeff [Fintype A] [Nonempty A] {k δ : ℝ}
    (hk : 1 < k) (hδ : 0 < δ) :
    (Fintype.card A : ℝ) ^ (1 / k) < fkDualCoeff A k δ := by
  rw [fkDualCoeff_def]
  have hcard : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hkkδ : 0 < k * (k - 1) * δ := mul_pos (mul_pos hk0 hk1) hδ
  have hgt1 : 1 < (1 + k * (k - 1) * δ) ^ (1 / k) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  nlinarith [Real.rpow_pos_of_pos hcard (1 / k)]

/-- Positivity of `fkDualCoeff A k δ` for `k > 1` and `δ > 0`. -/
lemma fkDualCoeff_pos [Fintype A] [Nonempty A] {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) :
    0 < fkDualCoeff A k δ :=
  (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _).trans
    (card_rpow_lt_fkDualCoeff hk hδ)

/-- For `t ∈ [0, 1]`, `interpDist p p_hat t a` is a probability distribution whenever `p a` and
`p_hat a` are probability distributions. -/
lemma isProbDist_interpDist [Fintype S] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    IsProbDist (interpDist p p_hat t a) := by
  rw [isProbDist_iff]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ht0 ((hp_hat a).nonneg x))
    (mul_nonneg ht1 ((hp a).nonneg x)), ?_⟩
  simp only [interpDist_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (hp_hat a).sum_eq_one, (hp a).sum_eq_one]
  ring

/-- Any state with positive interpolated mass belongs to `fkUnionSupport`. -/
lemma mem_fkUnionSupport_of_interpDist_pos [Fintype S] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    {t : ℝ} {a : A} {x : S} (hx : 0 < interpDist p p_hat t a x) :
    x ∈ fkUnionSupport p p_hat a := by
  rw [mem_fkUnionSupport_iff]
  by_contra hnot
  push Not at hnot
  have hp_hat0 : p_hat a x = 0 := le_antisymm hnot.1 ((hp_hat a).nonneg x)
  have hp0 : p a x = 0 := le_antisymm hnot.2 ((hp a).nonneg x)
  simp [interpDist_apply, hp_hat0, hp0] at hx

/-- For interior `t ∈ (0, 1)`, `0 < interpDist p p_hat t a x ↔ x ∈ fkUnionSupport p p_hat a`. -/
lemma interpDist_pos_iff_mem_fkUnionSupport [Fintype S] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (a : A) (x : S) :
    0 < interpDist p p_hat t a x ↔ x ∈ fkUnionSupport p p_hat a := by
  refine ⟨mem_fkUnionSupport_of_interpDist_pos hp hp_hat, fun h ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [interpDist_apply]
  rcases h with h1 | h2
  · exact add_pos_of_pos_of_nonneg (mul_pos ht0 h1) (mul_nonneg ht1.le ((hp a).nonneg x))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht0.le ((hp_hat a).nonneg x)) (mul_pos ht1 h2)

/-- Nonemptiness of `fkUnionSupport p p_hat a` when `p a` is a probability distribution. -/
lemma fkUnionSupport_nonempty [Fintype S] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (a : A) :
    (fkUnionSupport p p_hat a).Nonempty := by
  obtain ⟨x, hx⟩ := (hp a).exists_pos
  exact ⟨x, Or.inr hx⟩

/-- Lower bound `fkSupportMin p p_hat φ z a ≤ φ a * z a x` on `fkUnionSupport`. -/
lemma fkSupportMin_le_of_mem [Finite S] {p p_hat : A → S → ℝ} {φ : A → ℝ}
    {z : A → S → ℝ} {a : A} {x : S} (hx : x ∈ fkUnionSupport p p_hat a) :
    fkSupportMin p p_hat φ z a ≤ φ a * z a x :=
  csInf_le (Set.toFinite _).bddBelow ⟨x, hx, rfl⟩

/-- Upper bound `φ a * z a x ≤ fkSupportMax p p_hat φ z a` on `fkUnionSupport`. -/
lemma le_fkSupportMax_of_mem [Finite S] {p p_hat : A → S → ℝ} {φ : A → ℝ}
    {z : A → S → ℝ} {a : A} {x : S} (hx : x ∈ fkUnionSupport p p_hat a) :
    φ a * z a x ≤ fkSupportMax p p_hat φ z a :=
  le_csSup (Set.toFinite _).bddAbove ⟨x, hx, rfl⟩

/-- Attainment of `fkSupportMin` on `fkUnionSupport`. -/
lemma exists_mem_eq_fkSupportMin [Fintype S] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (φ : A → ℝ) (z : A → S → ℝ) (a : A) :
    ∃ x ∈ fkUnionSupport p p_hat a, φ a * z a x = fkSupportMin p p_hat φ z a := by
  have hfin : ((fun x ↦ φ a * z a x) '' fkUnionSupport p p_hat a).Finite := Set.toFinite _
  exact hfin.isCompact.sInf_mem ((fkUnionSupport_nonempty hp a).image _)

/-- Attainment of `fkSupportMax` on `fkUnionSupport`. -/
lemma exists_mem_eq_fkSupportMax [Fintype S] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (φ : A → ℝ) (z : A → S → ℝ) (a : A) :
    ∃ x ∈ fkUnionSupport p p_hat a, φ a * z a x = fkSupportMax p p_hat φ z a := by
  have hfin : ((fun x ↦ φ a * z a x) '' fkUnionSupport p p_hat a).Finite := Set.toFinite _
  exact hfin.isCompact.sSup_mem ((fkUnionSupport_nonempty hp a).image _)

/-- Ordering `fkSupportMin ≤ fkSupportMax`. -/
lemma fkSupportMin_le_fkSupportMax [Fintype S] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (φ : A → ℝ) (z : A → S → ℝ) (a : A) :
    fkSupportMin p p_hat φ z a ≤ fkSupportMax p p_hat φ z a := by
  obtain ⟨x, hx⟩ := fkUnionSupport_nonempty hp a
  exact (fkSupportMin_le_of_mem hx).trans (le_fkSupportMax_of_mem hx)

/-- Membership of `fkSupportMin` in `fkCompactBox`. -/
lemma fkSupportMin_mem_fkCompactBox [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (φ : A → ℝ) (z : A → S → ℝ)
    {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) :
    fkSupportMin p p_hat φ z ∈ fkCompactBox p p_hat φ z k δ := by
  rw [fkCompactBox_def]
  intro a _
  have hgap : 0 < fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k) :=
    sub_pos.mpr (card_rpow_lt_fkDualCoeff hk hδ)
  have hR : 0 ≤ (∑ b : A, (fkSupportMax p p_hat φ z b - fkSupportMin p p_hat φ z b)) /
      (fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k)) :=
    div_nonneg (Finset.sum_nonneg fun b _ ↦ sub_nonneg.mpr (fkSupportMin_le_fkSupportMax hp φ z b))
      hgap.le
  exact ⟨le_rfl, (fkSupportMin_le_fkSupportMax hp φ z a).trans (by linarith)⟩

/-- Compactness of the uniform optimizer box `fkCompactBox`. -/
theorem isCompact_fkCompactBox [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ)
    (z : A → S → ℝ) (k δ : ℝ) :
    IsCompact (fkCompactBox p p_hat φ z k δ) := by
  rw [fkCompactBox_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Joint continuity of `(θ, t) ↦ fkInterpObj p p_hat φ z k δ θ t`. -/
lemma continuous_fkInterpObj_joint [Fintype S] [Fintype A]
    (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ) {k : ℝ} (hk : 1 < k) (δ : ℝ) :
    Continuous (fun q : (A → ℝ) × ℝ ↦ fkInterpObj p p_hat φ z k δ q.1 q.2) := by
  have hks_pos : 0 < fkConjExp k := fkConjExp_pos hk
  simp_rw [fkInterpObj_def, fkInterpMoment_def, expect_def, interpDist_apply]
  refine (continuous_sum_finset_fk Finset.univ fun a _ ↦
    (continuous_apply a).comp continuous_fst).sub
    (continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)))
  refine continuous_sum_finset_fk Finset.univ fun a _ ↦
    continuous_sum_finset_fk Finset.univ fun x _ ↦ ?_
  have hp_cont : Continuous (fun q : (A → ℝ) × ℝ ↦ q.2 * p_hat a x + (1 - q.2) * p a x) :=
    (continuous_snd.mul continuous_const).add
      ((continuous_const.sub continuous_snd).mul continuous_const)
  have hm_cont : Continuous (fun q : (A → ℝ) × ℝ ↦ max (q.1 a - φ a * z a x) 0 ^ fkConjExp k) :=
    ((((continuous_apply a).comp continuous_fst).sub continuous_const).max
      continuous_const).rpow_const fun _ ↦ Or.inr hks_pos.le
  exact hp_cont.mul hm_cont

/-- Nonnegativity of `fkInterpMoment` for `t ∈ [0, 1]`. -/
lemma fkInterpMoment_nonneg [Fintype S] [Fintype A] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) (k : ℝ) (θ : A → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ fkInterpMoment p p_hat φ z k θ t := by
  rw [fkInterpMoment_def]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  rw [expect_def]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg ((isProbDist_interpDist hp hp_hat ht a).nonneg x)
      (Real.rpow_nonneg (le_max_right _ _) _)

/-- Vanishing of `fkInterpMoment` at the lower corner `fkSupportMin`. -/
lemma fkInterpMoment_fkSupportMin [Fintype S] [Fintype A] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k : ℝ} (hk : 1 < k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fkInterpMoment p p_hat φ z k (fkSupportMin p p_hat φ z) t = 0 := by
  have hks : fkConjExp k ≠ 0 := (fkConjExp_pos hk).ne'
  rw [fkInterpMoment_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [expect_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases eq_or_lt_of_le ((isProbDist_interpDist hp hp_hat ht a).nonneg x) with h0 | hpos
  · rw [← h0, zero_mul]
  · have hx := mem_fkUnionSupport_of_interpDist_pos hp hp_hat hpos
    rw [max_eq_right (sub_nonpos.mpr (fkSupportMin_le_of_mem hx)), Real.zero_rpow hks, mul_zero]

/-- Objective value of `fkInterpObj` at the lower corner `fkSupportMin`. -/
lemma fkInterpObj_fkSupportMin [Fintype S] [Fintype A] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k : ℝ} (hk : 1 < k) (δ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fkInterpObj p p_hat φ z k δ (fkSupportMin p p_hat φ z) t =
      ∑ a : A, fkSupportMin p p_hat φ z a := by
  rw [fkInterpObj_def, fkInterpMoment_fkSupportMin hp hp_hat φ z hk ht,
    Real.zero_rpow (one_div_ne_zero (fkConjExp_pos hk).ne'), mul_zero, sub_zero]

/-- Nonemptiness of `fkMaximizers` and global optimality over `A → ℝ` for every `t ∈ [0, 1]`. -/
theorem exists_fkMaximizers_and_global_le [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (fkMaximizers p p_hat φ z k δ t).Nonempty ∧
      ∀ θ_star ∈ fkMaximizers p p_hat φ z k δ t, ∀ θ : A → ℝ,
        fkInterpObj p p_hat φ z k δ θ t ≤ fkInterpObj p p_hat φ z k δ θ_star t := by
  let L := fkSupportMin p p_hat φ z
  let M := fkSupportMax p p_hat φ z
  let c := fkDualCoeff A k δ
  let ks := fkConjExp k
  have hks_pos : 0 < ks := fkConjExp_pos hk
  have hc_pos : 0 < c := fkDualCoeff_pos hk hδ
  have hgap_pos : 0 < c - (Fintype.card A : ℝ) ^ (1 / k) :=
    sub_pos.mpr (card_rpow_lt_fkDualCoeff hk hδ)
  have hL_mem : L ∈ fkCompactBox p p_hat φ z k δ := fkSupportMin_mem_fkCompactBox hp φ z hk hδ
  have hf_cont : Continuous (fun θ : A → ℝ ↦ fkInterpObj p p_hat φ z k δ θ t) :=
    (continuous_fkInterpObj_joint p p_hat φ z hk δ).comp (continuous_id.prodMk continuous_const)
  obtain ⟨θ₀, hθ₀_X, hθ₀_max⟩ :=
    (isCompact_fkCompactBox p p_hat φ z k δ).exists_isMaxOn ⟨L, hL_mem⟩ hf_cont.continuousOn
  have hθ₀_mem : θ₀ ∈ fkMaximizers p p_hat φ z k δ t :=
    ⟨hθ₀_X, fun θ' hθ' ↦ isMaxOn_iff.mp hθ₀_max θ' hθ'⟩
  refine ⟨⟨θ₀, hθ₀_mem⟩, fun θ_star hθ_star θ ↦ ?_⟩
  let θ' : A → ℝ := fun a ↦ max (θ a) (L a)
  have hB_eq : fkInterpMoment p p_hat φ z k θ' t = fkInterpMoment p p_hat φ z k θ t := by
    rw [fkInterpMoment_def, fkInterpMoment_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [expect_def, expect_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le ((isProbDist_interpDist hp hp_hat ht a).nonneg x) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hLw := fkSupportMin_le_of_mem (φ := φ) (z := z)
        (mem_fkUnionSupport_of_interpDist_pos hp hp_hat hpos)
      dsimp only [θ']
      rcases le_or_gt (θ a) (L a) with hle | hgt
      · rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hLw),
          max_eq_right (sub_nonpos.mpr (hle.trans hLw))]
      · rw [max_eq_left hgt.le]
  have hf_le : fkInterpObj p p_hat φ z k δ θ t ≤ fkInterpObj p p_hat φ z k δ θ' t := by
    rw [fkInterpObj_def, fkInterpObj_def, hB_eq]
    linarith [Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ le_max_left (θ a) (L a)]
  rcases lt_or_ge (fkInterpObj p p_hat φ z k δ θ' t) (fkInterpObj p p_hat φ z k δ L t) with
    hlt_L | hge_L
  · exact hf_le.trans (hlt_L.le.trans (hθ_star.2 L hL_mem))
  · refine hf_le.trans (hθ_star.2 θ' ?_)
    rw [fkCompactBox_def]
    intro a _
    refine ⟨le_max_right _ _, ?_⟩
    let u : A → ℝ := fun b ↦ max (θ' b - M b) 0
    have hu_le_B : (∑ b : A, u b ^ ks) ≤ fkInterpMoment p p_hat φ z k θ' t := by
      rw [fkInterpMoment_def]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hprob_b := isProbDist_interpDist hp hp_hat ht b
      rw [← expect_const hprob_b (u b ^ ks), expect_def, expect_def]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rcases eq_or_lt_of_le (hprob_b.nonneg x) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · have hwM := le_fkSupportMax_of_mem (φ := φ) (z := z)
          (mem_fkUnionSupport_of_interpDist_pos hp hp_hat hpos)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
          (max_le_max_right 0 (by linarith)) hks_pos.le) hpos.le
    let U_norm := (∑ b : A, u b ^ ks) ^ (1 / ks)
    have hu_sum_le : (∑ b : A, u b) ≤ (Fintype.card A : ℝ) ^ (1 / k) * U_norm := by
      simpa [U_norm] using Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
        (f := fun _ : A ↦ (1 : ℝ)) (g := u) (holderConjugate_fkConjExp hk)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_max_right _ _)
    have hU_le_B : U_norm ≤ fkInterpMoment p p_hat φ z k θ' t ^ (1 / ks) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
        hu_le_B (by positivity)
    have hθ'_sum : (∑ b : A, θ' b) ≤ (∑ b : A, M b) + ∑ b : A, u b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ ↦ by dsimp only [u]; linarith [le_max_left (θ' b - M b) 0]
    have hfθ'_ub : fkInterpObj p p_hat φ z k δ θ' t ≤
        (∑ b : A, M b) - (c - (Fintype.card A : ℝ) ^ (1 / k)) * U_norm := by
      rw [fkInterpObj_def]
      change (∑ b : A, θ' b) - c * fkInterpMoment p p_hat φ z k θ' t ^ (1 / ks) ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hU_le_B hc_pos.le]
    have hfL := fkInterpObj_fkSupportMin hp hp_hat φ z hk δ ht
    have hU_le_R : U_norm ≤ (∑ b : A, (M b - L b)) / (c - (Fintype.card A : ℝ) ^ (1 / k)) := by
      rw [le_div_iff₀ hgap_pos, Finset.sum_sub_distrib]
      linarith
    have hua_le : u a ≤ U_norm := by
      calc
        u a = (u a ^ ks) ^ (1 / ks) := by
          rw [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hks_pos.ne', Real.rpow_one]
        _ ≤ U_norm := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right _ _) _)
            (Finset.single_le_sum (f := fun b ↦ u b ^ ks)
              (fun _ _ ↦ Real.rpow_nonneg (le_max_right _ _) _) (Finset.mem_univ a))
            (by positivity)
    have hθ'a : θ' a ≤ M a + u a := by dsimp only [u]; linarith [le_max_left (θ' a - M a) 0]
    change θ' a ≤ M a + (∑ b : A, (M b - L b)) / (c - (Fintype.card A : ℝ) ^ (1 / k))
    linarith

/-- Every compact-box maximizer `θ ∈ fkMaximizers p p_hat φ z k δ t` attains the global dual
supremum `fkInterpVal p p_hat φ z k δ t` for `t ∈ [0, 1]`. -/
lemma fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {θ : A → ℝ}
    (hθ : θ ∈ fkMaximizers p p_hat φ z k δ t) :
    fkInterpObj p p_hat φ z k δ θ t = fkInterpVal p p_hat φ z k δ t := by
  have hglob := (exists_fkMaximizers_and_global_le hp hp_hat φ z hk hδ ht).2 θ hθ
  rw [fkInterpVal_def]
  apply le_antisymm
  · exact le_csSup ⟨fkInterpObj p p_hat φ z k δ θ t, by rintro _ ⟨θ', -, rfl⟩; exact hglob θ'⟩
      ⟨θ, Set.mem_univ θ, rfl⟩
  · refine csSup_le ⟨_, 0, Set.mem_univ 0, rfl⟩ ?_
    rintro _ ⟨θ', -, rfl⟩
    exact hglob θ'

/-- **Lemma 14**: for `k > 1`, `δ > 0`, transition
distributions `p, p_hat`, and action distribution `φ ∈ Δ(A)`, the global supremum `fkInterpVal`
reduces uniformly for all `t ∈ [0, 1]` to the compact box `fkCompactBox`. -/
theorem lem_s_rec_fk_compact_reduction [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    {φ : A → ℝ} (_hφ : IsProbDist φ) (z : A → S → ℝ)
    {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fkInterpVal p p_hat φ z k δ t =
      sSup ((fun θ ↦ fkInterpObj p p_hat φ z k δ θ t) '' fkCompactBox p p_hat φ z k δ) := by
  obtain ⟨⟨θ_star, hθ_star⟩, hglob⟩ := exists_fkMaximizers_and_global_le hp hp_hat φ z hk hδ ht
  rw [← fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers hp hp_hat φ z hk hδ ht hθ_star]
  apply le_antisymm
  · exact le_csSup ⟨fkInterpObj p p_hat φ z k δ θ_star t, by
      rintro _ ⟨θ', hθ', rfl⟩; exact hθ_star.2 θ' hθ'⟩ ⟨θ_star, hθ_star.1, rfl⟩
  · refine csSup_le ⟨_, θ_star, hθ_star.1, rfl⟩ ?_
    rintro _ ⟨θ', hθ', rfl⟩
    exact hθ_star.2 θ' hθ'

end CompactReduction

end Papers.arxiv_2609_32727
