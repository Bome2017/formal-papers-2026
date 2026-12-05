module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeraj Rajindran Nair, Christopher Ferrie,
   "Local tensor-train surrogates for quantum learning models", arXiv:2604.25631,
   https://arxiv.org/abs/2604.25631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VC Dimension, Pseudo-Dimension, and Squared-Loss Lifting

Formalizes the combinatorial complexity results of Section 7 and Appendix A of
*Local tensor-train surrogates for quantum learning models* (`arXiv:2604.25631`), built directly
on `Cslib.MachineLearning.PACLearning` and `CslibFrontier.MachineLearning.PACLearning`:

- `setFamilyConceptClass`, `thresholdConceptClass`, `epseudoDim`, `pseudoDim`,
  `HasFinitePseudoDim`: canonical VC-dimension and pseudo-dimension definitions via
  `Cslib.MachineLearning.PACLearning.evcDim` / `vcDim`.
- `lem:vc-union` (`evcDim_union_le`, `vcDim_union_le`): VC-dimension union bound
  $\mathrm{VCdim}(\mathcal{C}_1 \cup \mathcal{C}_2) \le d_1 + d_2 + 1$.
- Blumer et al. (1989) Lemma 3.2.3 (`card_le_of_setShatters_pairwiseOr`): for $s = 2$ pairwise
  unions $\mathcal{F}^{\cup 2} = \{A \cup B : A, B \in \mathcal{F}\}$,
  $\mathrm{VCdim}(\mathcal{F}^{\cup 2}) \le 4\,\mathrm{VCdim}(\mathcal{F})\,\log_2(6)$.
- `lem:loss_pdim_sq` (`pdim_sqLoss_le`): squared-loss pseudo-dimension lifting
  $\mathrm{Pdim}(\mathcal{G}_{\mathcal{H}}) \le 4(2\,\mathrm{Pdim}(\mathcal{H}) + 1)\log_2(6)$.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open Cslib.MachineLearning.PACLearning Set
open scoped BigOperators

namespace Papers.arxiv_2604_25631

/-! ### Canonical Set-Family VC Dimension and Pseudo-Dimension -/

/-- Concept class associated to a family of subsets `𝒞 : Set (Set α)`, sending each `s ∈ 𝒞` to
its Boolean indicator function. -/
def setFamilyConceptClass {α : Type*} (𝒞 : Set (Set α)) : ConceptClass α Bool :=
  {c : α → Bool | ∃ s ∈ 𝒞, ∀ x, c x = true ↔ x ∈ s}

/-- Extended VC dimension of a set family `𝒞 : Set (Set α)` via `Cslib` `evcDim`. -/
def setFamilyEVCDim {α : Type*} (𝒞 : Set (Set α)) : ℕ∞ :=
  evcDim (setFamilyConceptClass 𝒞)

/-- Strict upper-threshold concept class `{(x, t) ↦ 1[h x > t] : h ∈ ℋ}` on `α × ℝ`. -/
def thresholdConceptClass {α : Type*} (ℋ : Set (α → ℝ)) : ConceptClass (α × ℝ) Bool :=
  {c : α × ℝ → Bool | ∃ h ∈ ℋ, ∀ p : α × ℝ, c p = true ↔ p.2 < h p.1}

/-- Extended pseudo-dimension $\mathrm{Pdim}(\mathcal{H}) \in \mathbb{N}_\infty$ of a real-valued
function class $\mathcal{H} \subseteq \mathbb{R}^\alpha$. -/
def epseudoDim {α : Type*} (ℋ : Set (α → ℝ)) : ℕ∞ :=
  evcDim (thresholdConceptClass ℋ)

/-- Natural-valued pseudo-dimension $\mathrm{Pdim}(\mathcal{H}) \in \mathbb{N}$ (meaningful when
`HasFinitePseudoDim ℋ`). -/
def pseudoDim {α : Type*} (ℋ : Set (α → ℝ)) : ℕ :=
  vcDim (thresholdConceptClass ℋ)

/-- Predicate asserting that $\mathcal{H}$ has finite pseudo-dimension. -/
def HasFinitePseudoDim {α : Type*} (ℋ : Set (α → ℝ)) : Prop :=
  HasFiniteVCDim (thresholdConceptClass ℋ)

/-- Squared-loss class $\mathcal{G}_{\mathcal{H}} = \{(x, y) \mapsto (h(x) - y)^2 :
h \in \mathcal{H}\}$. -/
def sqLossClass {α : Type*} (ℋ : Set (α → ℝ)) : Set (α × ℝ → ℝ) :=
  {ℓ : α × ℝ → ℝ | ∃ h ∈ ℋ, ℓ = fun p ↦ (h p.1 - p.2) ^ 2}

lemma mem_thresholdConceptClass {α : Type*} {ℋ : Set (α → ℝ)} {c : α × ℝ → Bool} :
    c ∈ thresholdConceptClass ℋ ↔ ∃ h ∈ ℋ, ∀ p : α × ℝ, c p = true ↔ p.2 < h p.1 := by
  unfold thresholdConceptClass; rfl

lemma epseudoDim_eq_evcDim {α : Type*} (ℋ : Set (α → ℝ)) :
    epseudoDim ℋ = evcDim (thresholdConceptClass ℋ) := by
  unfold epseudoDim; rfl

lemma mem_sqLossClass {α : Type*} {ℋ : Set (α → ℝ)} {ℓ : α × ℝ → ℝ} :
    ℓ ∈ sqLossClass ℋ ↔ ∃ h ∈ ℋ, ℓ = fun p ↦ (h p.1 - p.2) ^ 2 := by
  unfold sqLossClass; rfl

lemma epseudoDim_mono {α : Type*} {ℋ₁ ℋ₂ : Set (α → ℝ)} (h : ℋ₁ ⊆ ℋ₂) :
    epseudoDim ℋ₁ ≤ epseudoDim ℋ₂ := by
  rw [epseudoDim, evcDim_le_iff]
  intro W hW
  have hsub : thresholdConceptClass ℋ₁ ⊆ thresholdConceptClass ℋ₂ := by
    rintro c ⟨f, hf, hcf⟩
    exact ⟨f, h hf, hcf⟩
  exact (hW.superset hsub).card_le_evcDim

lemma hasFinitePseudoDim_of_epseudoDim_le {α : Type*} {ℋ : Set (α → ℝ)} {d : ℕ}
    (h : epseudoDim ℋ ≤ d) : HasFinitePseudoDim ℋ := by
  rw [HasFinitePseudoDim, hasFiniteVCDim_iff]
  refine ⟨d, fun W hW ↦ ?_⟩
  exact Nat.cast_le.mp (hW.card_le_evcDim.trans h)

lemma natCast_pseudoDim {α : Type*} {ℋ : Set (α → ℝ)} (h : HasFinitePseudoDim ℋ) :
    (pseudoDim ℋ : ℕ∞) = epseudoDim ℋ :=
  natCast_vcDim h

lemma pseudoDim_le_of_epseudoDim_le {α : Type*} {ℋ : Set (α → ℝ)} {d : ℕ}
    (h : epseudoDim ℋ ≤ d) : pseudoDim ℋ ≤ d := by
  have hfin := hasFinitePseudoDim_of_epseudoDim_le h
  exact Nat.cast_le.mp ((natCast_pseudoDim hfin).le.trans h)

lemma pseudoDim_mono {α : Type*} {ℋ₁ ℋ₂ : Set (α → ℝ)} (h : ℋ₁ ⊆ ℋ₂)
    (hfin : HasFinitePseudoDim ℋ₂) : pseudoDim ℋ₁ ≤ pseudoDim ℋ₂ := by
  have hle : epseudoDim ℋ₁ ≤ (pseudoDim ℋ₂ : ℕ∞) := by
    rw [natCast_pseudoDim hfin]
    exact epseudoDim_mono h
  exact pseudoDim_le_of_epseudoDim_le hle

lemma hasFinitePseudoDim_mono {α : Type*} {ℋ₁ ℋ₂ : Set (α → ℝ)} (h : ℋ₁ ⊆ ℋ₂)
    (hfin : HasFinitePseudoDim ℋ₂) : HasFinitePseudoDim ℋ₁ :=
  hasFinitePseudoDim_of_epseudoDim_le ((epseudoDim_mono h).trans (natCast_pseudoDim hfin).symm.le)

/-! ### Appendix A: VC Dimension Union Bound (`lem:vc-union`) -/

private lemma sum_choose_add_sum_choose_lt_two_pow (d₁ d₂ : ℕ) :
    ∑ j ∈ Finset.range (d₁ + 1), (d₁ + d₂ + 2).choose j +
      ∑ j ∈ Finset.range (d₂ + 1), (d₁ + d₂ + 2).choose j <
      2 ^ (d₁ + d₂ + 2) := by
  set n := d₁ + d₂ + 2
  have hsym : ∑ j ∈ Finset.range (d₂ + 1), n.choose j =
      ∑ j ∈ Finset.Ico (d₁ + 2) (n + 1), n.choose j := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' : j ≤ d₂ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : j₁ ≤ n := by have := Finset.mem_range.mp hj₁; omega
      have h2 : j₂ ≤ n := by have := Finset.mem_range.mp hj₂; omega
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
      exact (Nat.choose_symm hj').symm
  have hfull : ∑ j ∈ Finset.range (n + 1), n.choose j = 2 ^ n := Nat.sum_range_choose n
  have hsplit1 :
      ∑ j ∈ Finset.range (n + 1), n.choose j =
        ∑ j ∈ Finset.range (d₁ + 2), n.choose j +
          ∑ j ∈ Finset.Ico (d₁ + 2) (n + 1), n.choose j := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : d₁ + 2 ≤ n + 1)]
  have hsplit2 :
      ∑ j ∈ Finset.range (d₁ + 2), n.choose j =
        ∑ j ∈ Finset.range (d₁ + 1), n.choose j + n.choose (d₁ + 1) :=
    Finset.sum_range_succ _ (d₁ + 1)
  have hpos : 0 < n.choose (d₁ + 1) := Nat.choose_pos (by omega)
  omega

/-- **Lemma `lem:vc-union` (VC Dimension of Union, concept-class form)**:
If $\mathrm{VCdim}(C_1) \le d_1$ and $\mathrm{VCdim}(C_2) \le d_2$, then
$\mathrm{VCdim}(C_1 \cup C_2) \le d_1 + d_2 + 1$. -/
theorem evcDim_union_le {α : Type*} {C₁ C₂ : ConceptClass α Bool} {d₁ d₂ : ℕ}
    (h₁ : evcDim C₁ ≤ d₁) (h₂ : evcDim C₂ ≤ d₂) :
    evcDim (C₁ ∪ C₂) ≤ d₁ + d₂ + 1 := by
  classical
  rw [evcDim_le_iff]
  intro W hW
  by_contra hlt
  push Not at hlt
  have hcard : d₁ + d₂ + 2 ≤ W.card := by
    have : d₁ + d₂ + 1 < W.card := Nat.cast_lt.mp hlt
    omega
  obtain ⟨V, hVW, hVcard⟩ := Finset.exists_subset_card_eq hcard
  have hVshat : SetShatters (C₁ ∪ C₂) (V : Set α) := hW.subset (Finset.coe_subset.mpr hVW)
  have hgf_eq : growthFunction (C₁ ∪ C₂) (d₁ + d₂ + 2) = 2 ^ (d₁ + d₂ + 2) := by
    simpa [hVcard] using growthFunction_eq_two_pow_of_setShatters hVshat
  have hgf_union : growthFunction (C₁ ∪ C₂) (d₁ + d₂ + 2) ≤
      growthFunction C₁ (d₁ + d₂ + 2) + growthFunction C₂ (d₁ + d₂ + 2) := by
    refine growthFunction_le fun x ↦ ?_
    have hsub : restriction (C₁ ∪ C₂) x ⊆ restriction C₁ x ∪ restriction C₂ x := by
      intro v hv
      obtain ⟨c, hc | hc, hcv⟩ := mem_restriction.mp hv
      · exact Or.inl (mem_restriction.mpr ⟨c, hc, hcv⟩)
      · exact Or.inr (mem_restriction.mpr ⟨c, hc, hcv⟩)
    calc (restriction (C₁ ∪ C₂) x).ncard
        ≤ (restriction C₁ x ∪ restriction C₂ x).ncard :=
          Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.toFinite _))
      _ ≤ (restriction C₁ x).ncard + (restriction C₂ x).ncard := Set.ncard_union_le _ _
      _ ≤ growthFunction C₁ (d₁ + d₂ + 2) + growthFunction C₂ (d₁ + d₂ + 2) :=
          Nat.add_le_add (ncard_restriction_le_growthFunction C₁ x)
            (ncard_restriction_le_growthFunction C₂ x)
  have hgf₁ : growthFunction C₁ (d₁ + d₂ + 2) ≤
      ∑ j ∈ Finset.range (d₁ + 1), (d₁ + d₂ + 2).choose j :=
    growthFunction_le_sum_choose (fun U hU ↦ Nat.cast_le.mp (hU.card_le_evcDim.trans h₁)) _
  have hgf₂ : growthFunction C₂ (d₁ + d₂ + 2) ≤
      ∑ j ∈ Finset.range (d₂ + 1), (d₁ + d₂ + 2).choose j :=
    growthFunction_le_sum_choose (fun U hU ↦ Nat.cast_le.mp (hU.card_le_evcDim.trans h₂)) _
  have hstrict := sum_choose_add_sum_choose_lt_two_pow d₁ d₂
  omega

/-- **Lemma `lem:vc-union` (VC Dimension of Union, set-family form)**:
For set families $\mathcal{C}_1, \mathcal{C}_2$ over $\mathcal{X}$ with
$\mathrm{VCdim}(\mathcal{C}_1) \le d_1$ and $\mathrm{VCdim}(\mathcal{C}_2) \le d_2$,
$\mathrm{VCdim}(\mathcal{C}_1 \cup \mathcal{C}_2) \le d_1 + d_2 + 1$. -/
theorem setFamilyEVCDim_union_le {α : Type*} {𝒞₁ 𝒞₂ : Set (Set α)} {d₁ d₂ : ℕ}
    (h₁ : setFamilyEVCDim 𝒞₁ ≤ d₁) (h₂ : setFamilyEVCDim 𝒞₂ ≤ d₂) :
    setFamilyEVCDim (𝒞₁ ∪ 𝒞₂) ≤ d₁ + d₂ + 1 := by
  have heq : setFamilyConceptClass (𝒞₁ ∪ 𝒞₂) =
      setFamilyConceptClass 𝒞₁ ∪ setFamilyConceptClass 𝒞₂ := by
    ext c
    simp only [setFamilyConceptClass, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨s, hs | hs, hcs⟩
      · exact Or.inl ⟨s, hs, hcs⟩
      · exact Or.inr ⟨s, hs, hcs⟩
    · rintro (⟨s, hs, hcs⟩ | ⟨s, hs, hcs⟩)
      · exact ⟨s, Or.inl hs, hcs⟩
      · exact ⟨s, Or.inr hs, hcs⟩
  unfold setFamilyEVCDim
  rw [heq]
  exact evcDim_union_le h₁ h₂

/-- Natural-valued form of **Lemma `lem:vc-union`**:
$\mathrm{VCdim}(C_1 \cup C_2) \le \mathrm{VCdim}(C_1) + \mathrm{VCdim}(C_2) + 1$. -/
theorem vcDim_union_le {α : Type*} {C₁ C₂ : ConceptClass α Bool}
    (h₁ : HasFiniteVCDim C₁) (h₂ : HasFiniteVCDim C₂) :
    vcDim (C₁ ∪ C₂) ≤ vcDim C₁ + vcDim C₂ + 1 := by
  have he : evcDim (C₁ ∪ C₂) ≤ (vcDim C₁ + vcDim C₂ + 1 : ℕ) := by
    push_cast
    exact evcDim_union_le (natCast_vcDim h₁).symm.le (natCast_vcDim h₂).symm.le
  have hfin : HasFiniteVCDim (C₁ ∪ C₂) := by
    rw [hasFiniteVCDim_iff]
    exact ⟨vcDim C₁ + vcDim C₂ + 1, fun W hW ↦ Nat.cast_le.mp (hW.card_le_evcDim.trans he)⟩
  exact Nat.cast_le.mp ((natCast_vcDim hfin).le.trans he)

/-! ### Pairwise Union Growth Bound (Blumer et al. 1989, Lemma 3.2.3) -/

/-- Pairwise union (disjunction) of a Boolean concept class:
$C^{\cup 2} = \{x \mapsto c_1(x) \lor c_2(x) : c_1, c_2 \in C\}$. -/
def pairwiseOrClass {α : Type*} (C : ConceptClass α Bool) : ConceptClass α Bool :=
  {c : α → Bool | ∃ c₁ ∈ C, ∃ c₂ ∈ C, ∀ x, c x = (c₁ x || c₂ x)}

private lemma real_two_pow_gt_exp_mul_pow_two (x : ℝ) (hx : 4 * Real.logb 2 6 ≤ x) :
    (Real.exp 1 * x) ^ 2 < (2 : ℝ) ^ x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hx_pos : 0 < x := lt_of_lt_of_le (by rw [Real.logb]; positivity) hx
  rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
  rw [Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' hx_pos.ne', Real.log_exp,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog_x : Real.log x ≤ x / 10 + Real.log 10 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos (by norm_num : (0 : ℝ) < 10))
    rw [Real.log_div hx_pos.ne' (by norm_num : (10 : ℝ) ≠ 0)] at h1
    linarith
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have he_lt : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2.7182 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog6_gt : (7 / 4 : ℝ) < Real.log 6 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 6)]
    have hpow : (Real.exp (7 / 4 : ℝ)) ^ 4 < (6 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      have h7 : (4 : ℕ) * (7 / 4 : ℝ) = (7 : ℕ) * (1 : ℝ) := by norm_num
      rw [h7, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 7 < (2.7183 : ℝ) ^ 7 := by gcongr
        _ < (6 : ℝ) ^ 4 := by norm_num
    by_contra hge
    push Not at hge
    have : (6 : ℝ) ^ 4 ≤ (Real.exp (7 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  have hlog10_lt : Real.log 10 < (7 / 3 : ℝ) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
    have hpow : (10 : ℝ) ^ 3 < (Real.exp (7 / 3 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]
      have h7 : (3 : ℕ) * (7 / 3 : ℝ) = (7 : ℕ) * (1 : ℝ) := by norm_num
      rw [h7, Real.exp_nat_mul]
      calc (10 : ℝ) ^ 3 < (2.7182 : ℝ) ^ 7 := by norm_num
        _ < (Real.exp 1) ^ 7 := by gcongr
    by_contra hge
    push Not at hge
    have : (Real.exp (7 / 3 : ℝ)) ^ 3 ≤ (10 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hge 3
    linarith
  have hx_ge : (10.09 : ℝ) < x := by
    have hlb : (7 : ℝ) / 0.6932 < 4 * Real.logb 2 6 := by
      rw [Real.logb, ← mul_div_assoc]
      have hnum : (7 : ℝ) < 4 * Real.log 6 := by linarith
      calc (7 : ℝ) / 0.6932
          < (4 * Real.log 6) / 0.6932 := div_lt_div_of_pos_right hnum (by norm_num)
        _ < (4 * Real.log 6) / Real.log 2 :=
            div_lt_div_of_pos_left (by positivity) hlog2_pos hlog2_lt
    have hnum0 : (10.09 : ℝ) < (7 : ℝ) / 0.6932 := by norm_num
    linarith
  have hcoeff : (0.493 : ℝ) * x < x * (Real.log 2 - 1 / 5) := by nlinarith
  push_cast
  nlinarith

/-- **Blumer et al. (1989) Lemma 3.2.3 (case $s = 2$)**:
For any concept class $C$ with $\mathrm{VCdim}(C) \le d$ and any class $D \subseteq C^{\cup 2}$,
every shattered finite set $W$ of $D$ satisfies $|W| \le 4 d \log_2(6)$. -/
theorem card_le_of_setShatters_pairwiseOr {α : Type*} {C D : ConceptClass α Bool} {d : ℕ}
    (hC : evcDim C ≤ d) (hDC : D ⊆ pairwiseOrClass C) {W : Finset α} (hW : SetShatters D ↑W) :
    (W.card : ℝ) ≤ 4 * (d : ℝ) * Real.logb 2 6 := by
  classical
  have hgf_or : ∀ m : ℕ, growthFunction D m ≤ growthFunction C m * growthFunction C m := by
    intro m
    refine growthFunction_le fun x ↦ ?_
    have hsub : restriction D x ⊆
        (fun p : (Fin m → Bool) × (Fin m → Bool) ↦ fun i ↦ p.1 i || p.2 i) ''
          (restriction C x ×ˢ restriction C x) := by
      intro v hv
      obtain ⟨c, hcD, hcv⟩ := mem_restriction.mp hv
      obtain ⟨c₁, hc₁, c₂, hc₂, hc_eq⟩ := hDC hcD
      refine ⟨(fun i ↦ c₁ (x i), fun i ↦ c₂ (x i)),
        ⟨mem_restriction.mpr ⟨c₁, hc₁, fun _ ↦ rfl⟩,
          mem_restriction.mpr ⟨c₂, hc₂, fun _ ↦ rfl⟩⟩, ?_⟩
      ext i
      rw [← hcv i, hc_eq (x i)]
    calc (restriction D x).ncard
        ≤ ((fun p : (Fin m → Bool) × (Fin m → Bool) ↦ fun i ↦ p.1 i || p.2 i) ''
            (restriction C x ×ˢ restriction C x)).ncard :=
          Set.ncard_le_ncard hsub ((Set.toFinite _).image _)
      _ ≤ (restriction C x ×ˢ restriction C x).ncard :=
          Set.ncard_image_le (Set.toFinite _)
      _ = (restriction C x).ncard * (restriction C x).ncard := Set.ncard_prod
      _ ≤ growthFunction C m * growthFunction C m :=
          Nat.mul_le_mul (ncard_restriction_le_growthFunction C x)
            (ncard_restriction_le_growthFunction C x)
  by_cases hd : d = 0
  · subst hd
    have hW0 : W.card = 0 := by
      by_contra hne
      have hpos : 1 ≤ W.card := Nat.pos_of_ne_zero hne
      obtain ⟨V, hVW, hV1⟩ := Finset.exists_subset_card_eq hpos
      have hVshat : SetShatters D (V : Set α) := hW.subset (Finset.coe_subset.mpr hVW)
      have hgfD : growthFunction D 1 = 2 := by
        simpa [hV1] using growthFunction_eq_two_pow_of_setShatters hVshat
      have hgfC : growthFunction C 1 ≤ 1 := by
        simpa using growthFunction_le_sum_choose
          (fun U hU ↦ Nat.cast_le.mp (hU.card_le_evcDim.trans hC)) 1
      have hmul : growthFunction C 1 * growthFunction C 1 ≤ 1 * 1 :=
        Nat.mul_le_mul hgfC hgfC
      have := hgf_or 1
      omega
    simp [hW0]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    by_contra hgt
    push Not at hgt
    set m := W.card
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog6_gt1 : (1 : ℝ) < Real.logb 2 6 := by
      rw [Real.logb, one_lt_div hlog2_pos]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hdm : d ≤ m := by
      have hlt_real : (d : ℝ) < (m : ℝ) := by
        have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        nlinarith
      exact_mod_cast hlt_real.le
    have hgfD_eq : growthFunction D m = 2 ^ m :=
      growthFunction_eq_two_pow_of_setShatters hW
    have hC_sauer : (growthFunction C m : ℝ) ≤ (Real.exp 1 * m / d) ^ d :=
      growthFunction_le_exp_one_mul_div_pow
        (fun U hU ↦ Nat.cast_le.mp (hU.card_le_evcDim.trans hC)) hdm
    have h2m_le : ((2 : ℝ) ^ m) ≤ ((Real.exp 1 * (m / d)) ^ 2) ^ d := by
      have h1 : ((2 : ℝ) ^ m) ≤ (growthFunction C m : ℝ) ^ 2 := by
        have hcast : ((2 ^ m : ℕ) : ℝ) ≤ ((growthFunction C m * growthFunction C m : ℕ) : ℝ) := by
          exact_mod_cast (hgfD_eq ▸ hgf_or m)
        simpa [sq] using hcast
      have h2 : (growthFunction C m : ℝ) ^ 2 ≤ ((Real.exp 1 * m / d) ^ d) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hC_sauer 2
      have h3 : ((Real.exp 1 * m / d) ^ d) ^ 2 = ((Real.exp 1 * (m / d)) ^ 2) ^ d := by
        rw [← pow_mul, mul_comm d 2, pow_mul, mul_div_assoc]
      linarith
    have hx_ge : 4 * Real.logb 2 6 ≤ (m : ℝ) / (d : ℝ) := by
      have hd_pos' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      rw [le_div_iff₀ hd_pos']
      linarith
    have hstrict := real_two_pow_gt_exp_mul_pow_two ((m : ℝ) / (d : ℝ)) hx_ge
    have hpow_strict : ((Real.exp 1 * ((m : ℝ) / (d : ℝ))) ^ 2) ^ d <
        ((2 : ℝ) ^ ((m : ℝ) / (d : ℝ))) ^ d :=
      pow_lt_pow_left₀ hstrict (by positivity) hd
    have h2pow : ((2 : ℝ) ^ ((m : ℝ) / (d : ℝ))) ^ d = (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
      rw [div_mul_cancel₀ _ hd_ne, Real.rpow_natCast]
    linarith

/-! ### Squared-Loss Lifting (`lem:loss_pdim_sq`) -/

private lemma evcDim_posShift_le {α : Type*} (ℋ : Set (α → ℝ)) :
    evcDim {c : α × ℝ × ℝ → Bool | ∃ h ∈ ℋ, ∀ p, c p = true ↔ p.2.1 + p.2.2 < h p.1} ≤
      epseudoDim ℋ := by
  rw [evcDim_le_iff]
  intro W hW
  let φ : α × ℝ × ℝ → α × ℝ := fun p ↦ (p.1, p.2.1 + p.2.2)
  have hinj : Set.InjOn φ (W : Set (α × ℝ × ℝ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    obtain ⟨c, ⟨h, _, hc⟩, hce⟩ := hW {p₁} (Set.singleton_subset_iff.mpr hp₁)
    have h1 : c p₁ = true := by
      have : p₁ ∈ c ⁻¹' {true} ∩ (W : Set _) := hce.symm ▸ Set.mem_singleton p₁
      exact this.1
    have h2 : c p₂ ≠ true := by
      intro ht
      have : p₂ ∈ ({p₁} : Set _) := hce ▸ ⟨ht, hp₂⟩
      exact hne (Set.mem_singleton_iff.mp this).symm
    have h1' := (hc p₁).mp h1
    have h2' : ¬ (p₂.2.1 + p₂.2.2 < h p₂.1) := fun hlt ↦ h2 ((hc p₂).mpr hlt)
    have hp1_eq : p₁.1 = p₂.1 := congrArg (fun p : α × ℝ ↦ p.1) heq
    have hp2_eq : p₁.2.1 + p₁.2.2 = p₂.2.1 + p₂.2.2 := congrArg (fun p : α × ℝ ↦ p.2) heq
    rw [hp1_eq, hp2_eq] at h1'
    exact h2' h1'
  classical
  let W' : Finset (α × ℝ) := W.image φ
  have hcard : W'.card = W.card := Finset.card_image_of_injOn hinj
  have hshat : SetShatters (thresholdConceptClass ℋ) (W' : Set (α × ℝ)) := by
    intro U hUW'
    let V : Set (α × ℝ × ℝ) := (W : Set _) ∩ φ ⁻¹' U
    have hVW : V ⊆ (W : Set _) := Set.inter_subset_left
    obtain ⟨c, ⟨h, hh, hc⟩, hce⟩ := hW V hVW
    refine ⟨fun q ↦ decide (q.2 < h q.1), ⟨h, hh, fun q ↦ by simp⟩, ?_⟩
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Finset.mem_coe]
    constructor
    · rintro ⟨hq_lt, hqW'⟩
      obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hqW'
      have hcp : c p = true := (hc p).mpr hq_lt
      have hpV : p ∈ V := hce ▸ ⟨hcp, hpW⟩
      exact hpV.2
    · intro hqU
      have hqW' : q ∈ W' := Finset.mem_coe.mp (hUW' hqU)
      obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hqW'
      have hpV : p ∈ V := ⟨hpW, hqU⟩
      have hcp : c p = true := (hce.symm ▸ hpV).1
      exact ⟨(hc p).mp hcp, Finset.mem_image_of_mem φ hpW⟩
  rw [← hcard]
  exact hshat.card_le_evcDim

private lemma evcDim_negShift_le {α : Type*} (ℋ : Set (α → ℝ)) :
    evcDim {c : α × ℝ × ℝ → Bool | ∃ h ∈ ℋ, ∀ p, c p = true ↔ h p.1 < p.2.1 - p.2.2} ≤
      epseudoDim ℋ := by
  classical
  rw [evcDim_le_iff]
  intro W hW
  let ψ : α × ℝ × ℝ → α × ℝ := fun p ↦ (p.1, p.2.1 - p.2.2)
  have hinj : Set.InjOn ψ (W : Set (α × ℝ × ℝ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    obtain ⟨c, ⟨h, _, hc⟩, hce⟩ := hW {p₁} (Set.singleton_subset_iff.mpr hp₁)
    have h1 : c p₁ = true := (hce.symm ▸ Set.mem_singleton p₁).1
    have h2 : c p₂ ≠ true := fun ht ↦ hne (Set.mem_singleton_iff.mp (hce ▸ ⟨ht, hp₂⟩)).symm
    have h1' := (hc p₁).mp h1
    have h2' : ¬ (h p₂.1 < p₂.2.1 - p₂.2.2) := fun hlt ↦ h2 ((hc p₂).mpr hlt)
    have hp1_eq : p₁.1 = p₂.1 := congrArg (fun p : α × ℝ ↦ p.1) heq
    have hp2_eq : p₁.2.1 - p₁.2.2 = p₂.2.1 - p₂.2.2 := congrArg (fun p : α × ℝ ↦ p.2) heq
    rw [hp1_eq, hp2_eq] at h1'
    exact h2' h1'
  have hex : ∀ S : Finset (α × ℝ × ℝ), S ⊆ W →
      ∃ h ∈ ℋ, ∀ p ∈ W, h p.1 < p.2.1 - p.2.2 ↔ p ∈ S := by
    intro S hSW
    obtain ⟨c, ⟨h, hh, hc⟩, hce⟩ := hW (S : Set _) (Finset.coe_subset.mpr hSW)
    refine ⟨h, hh, fun p hpW ↦ ?_⟩
    rw [← hc p]
    constructor
    · intro hcp
      have : p ∈ (S : Set _) := hce ▸ ⟨hcp, hpW⟩
      exact Finset.mem_coe.mp this
    · intro hpS
      exact (hce.symm ▸ Finset.mem_coe.mpr hpS).1
  choose hWit hhWit hhSpec using hex
  -- Perturb thresholds slightly downward by `ε > 0` so strict `<` flips cleanly to `≤`.
  let gaps : Finset ℝ :=
    W.powerset.attach.biUnion fun S ↦
      S.1.image fun p ↦ (p.2.1 - p.2.2) - hWit S.1 (Finset.mem_powerset.mp S.2) p.1
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      ∀ (S : Finset (α × ℝ × ℝ)) (hSW : S ⊆ W), ∀ p ∈ S,
        ε < (p.2.1 - p.2.2) - hWit S hSW p.1 := by
    by_cases hg : gaps.Nonempty
    · let m := gaps.inf' hg id
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro r hr
        simp only [gaps, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image] at hr
        obtain ⟨S, p, hpS, rfl⟩ := hr
        have hSW : S.1 ⊆ W := Finset.mem_powerset.mp S.2
        have hlt := (hhSpec S.1 hSW p (hSW hpS)).mpr hpS
        dsimp only [id]
        linarith
      refine ⟨m / 2, half_pos hm_pos, fun S hSW p hpS ↦ ?_⟩
      have hmem : (p.2.1 - p.2.2) - hWit S hSW p.1 ∈ gaps := by
        simp only [gaps, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image]
        exact ⟨⟨S, Finset.mem_powerset.mpr hSW⟩, p, hpS, rfl⟩
      have hle : m ≤ (p.2.1 - p.2.2) - hWit S hSW p.1 := Finset.inf'_le id hmem
      linarith
    · refine ⟨1, zero_lt_one, fun S hSW p hpS ↦ ?_⟩
      exfalso
      apply hg
      refine ⟨(p.2.1 - p.2.2) - hWit S hSW p.1, ?_⟩
      simp only [gaps, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image]
      exact ⟨⟨S, Finset.mem_powerset.mpr hSW⟩, p, hpS, rfl⟩
  obtain ⟨ε, hε_pos, hε_lt⟩ := hε_exists
  let ψ' : α × ℝ × ℝ → α × ℝ := fun p ↦ (p.1, p.2.1 - p.2.2 - ε)
  have hinj' : Set.InjOn ψ' (W : Set (α × ℝ × ℝ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    apply hinj hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := congrArg (fun p : α × ℝ ↦ p.1) heq
    have h2 : p₁.2.1 - p₁.2.2 - ε = p₂.2.1 - p₂.2.2 - ε := congrArg (fun p : α × ℝ ↦ p.2) heq
    exact Prod.ext h1 (by linarith)
  let W' : Finset (α × ℝ) := W.image ψ'
  have hcard : W'.card = W.card := Finset.card_image_of_injOn hinj'
  have hshat : SetShatters (thresholdConceptClass ℋ) (W' : Set (α × ℝ)) := by
    intro U hUW'
    let S : Finset (α × ℝ × ℝ) := W.filter fun p ↦ ψ' p ∉ U
    have hSW : S ⊆ W := Finset.filter_subset _ _
    let h := hWit S hSW
    refine ⟨fun q ↦ decide (q.2 < h q.1), ⟨h, hhWit S hSW, fun q ↦ by simp⟩, ?_⟩
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Finset.mem_coe]
    constructor
    · rintro ⟨hq_lt, hqW'⟩
      obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hqW'
      by_contra hpU
      have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpW, hpU⟩
      have hgap := hε_lt S hSW p hpS
      dsimp only [ψ'] at hq_lt
      linarith
    · intro hqU
      have hqW' : q ∈ W' := Finset.mem_coe.mp (hUW' hqU)
      obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hqW'
      have hp_notS : p ∉ S := fun hmem ↦ (Finset.mem_filter.mp hmem).2 hqU
      have hge : p.2.1 - p.2.2 ≤ h p.1 := by
        by_contra hlt
        push Not at hlt
        exact hp_notS ((hhSpec S hSW p hpW).mp hlt)
      refine ⟨?_, Finset.mem_image_of_mem ψ' hpW⟩
      dsimp only [ψ']
      linarith
  rw [← hcard]
  exact hshat.card_le_evcDim

/-- **Lemma `lem:loss_pdim_sq` (Squared-loss lifting: $\mathrm{Pdim}(\mathcal{G}_{\mathcal{H}})$
from $\mathrm{Pdim}(\mathcal{H})$)**:
For any function class $\mathcal{H} \subseteq \mathbb{R}^\alpha$ with finite pseudo-dimension
$d_H = \mathrm{Pdim}(\mathcal{H})$, the squared-loss class
$\mathcal{G}_{\mathcal{H}} = \{(x, y) \mapsto (h(x) - y)^2 : h \in \mathcal{H}\}$ has finite
pseudo-dimension satisfying
$\mathrm{Pdim}(\mathcal{G}_{\mathcal{H}}) \le 4 (2\,\mathrm{Pdim}(\mathcal{H}) + 1)\log_2(6)$. -/
theorem pdim_sqLoss_le {α : Type*} {ℋ : Set (α → ℝ)} {dH : ℕ} (hH : epseudoDim ℋ ≤ dH) :
    HasFinitePseudoDim (sqLossClass ℋ) ∧
      (pseudoDim (sqLossClass ℋ) : ℝ) ≤ 4 * (2 * (dH : ℝ) + 1) * Real.logb 2 6 := by
  classical
  let Fpos : ConceptClass (α × ℝ × ℝ) Bool :=
    {c | ∃ h ∈ ℋ, ∀ p, c p = true ↔ p.2.1 + p.2.2 < h p.1}
  let Fneg : ConceptClass (α × ℝ × ℝ) Bool :=
    {c | ∃ h ∈ ℋ, ∀ p, c p = true ↔ h p.1 < p.2.1 - p.2.2}
  let F := Fpos ∪ Fneg
  have hF_evc : evcDim F ≤ ((2 * dH + 1 : ℕ) : ℕ∞) := by
    have h : evcDim F ≤ (dH : ℕ∞) + (dH : ℕ∞) + 1 :=
      evcDim_union_le ((evcDim_posShift_le ℋ).trans hH) ((evcDim_negShift_le ℋ).trans hH)
    have h2 : (dH : ℕ∞) + (dH : ℕ∞) + 1 = ((2 * dH + 1 : ℕ) : ℕ∞) := by
      norm_cast; omega
    rwa [h2] at h
  let D : ConceptClass (α × ℝ × ℝ) Bool :=
    {c | ∃ h ∈ ℋ, ∀ p, c p = true ↔ p.2.1 + p.2.2 < h p.1 ∨ h p.1 < p.2.1 - p.2.2}
  have hD_sub : D ⊆ pairwiseOrClass F := by
    rintro c ⟨h, hh, hc⟩
    refine ⟨fun p ↦ decide (p.2.1 + p.2.2 < h p.1), Or.inl ⟨h, hh, fun _ ↦ by simp⟩,
      fun p ↦ decide (h p.1 < p.2.1 - p.2.2), Or.inr ⟨h, hh, fun _ ↦ by simp⟩, fun p ↦ ?_⟩
    cases hcp : c p
    · have hn : ¬ (p.2.1 + p.2.2 < h p.1 ∨ h p.1 < p.2.1 - p.2.2) := by
        rw [← hc p, hcp]; decide
      push Not at hn
      simp [not_lt.mpr hn.1, not_lt.mpr hn.2]
    · have hp : p.2.1 + p.2.2 < h p.1 ∨ h p.1 < p.2.1 - p.2.2 := (hc p).mp hcp
      rcases hp with h1 | h2
      · simp [h1]
      · simp [h2]
  have hbound : ∀ W : Finset ((α × ℝ) × ℝ),
      SetShatters (thresholdConceptClass (sqLossClass ℋ)) ↑W →
      (W.card : ℝ) ≤ 4 * (2 * (dH : ℝ) + 1) * Real.logb 2 6 := by
    intro W hW
    have ht_nonneg : ∀ q ∈ W, 0 ≤ q.2 := by
      intro q hq
      by_contra hlt
      push Not at hlt
      obtain ⟨c, ⟨_, ⟨h, _, rfl⟩, hc⟩, hce⟩ := hW ∅ (Set.empty_subset _)
      have hct : c q = true := (hc q).mpr (lt_of_lt_of_le hlt (sq_nonneg _))
      have : q ∈ (∅ : Set _) := hce ▸ ⟨hct, Finset.mem_coe.mpr hq⟩
      exact this
    let φ : (α × ℝ) × ℝ → α × ℝ × ℝ := fun q ↦ (q.1.1, q.1.2, Real.sqrt q.2)
    have hinj : Set.InjOn φ (W : Set ((α × ℝ) × ℝ)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 : q₁.1.1 = q₂.1.1 := congrArg (fun p : α × ℝ × ℝ ↦ p.1) heq
      have h2 : q₁.1.2 = q₂.1.2 := congrArg (fun p : α × ℝ × ℝ ↦ p.2.1) heq
      have h3 : Real.sqrt q₁.2 = Real.sqrt q₂.2 := congrArg (fun p : α × ℝ × ℝ ↦ p.2.2) heq
      have hsq : q₁.2 = q₂.2 := by
        rw [← Real.sq_sqrt (ht_nonneg q₁ hq₁), ← Real.sq_sqrt (ht_nonneg q₂ hq₂), h3]
      exact Prod.ext (Prod.ext h1 h2) hsq
    let W' : Finset (α × ℝ × ℝ) := W.image φ
    have hcard : W'.card = W.card := Finset.card_image_of_injOn hinj
    have hshatD : SetShatters D (W' : Set (α × ℝ × ℝ)) := by
      intro U hUW'
      let V : Set ((α × ℝ) × ℝ) := (W : Set _) ∩ φ ⁻¹' U
      obtain ⟨c, ⟨_, ⟨h, hh, rfl⟩, hc⟩, hce⟩ := hW V Set.inter_subset_left
      refine ⟨fun p ↦ decide (p.2.1 + p.2.2 < h p.1 ∨ h p.1 < p.2.1 - p.2.2),
        ⟨h, hh, fun _ ↦ by simp⟩, ?_⟩
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
        Finset.mem_coe]
      have hiff_sq : ∀ q ∈ W,
          (q.2 < (h q.1.1 - q.1.2) ^ 2) ↔
            (q.1.2 + Real.sqrt q.2 < h q.1.1 ∨ h q.1.1 < q.1.2 - Real.sqrt q.2) := by
        intro q hq
        have hq0 : 0 ≤ q.2 := ht_nonneg q hq
        have hsqrt_nn : 0 ≤ Real.sqrt q.2 := Real.sqrt_nonneg q.2
        have hsq_eq : (Real.sqrt q.2) ^ 2 = q.2 := Real.sq_sqrt hq0
        constructor
        · intro hlt
          have habs : Real.sqrt q.2 < |h q.1.1 - q.1.2| := by
            nlinarith [sq_abs (h q.1.1 - q.1.2), abs_nonneg (h q.1.1 - q.1.2)]
          rcases lt_abs.mp habs with h1 | h2
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        · rintro (h1 | h2)
          · nlinarith
          · nlinarith
      constructor
      · rintro ⟨hp_or, hpW'⟩
        obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp hpW'
        have hlt : q.2 < (h q.1.1 - q.1.2) ^ 2 := (hiff_sq q hqW).mpr hp_or
        have hcq : c q = true := (hc q).mpr hlt
        have hqV : q ∈ V := hce ▸ (⟨hcq, Finset.mem_coe.mpr hqW⟩ : q ∈ c ⁻¹' {true} ∩ (W : Set _))
        exact hqV.2
      · intro hpU
        have hpW' : p ∈ W' := Finset.mem_coe.mp (hUW' hpU)
        obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp hpW'
        have hqV : q ∈ V := ⟨Finset.mem_coe.mpr hqW, hpU⟩
        have hcq : c q = true := (hce.symm ▸ hqV).1
        exact ⟨(hiff_sq q hqW).mp ((hc q).mp hcq), Finset.mem_image_of_mem φ hqW⟩
    rw [← hcard]
    have hres := card_le_of_setShatters_pairwiseOr hF_evc hD_sub hshatD
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hres
  have hfin : HasFinitePseudoDim (sqLossClass ℋ) := by
    rw [HasFinitePseudoDim, hasFiniteVCDim_iff]
    refine ⟨Nat.ceil (4 * (2 * (dH : ℝ) + 1) * Real.logb 2 6), fun W hW ↦ ?_⟩
    exact Nat.le_ceil _ |> fun hceil ↦ Nat.cast_le.mp ((hbound W hW).trans hceil)
  refine ⟨hfin, ?_⟩
  by_cases hne : {n : ℕ | ∃ W : Finset ((α × ℝ) × ℝ), W.card = n ∧
      SetShatters (thresholdConceptClass (sqLossClass ℋ)) ↑W}.Nonempty
  · have hmem : pseudoDim (sqLossClass ℋ) ∈
        {n : ℕ | ∃ W : Finset ((α × ℝ) × ℝ), W.card = n ∧
          SetShatters (thresholdConceptClass (sqLossClass ℋ)) ↑W} :=
      Nat.sSup_mem hne hfin
    obtain ⟨W, hWc, hW⟩ := hmem
    rw [← hWc]
    exact hbound W hW
  · have hzero : pseudoDim (sqLossClass ℋ) = 0 := by
      have he0 : epseudoDim (sqLossClass ℋ) ≤ (0 : ℕ) := by
        rw [epseudoDim_eq_evcDim, evcDim_le_iff]
        intro W hW
        exact (hne ⟨W.card, W, rfl, hW⟩).elim
      exact Nat.eq_zero_of_le_zero (pseudoDim_le_of_epseudoDim_le he0)
    rw [hzero, Nat.cast_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
    rw [Real.logb]
    positivity

end Papers.arxiv_2604_25631
