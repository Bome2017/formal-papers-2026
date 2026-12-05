module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Lukomskii, "Construction of step
   scaling functions in the Vilenkin group", arXiv:2608.16516, https://arxiv.org/abs/2608.16516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16516.HaarMeasure
public import Papers.arxiv_2608_16516.MaskTree

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step Refinable Functions and Mask Synthesis on Vilenkin Groups

This module formalizes Definition 2.1 and the mask/product construction of Section 3 of Lukomskii
(`arXiv:2608.16516`):

1. **Fourier transform, inversion, Plancherel, and step spaces $\mathfrak{D}_{G_M}(G_{-N})$ and
   $\mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$** (Definition 2.1, lines 174--192 and 265--271):
   `vilenkinFourier`, `vilenkinInvFourier`, `InStepSpace`, `InDualStepSpace`,
   `vilenkinInvFourier_mem_inStepSpace`, `vilenkinFourier_vilenkinInvFourier`, and
   `plancherel_inDualStepSpace`.
2. **Half-line sets $H_0^{(s)}$, $H_0$ and trigonometric mask $m_0(\chi)$** (lines 211--222 and
   `\eqref{eq2.2}`, lines 292--302): `halfLineElement`, `halfLineBlockSet`, `halfLineSet`,
   `vilenkinMask`, constancy on cosets of $G_{-N}^\bot$, periodicity under $r_1^{\alpha_1}\cdots
   r_s^{\alpha_s}$, and discrete Fourier synthesis `exists_vilenkinMask_eq_coset_values`.
3. **Tree product formula and sufficiency of Conditions A1) and A2)** (`\eqref{eq2.1}`,
   `\eqref{eq2.3}`--`\eqref{eq2.4}`, lines 307--405): `TreeConditionA1`, `TreeConditionA2`, and
   `exists_step_refinable_of_tree_conditions`.

## Main declarations

- `Papers.arxiv_2608_16516.vilenkinFourier`, `Papers.arxiv_2608_16516.vilenkinInvFourier`:
  Fourier and inverse Fourier transforms on $G$ and $X$.
- `Papers.arxiv_2608_16516.InStepSpace`, `Papers.arxiv_2608_16516.InDualStepSpace`:
  step function classes $\mathfrak{D}_{G_M}(G_{-N})$ and $\mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$.
- `Papers.arxiv_2608_16516.vilenkinMask`, `Papers.arxiv_2608_16516.vilenkinMask_const_on_coset`,
  `Papers.arxiv_2608_16516.vilenkinMask_periodic`,
  `Papers.arxiv_2608_16516.exists_vilenkinMask_eq_coset_values`: trigonometric mask and its
  three fundamental properties.
- `Papers.arxiv_2608_16516.TreeConditionA1`, `Papers.arxiv_2608_16516.TreeConditionA2`,
  `Papers.arxiv_2608_16516.exists_step_refinable_of_tree_conditions`: tree conditions A1)--A2)
  and construction of the step refinable function $\varphi$.

## Source correspondence

Corresponds to `VilenkStepRefFunc.tex` (lines 174--192, 211--222,
Definition 2.1 lines 265--271, and Section 3 lines 279--405).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2608_16516

noncomputable section

/-! ### Fourier Transform, Inversion, and Step Spaces (Definition 2.1) -/

/-- Fourier transform $\widehat{f}(\chi) = \int_G f(x)\overline{(\chi, x)}\, d\mu(x)$. -/
def vilenkinFourier (p : ℕ) [NeZero p] (f : VilenkinGroup p → ℂ) (χ : VilenkinDual p) : ℂ :=
  ∫ x, f x * star (charPair p χ x) ∂vilenkinHaarMeasure p

/-- Inverse Fourier transform $\check{F}(x) = \int_X F(\chi)(\chi, x)\, d\nu(\chi)$. -/
def vilenkinInvFourier (p : ℕ) [NeZero p] (F : VilenkinDual p → ℂ) (x : VilenkinGroup p) : ℂ :=
  ∫ χ, F χ * charPair p χ x ∂vilenkinDualHaarMeasure p

/-- **Definition 2.1 (1)** (`VilenkStepRefFunc.tex`, lines 266--269): the step space
$\mathfrak{D}_{G_M}(G_{-N})$ of functions supported in $G_{-N}$ and constant on cosets
$G_M + g$. -/
def InStepSpace (p M N : ℕ) (f : VilenkinGroup p → ℂ) : Prop :=
  (∀ x : VilenkinGroup p, x ∉ filtrationSubgroup p (-(N : ℤ)) → f x = 0) ∧
    (∀ g : VilenkinGroup p, ∀ y ∈ filtrationSubgroup p (M : ℤ), f (y + g) = f g)

/-- **Definition 2.1 (2)** (`VilenkStepRefFunc.tex`, lines 269--270): the dual step space
$\mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$ of functions supported in $G_M^\bot$ and constant on
cosets $G_{-N}^\bot \cdot \chi$. -/
def InDualStepSpace (p M N : ℕ) (F : VilenkinDual p → ℂ) : Prop :=
  (∀ χ : VilenkinDual p, χ ∉ dualAnnihilatorSubgroup p (M : ℤ) → F χ = 0) ∧
    (∀ χ : VilenkinDual p, ∀ ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ)), F (ψ * χ) = F χ)

/-- Rademacher block product $\prod_{j=0}^{M+N-1} r_{-N+j}^{a_j}$ indexing the cosets of
$G_{-N}^\bot$ in $G_M^\bot$. -/
def dualStepCosetRep (p M N : ℕ) [NeZero p] (a : Fin (M + N) → Fin p) : VilenkinDual p :=
  rademacherBlockProd p (-(N : ℤ)) (M + N) (fun j ↦ (a j).1)

theorem dualStepCosetRep_def (p M N : ℕ) [NeZero p] (a : Fin (M + N) → Fin p) :
    dualStepCosetRep p M N a = rademacherBlockProd p (-(N : ℤ)) (M + N) (fun j ↦ (a j).1) :=
  rfl

/-- The coset $G_{-N}^\bot \cdot \chi_a$ for
$a : \mathrm{Fin}(M+N) \to \mathrm{Fin}\, p$. -/
def dualStepCoset (p M N : ℕ) [NeZero p] (a : Fin (M + N) → Fin p) : Set (VilenkinDual p) :=
  (fun ψ ↦ ψ * dualStepCosetRep p M N a) ''
    (dualAnnihilatorSubgroup p (-(N : ℤ)) : Set (VilenkinDual p))

private lemma dualStepCosetRep_mem (p M N : ℕ) [NeZero p] (a : Fin (M + N) → Fin p) :
    dualStepCosetRep p M N a ∈ dualAnnihilatorSubgroup p (M : ℤ) := by
  have hm : (-(N : ℤ)) + ((M + N : ℕ) : ℤ) = (M : ℤ) := by
    push_cast
    ring
  rw [← hm]
  exact rademacherBlockProd_mem_dualAnnihilatorSubgroup p (-(N : ℤ)) (M + N) _

private lemma dualStepCoset_subset (p M N : ℕ) [NeZero p] (a : Fin (M + N) → Fin p) :
    dualStepCoset p M N a ⊆ (dualAnnihilatorSubgroup p (M : ℤ) : Set (VilenkinDual p)) := by
  rintro _ ⟨ψ, hψ, rfl⟩
  have hle : (-(N : ℤ)) ≤ (M : ℤ) := by omega
  exact (dualAnnihilatorSubgroup p (M : ℤ)).mul_mem
    (dualAnnihilatorSubgroup_mono p hle hψ) (dualStepCosetRep_mem p M N a)

private lemma dualStepCoset_eq_preimage (p M N : ℕ) [NeZero p] (a : Fin (M + N) → Fin p) :
    dualStepCoset p M N a =
      (fun χ ↦ (dualStepCosetRep p M N a)⁻¹ * χ) ⁻¹'
        (dualAnnihilatorSubgroup p (-(N : ℤ)) : Set (VilenkinDual p)) := by
  ext χ
  simp only [dualStepCoset, Set.mem_image, Set.mem_preimage]
  refine ⟨?_, fun hχ ↦ ⟨(dualStepCosetRep p M N a)⁻¹ * χ, hχ,
    by rw [mul_comm, mul_inv_cancel_left]⟩⟩
  rintro ⟨ψ, hψ, rfl⟩
  rw [mul_comm, mul_inv_cancel_right]
  exact hψ

private lemma measurableSet_dualStepCoset (p M N : ℕ) [NeZero p] (a : Fin (M + N) → Fin p) :
    MeasurableSet (dualStepCoset p M N a) := by
  rw [dualStepCoset_eq_preimage]
  exact measurable_const_mul _ (measurableSet_dualAnnihilatorSubgroup p (-(N : ℤ)))

private lemma dualAnnihilatorSubgroup_eq_biUnion_dualStepCoset {p : ℕ} [NeZero p] (hp : 1 < p)
    (M N : ℕ) :
    (dualAnnihilatorSubgroup p (M : ℤ) : Set (VilenkinDual p)) =
      ⋃ a ∈ (Finset.univ : Finset (Fin (M + N) → Fin p)), dualStepCoset p M N a := by
  ext χ
  simp only [SetLike.mem_coe, Finset.mem_univ, Set.mem_iUnion, dualStepCoset, Set.mem_image,
    exists_prop, true_and]
  refine ⟨fun hχ ↦ ?_, ?_⟩
  · have hχ' : χ ∈ dualAnnihilatorSubgroup p ((-(N : ℤ)) + ((M + N : ℕ) : ℤ)) := by
      convert hχ using 2
      push_cast
      ring
    obtain ⟨⟨ψ, d⟩, ⟨hψ, hd, hEq⟩, _⟩ :=
      existsUnique_dualAnnihilatorSubgroup_add_decomp hp (-(N : ℤ)) (M + N) hχ'
    exact ⟨fun j ↦ ⟨d j, hd j⟩, ψ, hψ, hEq.symm⟩
  · rintro ⟨a, ψ, hψ, rfl⟩
    exact dualStepCoset_subset p M N a ⟨ψ, hψ, rfl⟩

private lemma pairwiseDisjoint_dualStepCoset {p : ℕ} [NeZero p] (hp : 1 < p) (M N : ℕ) :
    ((Finset.univ : Finset (Fin (M + N) → Fin p)) : Set (Fin (M + N) → Fin p)).PairwiseDisjoint
      (dualStepCoset p M N) := by
  intro a _ b _ hab
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro _ ⟨ψ₁, hψ₁, rfl⟩ ⟨ψ₂, hψ₂, hEq⟩
  apply hab
  ext i
  have hval := congr_arg
    (fun χ : VilenkinDual p ↦ charPair p χ (basicElem p (-(N : ℤ) + (i.1 : ℤ)))) hEq
  have hg_mem : basicElem p (-(N : ℤ) + (i.1 : ℤ)) ∈ filtrationSubgroup p (-(N : ℤ)) :=
    filtrationSubgroup_anti p (by omega) (basicElem_mem_filtrationSubgroup p _)
  simp only [charPair_mul_left, hψ₁ _ hg_mem, hψ₂ _ hg_mem, one_mul, dualStepCosetRep_def,
    charPair_rademacherBlockProd_basicElem p hp] at hval
  exact congr_arg Fin.val (omegaCircle_pow_injective_fin hp hval.symm)

/-- Explicit formula for the inverse Fourier transform of
$F \in \mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$:
$$\check{F}(x) = \sum_{a : \mathrm{Fin}(M+N) \to \mathrm{Fin}\, p}
  F(\chi_a) p^{-N} (\chi_a, x) \mathbf{1}_{G_{-N}}(x).$$ -/
theorem vilenkinInvFourier_eq_sum_of_inDualStepSpace {p M N : ℕ} [NeZero p] (hp : 1 < p)
    {F : VilenkinDual p → ℂ} (hF : InDualStepSpace p M N F) (x : VilenkinGroup p) :
    vilenkinInvFourier p F x =
      (∑ a : Fin (M + N) → Fin p,
        F (dualStepCosetRep p M N a) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) *
          charPair p (dualStepCosetRep p M N a) x) *
        (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)).indicator
          (1 : VilenkinGroup p → ℂ) x := by
  have hsupp : (fun χ ↦ F χ * charPair p χ x) =
      (dualAnnihilatorSubgroup p (M : ℤ) : Set (VilenkinDual p)).indicator
        (fun χ ↦ F χ * charPair p χ x) := by
    ext χ
    by_cases hχ : χ ∈ (dualAnnihilatorSubgroup p (M : ℤ) : Set (VilenkinDual p))
    · rw [Set.indicator_of_mem hχ]
    · rw [Set.indicator_of_notMem hχ, hF.1 χ hχ, zero_mul]
  rw [vilenkinInvFourier, hsupp,
    integral_indicator (measurableSet_dualAnnihilatorSubgroup p (M : ℤ)),
    dualAnnihilatorSubgroup_eq_biUnion_dualStepCoset hp M N]
  have hint : ∀ a ∈ (Finset.univ : Finset (Fin (M + N) → Fin p)),
      IntegrableOn (fun χ ↦ F χ * charPair p χ x) (dualStepCoset p M N a)
        (vilenkinDualHaarMeasure p) := by
    intro a _
    refine (((continuous_const (y := F (dualStepCosetRep p M N a))).mul
      (continuous_charPair_left p x)).continuousOn.integrableOn_compact
      (μ := vilenkinDualHaarMeasure p)
      (isCompact_dualAnnihilatorSubgroup p (M : ℤ))).mono_set
      (dualStepCoset_subset p M N a) |>.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_dualStepCoset p M N a)] with χ hχ
    rcases hχ with ⟨ψ, hψ, rfl⟩
    simp [hF.2 _ ψ hψ]
  rw [integral_biUnion_finset Finset.univ
    (fun a _ ↦ measurableSet_dualStepCoset p M N a) (pairwiseDisjoint_dualStepCoset hp M N) hint]
  have hterm : ∀ a : Fin (M + N) → Fin p,
      (∫ χ in dualStepCoset p M N a, F χ * charPair p χ x ∂vilenkinDualHaarMeasure p) =
        F (dualStepCosetRep p M N a) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) *
          charPair p (dualStepCosetRep p M N a) x *
          (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)).indicator
            (1 : VilenkinGroup p → ℂ) x := by
    intro a
    have hcongr : Set.EqOn (fun χ ↦ F χ * charPair p χ x)
        (fun χ ↦ F (dualStepCosetRep p M N a) * charPair p χ x) (dualStepCoset p M N a) := by
      rintro _ ⟨ψ, hψ, rfl⟩
      simp [hF.2 _ ψ hψ]
    rw [setIntegral_congr_fun (measurableSet_dualStepCoset p M N a) hcongr,
      MeasureTheory.integral_const_mul, dualStepCoset,
      lemma2_3 p hp (-(N : ℤ)) (dualStepCosetRep p M N a) x]
    ring
  simp_rw [hterm, ← Finset.sum_mul]

/-- If $F \in \mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$, then its inverse Fourier transform
$\check{F}$ lies in $\mathfrak{D}_{G_M}(G_{-N})$. -/
theorem vilenkinInvFourier_mem_inStepSpace {p M N : ℕ} [NeZero p] (hp : 1 < p)
    {F : VilenkinDual p → ℂ} (hF : InDualStepSpace p M N F) :
    InStepSpace p M N (vilenkinInvFourier p F) := by
  refine ⟨fun x hx ↦ ?_, fun g y hy ↦ ?_⟩
  · rw [vilenkinInvFourier_eq_sum_of_inDualStepSpace hp hF x, Set.indicator_of_notMem hx, mul_zero]
  · rw [vilenkinInvFourier_eq_sum_of_inDualStepSpace hp hF (y + g),
      vilenkinInvFourier_eq_sum_of_inDualStepSpace hp hF g]
    have hle : (-(N : ℤ)) ≤ (M : ℤ) := by omega
    have hyN : y ∈ filtrationSubgroup p (-(N : ℤ)) := filtrationSubgroup_anti p hle hy
    have hind : (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)).indicator
        (1 : VilenkinGroup p → ℂ) (y + g) =
        (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)).indicator
          (1 : VilenkinGroup p → ℂ) g := by
      by_cases hg : g ∈ (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p))
      · rw [Set.indicator_of_mem ((filtrationSubgroup p (-(N : ℤ))).add_mem hyN hg),
          Set.indicator_of_mem hg]
        simp only [Pi.one_apply]
      · have hyg : y + g ∉ (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)) := by
          intro hm
          have : -y + (y + g) ∈ filtrationSubgroup p (-(N : ℤ)) :=
            (filtrationSubgroup p (-(N : ℤ))).add_mem
              ((filtrationSubgroup p (-(N : ℤ))).neg_mem hyN) hm
          rw [neg_add_cancel_left] at this
          exact hg this
        rw [Set.indicator_of_notMem hyg, Set.indicator_of_notMem hg]
    rw [hind]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha_y : charPair p (dualStepCosetRep p M N a) y = 1 :=
      dualStepCosetRep_mem p M N a y hy
    rw [charPair_add_right, ha_y, one_mul]

/-- **Fourier Inversion on $\mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$** (`VilenkStepRefFunc.tex`,
lines 180--186): for every $F \in \mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$,
$\widehat{(\check{F})} = F$. -/
theorem vilenkinFourier_vilenkinInvFourier {p M N : ℕ} [NeZero p] (hp : 1 < p)
    {F : VilenkinDual p → ℂ} (hF : InDualStepSpace p M N F) (ξ : VilenkinDual p) :
    vilenkinFourier p (vilenkinInvFourier p F) ξ = F ξ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  rw [vilenkinFourier]
  have hfun : (fun x ↦ vilenkinInvFourier p F x * star (charPair p ξ x)) =
      (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)).indicator
        (fun x ↦ ∑ a : Fin (M + N) → Fin p,
          F (dualStepCosetRep p M N a) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) *
            charPair p (dualStepCosetRep p M N a * ξ⁻¹) x) := by
    ext x
    rw [vilenkinInvFourier_eq_sum_of_inDualStepSpace hp hF x]
    by_cases hx : x ∈ (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [charPair_mul_left, charPair_inv_left, mul_assoc]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, zero_mul]
  rw [hfun, integral_indicator (measurableSet_filtrationSubgroup p (-(N : ℤ)))]
  have hint_a : ∀ a ∈ (Finset.univ : Finset (Fin (M + N) → Fin p)),
      IntegrableOn (fun x ↦ F (dualStepCosetRep p M N a) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) *
        charPair p (dualStepCosetRep p M N a * ξ⁻¹) x)
        (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)) (vilenkinHaarMeasure p) := by
    intro a _
    exact (continuous_const.mul (continuous_charPair_right p _)).continuousOn.integrableOn_compact
      (μ := vilenkinHaarMeasure p) (isCompact_filtrationSubgroup p (-(N : ℤ)))
  rw [integral_finsetSum Finset.univ hint_a]
  have hterm : ∀ a : Fin (M + N) → Fin p,
      (∫ x in (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)),
        F (dualStepCosetRep p M N a) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) *
          charPair p (dualStepCosetRep p M N a * ξ⁻¹) x ∂vilenkinHaarMeasure p) =
        (dualStepCoset p M N a).indicator (fun _ ↦ F (dualStepCosetRep p M N a)) ξ := by
    intro a
    rw [MeasureTheory.integral_const_mul, lemma2_2_group p hp (-(N : ℤ)), neg_neg]
    have hmem_iff : dualStepCosetRep p M N a * ξ⁻¹ ∈
        (dualAnnihilatorSubgroup p (-(N : ℤ)) : Set (VilenkinDual p)) ↔
        ξ ∈ dualStepCoset p M N a := by
      rw [dualStepCoset_eq_preimage, Set.mem_preimage, SetLike.mem_coe]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hinv := (dualAnnihilatorSubgroup p (-(N : ℤ))).inv_mem h
        rwa [mul_inv_rev, inv_inv, mul_comm] at hinv
      · have hinv := (dualAnnihilatorSubgroup p (-(N : ℤ))).inv_mem h
        rwa [mul_inv_rev, inv_inv, mul_comm] at hinv
    by_cases hξa : ξ ∈ dualStepCoset p M N a
    · have hm : dualStepCosetRep p M N a * ξ⁻¹ ∈
          (dualAnnihilatorSubgroup p (-(N : ℤ)) : Set (VilenkinDual p)) := hmem_iff.mpr hξa
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hξa, Pi.one_apply, mul_one]
      have hcancel : ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * ((p : ℝ) ^ (N : ℤ) : ℂ) = 1 := by
        rw [← zpow_add₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)), neg_add_cancel, zpow_zero]
      calc
        F (dualStepCosetRep p M N a) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * ((p : ℝ) ^ (N : ℤ) : ℂ) =
            F (dualStepCosetRep p M N a) *
              (((p : ℝ) ^ (-(N : ℤ)) : ℂ) * ((p : ℝ) ^ (N : ℤ) : ℂ)) := by ring
        _ = F (dualStepCosetRep p M N a) := by rw [hcancel, mul_one]
    · have hm : dualStepCosetRep p M N a * ξ⁻¹ ∉
          (dualAnnihilatorSubgroup p (-(N : ℤ)) : Set (VilenkinDual p)) :=
        mt hmem_iff.mp hξa
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hξa, mul_zero, mul_zero]
  simp_rw [hterm]
  by_cases hξM : ξ ∈ (dualAnnihilatorSubgroup p (M : ℤ) : Set (VilenkinDual p))
  · rw [dualAnnihilatorSubgroup_eq_biUnion_dualStepCoset hp M N, Set.mem_iUnion] at hξM
    obtain ⟨a₀, ha₀⟩ := hξM
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and] at ha₀
    rw [Finset.sum_eq_single a₀]
    · rw [Set.indicator_of_mem ha₀]
      rcases ha₀ with ⟨ψ, hψ, rfl⟩
      exact (hF.2 _ ψ hψ).symm
    · intro b _ hba
      have hdisj := pairwiseDisjoint_dualStepCoset hp M N
        (Finset.mem_univ a₀) (Finset.mem_univ b) hba.symm
      rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj ha₀)]
    · intro ha₀_not
      exact absurd (Finset.mem_univ a₀) ha₀_not
  · rw [hF.1 ξ hξM]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    exact Set.indicator_of_notMem (fun h ↦ hξM (dualStepCoset_subset p M N a h)) _

/-- **Plancherel Formula on $\mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$** (`VilenkStepRefFunc.tex`,
lines 188--192): for $F_1, F_2 \in \mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$,
$$\int_G \check{F}_1(x) \overline{\check{F}_2(x)}\, d\mu(x) =
  \int_X F_1(\chi) \overline{F_2(\chi)}\, d\nu(\chi).$$ -/
theorem plancherel_inDualStepSpace {p M N : ℕ} [NeZero p] (hp : 1 < p)
    {F₁ F₂ : VilenkinDual p → ℂ} (hF₁ : InDualStepSpace p M N F₁)
    (hF₂ : InDualStepSpace p M N F₂) :
    ∫ x, vilenkinInvFourier p F₁ x * star (vilenkinInvFourier p F₂ x) ∂vilenkinHaarMeasure p =
      ∫ χ, F₁ χ * star (F₂ χ) ∂vilenkinDualHaarMeasure p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hLHS :
      (∫ x, vilenkinInvFourier p F₁ x * star (vilenkinInvFourier p F₂ x) ∂vilenkinHaarMeasure p) =
        ∑ a : Fin (M + N) → Fin p,
          ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * F₁ (dualStepCosetRep p M N a) *
            star (F₂ (dualStepCosetRep p M N a)) := by
    have hfun : (fun x ↦ vilenkinInvFourier p F₁ x * star (vilenkinInvFourier p F₂ x)) =
        (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)).indicator
          (fun x ↦ ∑ a : Fin (M + N) → Fin p, ∑ b : Fin (M + N) → Fin p,
            F₁ (dualStepCosetRep p M N a) * star (F₂ (dualStepCosetRep p M N b)) *
              ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) *
              charPair p (dualStepCosetRep p M N a * (dualStepCosetRep p M N b)⁻¹) x) := by
      ext x
      rw [vilenkinInvFourier_eq_sum_of_inDualStepSpace hp hF₁ x,
        vilenkinInvFourier_eq_sum_of_inDualStepSpace hp hF₂ x]
      by_cases hx : x ∈ (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p))
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one, mul_one,
          star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [star_mul', Complex.star_def, ← Complex.ofReal_zpow, Complex.conj_ofReal]
        rw [charPair_mul_left, charPair_inv_left, Complex.star_def]
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, zero_mul]
    rw [hfun, integral_indicator (measurableSet_filtrationSubgroup p (-(N : ℤ)))]
    have hint : ∀ a ∈ (Finset.univ : Finset (Fin (M + N) → Fin p)),
        IntegrableOn (fun x ↦ ∑ b : Fin (M + N) → Fin p,
          F₁ (dualStepCosetRep p M N a) * star (F₂ (dualStepCosetRep p M N b)) *
            ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) *
            charPair p (dualStepCosetRep p M N a * (dualStepCosetRep p M N b)⁻¹) x)
          (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)) (vilenkinHaarMeasure p) := by
      intro a _
      refine integrable_finsetSum Finset.univ fun b _ ↦ ?_
      exact (continuous_const.mul (continuous_charPair_right p _)).continuousOn.integrableOn_compact
        (μ := vilenkinHaarMeasure p) (isCompact_filtrationSubgroup p (-(N : ℤ)))
    rw [integral_finsetSum Finset.univ hint]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hint_b : ∀ b ∈ (Finset.univ : Finset (Fin (M + N) → Fin p)),
        IntegrableOn (fun x ↦
          F₁ (dualStepCosetRep p M N a) * star (F₂ (dualStepCosetRep p M N b)) *
            ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) *
            charPair p (dualStepCosetRep p M N a * (dualStepCosetRep p M N b)⁻¹) x)
          (filtrationSubgroup p (-(N : ℤ)) : Set (VilenkinGroup p)) (vilenkinHaarMeasure p) := by
      intro b _
      exact (continuous_const.mul (continuous_charPair_right p _)).continuousOn.integrableOn_compact
        (μ := vilenkinHaarMeasure p) (isCompact_filtrationSubgroup p (-(N : ℤ)))
    rw [integral_finsetSum Finset.univ hint_b, Finset.sum_eq_single a]
    · rw [mul_inv_cancel, MeasureTheory.integral_const_mul, lemma2_2_group p hp (-(N : ℤ)),
        neg_neg, Set.indicator_of_mem (one_mem _), Pi.one_apply, mul_one]
      have hcancel : ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * ((p : ℝ) ^ (N : ℤ) : ℂ) = 1 := by
        rw [← zpow_add₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)), neg_add_cancel, zpow_zero]
      calc
        F₁ (dualStepCosetRep p M N a) * star (F₂ (dualStepCosetRep p M N a)) *
            ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * ((p : ℝ) ^ (-(N : ℤ)) : ℂ) *
            ((p : ℝ) ^ (N : ℤ) : ℂ) =
          ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * F₁ (dualStepCosetRep p M N a) *
            star (F₂ (dualStepCosetRep p M N a)) *
            (((p : ℝ) ^ (-(N : ℤ)) : ℂ) * ((p : ℝ) ^ (N : ℤ) : ℂ)) := by ring
        _ = ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * F₁ (dualStepCosetRep p M N a) *
            star (F₂ (dualStepCosetRep p M N a)) := by rw [hcancel, mul_one]
    · intro b _ hba
      rw [MeasureTheory.integral_const_mul, lemma2_2_group p hp (-(N : ℤ)), neg_neg]
      have hnotMem : dualStepCosetRep p M N a * (dualStepCosetRep p M N b)⁻¹ ∉
          (dualAnnihilatorSubgroup p (-(N : ℤ)) : Set (VilenkinDual p)) := by
        intro hm
        have hcos : dualStepCosetRep p M N a ∈ dualStepCoset p M N b := by
          rw [dualStepCoset_eq_preimage, Set.mem_preimage, SetLike.mem_coe]
          rwa [mul_comm] at hm
        have ha_self : dualStepCosetRep p M N a ∈ dualStepCoset p M N a := ⟨1, one_mem _, one_mul _⟩
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_dualStepCoset hp M N (Finset.mem_univ a) (Finset.mem_univ b) hba.symm)
          ha_self hcos
      rw [Set.indicator_of_notMem hnotMem, mul_zero, mul_zero]
    · intro ha_not
      exact absurd (Finset.mem_univ a) ha_not
  have hRHS :
      (∫ χ, F₁ χ * star (F₂ χ) ∂vilenkinDualHaarMeasure p) =
        ∑ a : Fin (M + N) → Fin p,
          ((p : ℝ) ^ (-(N : ℤ)) : ℂ) * F₁ (dualStepCosetRep p M N a) *
            star (F₂ (dualStepCosetRep p M N a)) := by
    have hsupp : (fun χ ↦ F₁ χ * star (F₂ χ)) =
        (dualAnnihilatorSubgroup p (M : ℤ) : Set (VilenkinDual p)).indicator
          (fun χ ↦ F₁ χ * star (F₂ χ)) := by
      ext χ
      by_cases hχ : χ ∈ (dualAnnihilatorSubgroup p (M : ℤ) : Set (VilenkinDual p))
      · rw [Set.indicator_of_mem hχ]
      · rw [Set.indicator_of_notMem hχ, hF₁.1 χ hχ, zero_mul]
    rw [hsupp, integral_indicator (measurableSet_dualAnnihilatorSubgroup p (M : ℤ)),
      dualAnnihilatorSubgroup_eq_biUnion_dualStepCoset hp M N]
    have hcoset_meas : ∀ a : Fin (M + N) → Fin p,
        vilenkinDualHaarMeasure p (dualStepCoset p M N a) =
          ENNReal.ofReal ((p : ℝ) ^ (-(N : ℤ))) := by
      intro a
      have himg : dualStepCoset p M N a =
          (fun ψ ↦ dualStepCosetRep p M N a * ψ) ''
            (dualAnnihilatorSubgroup p (-(N : ℤ)) : Set (VilenkinDual p)) := by
        simp only [dualStepCoset, mul_comm _ (dualStepCosetRep p M N a)]
      rw [himg, vilenkinDualHaarMeasure_coset_dualAnnihilatorSubgroup,
        vilenkinDualHaarMeasure_dualAnnihilatorSubgroup p hp]
    have hint : ∀ a ∈ (Finset.univ : Finset (Fin (M + N) → Fin p)),
        IntegrableOn (fun χ ↦ F₁ χ * star (F₂ χ)) (dualStepCoset p M N a)
          (vilenkinDualHaarMeasure p) := by
      intro a _
      have hfin : vilenkinDualHaarMeasure p (dualStepCoset p M N a) ≠ ⊤ := by
        rw [hcoset_meas]
        exact ENNReal.ofReal_ne_top
      refine (integrableOn_const (C := F₁ (dualStepCosetRep p M N a) *
        star (F₂ (dualStepCosetRep p M N a))) (hs := hfin)
        (hC := ENNReal.coe_ne_top)).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_dualStepCoset p M N a)] with χ hχ
      rcases hχ with ⟨ψ, hψ, rfl⟩
      simp [hF₁.2 _ ψ hψ, hF₂.2 _ ψ hψ]
    rw [integral_biUnion_finset Finset.univ
      (fun a _ ↦ measurableSet_dualStepCoset p M N a) (pairwiseDisjoint_dualStepCoset hp M N) hint]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcongr : Set.EqOn (fun χ ↦ F₁ χ * star (F₂ χ))
        (fun _ ↦ F₁ (dualStepCosetRep p M N a) * star (F₂ (dualStepCosetRep p M N a)))
        (dualStepCoset p M N a) := by
      rintro _ ⟨ψ, hψ, rfl⟩
      simp [hF₁.2 _ ψ hψ, hF₂.2 _ ψ hψ]
    rw [setIntegral_congr_fun (measurableSet_dualStepCoset p M N a) hcongr,
      setIntegral_const, Complex.real_smul, Measure.real, hcoset_meas,
      ENNReal.toReal_ofReal (zpow_nonneg (Nat.cast_nonneg p) (-(N : ℤ)))]
    push_cast
    ring
  rw [hLHS, hRHS]

/-! ### Half-Line Sets $H_0^{(s)}$, $H_0$ and Mask $m_0(\chi)$ (`\eqref{eq2.2}`) -/

/-- Element $h = \sum_{j=0}^{s-1} a_j g_{-j-1} \in H_0^{(s)}$
(`VilenkStepRefFunc.tex`, line 217). -/
def halfLineElement (p : ℕ) (s : ℕ) (a : Fin s → ℕ) : VilenkinGroup p :=
  ∑ j : Fin s, a j • basicElem p (-(j.1 : ℤ) - 1)

/-- Finite block $H_0^{(s)}$ (`VilenkStepRefFunc.tex`, lines 217--219). -/
def halfLineBlockSet (p : ℕ) (s : ℕ) : Set (VilenkinGroup p) :=
  Set.range (fun a : Fin s → Fin p ↦ halfLineElement p s (fun j ↦ (a j).1))

/-- Half-line analog $H_0 = \bigcup_{s \in \mathbb{N}} H_0^{(s)}$ (`VilenkStepRefFunc.tex`,
lines 213--215). -/
def halfLineSet (p : ℕ) : Set (VilenkinGroup p) :=
  ⋃ s : ℕ, halfLineBlockSet p s

private lemma dilate_symm_halfLineElement (p : ℕ) (s : ℕ) (a : Fin s → ℕ) :
    (dilate p).symm (halfLineElement p s a) =
      ∑ j : Fin s, a j • basicElem p (-(j.1 : ℤ)) := by
  simp only [halfLineElement, map_sum, map_nsmul, dilate_symm_basicElem]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  ring

private lemma dilate_symm_halfLineElement_mem_filtrationSubgroup (p N : ℕ)
    (a : Fin (N + 1) → ℕ) :
    (dilate p).symm (halfLineElement p (N + 1) a) ∈ filtrationSubgroup p (-(N : ℤ)) := by
  rw [dilate_symm_halfLineElement]
  refine (filtrationSubgroup p (-(N : ℤ))).sum_mem fun j _ ↦
    (filtrationSubgroup p (-(N : ℤ))).nsmul_mem ?_ _
  have hj : (j.1 : ℤ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)
  refine filtrationSubgroup_anti p (m := -(N : ℤ)) (n := -(j.1 : ℤ)) (by omega)
    (basicElem_mem_filtrationSubgroup p _)

/-- Trigonometric mask
$m_0(\chi) = \sum_{h \in H_0^{(N+1)}} \beta_h \overline{(\chi, \mathcal{A}^{-1}h)}$
(`\eqref{eq2.2}`, lines 292--295). -/
def vilenkinMask (p N : ℕ) (β : (Fin (N + 1) → Fin p) → ℂ)
    (χ : VilenkinDual p) : ℂ :=
  ∑ a : Fin (N + 1) → Fin p,
    β a * star (charPair p χ
      ((dilate p).symm (halfLineElement p (N + 1) (fun j ↦ (a j).1))))

/-- **Mask Property 1** (`VilenkStepRefFunc.tex`, line 297): $m_0$ is constant on cosets
$G_{-N}^\bot \cdot \chi$. -/
theorem vilenkinMask_const_on_coset (p N : ℕ) (β : (Fin (N + 1) → Fin p) → ℂ)
    (χ : VilenkinDual p) {ψ : VilenkinDual p} (hψ : ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ))) :
    vilenkinMask p N β (ψ * χ) = vilenkinMask p N β χ := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [charPair_mul_left,
    hψ _ (dilate_symm_halfLineElement_mem_filtrationSubgroup p N _), one_mul]

private lemma charPair_prod_left {ι : Type*} (p : ℕ) (s : Finset ι)
    (f : ι → VilenkinDual p) (x : VilenkinGroup p) :
    charPair p (∏ j ∈ s, f j) x = ∏ j ∈ s, charPair p (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, charPair_mul_left, ih]

private lemma charPair_sum_right {ι : Type*} (p : ℕ) (χ : VilenkinDual p) (s : Finset ι)
    (f : ι → VilenkinGroup p) :
    charPair p χ (∑ j ∈ s, f j) = ∏ j ∈ s, charPair p χ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, charPair_add_right, ih]

/-- **Mask Property 2** (`VilenkStepRefFunc.tex`, lines 298--300): $m_0$ is periodic with any
period $r_1^{\alpha_1} r_2^{\alpha_2} \cdots r_s^{\alpha_s}$. -/
theorem vilenkinMask_periodic (p N : ℕ) [NeZero p] (β : (Fin (N + 1) → Fin p) → ℂ)
    (χ : VilenkinDual p) (s : ℕ) (α : Fin s → ℕ) :
    vilenkinMask p N β (χ * rademacherBlockProd p 1 s α) = vilenkinMask p N β χ := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hper : charPair p (rademacherBlockProd p 1 s α)
      ((dilate p).symm (halfLineElement p (N + 1) (fun j ↦ (a j).1))) = 1 := by
    simp only [rademacherBlockProd_def, dilate_symm_halfLineElement]
    rw [charPair_prod_left]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [charPair_pow_left, charPair_sum_right]
    have hsum1 : (∏ k : Fin (N + 1),
        charPair p (rademacherChar p (1 + (j.1 : ℤ)))
          ((a k).1 • basicElem p (-(k.1 : ℤ)))) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have hb : basicElem p (-(k.1 : ℤ)) (1 + (j.1 : ℤ)) = 0 :=
        basicElem_apply_of_ne (p := p) (by omega)
      rw [charPair_nsmul_right, charPair_rademacherChar, hb, ZMod.val_zero, pow_zero, one_pow]
    rw [hsum1, one_pow]
  rw [charPair_mul_left, hper, mul_one]

private lemma charPair_rademacherBlockProd_dilate_symm_halfLine (p N : ℕ) [NeZero p] (hp : 1 < p)
    (α : Fin (N + 1) → Fin p) (a : Fin (N + 1) → Fin p) :
    charPair p (rademacherBlockProd p (-(N : ℤ)) (N + 1) (fun j ↦ (α j).1))
        ((dilate p).symm (halfLineElement p (N + 1) (fun j ↦ (a j).1))) =
      ∏ j : Fin (N + 1), (omegaCircle p : ℂ) ^ ((α j).1 * (a (Fin.rev j)).1) := by
  rw [dilate_symm_halfLineElement, charPair_sum_right]
  have hrev : (∏ k : Fin (N + 1),
      charPair p (rademacherBlockProd p (-(N : ℤ)) (N + 1) (fun j ↦ (α j).1))
        ((a k).1 • basicElem p (-(k.1 : ℤ)))) =
      ∏ j : Fin (N + 1),
        charPair p (rademacherBlockProd p (-(N : ℤ)) (N + 1) (fun j ↦ (α j).1))
          ((a (Fin.rev j)).1 • basicElem p (-((Fin.rev j).1 : ℤ))) :=
    (Fintype.prod_bijective Fin.rev Fin.rev_bijective _ _ fun _ ↦ rfl).symm
  rw [hrev]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hidx : (-(N : ℤ)) + (j.1 : ℤ) = -((Fin.rev j).1 : ℤ) := by
    simp only [Fin.val_rev]
    omega
  rw [charPair_nsmul_right, ← hidx, charPair_rademacherBlockProd_basicElem p hp, ← pow_mul]

private lemma circle_coe_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  have hnorm : Complex.normSq (z : ℂ) = 1 := Circle.normSq_coe z
  change (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1
  rw [Complex.mul_conj, Complex.ofReal_eq_one.mpr hnorm]

private lemma sum_omegaCircle_fin_eq_ite {p : ℕ} [NeZero p] (hp : 1 < p) (d₁ d₂ : Fin p) :
    (∑ c : Fin p, ((omegaCircle p : ℂ) ^ (d₁.1 * c.1)) *
      star ((omegaCircle p : ℂ) ^ (d₂.1 * c.1))) =
      if d₁ = d₂ then (p : ℂ) else 0 := by
  by_cases hd : d₁ = d₂
  · subst hd
    have h1 : ∀ c : Fin p,
        ((omegaCircle p : ℂ) ^ (d₁.1 * c.1)) *
          star ((omegaCircle p : ℂ) ^ (d₁.1 * c.1)) = 1 := by
      intro c
      have hcoe : ((omegaCircle p ^ (d₁.1 * c.1) : Circle) : ℂ) =
          (omegaCircle p : ℂ) ^ (d₁.1 * c.1) := rfl
      rw [← hcoe]
      exact circle_coe_mul_star (omegaCircle p ^ (d₁.1 * c.1))
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    let ζ : ℂ := ((omegaCircle p : ℂ) ^ d₁.1) * star ((omegaCircle p : ℂ) ^ d₂.1)
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hmul := congr_arg (· * (omegaCircle p : ℂ) ^ d₂.1) h1
      dsimp only [ζ] at hmul
      have hcoe : ((omegaCircle p ^ d₂.1 : Circle) : ℂ) = (omegaCircle p : ℂ) ^ d₂.1 := rfl
      have hconj : star ((omegaCircle p : ℂ) ^ d₂.1) * ((omegaCircle p : ℂ) ^ d₂.1) = 1 := by
        rw [mul_comm, ← hcoe]
        exact circle_coe_mul_star (omegaCircle p ^ d₂.1)
      rw [mul_assoc, hconj, mul_one, one_mul] at hmul
      exact hd (omegaCircle_pow_injective_fin hp hmul)
    have hterm : ∀ c : Fin p,
        ((omegaCircle p : ℂ) ^ (d₁.1 * c.1)) *
          star ((omegaCircle p : ℂ) ^ (d₂.1 * c.1)) = ζ ^ c.1 := by
      intro c
      dsimp only [ζ]
      rw [mul_pow, ← pow_mul, ← star_pow, ← pow_mul]
    simp_rw [hterm]
    have hsum_range : (∑ c : Fin p, ζ ^ c.1) = ∑ k ∈ Finset.range p, ζ ^ k :=
      Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) p
    rw [hsum_range]
    have hgeom : (∑ k ∈ Finset.range p, ζ ^ k) * (ζ - 1) = ζ ^ p - 1 :=
      geom_sum_mul ζ p
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      have hc : ((omegaCircle p : ℂ) ^ p) = 1 := by
        exact_mod_cast congr_arg Subtype.val (omegaCircle_pow_self p)
      have hp1 : ((omegaCircle p : ℂ) ^ (d₁.1 * p)) = 1 := by
        rw [mul_comm, pow_mul, hc, one_pow]
      have hp2 : ((omegaCircle p : ℂ) ^ (d₂.1 * p)) = 1 := by
        rw [mul_comm, pow_mul, hc, one_pow]
      rw [mul_pow, ← pow_mul, ← star_pow, ← pow_mul, hp1, hp2, star_one, mul_one]
    rw [hζp, sub_self, mul_eq_zero] at hgeom
    exact hgeom.resolve_right (sub_ne_zero.mpr hζ_ne)

/-- **Mask Property 3** (`VilenkStepRefFunc.tex`, lines 301--302): given any prescribed values
$\lambda(\alpha)$ on the $p^{N+1}$ cosets $G_{-N}^\bot r_{-N}^{\alpha_{-N}}\cdots r_0^{\alpha_0}$,
there exist explicit Fourier coefficients $\beta$ whose mask $m_0$ attains those values on every
coset. -/
theorem exists_vilenkinMask_eq_coset_values {p : ℕ} [NeZero p] (hp : 1 < p) (N : ℕ)
    (lam : (Fin (N + 1) → Fin p) → ℂ) :
    ∃ β : (Fin (N + 1) → Fin p) → ℂ,
      ∀ (α : Fin (N + 1) → Fin p) (ψ : VilenkinDual p),
        ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ)) →
        vilenkinMask p N β
            (ψ * rademacherBlockProd p (-(N : ℤ)) (N + 1) (fun j ↦ (α j).1)) =
          lam α := by
  classical
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let β : (Fin (N + 1) → Fin p) → ℂ := fun a ↦
    ((p : ℂ) ^ (N + 1))⁻¹ * ∑ α : Fin (N + 1) → Fin p,
      lam α * charPair p (rademacherBlockProd p (-(N : ℤ)) (N + 1) (fun j ↦ (α j).1))
        ((dilate p).symm (halfLineElement p (N + 1) (fun j ↦ (a j).1)))
  refine ⟨β, fun α' ψ hψ ↦ ?_⟩
  rw [vilenkinMask_const_on_coset p N β _ hψ]
  simp only [vilenkinMask, β, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ α : Fin (N + 1) → Fin p,
      (∑ a : Fin (N + 1) → Fin p,
        ((p : ℂ) ^ (N + 1))⁻¹ * (lam α *
          charPair p (rademacherBlockProd p (-(N : ℤ)) (N + 1) (fun j ↦ (α j).1))
            ((dilate p).symm (halfLineElement p (N + 1) (fun j ↦ (a j).1)))) *
          star (charPair p (rademacherBlockProd p (-(N : ℤ)) (N + 1) (fun j ↦ (α' j).1))
            ((dilate p).symm (halfLineElement p (N + 1) (fun j ↦ (a j).1))))) =
      if α = α' then lam α else 0 := by
    intro α
    simp_rw [charPair_rademacherBlockProd_dilate_symm_halfLine p N hp]
    have hprod_split : ∀ a : Fin (N + 1) → Fin p,
        ((p : ℂ) ^ (N + 1))⁻¹ *
          (lam α * ∏ j : Fin (N + 1), (omegaCircle p : ℂ) ^ ((α j).1 * (a (Fin.rev j)).1)) *
          star (∏ j : Fin (N + 1), (omegaCircle p : ℂ) ^ ((α' j).1 * (a (Fin.rev j)).1)) =
        ((p : ℂ) ^ (N + 1))⁻¹ * lam α *
          ∏ j : Fin (N + 1),
            ((omegaCircle p : ℂ) ^ ((α j).1 * (a (Fin.rev j)).1)) *
              star ((omegaCircle p : ℂ) ^ ((α' j).1 * (a (Fin.rev j)).1)) := by
      intro a
      rw [star_prod, ← mul_assoc (((p : ℂ) ^ (N + 1))⁻¹), mul_assoc (((p : ℂ) ^ (N + 1))⁻¹ * lam α),
        ← Finset.prod_mul_distrib]
    simp_rw [hprod_split, ← Finset.mul_sum]
    have hfactor :
        (∑ a : Fin (N + 1) → Fin p,
          ∏ j : Fin (N + 1),
            ((omegaCircle p : ℂ) ^ ((α j).1 * (a (Fin.rev j)).1)) *
              star ((omegaCircle p : ℂ) ^ ((α' j).1 * (a (Fin.rev j)).1))) =
        ∏ j : Fin (N + 1),
          ∑ c : Fin p,
            ((omegaCircle p : ℂ) ^ ((α j).1 * c.1)) *
              star ((omegaCircle p : ℂ) ^ ((α' j).1 * c.1)) := by
      have hreindex :
          (∑ a : Fin (N + 1) → Fin p,
            ∏ j : Fin (N + 1),
              ((omegaCircle p : ℂ) ^ ((α j).1 * (a (Fin.rev j)).1)) *
                star ((omegaCircle p : ℂ) ^ ((α' j).1 * (a (Fin.rev j)).1))) =
          ∑ b : Fin (N + 1) → Fin p,
            ∏ j : Fin (N + 1),
              ((omegaCircle p : ℂ) ^ ((α j).1 * (b j).1)) *
                star ((omegaCircle p : ℂ) ^ ((α' j).1 * (b j).1)) :=
        Fintype.sum_bijective (fun a : Fin (N + 1) → Fin p ↦ fun j ↦ a (Fin.rev j))
          ⟨fun a₁ a₂ h ↦ funext fun j ↦ by
            have := congr_fun h (Fin.rev j)
            simpa using this,
           fun b ↦ ⟨fun j ↦ b (Fin.rev j), funext fun j ↦ by simp⟩⟩
          _ _ fun _ ↦ rfl
      rw [hreindex, Fintype.prod_sum]
    rw [hfactor]
    simp_rw [sum_omegaCircle_fin_eq_ite hp]
    by_cases hα : α = α'
    · subst hα
      simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc
        ((p : ℂ) ^ (N + 1))⁻¹ * lam α * (p : ℂ) ^ (N + 1) =
            lam α * (((p : ℂ) ^ (N + 1))⁻¹ * (p : ℂ) ^ (N + 1)) := by ring
        _ = lam α := by rw [inv_mul_cancel₀ (pow_ne_zero _ hp_ne), mul_one]
    · simp only [hα, ↓reduceIte]
      have hex : ∃ j : Fin (N + 1), α j ≠ α' j := by
        by_contra hall
        push Not at hall
        exact hα (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      have hzero : (∏ j : Fin (N + 1), if α j = α' j then (p : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hzero, mul_zero]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-! ### Tree Product Formula (`\eqref{eq2.3}`--`\eqref{eq2.4}`) & Sufficiency of A1)--A2) -/

/-- Base-$p$ index $n = \sum_{j=0}^{L-1} \alpha_j p^j$ (`\eqref{eq2.4}`, line 318). -/
def cosetIndex (p L : ℕ) (α : Fin L → ℕ) : ℕ :=
  ∑ j : Fin L, α j * p ^ j.1

/-- Base-$p$ digits $j \mapsto \mathrm{radixDigit}\, p\, n\, j$ for $j < L$. -/
def indexDigits (p L n : ℕ) : Fin L → ℕ :=
  fun j ↦ radixDigit p n j.1

private lemma cosetIndex_lt {p : ℕ} (hp : 1 < p) :
    ∀ (L : ℕ) (α : Fin L → ℕ), (∀ j, α j < p) → cosetIndex p L α < p ^ L
  | 0, _, _ => by simp [cosetIndex]
  | L + 1, α, hα => by
    rw [cosetIndex, Fin.sum_univ_castSucc, pow_succ]
    have hinit : cosetIndex p L (Fin.init α) < p ^ L :=
      cosetIndex_lt hp L (Fin.init α) (fun j ↦ hα j.castSucc)
    have hlast : α (Fin.last L) + 1 ≤ p := hα (Fin.last L)
    calc
      (∑ i : Fin L, α i.castSucc * p ^ i.1) + α (Fin.last L) * p ^ L
          < p ^ L + α (Fin.last L) * p ^ L := Nat.add_lt_add_right hinit _
      _ = (α (Fin.last L) + 1) * p ^ L := by ring
      _ ≤ p * p ^ L := Nat.mul_le_mul_right _ hlast
      _ = p ^ L * p := Nat.mul_comm _ _

private lemma cosetIndex_indexDigits {p : ℕ} (hp : 1 < p) :
    ∀ (L n : ℕ), n < p ^ L → cosetIndex p L (indexDigits p L n) = n
  | 0, n, hn => by
    simp only [pow_zero] at hn
    simp [cosetIndex, Nat.lt_one_iff.mp hn]
  | L + 1, n, hn => by
    rw [cosetIndex, Fin.sum_univ_castSucc]
    have hq : n / p < p ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hn
    have hmod : indexDigits p (L + 1) n (Fin.last L) = n / p ^ L := by
      simp only [indexDigits, Fin.val_last, radixDigit_def]
      refine Nat.mod_eq_of_lt ?_
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) L), ← pow_succ']
      exact hn
    have hinit : (∑ i : Fin L, indexDigits p (L + 1) n i.castSucc * p ^ i.1) = n % p ^ L := by
      have hid : (∑ i : Fin L, indexDigits p (L + 1) n i.castSucc * p ^ i.1) =
          cosetIndex p L (indexDigits p L (n % p ^ L)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [indexDigits, Fin.val_castSucc, radixDigit_def]
        congr 1
        have hpow : p ^ L = p ^ i.1 * p ^ (L - i.1) := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.2)]
        have hpow' : p ^ (L - i.1) = p * p ^ (L - i.1 - 1) := by
          cases hd : L - i.1 with
          | zero => omega
          | succ m => simp [pow_succ']
        rw [hpow, Nat.mod_mul_right_div_self, hpow',
          Nat.mod_mod_of_dvd (n / p ^ i.1) (dvd_mul_right p _)]
      rw [hid, cosetIndex_indexDigits hp L (n % p ^ L)
        (Nat.mod_lt _ (pow_pos (by omega) L))]
    simp only [Fin.val_castSucc, Fin.val_last] at hinit ⊢
    rw [hinit, hmod, mul_comm (n / p ^ L), Nat.mod_add_div]

private lemma indexDigits_cosetIndex {p : ℕ} (hp : 1 < p) :
    ∀ (L : ℕ) (α : Fin L → ℕ), (∀ j, α j < p) → indexDigits p L (cosetIndex p L α) = α
  | 0, _, _ => funext fun j ↦ Fin.elim0 j
  | L + 1, α, hα => by
    have hsplit : cosetIndex p (L + 1) α =
        cosetIndex p L (Fin.init α) + α (Fin.last L) * p ^ L := by
      rw [cosetIndex, Fin.sum_univ_castSucc]
      rfl
    have hinit_lt : cosetIndex p L (Fin.init α) < p ^ L :=
      cosetIndex_lt hp L (Fin.init α) (fun j ↦ hα j.castSucc)
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [indexDigits, Fin.val_last, radixDigit_def, hsplit]
      rw [Nat.add_mul_div_right _ _ (pow_pos (by omega) L),
        Nat.div_eq_of_lt hinit_lt, zero_add, Nat.mod_eq_of_lt (hα (Fin.last L))]
    · intro i
      simp only [indexDigits, Fin.val_castSucc, radixDigit_def, hsplit]
      have hpow : p ^ L = p ^ i.1 * p ^ (L - i.1) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.2)]
      have hpow' : p ^ (L - i.1) = p * p ^ (L - i.1 - 1) := by
        cases hd : L - i.1 with
        | zero => omega
        | succ m => simp [pow_succ']
      rw [hpow, ← mul_assoc, hpow', ← mul_assoc]
      have hassoc : cosetIndex p L (Fin.init α) +
          α (Fin.last L) * p ^ i.1 * p * p ^ (L - i.1 - 1) =
          cosetIndex p L (Fin.init α) +
            (α (Fin.last L) * p * p ^ (L - i.1 - 1)) * p ^ i.1 := by ring
      rw [hassoc, Nat.add_mul_div_right _ _ (pow_pos (by omega) i.1),
        mul_right_comm (α (Fin.last L)) p _, Nat.add_mul_mod_self_right]
      exact congr_fun (indexDigits_cosetIndex hp L (Fin.init α) (fun k ↦ hα k.castSucc)) i

/-- **Condition A1)** (`VilenkStepRefFunc.tex`, line 403): on each branch with a leaf in
$G_{M+1}^\bot \setminus G_M^\bot$, there is at least one zero node. -/
def TreeConditionA1 (p N M : ℕ) (lam : ℕ → ℂ) : Prop :=
  ∀ n ∈ Set.Ico (p ^ (N + M)) (p ^ (N + M + 1)),
    ∏ ν ∈ Finset.range (N + M + 1), lam (n / p ^ ν) = 0

/-- **Condition A2)** (`VilenkStepRefFunc.tex`, line 404): there exists a path from the root
$\lambda_0$ to a node $\lambda_m$ at level $G_M^\bot \setminus G_{M-1}^\bot$ on which all
$\lambda_\nu \ne 0$. -/
def TreeConditionA2 (p N M : ℕ) (lam : ℕ → ℂ) : Prop :=
  ∃ m ∈ Set.Ico (p ^ (N + M - 1)) (p ^ (N + M)),
    ∀ ν ∈ Finset.range (N + M), lam (m / p ^ ν) ≠ 0

private def rademacherRangeProd (p : ℕ) [NeZero p] (m : ℤ) (K : ℕ) (f : ℕ → ℕ) :
    VilenkinDual p :=
  ∏ j ∈ Finset.range K, rademacherChar p (m + (j : ℤ)) ^ f j

private lemma rademacherBlockProd_eq_rangeProd (p : ℕ) [NeZero p] (m : ℤ) (K : ℕ)
    (a : Fin K → ℕ) :
    rademacherBlockProd p m K a =
      rademacherRangeProd p m K (fun j ↦ if h : j < K then a ⟨j, h⟩ else 0) := by
  simp only [rademacherBlockProd_def, rademacherRangeProd]
  have hlhs : (∏ j : Fin K, rademacherChar p (m + (j.1 : ℤ)) ^ a j) =
      ∏ j : Fin K, if h : j.1 < K then
        rademacherChar p (m + (j.1 : ℤ)) ^ a ⟨j.1, h⟩ else 1 :=
    Finset.prod_congr rfl fun j _ ↦ by simp
  rw [hlhs, Fin.prod_univ_eq_prod_range
    (fun j ↦ if h : j < K then rademacherChar p (m + (j : ℤ)) ^ a ⟨j, h⟩ else 1) K]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp [hj]

private lemma rademacherRangeProd_add (p : ℕ) [NeZero p] (m : ℤ) (K₁ K₂ : ℕ) (f : ℕ → ℕ) :
    rademacherRangeProd p m (K₁ + K₂) f =
      rademacherRangeProd p m K₁ f *
        rademacherRangeProd p (m + (K₁ : ℤ)) K₂ (fun j ↦ f (K₁ + j)) := by
  simp only [rademacherRangeProd, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 2
  push_cast
  ring

private lemma rademacherRangeProd_eq_one (p : ℕ) [NeZero p] (m : ℤ) (K : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j < K, f j = 0) :
    rademacherRangeProd p m K f = 1 := by
  refine Finset.prod_eq_one fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp [hf j hj]

private lemma rademacherRangeProd_mem_dualAnnihilatorSubgroup (p : ℕ) [NeZero p] (m : ℤ)
    (K : ℕ) (f : ℕ → ℕ) :
    rademacherRangeProd p m K f ∈ dualAnnihilatorSubgroup p (m + (K : ℤ)) := by
  refine (dualAnnihilatorSubgroup p (m + (K : ℤ))).prod_mem fun j hj ↦
    (dualAnnihilatorSubgroup p (m + (K : ℤ))).pow_mem ?_ _
  rw [Finset.mem_range] at hj
  refine dualAnnihilatorSubgroup_mono p (by omega)
    (rademacherChar_mem_dualAnnihilatorSubgroup_succ p (m + (j : ℤ)))

private lemma dilateDual_symm_iterate_rademacherChar (p : ℕ) [NeZero p] (k : ℤ) :
    ∀ ν : ℕ, ((dilateDual p).symm^[ν]) (rademacherChar p k) = rademacherChar p (k - (ν : ℤ))
  | 0 => by simp
  | ν + 1 => by
    rw [Function.iterate_succ_apply', dilateDual_symm_iterate_rademacherChar p k ν,
      dilateDual_symm_rademacherChar]
    congr 1
    push_cast
    ring

private lemma dilateDual_symm_iterate_mem_dualAnnihilatorSubgroup (p : ℕ) (n : ℤ) :
    ∀ (ν : ℕ) {ψ : VilenkinDual p}, ψ ∈ dualAnnihilatorSubgroup p n →
      ((dilateDual p).symm^[ν]) ψ ∈ dualAnnihilatorSubgroup p (n - (ν : ℤ))
  | 0, ψ, hψ => by simpa using hψ
  | ν + 1, ψ, hψ => by
    rw [Function.iterate_succ_apply']
    have h1 := dilateDual_symm_iterate_mem_dualAnnihilatorSubgroup p n ν hψ
    have h2 : ((dilateDual p).symm) (((dilateDual p).symm^[ν]) ψ) ∈
        (dilateDual p).symm ''
          (dualAnnihilatorSubgroup p (n - (ν : ℤ)) : Set (VilenkinDual p)) :=
      ⟨_, h1, rfl⟩
    rw [image_dilateDual_symm_dualAnnihilatorSubgroup] at h2
    have hidx : n - ((ν + 1 : ℕ) : ℤ) = n - (ν : ℤ) - 1 := by
      push_cast
      ring
    rw [hidx]
    exact h2

private lemma dilateDual_symm_iterate_rademacherBlockProd (p : ℕ) [NeZero p] (n : ℤ) (L : ℕ)
    (a : Fin L → ℕ) (ν : ℕ) :
    ((dilateDual p).symm^[ν]) (rademacherBlockProd p n L a) =
      rademacherBlockProd p (n - (ν : ℤ)) L a := by
  have hhom : ∀ (m : ℕ) (χ₁ χ₂ : VilenkinDual p),
      ((dilateDual p).symm^[m]) (χ₁ * χ₂) =
        ((dilateDual p).symm^[m]) χ₁ * ((dilateDual p).symm^[m]) χ₂ := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro χ₁ χ₂
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_mul]
  have hpow : ∀ (m k : ℕ) (χ : VilenkinDual p),
      ((dilateDual p).symm^[m]) (χ ^ k) = (((dilateDual p).symm^[m]) χ) ^ k := by
    intro m k χ
    induction k with
    | zero =>
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, pow_zero, map_one, pow_zero]
    | succ k ih =>
      rw [pow_succ, hhom, ih, pow_succ]
  simp only [rademacherBlockProd_def]
  induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
  | empty =>
    induction ν with
    | zero => rfl
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, Finset.prod_empty, map_one, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, hhom, hpow,
      dilateDual_symm_iterate_rademacherChar, ih]
    congr 2
    ring_nf

/-- **Sufficiency of Conditions A1) and A2) and Product Formula** (`\eqref{eq2.1}`--`\eqref{eq2.4}`,
lines 288--405): given $1 \le M \le N$, $1 < p$, and tree node values $\lambda_n$ satisfying
$\lambda_0 = 1$, periodicity $\lambda_k = \lambda_{k \bmod p^{N+1}}$, and Conditions A1) and A2),
there exist a mask $m_0$, a Fourier-side refinable function
$\widehat{\varphi} \in \mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$, and a physical-space step scaling
function $\varphi \in \mathfrak{D}_{G_M}(G_{-N})$ satisfying:
1) $m_0(G_{-N}^\bot) = 1$ and $m_0(\chi) = \lambda_n$ on each coset of $G_{-N}^\bot$ in
   $G_{M+1}^\bot$;
2) $\widehat{\varphi}(\chi) = \widehat{\varphi}(\chi \mathcal{A}^{-1}) m_0(\chi)$ for all
   $\chi \in X$;
3) $\widehat{\varphi}(\chi) \ne 0$ for some $\chi \in G_M^\bot \setminus G_{M-1}^\bot$;
4) $\varphi = \check{\widehat{\varphi}} \in \mathfrak{D}_{G_M}(G_{-N})$ with
   $\widehat{\varphi} = \widehat{\varphi}_{\text{Fourier}}$. -/
theorem exists_step_refinable_of_tree_conditions {p N M : ℕ} [NeZero p] (hp : 1 < p)
    (hM1 : 1 ≤ M) (hMN : M ≤ N) (lam : ℕ → ℂ)
    (hlam0 : lam 0 = 1)
    (hlam_per : ∀ k : ℕ, k < p ^ (N + M + 1) → lam k = lam (k % p ^ (N + 1)))
    (hA1 : TreeConditionA1 p N M lam)
    (hA2 : TreeConditionA2 p N M lam) :
    ∃ (β : (Fin (N + 1) → Fin p) → ℂ) (phiHat : VilenkinDual p → ℂ)
      (phi : VilenkinGroup p → ℂ),
      (∀ ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ)), vilenkinMask p N β ψ = 1) ∧
      InDualStepSpace p M N phiHat ∧
      InStepSpace p M N phi ∧
      (∀ χ : VilenkinDual p, phiHat χ = phiHat ((dilateDual p).symm χ) * vilenkinMask p N β χ) ∧
      (∃ χ ∈ dualAnnihilatorSubgroup p (M : ℤ),
        χ ∉ dualAnnihilatorSubgroup p ((M : ℤ) - 1) ∧ phiHat χ ≠ 0) ∧
      (∀ χ : VilenkinDual p, vilenkinFourier p phi χ = phiHat χ) := by
  classical
  let L : ℕ := N + M + 1
  obtain ⟨β, hβ⟩ := exists_vilenkinMask_eq_coset_values hp N
    (fun α : Fin (N + 1) → Fin p ↦ lam (cosetIndex p (N + 1) (fun j ↦ (α j).1)))
  have hmask_zero : ∀ ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ)), vilenkinMask p N β ψ = 1 := by
    intro ψ hψ
    have h0 := hβ (fun _ ↦ ⟨0, by omega⟩) ψ hψ
    simp only [rademacherBlockProd_def, pow_zero, Finset.prod_const_one, mul_one,
      cosetIndex, zero_mul, Finset.sum_const_zero, hlam0] at h0
    exact h0
  have hmask_coset : ∀ (n : ℕ) (hn : n < p ^ L) (ψ : VilenkinDual p),
      ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ)) →
      vilenkinMask p N β
          (ψ * rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L n)) =
        lam n := by
    intro n hn ψ hψ
    let d := indexDigits p L n
    have hd_lt : ∀ j : Fin L, d j < p := fun j ↦ radixDigit_lt p n j.1 (by omega)
    have hsplit_prod : rademacherBlockProd p (-(N : ℤ)) L d =
        rademacherBlockProd p (-(N : ℤ)) (N + 1) (fun j ↦ d ⟨j.1, by omega⟩) *
          rademacherBlockProd p 1 M (fun k ↦ d ⟨N + 1 + k.1, by omega⟩) := by
      simp only [rademacherBlockProd_def]
      have hrange : (∏ j : Fin L, rademacherChar p (-(N : ℤ) + (j.1 : ℤ)) ^ d j) =
          ∏ j ∈ Finset.range L,
            rademacherChar p (-(N : ℤ) + (j : ℤ)) ^ radixDigit p n j :=
        Fin.prod_univ_eq_prod_range
          (fun j ↦ rademacherChar p (-(N : ℤ) + (j : ℤ)) ^ radixDigit p n j) L
      have hrange1 : (∏ j : Fin (N + 1),
          rademacherChar p (-(N : ℤ) + (j.1 : ℤ)) ^ d ⟨j.1, by omega⟩) =
          ∏ j ∈ Finset.range (N + 1),
            rademacherChar p (-(N : ℤ) + (j : ℤ)) ^ radixDigit p n j :=
        Fin.prod_univ_eq_prod_range
          (fun j ↦ rademacherChar p (-(N : ℤ) + (j : ℤ)) ^ radixDigit p n j) (N + 1)
      have hrange2 : (∏ k : Fin M,
          rademacherChar p (1 + (k.1 : ℤ)) ^ d ⟨N + 1 + k.1, by omega⟩) =
          ∏ k ∈ Finset.range M,
            rademacherChar p (-(N : ℤ) + ((N + 1 + k : ℕ) : ℤ)) ^
              radixDigit p n (N + 1 + k) := by
        have hk : (∏ k : Fin M,
            rademacherChar p (1 + (k.1 : ℤ)) ^ d ⟨N + 1 + k.1, by omega⟩) =
            ∏ k : Fin M,
              rademacherChar p (-(N : ℤ) + ((N + 1 + k.1 : ℕ) : ℤ)) ^
                radixDigit p n (N + 1 + k.1) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          dsimp only [d, indexDigits]
          congr 2
          push_cast
          ring
        rw [hk, Fin.prod_univ_eq_prod_range
          (fun k ↦ rademacherChar p (-(N : ℤ) + ((N + 1 + k : ℕ) : ℤ)) ^
            radixDigit p n (N + 1 + k)) M]
      rw [hrange, hrange1, hrange2]
      have hL : L = (N + 1) + M := by dsimp only [L]; omega
      rw [hL, Finset.prod_range_add]
    rw [hsplit_prod, ← mul_assoc, vilenkinMask_periodic]
    have hval := hβ (fun j ↦ ⟨d ⟨j.1, by omega⟩, hd_lt ⟨j.1, by omega⟩⟩) ψ hψ
    rw [hval, hlam_per n hn]
    congr 1
    have hmod_eq : cosetIndex p (N + 1) (fun j ↦ d ⟨j.1, by omega⟩) =
        cosetIndex p (N + 1) (indexDigits p (N + 1) (n % p ^ (N + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [d, indexDigits, radixDigit_def]
      congr 1
      have hpow : p ^ (N + 1) = p ^ j.1 * p ^ (N + 1 - j.1) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt j.2)]
      have hpow' : p ^ (N + 1 - j.1) = p * p ^ (N + 1 - j.1 - 1) := by
        cases hd : N + 1 - j.1 with
        | zero => omega
        | succ m => simp [pow_succ']
      rw [hpow, Nat.mod_mul_right_div_self, hpow',
        Nat.mod_mod_of_dvd (n / p ^ j.1) (dvd_mul_right p _)]
    rw [hmod_eq, cosetIndex_indexDigits hp (N + 1) (n % p ^ (N + 1))
      (Nat.mod_lt _ (pow_pos (by omega) (N + 1)))]
  have hhom_mul : ∀ (m : ℕ) (χ₁ χ₂ : VilenkinDual p),
      ((dilateDual p).symm^[m]) (χ₁ * χ₂) =
        ((dilateDual p).symm^[m]) χ₁ * ((dilateDual p).symm^[m]) χ₂ := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro χ₁ χ₂
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_mul]
  have hmask_shift : ∀ (n : ℕ) (hn : n < p ^ L) (ψ : VilenkinDual p)
      (hψ : ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ))) (ν : ℕ) (hν : ν ≤ N + M),
      vilenkinMask p N β
          (((dilateDual p).symm^[ν])
            (ψ * rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L n))) =
        lam (n / p ^ ν) := by
    intro n hn ψ hψ ν hν
    rw [hhom_mul, dilateDual_symm_iterate_rademacherBlockProd]
    let n' := n / p ^ ν
    have hn' : n' < p ^ L := lt_of_le_of_lt (Nat.div_le_self n _) hn
    have hL_split : L = ν + (L - ν) := by omega
    have hL_split2 : L = (L - ν) + ν := by omega
    have hblock1 : rademacherBlockProd p (-(N : ℤ) - (ν : ℤ)) L (indexDigits p L n) =
        rademacherRangeProd p (-(N : ℤ) - (ν : ℤ)) ν (radixDigit p n) *
          rademacherRangeProd p (-(N : ℤ)) (L - ν) (fun j ↦ radixDigit p n (ν + j)) := by
      rw [rademacherBlockProd_eq_rangeProd]
      have hcongr : rademacherRangeProd p (-(N : ℤ) - (ν : ℤ)) L
          (fun j ↦ if h : j < L then indexDigits p L n ⟨j, h⟩ else 0) =
          rademacherRangeProd p (-(N : ℤ) - (ν : ℤ)) L (radixDigit p n) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp [hj, indexDigits]
      rw [hcongr]
      conv_lhs => rw [hL_split]
      rw [rademacherRangeProd_add]
      congr 1
      have hidx : (-(N : ℤ)) - (ν : ℤ) + (ν : ℤ) = -(N : ℤ) := by ring
      rw [hidx]
    have hblock2 : rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L n') =
        rademacherRangeProd p (-(N : ℤ)) (L - ν) (fun j ↦ radixDigit p n (ν + j)) := by
      rw [rademacherBlockProd_eq_rangeProd]
      have hcongr : rademacherRangeProd p (-(N : ℤ)) L
          (fun j ↦ if h : j < L then indexDigits p L n' ⟨j, h⟩ else 0) =
          rademacherRangeProd p (-(N : ℤ)) L (fun j ↦ radixDigit p n (ν + j)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [hj, ↓reduceDIte, indexDigits, radixDigit_def, n']
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm ν j]
      rw [hcongr]
      conv_lhs => rw [hL_split2]
      have htail_one : rademacherRangeProd p (-(N : ℤ) + ((L - ν : ℕ) : ℤ)) ν
          (fun j ↦ radixDigit p n (ν + ((L - ν) + j))) = 1 := by
        refine rademacherRangeProd_eq_one _ _ _ _ fun j hj ↦ ?_
        simp only [radixDigit_def]
        rw [Nat.div_eq_of_lt, Nat.zero_mod]
        exact lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega))
      rw [rademacherRangeProd_add, htail_one, mul_one]
    have hψ' : ((dilateDual p).symm^[ν]) ψ *
        rademacherRangeProd p (-(N : ℤ) - (ν : ℤ)) ν (radixDigit p n) ∈
        dualAnnihilatorSubgroup p (-(N : ℤ)) := by
      refine (dualAnnihilatorSubgroup p (-(N : ℤ))).mul_mem
        (dualAnnihilatorSubgroup_mono p (by omega)
          (dilateDual_symm_iterate_mem_dualAnnihilatorSubgroup p (-(N : ℤ)) ν hψ)) ?_
      have hm := rademacherRangeProd_mem_dualAnnihilatorSubgroup p (-(N : ℤ) - (ν : ℤ)) ν
        (radixDigit p n)
      convert hm using 2
      ring
    rw [hblock1, ← mul_assoc, ← hblock2]
    exact hmask_coset n' hn' _ hψ'
  have hex_decomp : ∀ {χ : VilenkinDual p}, χ ∈ dualAnnihilatorSubgroup p ((M : ℤ) + 1) →
      ∃! pair : VilenkinDual p × ℕ,
        pair.1 ∈ dualAnnihilatorSubgroup p (-(N : ℤ)) ∧ pair.2 < p ^ L ∧
          χ = pair.1 * rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L pair.2) := by
    intro χ hχ
    have hχ' : χ ∈ dualAnnihilatorSubgroup p ((-(N : ℤ)) + (L : ℤ)) := by
      convert hχ using 2
      dsimp only [L]
      push_cast
      ring
    obtain ⟨⟨ψ, d⟩, ⟨hψ, hd, hEq⟩, huniq⟩ :=
      existsUnique_dualAnnihilatorSubgroup_add_decomp hp (-(N : ℤ)) L hχ'
    refine ⟨(ψ, cosetIndex p L d), ⟨hψ, cosetIndex_lt hp L d hd, ?_⟩, ?_⟩
    · rw [indexDigits_cosetIndex hp L d hd]
      exact hEq
    · rintro ⟨ψ', n'⟩ ⟨hψ', hn', hEq'⟩
      have hpair : (ψ', indexDigits p L n') = (ψ, d) := huniq (ψ', indexDigits p L n')
        ⟨hψ', fun j ↦ radixDigit_lt p n' j.1 (by omega), hEq'⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
      exact Prod.ext h1 (by rw [← h2, cosetIndex_indexDigits hp L n' hn'])
  let phiHat : VilenkinDual p → ℂ := fun χ ↦
    if χ ∈ dualAnnihilatorSubgroup p ((M : ℤ) + 1) then
      ∏ ν ∈ Finset.range L, vilenkinMask p N β (((dilateDual p).symm^[ν]) χ)
    else 0
  have hphiHat_formula : ∀ (n : ℕ) (hn : n < p ^ L) (ψ : VilenkinDual p),
      ψ ∈ dualAnnihilatorSubgroup p (-(N : ℤ)) →
      phiHat (ψ * rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L n)) =
        ∏ ν ∈ Finset.range L, lam (n / p ^ ν) := by
    intro n hn ψ hψ
    have hmem : ψ * rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L n) ∈
        dualAnnihilatorSubgroup p ((M : ℤ) + 1) := by
      have hm : ψ * rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L n) ∈
          dualAnnihilatorSubgroup p ((-(N : ℤ)) + (L : ℤ)) :=
        (dualAnnihilatorSubgroup p _).mul_mem
          (dualAnnihilatorSubgroup_mono p (by omega) hψ)
          (rademacherBlockProd_mem_dualAnnihilatorSubgroup p (-(N : ℤ)) L _)
      convert hm using 2
      dsimp only [L]
      push_cast
      ring
    simp only [phiHat, hmem, ↓reduceIte]
    refine Finset.prod_congr rfl fun ν hν ↦ ?_
    rw [Finset.mem_range] at hν
    exact hmask_shift n hn ψ hψ ν (by dsimp only [L] at hν; omega)
  have hphiHat_dual : InDualStepSpace p M N phiHat := by
    refine ⟨fun χ hχM ↦ ?_, fun χ ψ₀ hψ₀ ↦ ?_⟩
    · by_cases hχM1 : χ ∈ dualAnnihilatorSubgroup p ((M : ℤ) + 1)
      · obtain ⟨⟨ψ, n⟩, ⟨hψ, hn, hEq⟩, _⟩ := hex_decomp hχM1
        have hge : p ^ (N + M) ≤ n := by
          by_contra hlt
          push Not at hlt
          apply hχM
          rw [hEq]
          have hmem : ψ * rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L n) ∈
              dualAnnihilatorSubgroup p ((-(N : ℤ)) + ((N + M : ℕ) : ℤ)) := by
            rw [rademacherBlockProd_eq_rangeProd]
            have hL_eq : L = (N + M) + 1 := rfl
            have htail_one : rademacherRangeProd p (-(N : ℤ) + ((N + M : ℕ) : ℤ)) 1
                (fun j ↦ if h : N + M + j < L then
                  indexDigits p L n ⟨N + M + j, h⟩ else 0) = 1 := by
              refine rademacherRangeProd_eq_one _ _ _ _ fun j hj ↦ ?_
              rw [Nat.lt_one_iff] at hj
              subst hj
              split_ifs
              · simp only [Nat.add_zero, indexDigits, radixDigit_def]
                rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
              · rfl
            rw [hL_eq, rademacherRangeProd_add, htail_one, mul_one]
            exact (dualAnnihilatorSubgroup p _).mul_mem
              (dualAnnihilatorSubgroup_mono p (by omega) hψ)
              (rademacherRangeProd_mem_dualAnnihilatorSubgroup p (-(N : ℤ)) (N + M) _)
          convert hmem using 2
          push_cast
          ring
        rw [hEq, hphiHat_formula n hn ψ hψ]
        exact hA1 n ⟨hge, hn⟩
      · simp only [phiHat, hχM1, ↓reduceIte]
    · by_cases hχM1 : χ ∈ dualAnnihilatorSubgroup p ((M : ℤ) + 1)
      · obtain ⟨⟨ψ, n⟩, ⟨hψ, hn, hEq⟩, _⟩ := hex_decomp hχM1
        have hmul_eq : ψ₀ * χ =
            (ψ₀ * ψ) * rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L n) := by
          rw [hEq, mul_assoc]
        rw [hmul_eq, hphiHat_formula n hn _ ((dualAnnihilatorSubgroup p _).mul_mem hψ₀ hψ)]
        symm
        rw [hEq]
        exact hphiHat_formula n hn ψ hψ
      · have hmul_nmem : ψ₀ * χ ∉ dualAnnihilatorSubgroup p ((M : ℤ) + 1) := by
          intro hm
          have : ψ₀⁻¹ * (ψ₀ * χ) ∈ dualAnnihilatorSubgroup p ((M : ℤ) + 1) :=
            (dualAnnihilatorSubgroup p _).mul_mem
              ((dualAnnihilatorSubgroup p _).inv_mem
                (dualAnnihilatorSubgroup_mono p (by omega) hψ₀)) hm
          rw [inv_mul_cancel_left] at this
          exact hχM1 this
        simp only [phiHat, hmul_nmem, hχM1, ↓reduceIte]
  have href : ∀ χ : VilenkinDual p,
      phiHat χ = phiHat ((dilateDual p).symm χ) * vilenkinMask p N β χ := by
    intro χ
    by_cases hχM1 : χ ∈ dualAnnihilatorSubgroup p ((M : ℤ) + 1)
    · have hχ_symm : (dilateDual p).symm χ ∈ dualAnnihilatorSubgroup p (M : ℤ) := by
        have hm : (dilateDual p).symm χ ∈
            (dilateDual p).symm ''
              (dualAnnihilatorSubgroup p ((M : ℤ) + 1) : Set (VilenkinDual p)) :=
          ⟨χ, hχM1, rfl⟩
        rw [image_dilateDual_symm_dualAnnihilatorSubgroup] at hm
        have hidx : ((M : ℤ) + 1) - 1 = (M : ℤ) := by ring
        rw [← hidx]
        exact hm
      have hχ_symm1 : (dilateDual p).symm χ ∈ dualAnnihilatorSubgroup p ((M : ℤ) + 1) :=
        dualAnnihilatorSubgroup_mono p (le_add_of_nonneg_right zero_le_one) hχ_symm
      simp only [phiHat, hχM1, hχ_symm1, ↓reduceIte]
      have hL_pos : L = (N + M) + 1 := rfl
      rw [hL_pos, Finset.prod_range_succ', Finset.prod_range_succ]
      have hshift_prod :
          (∏ x ∈ Finset.range (N + M),
            vilenkinMask p N β (((dilateDual p).symm^[x + 1]) χ)) =
          ∏ x ∈ Finset.range (N + M),
            vilenkinMask p N β (((dilateDual p).symm^[x]) ((dilateDual p).symm χ)) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [Function.iterate_succ_apply]
      have htail_mem : ((dilateDual p).symm^[N + M]) ((dilateDual p).symm χ) ∈
          dualAnnihilatorSubgroup p (-(N : ℤ)) := by
        have hm := dilateDual_symm_iterate_mem_dualAnnihilatorSubgroup p (M : ℤ) (N + M) hχ_symm
        convert hm using 2
        push_cast
        ring
      rw [hshift_prod, hmask_zero _ htail_mem, mul_one, Function.iterate_zero_apply, mul_comm]
    · have hχ_symm_nmem : (dilateDual p).symm χ ∉ dualAnnihilatorSubgroup p (M : ℤ) := by
        intro hm
        apply hχM1
        intro x hx
        have h1 := hm ((dilate p) x) fun k hk ↦ hx (k + 1) (by linarith)
        rw [charPair_dilateDual_symm, (dilate p).symm_apply_apply] at h1
        exact h1
      rw [hphiHat_dual.1 _ hχ_symm_nmem, zero_mul]
      simp only [phiHat, hχM1, ↓reduceIte]
  obtain ⟨m, ⟨hm_lo, hm_hi⟩, hm_nz⟩ := hA2
  let χm := rademacherBlockProd p (-(N : ℤ)) L (indexDigits p L m)
  have hm_ltL : m < p ^ L := lt_trans hm_hi (Nat.pow_lt_pow_right hp (by dsimp only [L]; omega))
  have hχm_memM : χm ∈ dualAnnihilatorSubgroup p (M : ℤ) := by
    have hm_sub : χm ∈ dualAnnihilatorSubgroup p ((-(N : ℤ)) + ((N + M : ℕ) : ℤ)) := by
      dsimp only [χm]
      rw [rademacherBlockProd_eq_rangeProd]
      have hL_eq : L = (N + M) + 1 := rfl
      have htail_one : rademacherRangeProd p (-(N : ℤ) + ((N + M : ℕ) : ℤ)) 1
          (fun j ↦ if h : N + M + j < L then indexDigits p L m ⟨N + M + j, h⟩ else 0) = 1 := by
        refine rademacherRangeProd_eq_one _ _ _ _ fun j hj ↦ ?_
        rw [Nat.lt_one_iff] at hj
        subst hj
        split_ifs
        · simp only [Nat.add_zero, indexDigits, radixDigit_def]
          rw [Nat.div_eq_of_lt hm_hi, Nat.zero_mod]
        · rfl
      rw [hL_eq, rademacherRangeProd_add, htail_one, mul_one]
      exact rademacherRangeProd_mem_dualAnnihilatorSubgroup p (-(N : ℤ)) (N + M) _
    convert hm_sub using 2
    push_cast
    ring
  have hχm_nmem : χm ∉ dualAnnihilatorSubgroup p ((M : ℤ) - 1) := by
    intro hmem
    have hidx_eq : (-(N : ℤ)) + ((N + M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by
      omega
    have hg_mem : basicElem p ((-(N : ℤ)) + ((N + M - 1 : ℕ) : ℤ)) ∈
        filtrationSubgroup p ((M : ℤ) - 1) := by
      rw [hidx_eq]
      exact basicElem_mem_filtrationSubgroup p ((M : ℤ) - 1)
    have hpair1 := hmem _ hg_mem
    have hpair2 := charPair_rademacherBlockProd_basicElem p hp (-(N : ℤ)) L (indexDigits p L m)
      ⟨N + M - 1, by dsimp only [L]; omega⟩
    dsimp only [χm] at hpair1
    rw [hpair1] at hpair2
    have hdig_lt : indexDigits p L m ⟨N + M - 1, by dsimp only [L]; omega⟩ < p :=
      radixDigit_lt p m (N + M - 1) (by omega)
    have hfin : (⟨0, by omega⟩ : Fin p) = ⟨_, hdig_lt⟩ :=
      omegaCircle_pow_injective_fin hp (by simpa using hpair2)
    have hdig0 : radixDigit p m (N + M - 1) = 0 := (congr_arg Fin.val hfin).symm
    simp only [radixDigit_def] at hdig0
    rw [Nat.mod_eq_of_lt] at hdig0
    · have hp0_ne : p ^ (N + M - 1) ≠ 0 := pow_ne_zero _ (by omega)
      rcases Nat.div_eq_zero_iff.mp hdig0 with hp0 | hlt
      · exact absurd hp0 hp0_ne
      · exact absurd hm_lo (not_le.mpr hlt)
    · rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _), ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact hm_hi
  have hχm_nz : phiHat χm ≠ 0 := by
    have hform := hphiHat_formula m hm_ltL 1 (one_mem _)
    rw [one_mul] at hform
    rw [hform]
    refine Finset.prod_ne_zero_iff.mpr fun ν hν ↦ ?_
    rw [Finset.mem_range] at hν
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hν) with hlt | rfl
    · exact hm_nz ν (Finset.mem_range.mpr hlt)
    · rw [Nat.div_eq_of_lt hm_hi, hlam0]
      exact one_ne_zero
  refine ⟨β, phiHat, vilenkinInvFourier p phiHat, hmask_zero, hphiHat_dual,
    vilenkinInvFourier_mem_inStepSpace hp hphiHat_dual, href,
    ⟨χm, hχm_memM, hχm_nmem, hχm_nz⟩,
    vilenkinFourier_vilenkinInvFourier hp hphiHat_dual⟩

end

end Papers.arxiv_2608_16516
