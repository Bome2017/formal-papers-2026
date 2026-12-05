module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ding, Zhiyuan Guo, Hongju Li, Yuying
   Man, "Cryptanalysis of a Class of Ideal Secret Sharing Schemes Based on the CRT for
   Polynomial Rings", arXiv:2610.06312 (v1), https://arxiv.org/abs/2610.06312. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.ValMinAbs
public import Papers.arxiv_2610_06312.UnauthorizedWitnesses

/-!
# Concrete Intended-Domain Non-Vacuity Witnesses over $\mathbb{F}_5[x]$ and $\mathbb{F}_3[x]$

This module constructs explicit, non-degenerate finite-field instances of
`Papers.«arxiv-2610.06312».YangParameters` and `Papers.«arxiv-2610.06312».YangDeal` satisfying
all standing hypotheses of Jian Ding, Zhiyuan Guo, Hongju Li, and Yuying Man, *"Cryptanalysis of a
Class of Ideal Secret Sharing Schemes Based on the CRT for Polynomial Rings"*
(`arXiv:2610.06312v1`):

1. **Non-degenerate $\mathbb{F}_5[x]$ witness (`exampleCS`, `exampleYangParams`,
   `exampleYangDeal`, `exampleYangParams_all_three_unauthorized_attacks`)**:
   - Constructed via `SecretSharing.CompartmentedAccessStructure.ofSizes ![2, 2] ![1, 1] 2` with
     explicit `SecretSharing.indexedParticipant` correspondence.
   - Quadratic moduli $m_\theta(x) = (x + \theta + 1)^2 \in \mathbb{F}_5[x]$ ($d_0 = 1 < d_\theta =
     2$), allowing nonzero secret $s(x) = 4$, nonzero piece polynomials $s_0 = 1, s_1 = 2, s_2 = 1$,
     nonzero compartment masks $\alpha'_0 = 2, \alpha'_1 = 3$, and nonzero global mask
     $\alpha'_2 = x + 1$.
   - Simultaneously realizes all three unauthorized attack regimes of Theorem 1 and Corollary 1,
     every single-participant break of Remark 1, and refutes
     `BlocksUnauthorizedReconstruction`, `IsNoDiscarding`, `HasUniformPrivacy`, and
     `IsPerfectIdeal`.
2. **$\mathbb{F}_3[x]$ $B = \emptyset$ witness (`exampleZMod3Params`, `exampleZMod3Deal`,
   `exampleZMod3Params_empty_publicBoard_vs_scheme`)**:
   - Uses quadratic moduli $(x - 1)^2, (x + 1)^2, x^2 + 1, x^2 + x + 2 \in \mathbb{F}_3[x]$ with
     $q + 1 = 3 = 0$ in $\mathbb{F}_3$ and $n_u = 2 \ge t = 2$ for all $u$, demonstrating
     `CanReconstructWithPublicBoard ∅` alongside `¬ yangSecretSharingScheme.CanReconstruct ∅`.

## Main declarations

- `Papers.«arxiv-2610.06312».exampleCS`,
  `Papers.«arxiv-2610.06312».exampleCS_indexedParticipant_eq`,
  `Papers.«arxiv-2610.06312».exampleYangParams`,
  `Papers.«arxiv-2610.06312».exampleYangDeal`,
  `Papers.«arxiv-2610.06312».exampleYangDeal_nonzero_components`,
  `Papers.«arxiv-2610.06312».exampleYangParams_all_three_unauthorized_attacks`
- `Papers.«arxiv-2610.06312».exampleZMod3Modulus`,
  `Papers.«arxiv-2610.06312».exampleZMod3Params`,
  `Papers.«arxiv-2610.06312».exampleZMod3Deal`,
  `Papers.«arxiv-2610.06312».exampleZMod3Params_empty_publicBoard_vs_scheme`

## Source correspondence

- `css_cryptanalysis1005-2.tex` (`arXiv:2610.06312v1`):
  - Standing parameter constraints (`\label{def: CSS}`, `\label{Sec: review}`, `\label{Th: attack}`,
    `\label{Cor: witnesses}`, `\label{Re: degeneration}`): non-vacuity and separation witnesses.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_06312

open Finset Polynomial PaperLib SecretSharing

/-! ### 1. Non-Degenerate Intended-Domain Witness over $\mathbb{F}_5[x]$ -/

/-- Prime fact instance for $p = 5$ so that $\mathbb{F}_5 = \mathrm{ZMod}\, 5$ is a field. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

/-- Compartment size sequence `(2, 2)` for the concrete 4-participant witness. -/
@[expose] def exampleSizes : Fin 2 → ℕ := ![2, 2]

/-- Compartment threshold sequence `(1, 1)` for the concrete 4-participant witness. -/
@[expose] def exampleThresh : Fin 2 → ℕ := ![1, 1]

/-- Concrete 4-participant, 2-compartment access structure built via
`SecretSharing.CompartmentedAccessStructure.ofSizes` with compartment sizes `(2, 2)`,
thresholds `(1, 1)`, and global threshold `2`. -/
@[expose] def exampleCS : CompartmentedAccessStructure (Fin 4) (Fin 2) :=
  CompartmentedAccessStructure.ofSizes exampleSizes exampleThresh 2
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (by decide)
    (by decide)

@[simp]
theorem exampleCS_compartmentThreshold (i : Fin 2) :
    exampleCS.compartmentThreshold i = 1 := by
  fin_cases i <;> rfl

@[simp]
theorem exampleCS_globalThreshold : exampleCS.globalThreshold = 2 := rfl

theorem exampleCS_compartmentSize (i : Fin 2) :
    exampleCS.compartmentSize i = 2 := by
  have h :
      ∀ (h1 : ∀ j : Fin 2, 0 < exampleThresh j)
        (h2 : ∀ j : Fin 2, exampleThresh j ≤ exampleSizes j)
        (h3 : ∑ j : Fin 2, exampleThresh j ≤ 2)
        (h4 : 2 ≤ ∑ j : Fin 2, exampleSizes j),
        (CompartmentedAccessStructure.ofSizes
          exampleSizes exampleThresh 2 h1 h2 h3 h4).compartmentSize i = 2 := by
    intro h1 h2 h3 h4
    rw [CompartmentedAccessStructure.ofSizes_compartmentSize]
    fin_cases i <;> rfl
  exact h _ _ _ _

/-- Correspondence between `SecretSharing.indexedParticipant` on `exampleSizes` and `Fin 4`:
participant `(0, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 0) ↦ 2`, `(1, 1) ↦ 3`. -/
theorem exampleCS_indexedParticipant_eq (u : Fin 2) (v : Fin (exampleSizes u)) :
    (Fin.cast (by decide : (∑ i : Fin 2, exampleSizes i) = 4)
        (indexedParticipant exampleSizes u v)).1 = 2 * u.1 + v.1 ∧
      Fin.cast (by decide : (∑ i : Fin 2, exampleSizes i) = 4)
        (indexedParticipant exampleSizes u v) ∈ exampleCS.compartment u := by
  refine ⟨?_, ?_⟩
  · rw [Fin.val_cast, indexedParticipant_val]
    fin_cases u
    · change cumulativeSize exampleSizes 0 + v.1 = 2 * 0 + v.1
      rw [cumulativeSize_zero, zero_add, mul_zero, zero_add]
    · have h1 : cumulativeSize exampleSizes 1 = 2 := by
        have hs := cumulativeSize_succ exampleSizes 0
        rw [Fin.val_zero, zero_add, cumulativeSize_zero, zero_add] at hs
        rw [hs]
        rfl
      change cumulativeSize exampleSizes 1 + v.1 = 2 * 1 + v.1
      rw [h1, mul_one]
  · have hmem :
        ∀ (h1 : ∀ j : Fin 2, 0 < exampleThresh j)
          (h2 : ∀ j : Fin 2, exampleThresh j ≤ exampleSizes j)
          (h3 : ∑ j : Fin 2, exampleThresh j ≤ 2)
          (h4 : 2 ≤ ∑ j : Fin 2, exampleSizes j),
          indexedParticipant exampleSizes u v ∈
            (CompartmentedAccessStructure.ofSizes
              exampleSizes exampleThresh 2 h1 h2 h3 h4).compartment u :=
      fun _ _ _ _ ↦
        CompartmentedAccessStructure.indexedParticipant_mem_ofSizes_compartment u v
    exact hmem _ _ _ _

/-- Linear base polynomials $x + (\theta + 1) \in \mathbb{F}_5[x]$. -/
@[expose] noncomputable def exampleLinearModulus (θ : Fin 4) : (ZMod 5)[X] :=
  X + C ((θ.1 : ZMod 5) + 1)

/-- Non-degenerate quadratic participant moduli
$m_\theta(x) = (x + \theta + 1)^2 \in \mathbb{F}_5[x]$ ($\deg m_\theta = 2 > d_0 = 1$). -/
@[expose] noncomputable def exampleModulus (θ : Fin 4) : (ZMod 5)[X] :=
  (exampleLinearModulus θ) ^ 2

private theorem exampleLinearModulus_const_ne_zero (θ : Fin 4) :
    ((θ.1 : ZMod 5) + 1) ≠ 0 := by
  fin_cases θ <;> decide

private theorem exampleLinearModulus_const_sub_ne_zero {θ₁ θ₂ : Fin 4} (hne : θ₁ ≠ θ₂) :
    ((θ₁.1 : ZMod 5) + 1) - ((θ₂.1 : ZMod 5) + 1) ≠ 0 := by
  fin_cases θ₁ <;> fin_cases θ₂ <;> first | exact False.elim (hne rfl) | decide

theorem exampleModulus_natDegree (θ : Fin 4) :
    (exampleModulus θ).natDegree = 2 := by
  rw [exampleModulus, exampleLinearModulus,
    (monic_X_add_C ((θ.1 : ZMod 5) + 1)).natDegree_pow, natDegree_X_add_C, mul_one]

theorem exampleModulus_pairwise_coprime :
    Pairwise (fun θ₁ θ₂ : Fin 4 ↦ IsCoprime (exampleModulus θ₁) (exampleModulus θ₂)) := by
  intro θ₁ θ₂ hne
  let c₁ : ZMod 5 := (θ₁.1 : ZMod 5) + 1
  let c₂ : ZMod 5 := (θ₂.1 : ZMod 5) + 1
  have hdiff : c₁ - c₂ ≠ 0 := exampleLinearModulus_const_sub_ne_zero hne
  have hlin : IsCoprime (exampleLinearModulus θ₁) (exampleLinearModulus θ₂) := by
    refine ⟨C (c₁ - c₂)⁻¹, -C (c₁ - c₂)⁻¹, ?_⟩
    change C (c₁ - c₂)⁻¹ * (X + C c₁) + -C (c₁ - c₂)⁻¹ * (X + C c₂) = 1
    calc
      C (c₁ - c₂)⁻¹ * (X + C c₁) + -C (c₁ - c₂)⁻¹ * (X + C c₂)
        = C (c₁ - c₂)⁻¹ * C (c₁ - c₂) := by rw [map_sub]; ring
      _ = C ((c₁ - c₂)⁻¹ * (c₁ - c₂)) := by rw [← C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hdiff, map_one]
  exact hlin.pow_left.pow_right

theorem exampleModulus_coprime_X_pow (θ : Fin 4) :
    IsCoprime ((X : (ZMod 5)[X]) ^ 1) (exampleModulus θ) := by
  let c : ZMod 5 := (θ.1 : ZMod 5) + 1
  have hc : c ≠ 0 := exampleLinearModulus_const_ne_zero θ
  have hlin : IsCoprime ((X : (ZMod 5)[X]) ^ 1) (exampleLinearModulus θ) := by
    refine ⟨-C c⁻¹, C c⁻¹, ?_⟩
    change -C c⁻¹ * X ^ 1 + C c⁻¹ * (X + C c) = 1
    calc
      -C c⁻¹ * X ^ 1 + C c⁻¹ * (X + C c)
        = C c⁻¹ * C c := by ring
      _ = C (c⁻¹ * c) := by rw [← C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hc, map_one]
  exact hlin.pow_right

/-- Concrete non-degenerate parameters `YangParameters 4 2 (ZMod 5)` over $\mathbb{F}_5[x]$ with
$n = 4$, $q = 2$, $n_0 = n_1 = 2$, $t_0 = t_1 = 1$, $t = 2$, $d_0 = 1$, and
$m_\theta(x) = (x + \theta + 1)^2 \in \mathbb{F}_5[x]$. -/
@[expose] noncomputable def exampleYangParams : YangParameters 4 2 (ZMod 5) where
  cs := exampleCS
  two_le_q := le_rfl
  d₀ := 1
  m := exampleModulus
  one_le_d₀ := le_rfl
  pairwise_coprime_m := exampleModulus_pairwise_coprime
  coprime_X_pow_m := exampleModulus_coprime_X_pow
  d₀_le_natDegree_m := fun θ ↦ by rw [exampleModulus_natDegree θ]; decide
  monotone_natDegree_m := fun θ₁ θ₂ _ ↦ by
    dsimp only
    rw [exampleModulus_natDegree θ₁, exampleModulus_natDegree θ₂]
  compartment_degree_ineq := by
    intro i
    simp only [suffixDegreeSum_def, prefixDegreeSum_def, exampleModulus_natDegree,
      exampleCS_compartmentThreshold]
    decide
  global_degree_ineq := by
    simp only [suffixDegreeSum_def, prefixDegreeSum_def, exampleModulus_natDegree,
      exampleCS_globalThreshold]
    decide

/-- Concrete non-degenerate deal `YangDeal exampleYangParams` over $\mathbb{F}_5[x]$ in which the
secret $s(x) = 4$, piece polynomials $s_0 = 1, s_1 = 2, s_2 = 1$, compartment masks
$\alpha'_0 = 2, \alpha'_1 = 3$, and global mask $\alpha'_2 = x + 1$ are all nonzero. -/
@[expose] noncomputable def exampleYangDeal : YangDeal exampleYangParams where
  secret := C 4
  piecePoly := fun i ↦ if i.1 = 0 then C 1 else C 2
  compartmentMask := fun i ↦ if i.1 = 0 then C 2 else C 3
  globalMask := X + C 1
  degree_secret_lt :=
    (degree_C_le : (C (4 : ZMod 5)).degree ≤ 0).trans_lt
      (WithBot.coe_lt_coe.mpr (by decide : 0 < exampleYangParams.d₀))
  degree_piecePoly_lt := by
    intro u
    fin_cases u
    · exact (degree_C_le : (C (1 : ZMod 5)).degree ≤ 0).trans_lt
        (WithBot.coe_lt_coe.mpr (by decide : 0 < exampleYangParams.d₀))
    · exact (degree_C_le : (C (2 : ZMod 5)).degree ≤ 0).trans_lt
        (WithBot.coe_lt_coe.mpr (by decide : 0 < exampleYangParams.d₀))
  degree_compartmentMask_lt := by
    intro u
    have hTu : exampleYangParams.compartmentDegreeThreshold u = 2 := by
      simp only [YangParameters.compartmentDegreeThreshold_def, prefixDegreeSum_def,
        YangParameters.d_def, exampleYangParams, exampleModulus_natDegree,
        exampleCS_compartmentThreshold]
      decide
    rw [hTu]
    have hd₀ : exampleYangParams.d₀ = 1 := rfl
    rw [hd₀]
    fin_cases u
    · exact (degree_C_le : (C (2 : ZMod 5)).degree ≤ 0).trans_lt (by decide)
    · exact (degree_C_le : (C (3 : ZMod 5)).degree ≤ 0).trans_lt (by decide)
  degree_globalMask_lt := by
    have hT : exampleYangParams.globalDegreeThreshold = 4 := by
      simp only [YangParameters.globalDegreeThreshold_def, prefixDegreeSum_def,
        YangParameters.d_def, exampleYangParams, exampleModulus_natDegree,
        exampleCS_globalThreshold]
      decide
    have hd₀ : exampleYangParams.d₀ = 1 := rfl
    rw [hT, hd₀]
    have hdeg1 : (X + C (1 : ZMod 5)).degree ≤ 1 :=
      (degree_add_le X (C 1)).trans (max_le degree_X_le (degree_C_le.trans (by decide)))
    exact hdeg1.trans_lt (by decide)

/-- All components of `exampleYangDeal` (secret, pieces, global piece, compartment masks, and
global mask) are strictly nonzero. -/
theorem exampleYangDeal_nonzero_components :
    exampleYangDeal.secret ≠ 0 ∧
      (∀ u : Fin 2, exampleYangDeal.piecePoly u ≠ 0) ∧
      exampleYangDeal.globalPiecePoly ≠ 0 ∧
      (∀ u : Fin 2, exampleYangDeal.compartmentMask u ≠ 0) ∧
      exampleYangDeal.globalMask ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact C_ne_zero.mpr (by decide)
  · intro u
    fin_cases u <;> exact C_ne_zero.mpr (by decide)
  · rw [YangDeal.globalPiecePoly_def, YangParameters.m₀_def]
    have hsum :
        (∑ u : Fin 2, exampleYangDeal.piecePoly u) = C 1 + C 2 := by
      rw [Fin.sum_univ_two]
      rfl
    have hsub : (C (4 : ZMod 5) - (C 1 + C 2) : (ZMod 5)[X]) = C 1 := by
      rw [← map_add, ← map_sub]
      congr 1
    have hcalc :
        ((C (4 : ZMod 5) - (C 1 + C 2)) : (ZMod 5)[X]) % (X ^ 1) = C 1 := by
      rw [hsub, pow_one]
      exact mod_eq_self_of_degree_lt (degree_C_le.trans_lt (by simp))
    change (exampleYangDeal.secret - ∑ u : Fin 2, exampleYangDeal.piecePoly u) %
      (X ^ exampleYangParams.d₀) ≠ 0
    rw [hsum]
    change (C (4 : ZMod 5) - (C 1 + C 2)) % (X ^ 1) ≠ 0
    rw [hcalc]
    exact C_ne_zero.mpr (by decide)
  · intro u
    fin_cases u <;> exact C_ne_zero.mpr (by decide)
  · intro h0
    have h1 := congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 1) h0
    simp [exampleYangDeal, coeff_one] at h1

/-- **Joint intended-domain non-vacuity theorem over $\mathbb{F}_5[x]$**:
on the concrete non-degenerate $\mathbb{F}_5[x]$ scheme `exampleYangParams`, all three unauthorized
attack regimes of Theorem 1 and Corollary 1(i)–(iii) and the single-participant break of Remark 1
hold simultaneously, and the scheme refutes `BlocksUnauthorizedReconstruction`, `IsNoDiscarding`,
`HasUniformPrivacy`, and `IsPerfectIdeal`. -/
theorem exampleYangParams_all_three_unauthorized_attacks :
    (∃ B₁ ∉ exampleYangParams.cs.toAccessStructure,
      exampleYangParams.cs.globalThreshold ≤ B₁.card ∧
        exampleYangParams.CanReconstructWithPublicBoard B₁ ∧
        exampleYangParams.yangSecretSharingScheme.CanReconstruct B₁) ∧
    (∃ B₂ ∉ exampleYangParams.cs.toAccessStructure,
      (exampleYangParams.cs.compartmentThreshold 0 ≤
          (B₂ ∩ exampleYangParams.cs.compartment 0).card ∧
        exampleYangParams.cs.globalThreshold ≤
          (B₂ \ exampleYangParams.cs.compartment 0).card +
            exampleYangParams.cs.compartmentSize 0) ∧
        exampleYangParams.CanReconstructWithPublicBoard B₂ ∧
        exampleYangParams.yangSecretSharingScheme.CanReconstruct B₂) ∧
    (∃ B₃ ∉ exampleYangParams.cs.toAccessStructure,
      (exampleYangParams.cs.globalThreshold ≤ exampleYangParams.cs.compartmentSize 0 ∧
        exampleYangParams.cs.compartmentThreshold 0 ≤ B₃.card) ∧
        exampleYangParams.CanReconstructWithPublicBoard B₃ ∧
        exampleYangParams.yangSecretSharingScheme.CanReconstruct B₃) ∧
    (∀ θ : Fin 4,
      exampleYangParams.CanReconstructWithPublicBoard {θ} ∧
        exampleYangParams.yangSecretSharingScheme.CanReconstruct {θ}) ∧
    ¬ exampleYangParams.yangSecretSharingScheme.BlocksUnauthorizedReconstruction ∧
    ¬ exampleYangParams.yangSecretSharingScheme.IsNoDiscarding ∧
    ¬ exampleYangParams.yangSecretSharingScheme.HasUniformPrivacy ∧
    ¬ exampleYangParams.yangSecretSharingScheme.IsPerfectIdeal := by
  have h1 :
      exampleYangParams.cs.globalThreshold ≤
        4 - exampleYangParams.cs.compartmentSize 0 +
          exampleYangParams.cs.compartmentThreshold 0 - 1 := by
    change exampleCS.globalThreshold ≤
      4 - exampleCS.compartmentSize 0 + exampleCS.compartmentThreshold 0 - 1
    rw [exampleCS_globalThreshold, exampleCS_compartmentSize, exampleCS_compartmentThreshold]
  have h2 :
      exampleYangParams.cs.compartmentThreshold 0 <
        exampleYangParams.cs.compartmentSize 0 := by
    change exampleCS.compartmentThreshold 0 < exampleCS.compartmentSize 0
    rw [exampleCS_compartmentThreshold, exampleCS_compartmentSize]
    decide
  have h3 :
      exampleYangParams.cs.globalThreshold ≤
        exampleYangParams.cs.compartmentSize 0 := by
    change exampleCS.globalThreshold ≤ exampleCS.compartmentSize 0
    rw [exampleCS_globalThreshold, exampleCS_compartmentSize]
  have htu : exampleYangParams.cs.compartmentThreshold 0 = 1 :=
    exampleCS_compartmentThreshold 0
  obtain ⟨B₁, _, hB₁_unauth, hB₁_cond, hB₁_pub⟩ := exampleYangParams.corollary1_i h1
  obtain ⟨B₂, _, hB₂_unauth, hB₂_cond, hB₂_pub⟩ := exampleYangParams.corollary1_ii h2
  obtain ⟨B₃, _, _, hB₃_unauth, hB₃_cond, hB₃_pub⟩ := exampleYangParams.corollary1_iii h3
  have hB₁_sch := exampleYangParams.theorem1_canReconstruct (Or.inl hB₁_cond)
  have hB₂_sch := exampleYangParams.theorem1_canReconstruct (Or.inr (Or.inl ⟨0, hB₂_cond⟩))
  have hB₃_sch := exampleYangParams.theorem1_canReconstruct (Or.inr (Or.inr ⟨0, hB₃_cond⟩))
  have hinsec := exampleYangParams.corollary1_insecure_of_exists_lt ⟨0, h2⟩
  have hnot_pi := exampleYangParams.corollary1_not_isPerfectIdeal ⟨0, h2⟩
  exact ⟨⟨B₁, hB₁_unauth, hB₁_cond, hB₁_pub, hB₁_sch⟩,
    ⟨B₂, hB₂_unauth, hB₂_cond, hB₂_pub, hB₂_sch⟩,
    ⟨B₃, hB₃_unauth, hB₃_cond, hB₃_pub, hB₃_sch⟩,
    fun θ ↦ ⟨exampleYangParams.remark1_single_participant h3 htu θ,
      exampleYangParams.remark1_single_participant_scheme h3 htu θ⟩,
    hinsec.2.1, hinsec.2.2.1, hinsec.2.2.2, hnot_pi⟩

/-! ### 2. Concrete $\mathbb{F}_3[x]$ Witness Distinguishing `B = ∅` Public-Board Recovery -/

/-- Prime fact instance for $p = 3$ so that $\mathbb{F}_3 = \mathrm{ZMod}\, 3$ is a field. -/
local instance instFactPrimeThree : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

/-- Four pairwise coprime quadratic moduli in $\mathbb{F}_3[x]$ coprime to $x$:
$(x - 1)^2, (x + 1)^2, x^2 + 1, x^2 + x + 2$. -/
@[expose] noncomputable def exampleZMod3Modulus (θ : Fin 4) : (ZMod 3)[X] :=
  match θ with
  | 0 => (X - C 1) ^ 2
  | 1 => (X + C 1) ^ 2
  | 2 => X ^ 2 + C 1
  | 3 => X ^ 2 + X + C 2

private noncomputable def exampleZMod3Base (θ : Fin 4) : (ZMod 3)[X] :=
  match θ with
  | 0 => X - C 1
  | 1 => X + C 1
  | 2 => X ^ 2 + C 1
  | 3 => X ^ 2 + X + C 2

private theorem three_eq_zero_zmod3_poly : (3 : (ZMod 3)[X]) = 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [← map_ofNat C 3, h3, map_zero]

private theorem exampleZMod3Base_pairwise_coprime :
    Pairwise (fun i j : Fin 4 ↦ IsCoprime (exampleZMod3Base i) (exampleZMod3Base j)) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := three_eq_zero_zmod3_poly
  have hC1 : (C (1 : ZMod 3)) = 1 := map_one C
  have hC2 : (C (2 : ZMod 3)) = 2 := map_ofNat C 2
  have h01 : IsCoprime (exampleZMod3Base 0) (exampleZMod3Base 1) := by
    refine ⟨1, 2, ?_⟩
    dsimp [exampleZMod3Base]
    rw [hC1]
    calc
      1 * (X - 1) + 2 * (X + 1) = (3 : (ZMod 3)[X]) * X + 1 := by ring
      _ = 1 := by rw [h3, zero_mul, zero_add]
  have h02 : IsCoprime (exampleZMod3Base 0) (exampleZMod3Base 2) := by
    refine ⟨X + C 1, 2, ?_⟩
    dsimp [exampleZMod3Base]
    rw [hC1]
    calc
      (X + 1) * (X - 1) + 2 * (X ^ 2 + 1) = (3 : (ZMod 3)[X]) * X ^ 2 + 1 := by ring
      _ = 1 := by rw [h3, zero_mul, zero_add]
  have h03 : IsCoprime (exampleZMod3Base 0) (exampleZMod3Base 3) := by
    refine ⟨-(X + C 2), 1, ?_⟩
    dsimp [exampleZMod3Base]
    rw [hC1, hC2]
    calc
      -(X + 2) * (X - 1) + 1 * (X ^ 2 + X + 2) = (3 : (ZMod 3)[X]) + 1 := by ring
      _ = 1 := by rw [h3, zero_add]
  have h12 : IsCoprime (exampleZMod3Base 1) (exampleZMod3Base 2) := by
    refine ⟨X - C 1, 2, ?_⟩
    dsimp [exampleZMod3Base]
    rw [hC1]
    calc
      (X - 1) * (X + 1) + 2 * (X ^ 2 + 1) = (3 : (ZMod 3)[X]) * X ^ 2 + 1 := by ring
      _ = 1 := by rw [h3, zero_mul, zero_add]
  have h13 : IsCoprime (exampleZMod3Base 1) (exampleZMod3Base 3) := by
    refine ⟨X, 2, ?_⟩
    dsimp [exampleZMod3Base]
    rw [hC1, hC2]
    calc
      X * (X + 1) + 2 * (X ^ 2 + X + 2) =
          (3 : (ZMod 3)[X]) * X ^ 2 + (3 : (ZMod 3)[X]) * X + (3 : (ZMod 3)[X]) + 1 := by ring
      _ = 1 := by rw [h3]; ring
  have h23 : IsCoprime (exampleZMod3Base 2) (exampleZMod3Base 3) := by
    refine ⟨-X, X - C 1, ?_⟩
    dsimp [exampleZMod3Base]
    rw [hC1, hC2]
    calc
      -X * (X ^ 2 + 1) + (X - 1) * (X ^ 2 + X + 2) = -(3 : (ZMod 3)[X]) + 1 := by ring
      _ = 1 := by rw [h3, neg_zero, zero_add]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h02
  · exact h03
  · exact h01.symm
  · exact False.elim (hij rfl)
  · exact h12
  · exact h13
  · exact h02.symm
  · exact h12.symm
  · exact False.elim (hij rfl)
  · exact h23
  · exact h03.symm
  · exact h13.symm
  · exact h23.symm
  · exact False.elim (hij rfl)

private theorem exampleZMod3Modulus_natDegree (θ : Fin 4) :
    (exampleZMod3Modulus θ).natDegree = 2 := by
  fin_cases θ
  · change ((X - C (1 : ZMod 3)) ^ 2).natDegree = 2
    rw [(monic_X_sub_C (1 : ZMod 3)).natDegree_pow, natDegree_X_sub_C, mul_one]
  · change ((X + C (1 : ZMod 3)) ^ 2).natDegree = 2
    rw [(monic_X_add_C (1 : ZMod 3)).natDegree_pow, natDegree_X_add_C, mul_one]
  · change (X ^ 2 + C (1 : ZMod 3)).natDegree = 2
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  · change (X ^ 2 + X + C (2 : ZMod 3)).natDegree = 2
    have h1 : (X + C (2 : ZMod 3)).natDegree < (X ^ 2 : (ZMod 3)[X]).natDegree := by
      rw [natDegree_X_add_C, natDegree_X_pow]
      decide
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

/-- Concrete parameters `YangParameters 4 2 (ZMod 3)` over $\mathbb{F}_3[x]$ with $q = 2$,
$n_0 = n_1 = 2$, $t = 2$, $(q + 1 : \mathbb{F}_3) = 0$, and quadratic moduli
`exampleZMod3Modulus`. -/
@[expose] noncomputable def exampleZMod3Params : YangParameters 4 2 (ZMod 3) where
  cs := exampleCS
  two_le_q := le_rfl
  d₀ := 1
  m := exampleZMod3Modulus
  one_le_d₀ := le_rfl
  pairwise_coprime_m := by
    intro i j hij
    have hbase := exampleZMod3Base_pairwise_coprime hij
    fin_cases i <;> fin_cases j <;>
      dsimp [exampleZMod3Modulus, exampleZMod3Base] at *
    · exact False.elim (hij rfl)
    · exact hbase.pow_left.pow_right
    · exact hbase.pow_left
    · exact hbase.pow_left
    · exact hbase.pow_left.pow_right
    · exact False.elim (hij rfl)
    · exact hbase.pow_left
    · exact hbase.pow_left
    · exact hbase.pow_right
    · exact hbase.pow_right
    · exact False.elim (hij rfl)
    · exact hbase
    · exact hbase.pow_right
    · exact hbase.pow_right
    · exact hbase
    · exact False.elim (hij rfl)
  coprime_X_pow_m := by
    intro θ
    have h3 : (3 : (ZMod 3)[X]) = 0 := three_eq_zero_zmod3_poly
    have hC1 : (C (1 : ZMod 3)) = 1 := map_one C
    have hC2 : (C (2 : ZMod 3)) = 2 := map_ofNat C 2
    fin_cases θ <;> dsimp [exampleZMod3Modulus]
    · have h : IsCoprime ((X : (ZMod 3)[X]) ^ 1) (X - C 1) :=
        ⟨1, -1, by rw [hC1]; ring⟩
      exact h.pow_right
    · have h : IsCoprime ((X : (ZMod 3)[X]) ^ 1) (X + C 1) :=
        ⟨-1, 1, by rw [hC1]; ring⟩
      exact h.pow_right
    · exact ⟨-X, 1, by rw [hC1]; ring⟩
    · refine ⟨X + 1, 2, ?_⟩
      rw [hC2]
      calc
        (X + 1) * X ^ 1 + 2 * (X ^ 2 + X + 2) =
            (3 : (ZMod 3)[X]) * X ^ 2 + (3 : (ZMod 3)[X]) * X + (3 : (ZMod 3)[X]) + 1 := by ring
        _ = 1 := by rw [h3]; ring
  d₀_le_natDegree_m := fun θ ↦ by rw [exampleZMod3Modulus_natDegree θ]; decide
  monotone_natDegree_m := fun θ₁ θ₂ _ ↦ by
    dsimp only
    rw [exampleZMod3Modulus_natDegree θ₁, exampleZMod3Modulus_natDegree θ₂]
  compartment_degree_ineq := by
    intro i
    simp only [suffixDegreeSum_def, prefixDegreeSum_def, exampleZMod3Modulus_natDegree,
      exampleCS_compartmentThreshold]
    decide
  global_degree_ineq := by
    simp only [suffixDegreeSum_def, prefixDegreeSum_def, exampleZMod3Modulus_natDegree,
      exampleCS_globalThreshold]
    decide

/-- Concrete deal `YangDeal exampleZMod3Params` over $\mathbb{F}_3[x]$ with nonzero secret
$s(x) = 2$. -/
@[expose] noncomputable def exampleZMod3Deal : YangDeal exampleZMod3Params where
  secret := C 2
  piecePoly := fun _ ↦ C 1
  compartmentMask := fun _ ↦ C 1
  globalMask := X + C 1
  degree_secret_lt :=
    (degree_C_le : (C (2 : ZMod 3)).degree ≤ 0).trans_lt
      (WithBot.coe_lt_coe.mpr (by decide : 0 < exampleZMod3Params.d₀))
  degree_piecePoly_lt := fun _ ↦
    (degree_C_le : (C (1 : ZMod 3)).degree ≤ 0).trans_lt
      (WithBot.coe_lt_coe.mpr (by decide : 0 < exampleZMod3Params.d₀))
  degree_compartmentMask_lt := by
    intro u
    have hTu : exampleZMod3Params.compartmentDegreeThreshold u = 2 := by
      simp only [YangParameters.compartmentDegreeThreshold_def, prefixDegreeSum_def,
        YangParameters.d_def, exampleZMod3Params, exampleZMod3Modulus_natDegree,
        exampleCS_compartmentThreshold]
      decide
    rw [hTu]
    have hd₀ : exampleZMod3Params.d₀ = 1 := rfl
    rw [hd₀]
    exact (degree_C_le : (C (1 : ZMod 3)).degree ≤ 0).trans_lt (by decide)
  degree_globalMask_lt := by
    have hT : exampleZMod3Params.globalDegreeThreshold = 4 := by
      simp only [YangParameters.globalDegreeThreshold_def, prefixDegreeSum_def,
        YangParameters.d_def, exampleZMod3Params, exampleZMod3Modulus_natDegree,
        exampleCS_globalThreshold]
      decide
    have hd₀ : exampleZMod3Params.d₀ = 1 := rfl
    rw [hT, hd₀]
    have hdeg1 : (X + C (1 : ZMod 3)).degree ≤ 1 :=
      (degree_add_le X (C 1)).trans (max_le degree_X_le (degree_C_le.trans (by decide)))
    exact hdeg1.trans_lt (by decide)

/-- On `exampleZMod3Params`, the empty coalition `∅` reconstructs $s(x)$ from the public board
alone (`CanReconstructWithPublicBoard ∅`), whereas `yangSecretSharingScheme.CanReconstruct ∅`
fails (and `exampleZMod3Deal` has nonzero secret). -/
theorem exampleZMod3Params_empty_publicBoard_vs_scheme :
    exampleZMod3Params.CanReconstructWithPublicBoard ∅ ∧
      ¬ exampleZMod3Params.yangSecretSharingScheme.CanReconstruct ∅ ∧
      exampleZMod3Deal.secret ≠ 0 := by
  refine ⟨?_, exampleZMod3Params.not_canReconstruct_yangSecretSharingScheme_empty, ?_⟩
  · refine exampleZMod3Params.canReconstructWithPublicBoard_empty_of_all_ge (by decide) ?_
    intro u
    change exampleCS.globalThreshold ≤ exampleCS.compartmentSize u
    rw [exampleCS_globalThreshold, exampleCS_compartmentSize]
  · exact C_ne_zero.mpr (by decide)

end Papers.arxiv_2610_06312
