module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie Cailler, Noé Delorme, Simon Perdrix,
   Sophie Tourret, "Towards Term-based Verification of Diagrammatic Equivalence",
   arXiv:2602.11035, https://arxiv.org/abs/2602.11035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11035.PermRules

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Termination, Confluence, and Completeness of `R₀` for Permutations (`PROP_∅`)

This module formalizes Propositions 5–6, Lemmas 5–6, and Theorem 2 (`main.tex:839-877`) of
*Towards Term-based Verification of Diagrammatic Equivalence* (`arXiv:2602.11035`), together with
full soundness and completeness of `PRO_{Σ₀, E₀} = PROP_∅` with respect to permutation semantics.

## Main definitions

* `alpha` and `gamma`: the additional termination measures from Figure 3 (`fig:quantities`,
  `main.tex:534-587`).

## Main results

* `perm_terminating` and `perm_terminating_pp`: Proposition 5 (`prop:permterminaison`,
  `main.tex:841-846`), `R₀` terminates (`Relation.Terminating`).
* `interp_preserved`: Lemma 5 (`lem:cfispreserved`, `main.tex:848-853`),
  `t₁ →*_{R₀} t₂ → ⟦t₁⟧ = ⟦t₂⟧`.
* `isCanonicalForm_of_permNormal`: Lemma 6 (`lem:cfterminaison`, `main.tex:855-860`),
  `t ∈ ⟨Σ₀⟩^pp → t ↛_{R₀} → t ∈ ⟨Σ₀⟩^cf`.
* `perm_confluent`: Proposition 6 (`prop:permconfluence`, `main.tex:862-867`),
  `R₀` is confluent in `⟨Σ₀⟩^pp` (`Relation.Confluent`).
* `perm_eqv_of_interp_eq`: Theorem 2 (`th:swap`, `main.tex:871-876`),
  `⟦t₁⟧ = ⟦t₂⟧ → t₁ ↔*_{R₀} t₂` for any `t₁, t₂ ∈ ⟨Σ₀⟩^pp`.
* `permProEq_iff_interp_eq`: full soundness and completeness `PRO_{Σ₀, E₀} ⊢ t₁ = t₂ ↔ ⟦t₁⟧ = ⟦t₂⟧`.
-/

public section

namespace Papers.arxiv_2602_11035

universe u

private theorem symGen_raw (n m : ℕ) : (symGen n m).raw = .gen (n, m) := rfl

private theorem tobogganTerm_raw (d : ℕ) : (tobogganTerm d).raw = .gen (d - 1, 1) := rfl

/-! ### Termination measures `α`, `γ` and Proposition 5 (`prop:permterminaison`) -/

/-- The symmetry-complexity measure `α : ⟨Σ₀⟩ → ℕ` from Figure 3 (`fig:quantities`,
`main.tex:539-559`). -/
@[expose]
def alpha : RawTerm symSignature.Gen → ℕ
  | .id _ => 0
  | .gen g => g.1 * g.2 ^ 2 + 1
  | .seq u v => alpha u + alpha v
  | .par u v => alpha u + alpha v

/-- The identity-offset measure `γ : ⟨Σ⟩ → ℕ` from Figure 3 (`fig:quantities`,
`main.tex:539-559`). -/
@[expose]
def gamma {Gen : Type u} : RawTerm Gen → ℕ
  | .id n => n
  | .gen _ => 0
  | .seq u v => gamma u + gamma v
  | .par u v => gamma u + 2 * gamma v

private theorem alpha_tobogganLayer (k ℓ d : ℕ) (hd : 1 ≤ d) :
    alpha (tobogganLayer k ℓ d).raw = d := by
  rw [tobogganLayer_raw, layerRaw_eq, toboggan_eq]
  simp only [alpha]; omega

private theorem beta_tobogganLayer (k ℓ d : ℕ) :
    beta (tobogganLayer k ℓ d).raw = 200 := by
  rw [tobogganLayer_raw]
  exact beta_layerRaw k ℓ (toboggan d)

private theorem gamma_tobogganLayer (k ℓ d : ℕ) :
    gamma (tobogganLayer k ℓ d).raw = k + 4 * ℓ := by
  rw [tobogganLayer_raw, layerRaw_eq]
  simp only [gamma]; ring

private theorem delta_tobogganLayer (D k ℓ d : ℕ) :
    delta D (tobogganLayer k ℓ d).raw = (k : ℚ) := by
  rw [tobogganLayer_raw]
  exact delta_layerRaw D k ℓ (toboggan d)

private theorem commonRootRule_alpha_eq {t₁ t₂ : Term symSignature}
    (h : CommonRootRule symSignature t₁ t₂) : alpha t₁.raw = alpha t₂.raw := by
  cases h <;> simp [alpha, Nat.add_assoc]

private theorem permRootRule_measure {t₁ t₂ : Term symSignature} (h : PermRootRule t₁ t₂) :
    alpha t₂.raw < alpha t₁.raw ∨
    (alpha t₂.raw = alpha t₁.raw ∧ beta t₂.raw < beta t₁.raw) ∨
    (alpha t₂.raw = alpha t₁.raw ∧ beta t₂.raw = beta t₁.raw ∧ gamma t₂.raw < gamma t₁.raw) ∨
    (alpha t₂.raw = alpha t₁.raw ∧ beta t₂.raw = beta t₁.raw ∧ gamma t₂.raw = gamma t₁.raw ∧
      delta 2 t₂.raw < delta 2 t₁.raw ∧ ¬ t₁.raw.isId ∧ ¬ t₂.raw.isId) := by
  cases h with
  | common hc =>
    exact Or.inr (Or.inl ⟨(commonRootRule_alpha_eq hc).symm, commonRootRule_beta_lt hc⟩)
  | swap_zero_left n =>
    exact Or.inl (by simp [symGen_raw, alpha])
  | swap_zero_right n =>
    exact Or.inl (by simp [symGen_raw, alpha])
  | swap_reduce n m =>
    refine Or.inl ?_
    simp only [Term.raw_seq, Term.raw_par, Term.raw_id, symGen_raw, tobogganTerm_raw, alpha]
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    have hexp : (n + 1) * (m + 2) ^ 2 =
        (n + 1) * (m + 1) ^ 2 + (n + 1) * 1 ^ 2 + (n + 1) * (2 * m + 2) := by ring
    have hpos : 2 ≤ (n + 1) * (2 * m + 2) := by nlinarith
    omega
  | layer_nat k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch _ hlt =>
    have hm : k₁ + d₁ + ℓ₁ = k₂ + d₂ + ℓ₂ := by
      simpa [tobogganLayer_cod (show 1 ≤ d₁ by omega),
        tobogganLayer_dom (show 1 ≤ d₂ by omega)] using hmatch
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
    · simp only [Term.raw_seq, alpha, alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ by omega),
        alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ by omega)]; omega
    · simp only [Term.raw_seq, beta_seq, beta_tobogganLayer]
    · simp only [Term.raw_seq, gamma, gamma_tobogganLayer]; omega
  | layer_nat_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ t hd₁ hd₂ hmatch _ _ hlt =>
    have hm : k₁ + d₁ + ℓ₁ = k₂ + d₂ + ℓ₂ := by
      simpa [tobogganLayer_cod (show 1 ≤ d₁ by omega),
        tobogganLayer_dom (show 1 ≤ d₂ by omega)] using hmatch
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
    · simp only [Term.raw_seq, alpha, alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ by omega),
        alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ by omega)]; omega
    · simp only [Term.raw_seq, beta_seq, beta_tobogganLayer]
    · simp only [Term.raw_seq, gamma, gamma_tobogganLayer]; omega
  | layer_con k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ _ _ _ _ =>
    refine Or.inl ?_
    simp only [Term.raw_seq, alpha,
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ - 1 by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ - 1 by omega)]
    omega
  | layer_con_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ t hd₁ hd₂ _ _ _ _ _ =>
    refine Or.inl ?_
    simp only [Term.raw_seq, alpha,
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ - 1 by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ - 1 by omega)]
    omega
  | layer_fus k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ _ _ =>
    refine Or.inl ?_
    simp only [Term.raw_seq, alpha,
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ + d₂ - 1 by omega)]
    omega
  | layer_fus_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ t hd₁ hd₂ _ _ _ =>
    refine Or.inl ?_
    simp only [Term.raw_seq, alpha,
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ by omega),
      alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ + d₂ - 1 by omega)]
    omega
  | layer_com k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ _ hge =>
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, by simp, by simp⟩))
    · simp only [Term.raw_seq, alpha, alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ by omega),
        alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ by omega)]; omega
    · simp only [Term.raw_seq, beta_seq, beta_tobogganLayer]
    · simp only [Term.raw_seq, gamma, gamma_tobogganLayer]; omega
    · simp only [Term.raw_seq, delta_seq, delta_tobogganLayer]
      have hlt : (k₂ : ℚ) < (k₁ : ℚ) := by exact_mod_cast (show k₂ < k₁ by omega)
      linarith
  | layer_com_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ t hd₁ hd₂ _ _ hge =>
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, by simp, by simp⟩))
    · simp only [Term.raw_seq, alpha, alpha_tobogganLayer _ _ _ (show 1 ≤ d₁ by omega),
        alpha_tobogganLayer _ _ _ (show 1 ≤ d₂ by omega)]; omega
    · simp only [Term.raw_seq, beta_seq, beta_tobogganLayer]
    · simp only [Term.raw_seq, gamma, gamma_tobogganLayer]; omega
    · simp only [Term.raw_seq, delta_seq, delta_tobogganLayer]
      have hlt : (k₂ : ℚ) < (k₁ : ℚ) := by exact_mod_cast (show k₂ < k₁ by omega)
      linarith

private theorem permStep_measure {t₁ t₂ : Term symSignature} (h : PermStep t₁ t₂) :
    alpha t₂.raw < alpha t₁.raw ∨
    (alpha t₂.raw = alpha t₁.raw ∧ beta t₂.raw < beta t₁.raw) ∨
    (alpha t₂.raw = alpha t₁.raw ∧ beta t₂.raw = beta t₁.raw ∧ gamma t₂.raw < gamma t₁.raw) ∨
    (alpha t₂.raw = alpha t₁.raw ∧ beta t₂.raw = beta t₁.raw ∧ gamma t₂.raw = gamma t₁.raw ∧
      delta 2 t₂.raw < delta 2 t₁.raw ∧ ¬ t₁.raw.isId ∧ ¬ t₂.raw.isId) := by
  induction h with
  | root hr => exact permRootRule_measure hr
  | @seq_left u₁ u₂ v _ _ _ ih =>
    rcases ih with hα | ⟨hα, hβ⟩ | ⟨hα, hβ, hγ⟩ | ⟨hα, hβ, hγ, hδ, _, _⟩
    · exact Or.inl (by simp only [Term.raw_seq, alpha]; omega)
    · exact Or.inr (Or.inl ⟨by simp only [Term.raw_seq, alpha]; omega,
        by simp only [Term.raw_seq, beta_seq]; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp only [Term.raw_seq, alpha]; omega,
        by simp only [Term.raw_seq, beta_seq, hβ], by simp only [Term.raw_seq, gamma]; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp only [Term.raw_seq, alpha]; omega,
        by simp only [Term.raw_seq, beta_seq, hβ], by simp only [Term.raw_seq, gamma, hγ],
        by simp only [Term.raw_seq, delta_seq]; linarith, by simp, by simp⟩))
  | @seq_right u v₁ v₂ _ _ _ ih =>
    rcases ih with hα | ⟨hα, hβ⟩ | ⟨hα, hβ, hγ⟩ | ⟨hα, hβ, hγ, hδ, _, _⟩
    · exact Or.inl (by simp only [Term.raw_seq, alpha]; omega)
    · exact Or.inr (Or.inl ⟨by simp only [Term.raw_seq, alpha]; omega,
        by simp only [Term.raw_seq, beta_seq]; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp only [Term.raw_seq, alpha]; omega,
        by simp only [Term.raw_seq, beta_seq, hβ], by simp only [Term.raw_seq, gamma]; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp only [Term.raw_seq, alpha]; omega,
        by simp only [Term.raw_seq, beta_seq, hβ], by simp only [Term.raw_seq, gamma, hγ],
        by simp only [Term.raw_seq, delta_seq]; linarith, by simp, by simp⟩))
  | @par_left u₁ u₂ v _ ih =>
    have hv := beta_ge_two v.raw
    rcases ih with hα | ⟨hα, hβ⟩ | ⟨hα, hβ, hγ⟩ | ⟨hα, hβ, hγ, hδ, hni1, hni2⟩
    · exact Or.inl (by simp only [Term.raw_par, alpha]; omega)
    · refine Or.inr (Or.inl ⟨by simp only [Term.raw_par, alpha]; omega, ?_⟩)
      simp only [Term.raw_par, beta_par]
      have hsq : beta u₂.raw ^ 2 < beta u₁.raw ^ 2 := by nlinarith
      nlinarith
    · exact Or.inr (Or.inr (Or.inl ⟨by simp only [Term.raw_par, alpha]; omega,
        by simp only [Term.raw_par, beta_par, hβ], by simp only [Term.raw_par, gamma]; omega⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨by simp only [Term.raw_par, alpha]; omega,
        by simp only [Term.raw_par, beta_par, hβ], by simp only [Term.raw_par, gamma, hγ], ?_,
        by simp, by simp⟩))
      rw [Term.raw_par, Term.raw_par, delta_par_of_not_isId 2 hni1, delta_par_of_not_isId 2 hni2]
      linarith
  | @par_right u v₁ v₂ _ ih =>
    have hu := beta_ge_two u.raw
    rcases ih with hα | ⟨hα, hβ⟩ | ⟨hα, hβ, hγ⟩ | ⟨hα, hβ, hγ, hδ, _, _⟩
    · exact Or.inl (by simp only [Term.raw_par, alpha]; omega)
    · refine Or.inr (Or.inl ⟨by simp only [Term.raw_par, alpha]; omega, ?_⟩)
      simp only [Term.raw_par, beta_par]
      have hpos : 0 < beta u.raw ^ 2 := by nlinarith
      nlinarith
    · exact Or.inr (Or.inr (Or.inl ⟨by simp only [Term.raw_par, alpha]; omega,
        by simp only [Term.raw_par, beta_par, hβ], by simp only [Term.raw_par, gamma]; omega⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨by simp only [Term.raw_par, alpha]; omega,
        by simp only [Term.raw_par, beta_par, hβ], by simp only [Term.raw_par, gamma, hγ], ?_,
        by simp, by simp⟩))
      rw [Term.raw_par, Term.raw_par]
      cases hu' : u.raw with
      | id n => rw [delta_par_id, delta_par_id]; linarith
      | gen g =>
        rw [delta_par_of_not_isId 2 (RawTerm.isId_gen g),
          delta_par_of_not_isId 2 (RawTerm.isId_gen g)]
        linarith
      | seq a b =>
        rw [delta_par_of_not_isId 2 (RawTerm.isId_seq a b),
          delta_par_of_not_isId 2 (RawTerm.isId_seq a b)]
        linarith
      | par a b =>
        rw [delta_par_of_not_isId 2 (RawTerm.isId_par a b),
          delta_par_of_not_isId 2 (RawTerm.isId_par a b)]
        linarith

private abbrev PermMeasure := ℕ × (ℕ × (ℕ × ℕ))

private def permLex : PermMeasure → PermMeasure → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

private theorem permLex_wf : WellFounded permLex :=
  WellFounded.prod_lex Nat.lt_wfRel.wf
    (WellFounded.prod_lex Nat.lt_wfRel.wf
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))

private def permMeasure (t : Term symSignature) : PermMeasure :=
  (alpha t.raw, beta t.raw, gamma t.raw, deltaNat 2 (beta t.raw) t.raw)

/-- **Proposition 5** (`prop:permterminaison`, `main.tex:841-846`):
The permutation rewriting system `R₀` terminates on all terms `⟨Σ₀⟩`. -/
theorem perm_terminating : Relation.Terminating PermStep := by
  refine Subrelation.wf (r := InvImage permLex permMeasure) ?_ (InvImage.wf permMeasure permLex_wf)
  intro t₂ t₁ hstep
  change permLex (permMeasure t₂) (permMeasure t₁)
  rcases permStep_measure hstep with hα | ⟨hα, hβ⟩ | ⟨hα, hβ, hγ⟩ | ⟨hα, hβ, hγ, hδ, _, _⟩
  · exact Prod.Lex.left _ _ hα
  · unfold permMeasure permLex; rw [hα]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ hβ)
  · unfold permMeasure permLex; rw [hα, hβ]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hγ))
  · have h2pos : (0 : ℚ) < (2 : ℚ) ^ beta t₁.raw := pow_pos (by norm_num) _
    have hnat_lt : deltaNat 2 (beta t₂.raw) t₂.raw < deltaNat 2 (beta t₁.raw) t₁.raw := by
      rw [hβ]
      have hq : (deltaNat 2 (beta t₁.raw) t₂.raw : ℚ) < (deltaNat 2 (beta t₁.raw) t₁.raw : ℚ) := by
        rw [deltaNat_cast_eq (by decide) (le_of_eq hβ), deltaNat_cast_eq (by decide) le_rfl]
        exact mul_lt_mul_of_pos_right hδ h2pos
      exact_mod_cast hq
    unfold permMeasure permLex; rw [hα, hβ, hγ]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (by simpa [hβ] using hnat_lt)))

/-- Restriction of Proposition 5 to preprocessed terms `⟨Σ₀⟩^pp`. -/
theorem perm_terminating_pp : Relation.Terminating PermStepPP :=
  InvImage.wf PreprocessedTerm.toTerm perm_terminating

/-! ### Lemma 5 (`lem:cfispreserved`, `main.tex:848-853`): Invariance of `⟦·⟧` under `R₀` -/

private theorem evalWire_lt_dom {u : RawTerm symSignature.Gen} (hu : u.WellFormed symSignature)
    {i : ℕ} (hi : i < u.dom symSignature) : evalWire u i < u.dom symSignature := by
  have hv := interpPerm_val_eq_evalWire u hu ⟨i, hi⟩
  rw [← hv]
  exact (interpPerm u hu ⟨i, hi⟩).isLt

private theorem evalWire_commonRootRule {t₁ t₂ : Term symSignature}
    (h : CommonRootRule symSignature t₁ t₂) {i : ℕ} (hi : i < t₁.dom) :
    evalWire t₁.raw i = evalWire t₂.raw i := by
  cases h with
  | seq_assoc _ _ _ _ _ => rfl
  | par_assoc t u v =>
    simp only [Term.raw_par, evalWire_par, RawTerm.dom_par]
    by_cases h1 : i < t.raw.dom symSignature
    · have h2 : i < t.raw.dom symSignature + u.raw.dom symSignature := by omega
      simp [h1, h2]
    · by_cases h2 : i < t.raw.dom symSignature + u.raw.dom symSignature
      · have h3 : i - t.raw.dom symSignature < u.raw.dom symSignature := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ i - t.raw.dom symSignature < u.raw.dom symSignature := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        have hsub : i - t.raw.dom symSignature - u.raw.dom symSignature =
            i - (t.raw.dom symSignature + u.raw.dom symSignature) := by omega
        rw [hsub]; omega
  | seq_id_left _ => rfl
  | seq_id_right _ => rfl
  | id_par_id n _ =>
    simp only [Term.raw_par, Term.raw_id, evalWire_par, evalWire_id, RawTerm.dom_id]
    by_cases h1 : i < n
    · simp [h1]
    · simp [h1]; omega
  | id_par_id_ctx n m _ =>
    simp only [Term.raw_par, Term.raw_id, evalWire_par, evalWire_id, RawTerm.dom_id]
    by_cases h1 : i < n
    · have h2 : i < n + m := by omega
      simp [h1, h2]
    · by_cases h2 : i < n + m
      · have h3 : i - n < m := by omega
        simp [h1, h2, h3]; omega
      · have h3 : ¬ i - n < m := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        have hsub : i - n - m = i - (n + m) := by omega
        rw [hsub]; omega
  | par_split u v _ _ =>
    have huc : u.cod = u.raw.dom symSignature := u.sym_dom_eq_cod.symm
    simp only [Term.raw_par, Term.raw_seq, Term.raw_id, evalWire_par, evalWire_seq, evalWire_id,
      RawTerm.dom_id, huc]
    by_cases h1 : i < u.raw.dom symSignature
    · have hlt : evalWire u.raw i < u.raw.dom symSignature := evalWire_lt_dom u.wf h1
      simp [h1, hlt]
    · have hge : ¬ u.raw.dom symSignature + (i - u.raw.dom symSignature) <
          u.raw.dom symSignature := by omega
      simp only [h1, ↓reduceIte]
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
  | id_par_seq n u _ _ =>
    simp only [Term.raw_par, Term.raw_seq, Term.raw_id, evalWire_par, evalWire_seq, evalWire_id,
      RawTerm.dom_id]
    by_cases h1 : i < n
    · simp [h1]
    · have hge : ¬ n + evalWire u.raw (i - n) < n := by omega
      simp only [h1, hge, ↓reduceIte, Nat.add_sub_cancel_left]
  | seq_par_id u v hmatch _ =>
    have huc : u.raw.dom symSignature = v.raw.dom symSignature :=
      (sym_dom_eq_cod u.wf).trans hmatch
    simp only [Term.raw_par, Term.raw_seq, Term.raw_id, evalWire_par, evalWire_seq, evalWire_id,
      RawTerm.dom_seq]
    by_cases h1 : i < u.raw.dom symSignature
    · have hlt : evalWire u.raw i < v.raw.dom symSignature := huc ▸ evalWire_lt_dom u.wf h1
      simp [h1, hlt]
    · have hge : ¬ u.raw.dom symSignature + (i - u.raw.dom symSignature) <
          v.raw.dom symSignature := by omega
      simp only [h1, hge, ↓reduceIte]
      have hsub : u.raw.dom symSignature + (i - u.raw.dom symSignature) -
          v.raw.dom symSignature = i - u.raw.dom symSignature := by omega
      rw [hsub, huc]

private theorem evalWire_tob_lt {k ℓ d i : ℕ} (hd : 1 ≤ d) (h : i < k) :
    evalWire (layerRaw k ℓ (toboggan d)) i = i := by
  simp only [evalWire_tobogganLayer hd, h, ↓reduceIte]

private theorem evalWire_tob_mid {k ℓ d i : ℕ} (hd : 1 ≤ d) (h1 : k ≤ i) (h2 : i + 1 < k + d) :
    evalWire (layerRaw k ℓ (toboggan d)) i = i + 1 := by
  simp only [evalWire_tobogganLayer hd, show ¬ i < k by omega, h2, ↓reduceIte]

private theorem evalWire_tob_top {k ℓ d i : ℕ} (hd : 1 ≤ d) (h : i + 1 = k + d) :
    evalWire (layerRaw k ℓ (toboggan d)) i = k := by
  simp only [evalWire_tobogganLayer hd, show ¬ i < k by omega, h, Nat.lt_irrefl, ↓reduceIte]

private theorem evalWire_tob_ge {k ℓ d i : ℕ} (hd : 1 ≤ d) (h : k + d ≤ i) :
    evalWire (layerRaw k ℓ (toboggan d)) i = i := by
  simp only [evalWire_tobogganLayer hd, show ¬ i < k by omega, show ¬ i + 1 < k + d by omega,
    show ¬ i + 1 = k + d by omega, ↓reduceIte]

private theorem evalWire_layer_nat (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hle : k₂ ≤ k₁) (hlt : k₁ + d₁ < k₂ + d₂) (i : ℕ) :
    evalWire (layerRaw k₂ ℓ₂ (toboggan d₂)) (evalWire (layerRaw k₁ ℓ₁ (toboggan d₁)) i) =
      evalWire (layerRaw (k₁ + 1) (ℓ₁ - 1) (toboggan d₁))
        (evalWire (layerRaw k₂ ℓ₂ (toboggan d₂)) i) := by
  have h1d : 1 ≤ d₁ := by omega
  have h2d : 1 ≤ d₂ := by omega
  by_cases h1 : i < k₂
  · rw [evalWire_tob_lt h1d (by omega), evalWire_tob_lt h2d h1, evalWire_tob_lt h1d (by omega)]
  · by_cases h2 : i < k₁
    · rw [evalWire_tob_lt h1d h2, evalWire_tob_mid h2d (by omega) (by omega),
        evalWire_tob_lt h1d (by omega)]
    · by_cases h3 : i + 1 < k₁ + d₁
      · rw [evalWire_tob_mid h1d (by omega) h3, evalWire_tob_mid h2d (by omega) (by omega),
          evalWire_tob_mid h2d (by omega) (by omega), evalWire_tob_mid h1d (by omega) (by omega)]
      · by_cases h4 : i + 1 = k₁ + d₁
        · rw [evalWire_tob_top h1d h4, evalWire_tob_mid h2d hle (by omega),
            evalWire_tob_mid h2d (by omega) (by omega), evalWire_tob_top h1d (by omega)]
        · by_cases h5 : i + 1 < k₂ + d₂
          · rw [evalWire_tob_ge h1d (by omega), evalWire_tob_mid h2d (by omega) h5,
              evalWire_tob_ge h1d (by omega)]
          · by_cases h6 : i + 1 = k₂ + d₂
            · rw [evalWire_tob_ge h1d (by omega), evalWire_tob_top h2d h6,
                evalWire_tob_lt h1d (by omega)]
            · rw [evalWire_tob_ge h1d (by omega), evalWire_tob_ge h2d (by omega),
                evalWire_tob_ge h1d (by omega)]

private theorem evalWire_layer_con (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hle1 : k₂ ≤ k₁) (hle2 : k₂ + d₂ ≤ k₁ + d₁) (hlt : k₁ + 1 < k₂ + d₂) (i : ℕ) :
    evalWire (layerRaw k₂ ℓ₂ (toboggan d₂)) (evalWire (layerRaw k₁ ℓ₁ (toboggan d₁)) i) =
      evalWire (layerRaw (k₁ + 1) ℓ₁ (toboggan (d₁ - 1)))
        (evalWire (layerRaw k₂ (ℓ₂ + 1) (toboggan (d₂ - 1))) i) := by
  have h1d : 1 ≤ d₁ := by omega
  have h2d : 1 ≤ d₂ := by omega
  have h1d' : 1 ≤ d₁ - 1 := by omega
  have h2d' : 1 ≤ d₂ - 1 := by omega
  by_cases h1 : i < k₂
  · rw [evalWire_tob_lt h1d (by omega), evalWire_tob_lt h2d h1, evalWire_tob_lt h2d' h1,
      evalWire_tob_lt h1d' (by omega)]
  · by_cases h2 : i < k₁
    · rw [evalWire_tob_lt h1d h2, evalWire_tob_mid h2d (by omega) (by omega),
        evalWire_tob_mid h2d' (by omega) (by omega), evalWire_tob_lt h1d' (by omega)]
    · by_cases h3 : i + 1 < k₂ + (d₂ - 1)
      · rw [evalWire_tob_mid h1d (by omega) (by omega), evalWire_tob_mid h2d (by omega) (by omega),
          evalWire_tob_mid h2d' (by omega) h3, evalWire_tob_mid h1d' (by omega) (by omega)]
      · by_cases h4 : i + 1 = k₂ + (d₂ - 1)
        · rw [evalWire_tob_mid h1d (by omega) (by omega), evalWire_tob_top h2d (by omega),
            evalWire_tob_top h2d' h4, evalWire_tob_lt h1d' (by omega)]
        · by_cases h5 : i + 1 < k₁ + d₁
          · rw [evalWire_tob_mid h1d (by omega) h5, evalWire_tob_ge h2d (by omega),
              evalWire_tob_ge h2d' (by omega), evalWire_tob_mid h1d' (by omega) (by omega)]
          · by_cases h6 : i + 1 = k₁ + d₁
            · rw [evalWire_tob_top h1d h6, evalWire_tob_mid h2d hle1 hlt,
                evalWire_tob_ge h2d' (by omega), evalWire_tob_top h1d' (by omega)]
            · rw [evalWire_tob_ge h1d (by omega), evalWire_tob_ge h2d (by omega),
                evalWire_tob_ge h2d' (by omega), evalWire_tob_ge h1d' (by omega)]

private theorem evalWire_layer_fus (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (heq : k₁ + 1 = k₂ + d₂) (i : ℕ) :
    evalWire (layerRaw k₂ ℓ₂ (toboggan d₂)) (evalWire (layerRaw k₁ ℓ₁ (toboggan d₁)) i) =
      evalWire (layerRaw k₂ ℓ₁ (toboggan (d₁ + d₂ - 1))) i := by
  have h1d : 1 ≤ d₁ := by omega
  have h2d : 1 ≤ d₂ := by omega
  have hsd : 1 ≤ d₁ + d₂ - 1 := by omega
  by_cases h1 : i < k₂
  · rw [evalWire_tob_lt h1d (by omega), evalWire_tob_lt h2d h1, evalWire_tob_lt hsd h1]
  · by_cases h2 : i < k₁
    · rw [evalWire_tob_lt h1d h2, evalWire_tob_mid h2d (by omega) (by omega),
        evalWire_tob_mid hsd (by omega) (by omega)]
    · by_cases h3 : i + 1 < k₁ + d₁
      · rw [evalWire_tob_mid h1d (by omega) h3, evalWire_tob_ge h2d (by omega),
          evalWire_tob_mid hsd (by omega) (by omega)]
      · by_cases h4 : i + 1 = k₁ + d₁
        · rw [evalWire_tob_top h1d h4, evalWire_tob_top h2d heq,
            evalWire_tob_top hsd (by omega)]
        · rw [evalWire_tob_ge h1d (by omega), evalWire_tob_ge h2d (by omega),
            evalWire_tob_ge hsd (by omega)]

private theorem evalWire_layer_com (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hge : k₂ + d₂ ≤ k₁) (i : ℕ) :
    evalWire (layerRaw k₂ ℓ₂ (toboggan d₂)) (evalWire (layerRaw k₁ ℓ₁ (toboggan d₁)) i) =
      evalWire (layerRaw k₁ ℓ₁ (toboggan d₁)) (evalWire (layerRaw k₂ ℓ₂ (toboggan d₂)) i) := by
  have h1d : 1 ≤ d₁ := by omega
  have h2d : 1 ≤ d₂ := by omega
  by_cases h1 : i < k₂
  · rw [evalWire_tob_lt h1d (by omega), evalWire_tob_lt h2d h1, evalWire_tob_lt h1d (by omega)]
  · by_cases h2 : i + 1 < k₂ + d₂
    · rw [evalWire_tob_lt h1d (by omega), evalWire_tob_mid h2d (by omega) h2,
        evalWire_tob_lt h1d (by omega)]
    · by_cases h3 : i + 1 = k₂ + d₂
      · rw [evalWire_tob_lt h1d (by omega), evalWire_tob_top h2d h3,
          evalWire_tob_lt h1d (by omega)]
      · by_cases h4 : i < k₁
        · rw [evalWire_tob_lt h1d h4, evalWire_tob_ge h2d (by omega), evalWire_tob_lt h1d h4]
        · by_cases h5 : i + 1 < k₁ + d₁
          · rw [evalWire_tob_mid h1d (by omega) h5, evalWire_tob_ge h2d (by omega),
              evalWire_tob_ge h2d (by omega), evalWire_tob_mid h1d (by omega) h5]
          · by_cases h6 : i + 1 = k₁ + d₁
            · rw [evalWire_tob_top h1d h6, evalWire_tob_ge h2d hge,
                evalWire_tob_ge h2d (by omega), evalWire_tob_top h1d h6]
            · rw [evalWire_tob_ge h1d (by omega), evalWire_tob_ge h2d (by omega),
                evalWire_tob_ge h1d (by omega)]

private theorem rawDom_gen_sym (a b : ℕ) :
    RawTerm.dom symSignature (RawTerm.gen (a, b)) = a + b := rfl

private theorem evalWire_permRootRule {t₁ t₂ : Term symSignature}
    (h : PermRootRule t₁ t₂) {i : ℕ} (hi : i < t₁.dom) :
    evalWire t₁.raw i = evalWire t₂.raw i := by
  cases h with
  | common hc => exact evalWire_commonRootRule hc hi
  | swap_zero_left _ =>
    simp [symGen_raw, evalWire_gen]
  | swap_zero_right n =>
    have hi' : i < n := by simpa [symGen_dom] using hi
    simp [symGen_raw, evalWire_gen, hi']
  | swap_reduce n m =>
    have hi' : i < (n + 1) + (m + 2) := by simpa [symGen_dom] using hi
    change evalWire (RawTerm.gen (n + 1, m + 2)) i =
      evalWire (RawTerm.par (RawTerm.id (m + 1)) (RawTerm.gen (n + 2 - 1, 1)))
        (evalWire (RawTerm.par (RawTerm.gen (n + 1, m + 1)) (RawTerm.id 1)) i)
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    by_cases h1 : i < n + 1
    · have hs1 : evalWire (RawTerm.par (RawTerm.gen (n + 1, m + 1)) (RawTerm.id 1)) i =
          (m + 1) + i := by
        simp [evalWire_par, evalWire_gen, rawDom_gen_sym, h1, show i < n + 1 + (m + 1) by omega]
      rw [hs1]
      simp [evalWire_par, evalWire_gen, h1, show ¬ m + 1 + i < m + 1 by omega]
      omega
    · by_cases h2 : i < (n + 1) + (m + 1)
      · have hs1 : evalWire (RawTerm.par (RawTerm.gen (n + 1, m + 1)) (RawTerm.id 1)) i =
            i - (n + 1) := by
          simp [evalWire_par, evalWire_gen, rawDom_gen_sym, h1, h2]
        rw [hs1]
        simp [evalWire_par, evalWire_gen, h1, show i - (n + 1) < m + 1 by omega]
      · have heq : i = (n + 1) + (m + 1) := by omega
        have hs1 : evalWire (RawTerm.par (RawTerm.gen (n + 1, m + 1)) (RawTerm.id 1)) i =
            (n + 1) + (m + 1) := by
          simp [evalWire_par, rawDom_gen_sym, heq]
        rw [hs1]
        have hlt1 : ¬ (n + 1) + (m + 1) < m + 1 := by omega
        simp [evalWire_par, evalWire_gen, heq, hlt1]
        omega
  | layer_nat k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ _ hle hlt =>
    exact evalWire_layer_nat k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hle hlt i
  | layer_nat_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ _ hd₁ hd₂ _ _ hle hlt =>
    simp only [Term.raw_seq, tobogganLayer_raw, evalWire_seq]
    exact congrArg _ (evalWire_layer_nat k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hle hlt i)
  | layer_con k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ _ hle1 hle2 hlt =>
    exact evalWire_layer_con k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hle1 hle2 hlt i
  | layer_con_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ _ hd₁ hd₂ _ _ hle1 hle2 hlt =>
    simp only [Term.raw_seq, tobogganLayer_raw, evalWire_seq]
    exact congrArg _ (evalWire_layer_con k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hle1 hle2 hlt i)
  | layer_fus k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ _ heq =>
    exact evalWire_layer_fus k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ heq i
  | layer_fus_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ _ hd₁ hd₂ _ _ heq =>
    simp only [Term.raw_seq, tobogganLayer_raw, evalWire_seq]
    exact congrArg _ (evalWire_layer_fus k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ heq i)
  | layer_com k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ _ hge =>
    exact evalWire_layer_com k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hge i
  | layer_com_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ _ hd₁ hd₂ _ _ hge =>
    simp only [Term.raw_seq, tobogganLayer_raw, evalWire_seq]
    exact congrArg _ (evalWire_layer_com k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hge i)

private theorem evalWire_permStep {t₁ t₂ : Term symSignature} (h : PermStep t₁ t₂)
    {i : ℕ} (hi : i < t₁.dom) : evalWire t₁.raw i = evalWire t₂.raw i := by
  induction h generalizing i with
  | root hr => exact evalWire_permRootRule hr hi
  | @seq_left u₁ u₂ v _ _ _ ih =>
    simp only [Term.raw_seq, evalWire_seq]
    rw [ih hi]
  | @seq_right u v₁ v₂ h₁ _ _ ih =>
    simp only [Term.raw_seq, evalWire_seq]
    have hlt : evalWire u.raw i < v₁.dom := by
      have := evalWire_lt_dom u.wf hi
      have huc := u.sym_dom_eq_cod
      change evalWire u.raw i < v₁.raw.dom symSignature
      change u.raw.dom symSignature = u.raw.cod symSignature at huc
      change u.raw.cod symSignature = v₁.raw.dom symSignature at h₁
      omega
    exact ih hlt
  | @par_left u₁ u₂ v hstep ih =>
    have hdom : u₁.raw.dom symSignature = u₂.raw.dom symSignature :=
      CtxStep.dom_eq PermRootRule.dom_eq hstep
    simp only [Term.raw_par, evalWire_par, hdom]
    split_ifs with hlt
    · have hlt1 : i < u₁.dom := by
        change i < u₁.raw.dom symSignature
        omega
      exact ih hlt1
    · rfl
  | @par_right u v₁ v₂ _ ih =>
    simp only [Term.raw_par, evalWire_par]
    split_ifs with hlt
    · rfl
    · congr 1
      have hlt' : i - u.raw.dom symSignature < v₁.dom := by
        change i < u.raw.dom symSignature + v₁.raw.dom symSignature at hi
        change i - u.raw.dom symSignature < v₁.raw.dom symSignature
        omega
      exact ih hlt'

private theorem interp_permStep {t₁ t₂ : Term symSignature} (h : PermStep t₁ t₂) :
    interp t₁ = interp t₂ :=
  interp_eq_of_evalWire (CtxStep.dom_eq PermRootRule.dom_eq h) fun _ hi ↦ evalWire_permStep h hi

/-- **Lemma 5** (`lem:cfispreserved`, `main.tex:848-853`):
`t₁ →*_{R₀} t₂ → ⟦t₁⟧ = ⟦t₂⟧` for all terms `t₁, t₂ ∈ ⟨Σ₀⟩` (in particular for
`t₁, t₂ ∈ ⟨Σ₀⟩^pp`). -/
theorem interp_preserved {t₁ t₂ : Term symSignature}
    (h : Relation.ReflTransGen PermStep t₁ t₂) :
    interp t₁ = interp t₂ := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (interp_permStep step)

/-! ### Lemma 6 (`lem:cfterminaison`, `main.tex:855-860`): Normal forms of `R₀` -/

private theorem permNormal_seq_left {u v : Term symSignature} {h : u.cod = v.dom}
    (hn : Relation.Normal PermStep (Term.seq u v h)) : Relation.Normal PermStep u := by
  rintro ⟨u', hu'⟩
  have h2 : u'.cod = v.dom := (CtxStep.cod_eq PermRootRule.cod_eq hu').symm.trans h
  exact hn ⟨Term.seq u' v h2, CtxStep.seq_left h h2 hu'⟩

private theorem permNormal_seq_right {u v : Term symSignature} {h : u.cod = v.dom}
    (hn : Relation.Normal PermStep (Term.seq u v h)) : Relation.Normal PermStep v := by
  rintro ⟨v', hv'⟩
  have h2 : u.cod = v'.dom := h.trans (CtxStep.dom_eq PermRootRule.dom_eq hv')
  exact hn ⟨Term.seq u v' h2, CtxStep.seq_right h h2 hv'⟩

private theorem permNormal_par_left {u v : Term symSignature}
    (hn : Relation.Normal PermStep (Term.par u v)) : Relation.Normal PermStep u := by
  rintro ⟨u', hu'⟩
  exact hn ⟨Term.par u' v, CtxStep.par_left hu'⟩

private theorem permNormal_par_right {u v : Term symSignature}
    (hn : Relation.Normal PermStep (Term.par u v)) : Relation.Normal PermStep v := by
  rintro ⟨v', hv'⟩
  exact hn ⟨Term.par u v', CtxStep.par_right hv'⟩

private theorem gens_toboggan_of_permNormal {t : Term symSignature}
    (hn : Relation.Normal PermStep t) :
    ∀ g ∈ t.raw.gens, ∃ d, 2 ≤ d ∧ g = toboggan d := by
  rcases t with ⟨raw, wf⟩
  induction raw with
  | id _ => intro g hg; simp at hg
  | gen g =>
    intro g' hg'
    simp only [RawTerm.gens_gen, Set.mem_singleton_iff] at hg'
    subst hg'
    rcases g' with ⟨n, m⟩
    cases n with
    | zero => exact (hn ⟨Term.id m, CtxStep.root (PermRootRule.swap_zero_left m)⟩).elim
    | succ n =>
      cases m with
      | zero =>
        exact (hn ⟨Term.id (n + 1), CtxStep.root (PermRootRule.swap_zero_right (n + 1))⟩).elim
      | succ m =>
        cases m with
        | zero => exact ⟨n + 2, by omega, rfl⟩
        | succ m => exact (hn ⟨_, CtxStep.root (PermRootRule.swap_reduce n m)⟩).elim
  | seq u v ihu ihv =>
    rcases wf with ⟨hu, hv, huv⟩
    intro g hg
    rcases hg with hgu | hgv
    · exact ihu hu (permNormal_seq_left (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (h := huv) hn) g hgu
    · exact ihv hv (permNormal_seq_right (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (h := huv) hn) g hgv
  | par u v ihu ihv =>
    rcases wf with ⟨hu, hv⟩
    intro g hg
    rcases hg with hgu | hgv
    · exact ihu hu (permNormal_par_left (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hn) g hgu
    · exact ihv hv (permNormal_par_right (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hn) g hgv

private theorem permStep_of_proStep_of_toboggan {t₁ t₂ : Term symSignature}
    (h : ProStep t₁ t₂) (htob : ∀ g ∈ t₁.raw.gens, ∃ d, 2 ≤ d ∧ g = toboggan d) :
    PermStep t₁ t₂ := by
  induction h with
  | root hr =>
    cases hr with
    | common hc => exact CtxStep.root (PermRootRule.common hc)
    | layer_comm k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ hmatch hge =>
      obtain ⟨d₁, hd₁, rfl⟩ := htob g₁ (by simp)
      obtain ⟨d₂, hd₂, rfl⟩ := htob g₂ (by simp)
      have hge' : k₂ + d₂ ≤ k₁ := by simpa [toboggan_dom (show 1 ≤ d₂ by omega)] using hge
      have hrule := PermRootRule.layer_com k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hge'
      have hℓ : ℓ₂ + symSignature.dom (toboggan d₁) - symSignature.cod (toboggan d₁) = ℓ₂ := by
        simp [toboggan_dom (show 1 ≤ d₁ by omega), toboggan_cod (show 1 ≤ d₁ by omega)]
      have hk : k₁ + symSignature.cod (toboggan d₂) - symSignature.dom (toboggan d₂) = k₁ := by
        simp [toboggan_dom (show 1 ≤ d₂ by omega), toboggan_cod (show 1 ≤ d₂ by omega)]
      refine Eq.ndrec (motive := fun x ↦ PermStep _ x) (CtxStep.root hrule) ?_
      apply Term.ext
      simp [tobogganLayer_raw, hℓ, hk]
    | layer_comm_ctx k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ t hmatch h2t hge =>
      obtain ⟨d₁, hd₁, rfl⟩ := htob g₁ (by simp)
      obtain ⟨d₂, hd₂, rfl⟩ := htob g₂ (by simp)
      have hge' : k₂ + d₂ ≤ k₁ := by simpa [toboggan_dom (show 1 ≤ d₂ by omega)] using hge
      have hrule := PermRootRule.layer_com_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ t hd₁ hd₂ hmatch h2t hge'
      have hℓ : ℓ₂ + symSignature.dom (toboggan d₁) - symSignature.cod (toboggan d₁) = ℓ₂ := by
        simp [toboggan_dom (show 1 ≤ d₁ by omega), toboggan_cod (show 1 ≤ d₁ by omega)]
      have hk : k₁ + symSignature.cod (toboggan d₂) - symSignature.dom (toboggan d₂) = k₁ := by
        simp [toboggan_dom (show 1 ≤ d₂ by omega), toboggan_cod (show 1 ≤ d₂ by omega)]
      refine Eq.ndrec (motive := fun x ↦ PermStep _ x) (CtxStep.root hrule) ?_
      apply Term.ext
      simp [tobogganLayer_raw, hℓ, hk]
  | seq_left h₁ h₂ _ ih =>
    exact CtxStep.seq_left h₁ h₂ (ih fun g hg ↦ htob g (Or.inl hg))
  | seq_right h₁ h₂ _ ih =>
    exact CtxStep.seq_right h₁ h₂ (ih fun g hg ↦ htob g (Or.inr hg))
  | par_left _ ih =>
    exact CtxStep.par_left (ih fun g hg ↦ htob g (Or.inl hg))
  | par_right _ ih =>
    exact CtxStep.par_right (ih fun g hg ↦ htob g (Or.inr hg))

private theorem isCFLayers_of_isNFLayers_of_permNormal {hgt : ℕ} {raw : RawTerm symSignature.Gen}
    (hnf : raw.IsNFLayers symSignature hgt) (wf : raw.WellFormed symSignature)
    (htob : ∀ g ∈ raw.gens, ∃ d, 2 ≤ d ∧ g = toboggan d)
    (hn : Relation.Normal PermStep ⟨raw, wf⟩) :
    ∃ k d, 2 ≤ d ∧ hgt = k + d ∧ raw.IsCFLayers k := by
  induction hnf with
  | single k ℓ g =>
    obtain ⟨d, hd, rfl⟩ := htob g (by simp)
    exact ⟨k, d, hd, by rw [toboggan_dom (by omega)], RawTerm.IsCFLayers.single k ℓ d hd⟩
  | @cons k₁ ℓ₁ g₁ h₂ rest hrest hlt ih =>
    rcases wf with ⟨hw1, hw2, h12⟩
    obtain ⟨d₁, hd₁, rfl⟩ := htob g₁ (by simp)
    have hn_rest : Relation.Normal PermStep ⟨rest, hw2⟩ :=
      permNormal_seq_right (u := ⟨layerRaw k₁ ℓ₁ (toboggan d₁), hw1⟩) (v := ⟨rest, hw2⟩)
        (h := h12) hn
    obtain ⟨k₂, d₂, hd₂, hh2, hcf₂⟩ := ih hw2 (fun g hg ↦ htob g (Or.inr hg)) hn_rest
    have hlt_k : k₁ < k₂ := by
      by_contra hnot
      have hle : k₂ ≤ k₁ := Nat.le_of_not_lt hnot
      cases hcf₂ with
      | single _ ℓ₂ d₂' hd₂' =>
        have hd₂_eq : d₂' = d₂ := by
          cases hrest with
          | single _ _ _ =>
            have hdom : symSignature.dom (toboggan d₂') = d₂' := toboggan_dom (by omega)
            omega
        have h12' : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂').dom := h12
        by_cases h1 : k₁ + d₁ < k₂ + d₂'
        · exact hn ⟨_, CtxStep.root (PermRootRule.layer_nat k₁ ℓ₁ d₁ k₂ ℓ₂ d₂' hd₁ hd₂' h12'
            hle h1)⟩
        · by_cases h2 : k₁ + 1 < k₂ + d₂'
          · exact hn ⟨_, CtxStep.root (PermRootRule.layer_con k₁ ℓ₁ d₁ k₂ ℓ₂ d₂' hd₁ hd₂' h12' hle
              (by omega) h2)⟩
          · exact hn ⟨_, CtxStep.root (PermRootRule.layer_fus k₁ ℓ₁ d₁ k₂ ℓ₂ d₂' hd₁ hd₂' h12'
              (by omega))⟩
      | @cons _ ℓ₂ d₂' hd₂' _ tail _ _ =>
        have hd₂_eq : d₂' = d₂ := by
          cases hrest with
          | cons _ _ _ _ _ =>
            have hdom : symSignature.dom (toboggan d₂') = d₂' := toboggan_dom (by omega)
            omega
        rcases hw2 with ⟨_, hwt, h2t⟩
        have h12' : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂').dom := h12
        have h2t' : (tobogganLayer k₂ ℓ₂ d₂').cod = (Term.mk tail hwt).dom := h2t
        by_cases h1 : k₁ + d₁ < k₂ + d₂'
        · exact hn ⟨_, CtxStep.root (PermRootRule.layer_nat_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂' ⟨tail, hwt⟩
            hd₁ hd₂' h12' h2t' hle h1)⟩
        · by_cases h2 : k₁ + 1 < k₂ + d₂'
          · exact hn ⟨_, CtxStep.root (PermRootRule.layer_con_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂' ⟨tail, hwt⟩
              hd₁ hd₂' h12' h2t' hle (by omega) h2)⟩
          · exact hn ⟨_, CtxStep.root (PermRootRule.layer_fus_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂' ⟨tail, hwt⟩
              hd₁ hd₂' h12' h2t' (by omega))⟩
    exact ⟨k₁, d₁, hd₁, by rw [toboggan_dom (by omega)],
      RawTerm.IsCFLayers.cons k₁ ℓ₁ d₁ hd₁ hcf₂ hlt_k⟩

/-- **Lemma 6** (`lem:cfterminaison`, `main.tex:855-860`):
Every `R₀`-normal preprocessed term `t ∈ ⟨Σ₀⟩^pp` is in canonical form (`t ∈ ⟨Σ₀⟩^cf`). -/
theorem isCanonicalForm_of_permNormal {t : Term symSignature}
    (hpp : t.IsPreprocessed) (hn : Relation.Normal PermStep t) :
    t.IsCanonicalForm := by
  have htob := gens_toboggan_of_permNormal hn
  have hpro_normal : Relation.Normal ProStep t := by
    rintro ⟨t', ht'⟩
    exact hn ⟨t', permStep_of_proStep_of_toboggan ht' htob⟩
  have hnf : t.IsNormalForm := isNormalForm_of_proNormal hpp hpro_normal
  rw [Term.isNormalForm_iff] at hnf
  rw [Term.isCanonicalForm_iff]
  rcases t with ⟨raw, wf⟩
  dsimp only at hnf ⊢
  cases hnf with
  | id n => exact RawTerm.IsCanonicalForm.id n
  | layers hlayers =>
    obtain ⟨_, _, _, _, hcf⟩ := isCFLayers_of_isNFLayers_of_permNormal hlayers wf htob hn
    exact RawTerm.IsCanonicalForm.layers hcf

/-! ### Proposition 6 (`prop:permconfluence`) and Theorem 2 (`th:swap`, `main.tex:862-876`) -/

/-- Every preprocessed term `t ∈ ⟨Σ₀⟩^pp` rewrites in `R₀` to its canonical form `CF(⟦t⟧)`. -/
theorem permStep_reflTransGen_cf {t : Term symSignature} (hpp : t.IsPreprocessed) :
    Relation.ReflTransGen PermStep t (cf (interp t)) := by
  obtain ⟨u, htu, hnu⟩ := perm_terminating.to_normalizing t
  have hupp : u.IsPreprocessed := PermStep.reflTransGen_preserves_isPreprocessed htu hpp
  have hucf : u.IsCanonicalForm := isCanonicalForm_of_permNormal hupp hnu
  have heq : cf (interp t) = u := by
    rw [interp_preserved htu]
    exact cf_interp_of_isCanonicalForm hucf
  rwa [heq]

/-- **Proposition 6** (`prop:permconfluence`, `main.tex:862-867`, unbundled on `⟨Σ₀⟩^pp`):
if `t ∈ ⟨Σ₀⟩^pp`, `t →*_{R₀} u`, and `t →*_{R₀} v`, then `u` and `v` are joinable (at `CF(⟦t⟧)`). -/
theorem perm_confluent_of_isPreprocessed {t u v : Term symSignature}
    (hpp : t.IsPreprocessed)
    (hu : Relation.ReflTransGen PermStep t u)
    (hv : Relation.ReflTransGen PermStep t v) :
    Relation.Join (Relation.ReflTransGen PermStep) u v := by
  have hupp := PermStep.reflTransGen_preserves_isPreprocessed hu hpp
  have hvpp := PermStep.reflTransGen_preserves_isPreprocessed hv hpp
  refine ⟨cf (interp t), ?_, ?_⟩
  · rw [interp_preserved hu]; exact permStep_reflTransGen_cf hupp
  · rw [interp_preserved hv]; exact permStep_reflTransGen_cf hvpp

/-- Lift `ReflTransGen PermStepPP` down to `ReflTransGen PermStep`. -/
theorem permStepPP_reflTransGen_toTerm {a b : PreprocessedTerm symSignature}
    (h : Relation.ReflTransGen PermStepPP a b) :
    Relation.ReflTransGen PermStep a.toTerm b.toTerm := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step

/-- Lift `ReflTransGen PermStep` up to `ReflTransGen PermStepPP`. -/
theorem permStep_reflTransGen_toPP {a b : PreprocessedTerm symSignature}
    (h : Relation.ReflTransGen PermStep a.toTerm b.toTerm) :
    Relation.ReflTransGen PermStepPP a b := by
  generalize hx : a.toTerm = x at h
  generalize hy : b.toTerm = y at h
  induction h generalizing a b with
  | refl =>
    have hab : a = b := PreprocessedTerm.ext (hx.trans hy.symm)
    subst hab; exact .refl
  | @tail c d hxc hcd ih =>
    have hpc : c.IsPreprocessed :=
      PermStep.reflTransGen_preserves_isPreprocessed hxc (hx ▸ a.preprocessed)
    have h1 : Relation.ReflTransGen PermStepPP a ⟨c, hpc⟩ := ih hx rfl
    have hstep : PermStepPP ⟨c, hpc⟩ b := by
      rw [permStepPP_iff, hy]
      exact hcd
    exact h1.tail hstep

/-- **Proposition 6** (`prop:permconfluence`, `main.tex:862-867`):
The rewriting system `R₀` is confluent in `⟨Σ₀⟩^pp` (`Relation.Confluent PermStepPP`). -/
theorem perm_confluent : Relation.Confluent PermStepPP := by
  intro a b c hab hac
  obtain ⟨w, hbw, hcw⟩ := perm_confluent_of_isPreprocessed a.preprocessed
    (permStepPP_reflTransGen_toTerm hab) (permStepPP_reflTransGen_toTerm hac)
  have hwpp : w.IsPreprocessed :=
    PermStep.reflTransGen_preserves_isPreprocessed hbw b.preprocessed
  exact ⟨⟨w, hwpp⟩, permStep_reflTransGen_toPP hbw, permStep_reflTransGen_toPP hcw⟩

/-- **Theorem 2** (`th:swap`, `main.tex:871-876`, joinability form):
`⟦t₁⟧ = ⟦t₂⟧` implies `t₁` and `t₂` rewrite in `R₀` to a common canonical form `CF(⟦t₁⟧)`. -/
theorem perm_join_of_interp_eq {t₁ t₂ : Term symSignature}
    (h₁ : t₁.IsPreprocessed) (h₂ : t₂.IsPreprocessed)
    (h : interp t₁ = interp t₂) :
    Relation.Join (Relation.ReflTransGen PermStep) t₁ t₂ :=
  ⟨cf (interp t₁), permStep_reflTransGen_cf h₁, h ▸ permStep_reflTransGen_cf h₂⟩

/-- **Theorem 2** (`th:swap`, `main.tex:871-876`):
`⟦t₁⟧ = ⟦t₂⟧ → t₁ ↔*_{R₀} t₂` for any preprocessed terms `t₁, t₂ ∈ ⟨Σ₀⟩^pp`. -/
theorem perm_eqv_of_interp_eq {t₁ t₂ : Term symSignature}
    (h₁ : t₁.IsPreprocessed) (h₂ : t₂.IsPreprocessed)
    (h : interp t₁ = interp t₂) :
    Relation.EqvGen PermStep t₁ t₂ := by
  obtain ⟨w, h1w, h2w⟩ := perm_join_of_interp_eq h₁ h₂ h
  exact Relation.EqvGen.trans t₁ w t₂ h1w.to_eqvGen (Relation.EqvGen.symm _ _ h2w.to_eqvGen)

/-! ### Full Soundness and Completeness of `PRO_{Σ₀, E₀}` (`main.tex:623-626, 869-876`) -/

private theorem evalWire_propEq0 {t₁ t₂ : Term symSignature} (h : PropEq0 t₁ t₂)
    {i : ℕ} (hi : i < t₁.dom) : evalWire t₁.raw i = evalWire t₂.raw i := by
  cases h with
  | empty_right n =>
    have hi' : i < n := by simpa [symGen_dom] using hi
    simp [symGen_raw, evalWire_gen, hi']
  | empty_left _ =>
    simp [symGen_raw, evalWire_gen]
  | involution n m =>
    have hi' : i < n + m := by simpa [Term.dom_seq, symGen_dom] using hi
    simp only [Term.raw_seq, Term.raw_id, symGen_raw, evalWire_seq, evalWire_gen, evalWire_id]
    split_ifs <;> omega
  | naturality t k =>
    have htd : t.cod = t.raw.dom symSignature := t.sym_dom_eq_cod.symm
    have hi' : i < t.raw.dom symSignature + k := by
      simpa [Term.dom_eq_raw_dom] using hi
    change evalWire (RawTerm.gen (t.cod, k)) (evalWire (RawTerm.par t.raw (RawTerm.id k)) i) =
      evalWire (RawTerm.par (RawTerm.id k) t.raw) (evalWire (RawTerm.gen (t.dom, k)) i)
    rw [htd]
    change evalWire (RawTerm.gen (t.raw.dom symSignature, k))
        (evalWire (RawTerm.par t.raw (RawTerm.id k)) i) =
      evalWire (RawTerm.par (RawTerm.id k) t.raw)
        (evalWire (RawTerm.gen (t.raw.dom symSignature, k)) i)
    by_cases h1 : i < t.raw.dom symSignature
    · have hlt : evalWire t.raw i < t.raw.dom symSignature := evalWire_lt_dom t.wf h1
      simp only [evalWire_gen, evalWire_par, RawTerm.dom_id, h1, hlt, ↓reduceIte,
        show ¬ k + i < k by omega, Nat.add_sub_cancel_left]
    · have hge : ¬ t.raw.dom symSignature + (i - t.raw.dom symSignature) <
          t.raw.dom symSignature := by omega
      have hlt : i - t.raw.dom symSignature < k := by omega
      simp only [evalWire_gen, evalWire_par, evalWire_id, RawTerm.dom_id, h1, hge, hlt,
        ↓reduceIte, Nat.add_sub_cancel_left]
  | symmetry_induct n k m ℓ =>
    have hi' : i < (n + k) + (m + ℓ) := by simpa [symGen_dom] using hi
    change evalWire (RawTerm.gen (n + k, m + ℓ)) i =
      evalWire (RawTerm.par (RawTerm.par (RawTerm.id m) (RawTerm.gen (n, ℓ))) (RawTerm.id k))
        (evalWire (RawTerm.par (RawTerm.gen (n, m)) (RawTerm.gen (k, ℓ)))
          (evalWire (RawTerm.par (RawTerm.par (RawTerm.id n) (RawTerm.gen (k, m))) (RawTerm.id ℓ))
            i))
    by_cases h1 : i < n
    · have hs1 : evalWire
          (RawTerm.par (RawTerm.par (RawTerm.id n) (RawTerm.gen (k, m))) (RawTerm.id ℓ)) i = i := by
        simp [evalWire_par, rawDom_gen_sym, h1, show i < n + (k + m) by omega]
      have hs2 : evalWire (RawTerm.par (RawTerm.gen (n, m)) (RawTerm.gen (k, ℓ))) i = m + i := by
        simp [evalWire_par, evalWire_gen, rawDom_gen_sym, h1, show i < n + m by omega]
      rw [hs1, hs2]
      simp [evalWire_par, evalWire_gen, rawDom_gen_sym, show i < n + k by omega,
        show m + i < m + (n + ℓ) by omega, show ¬ m + i < m by omega, h1]
      omega
    · by_cases h2 : i < n + k
      · have hs1 : evalWire
            (RawTerm.par (RawTerm.par (RawTerm.id n) (RawTerm.gen (k, m))) (RawTerm.id ℓ)) i =
            n + (m + (i - n)) := by
          simp [evalWire_par, evalWire_gen, rawDom_gen_sym, h1, show i < n + (k + m) by omega,
            show i - n < k by omega]
        have hs2 : evalWire (RawTerm.par (RawTerm.gen (n, m)) (RawTerm.gen (k, ℓ)))
            (n + (m + (i - n))) = n + m + (ℓ + (i - n)) := by
          have ha : ¬ n + (m + (i - n)) < n + m := by omega
          have hb : n + (m + (i - n)) - (n + m) = i - n := by omega
          simp [evalWire_par, evalWire_gen, rawDom_gen_sym, ha, hb, show i - n < k by omega]
        rw [hs1, hs2]
        have hc : ¬ n + m + (ℓ + (i - n)) < m + (n + ℓ) := by omega
        simp [evalWire_par, evalWire_gen, rawDom_gen_sym, h2, hc]
        omega
      · by_cases h3 : i < n + k + m
        · have hs1 : evalWire
              (RawTerm.par (RawTerm.par (RawTerm.id n) (RawTerm.gen (k, m))) (RawTerm.id ℓ)) i =
              n + (i - n - k) := by
            simp [evalWire_par, evalWire_gen, rawDom_gen_sym, h1, show i < n + (k + m) by omega,
              show ¬ i - n < k by omega]
          have hs2 : evalWire (RawTerm.par (RawTerm.gen (n, m)) (RawTerm.gen (k, ℓ)))
              (n + (i - n - k)) = i - n - k := by
            simp [evalWire_par, evalWire_gen, rawDom_gen_sym, show n + (i - n - k) < n + m by omega,
              show ¬ n + (i - n - k) < n by omega]
          rw [hs1, hs2]
          simp [evalWire_par, evalWire_gen, rawDom_gen_sym, h2,
            show i - n - k < m + (n + ℓ) by omega, show i - n - k < m by omega]
          omega
        · have hs1 : evalWire
              (RawTerm.par (RawTerm.par (RawTerm.id n) (RawTerm.gen (k, m))) (RawTerm.id ℓ)) i =
              i := by
            simp [evalWire_par, rawDom_gen_sym, show ¬ i < n + (k + m) by omega]
            omega
          have hs2 : evalWire (RawTerm.par (RawTerm.gen (n, m)) (RawTerm.gen (k, ℓ))) i =
              n + m + (i - (n + m) - k) := by
            simp [evalWire_par, evalWire_gen, rawDom_gen_sym, show ¬ i < n + m by omega,
              show ¬ i - (n + m) < k by omega]
          rw [hs1, hs2]
          have ha : n + m + (i - (n + m) - k) < m + (n + ℓ) := by omega
          have hb : ¬ n + m + (i - (n + m) - k) < m := by omega
          have hc : ¬ n + m + (i - (n + m) - k) - m < n := by omega
          simp [evalWire_par, evalWire_gen, rawDom_gen_sym, h2, ha, hb, hc]
          omega

private theorem permProEq_dom_eq {t₁ t₂ : Term symSignature} (h : PermProEq t₁ t₂) :
    t₁.dom = t₂.dom := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_congr _ _ _ _ ih1 _ => exact ih1
  | par_congr _ _ ih1 ih2 => simp [ih1, ih2]
  | seq_assoc _ _ _ _ _ => rfl
  | seq_id_left _ => rfl
  | seq_id_right _ => rfl
  | par_assoc _ _ _ => simp [Nat.add_assoc]
  | par_id_left _ => simp
  | par_id_right _ => simp
  | id_par _ _ => rfl
  | interchange _ _ _ _ _ _ => rfl
  | eq_extra he =>
    cases he with
    | empty_right _ => simp
    | empty_left _ => simp
    | involution _ _ => simp
    | naturality _ _ => simp
    | symmetry_induct _ _ _ _ => simp [Nat.add_assoc]

private theorem evalWire_permProEq {t₁ t₂ : Term symSignature} (h : PermProEq t₁ t₂)
    {i : ℕ} (hi : i < t₁.dom) : evalWire t₁.raw i = evalWire t₂.raw i := by
  induction h generalizing i with
  | refl _ => rfl
  | @symm a b hab ih =>
    have hdom : a.dom = b.dom := permProEq_dom_eq hab
    exact (ih (hdom ▸ hi)).symm
  | @trans a b c hab _ ih1 ih2 =>
    exact (ih1 hi).trans (ih2 (permProEq_dom_eq hab ▸ hi))
  | @seq_congr u₁ u₂ v₁ v₂ h₁ _ hu _ ih1 ih2 =>
    simp only [Term.raw_seq, evalWire_seq]
    rw [ih1 hi]
    have hlt : evalWire u₂.raw i < v₁.dom := by
      have hlt2 := evalWire_lt_dom u₂.wf (permProEq_dom_eq hu ▸ hi)
      have huc := u₂.sym_dom_eq_cod
      have huc1 : u₁.cod = u₂.cod :=
        (u₁.sym_dom_eq_cod.symm.trans (permProEq_dom_eq hu)).trans u₂.sym_dom_eq_cod
      change evalWire u₂.raw i < v₁.raw.dom symSignature
      change u₂.raw.dom symSignature = u₂.raw.cod symSignature at huc
      change u₁.raw.cod symSignature = u₂.raw.cod symSignature at huc1
      change u₁.raw.cod symSignature = v₁.raw.dom symSignature at h₁
      omega
    exact ih2 hlt
  | @par_congr u₁ u₂ v₁ v₂ hu _ ih1 ih2 =>
    have hdom : u₁.raw.dom symSignature = u₂.raw.dom symSignature := permProEq_dom_eq hu
    simp only [Term.raw_par, evalWire_par, hdom]
    by_cases hlt : i < u₂.raw.dom symSignature
    · simp only [hlt, ↓reduceIte]
      have hlt1 : i < u₁.dom := by change i < u₁.raw.dom symSignature; omega
      exact ih1 hlt1
    · simp only [hlt, ↓reduceIte]
      congr 1
      have hlt2 : i - u₂.raw.dom symSignature < v₁.dom := by
        change i < u₁.raw.dom symSignature + v₁.raw.dom symSignature at hi
        change i - u₂.raw.dom symSignature < v₁.raw.dom symSignature
        omega
      exact ih2 hlt2
  | seq_assoc _ _ _ _ _ => rfl
  | seq_id_left _ => rfl
  | seq_id_right _ => rfl
  | par_assoc t u v =>
    exact evalWire_commonRootRule (.par_assoc t u v) hi
  | par_id_left _ =>
    simp [evalWire_par]
  | par_id_right t =>
    have hi' : i < t.raw.dom symSignature := by simpa [Term.dom_eq_raw_dom] using hi
    simp [evalWire_par, hi']
  | id_par n m =>
    exact (evalWire_commonRootRule (.id_par_id n m) (by simpa using hi)).symm
  | interchange u₁ v₁ u₂ v₂ h₁ _ =>
    have hu1 : u₁.raw.dom symSignature = v₁.raw.dom symSignature :=
      (sym_dom_eq_cod u₁.wf).trans h₁
    simp only [Term.raw_seq, Term.raw_par, evalWire_seq, evalWire_par, RawTerm.dom_seq]
    by_cases hlt : i < u₁.raw.dom symSignature
    · have hlt2 : evalWire u₁.raw i < v₁.raw.dom symSignature := hu1 ▸ evalWire_lt_dom u₁.wf hlt
      simp [hlt, hlt2]
    · have hge : ¬ u₁.raw.dom symSignature + evalWire u₂.raw (i - u₁.raw.dom symSignature) <
          v₁.raw.dom symSignature := by omega
      simp only [hlt, ↓reduceIte]
      simp only [hge, ↓reduceIte]
      rw [← hu1, Nat.add_sub_cancel_left]
  | eq_extra he => exact evalWire_propEq0 he hi

/-- Soundness of `PRO_{Σ₀, E₀}`: equivalent terms denote the same permutation (`main.tex:638`). -/
theorem interp_eq_of_permProEq {t₁ t₂ : Term symSignature} (h : PermProEq t₁ t₂) :
    interp t₁ = interp t₂ :=
  interp_eq_of_evalWire (permProEq_dom_eq h) fun _ hi ↦ evalWire_permProEq h hi

/-- Completeness of `PRO_{Σ₀, E₀}` (`main.tex:869-876`): any two well-formed terms in `⟨Σ₀⟩`
with equal permutation interpretation are provably equal in `PRO_{Σ₀, E₀}`. -/
theorem permProEq_of_interp_eq {t₁ t₂ : Term symSignature} (h : interp t₁ = interp t₂) :
    PermProEq t₁ t₂ := by
  have hp1 : PermProEq (preprocess t₁) t₁ := (freeProEq_preprocess t₁).mono fun _ _ h ↦ h.elim
  have hp2 : PermProEq (preprocess t₂) t₂ := (freeProEq_preprocess t₂).mono fun _ _ h ↦ h.elim
  have hint : interp (preprocess t₁) = interp (preprocess t₂) :=
    (interp_eq_of_permProEq hp1).trans (h.trans (interp_eq_of_permProEq hp2).symm)
  have heqv : Relation.EqvGen PermStep (preprocess t₁) (preprocess t₂) :=
    perm_eqv_of_interp_eq (preprocess_isPreprocessed t₁) (preprocess_isPreprocessed t₂) hint
  exact ProEq.trans (ProEq.symm hp1) (ProEq.trans (perm_soundness_eqv heqv) hp2)

/-- Full characterization of `PRO_{Σ₀, E₀} = PROP_∅`: two terms in `⟨Σ₀⟩` are equivalent modulo
the PRO and symmetry axioms `(1)–(10)` if and only if they denote the same permutation. -/
theorem permProEq_iff_interp_eq {t₁ t₂ : Term symSignature} :
    PermProEq t₁ t₂ ↔ interp t₁ = interp t₂ :=
  ⟨interp_eq_of_permProEq, permProEq_of_interp_eq⟩

end Papers.arxiv_2602_11035
