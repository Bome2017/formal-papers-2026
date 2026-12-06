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

public import Papers.arxiv_2602_11035.PermCanonical
public import Papers.arxiv_2602_11035.ProRewriting

/-!
# Rewrite Rules `R₀` for Permutations and Equational Soundness (Proposition 4)

This module formalizes the rewrite system `R₀` (`fig:permrs`, `main.tex:711-825`), a
non-termination counterexample for the verbatim printed rule `(R22)` (`main.tex:816`), and
Proposition 4 (`prop:permsoundness`, `main.tex:704-709`) of
*Towards Term-based Verification of Diagrammatic Equivalence* (`arXiv:2602.11035`).

## Main definitions

* `PermRootRule`: the rewrite rules `(R1)–(R9)` and `(R12)–(R22)` of `R₀`, with `(R22)` repaired
  by swapping the two commuting layers on the right-hand side.
* `PermStep` and `PermStepPP`: contextual closure of `PermRootRule` on `⟨Σ₀⟩` and its restriction
  to preprocessed terms `⟨Σ₀⟩^pp`.
* `LiteralPermRootRule`, `LiteralPermStep`, and `LiteralPermStepPP`: the verbatim version of
  `main.tex:816` where `(R22)` has identical left- and right-hand sides.

## Main results

* `not_terminating_literalPermStep` and `not_terminating_literalPermStepPP`:
  counterexamples showing that verbatim `(R22)` at `main.tex:816` violates termination.
* `perm_soundness`: Proposition 4 (`prop:permsoundness`, `main.tex:704-709`),
  `t₁ →*_{R₀} t₂ → PRO_{Σ₀, E₀} ⊢ t₁ = t₂`.
* `perm_soundness_eqv`: bidirectional soundness `t₁ ↔*_{R₀} t₂ → PRO_{Σ₀, E₀} ⊢ t₁ = t₂`.
-/

public section

namespace Papers.arxiv_2602_11035

/-! ### Rewrite rules `(R1)–(R9), (R12)–(R22)` of `R₀` (`fig:permrs`, `main.tex:711-825`) -/

/-- Root rewrite rules of the permutation rewriting system `R₀` (`fig:permrs`, `main.tex:711-825`),
consisting of `(R1)–(R9)` together with `(R12)–(R22)` (with the repaired layer swap in `(R22)`). -/
inductive PermRootRule : Term symSignature → Term symSignature → Prop
  /-- One of the nine structural rules `(R1)–(R9)`. -/
  | common {t₁ t₂ : Term symSignature} :
      CommonRootRule symSignature t₁ t₂ → PermRootRule t₁ t₂
  /-- `(R12)`: `σ_{0, n} → id_n`. -/
  | swap_zero_left (n : ℕ) :
      PermRootRule (symGen 0 n) (Term.id n)
  /-- `(R13)`: `σ_{n, 0} → id_n`. -/
  | swap_zero_right (n : ℕ) :
      PermRootRule (symGen n 0) (Term.id n)
  /-- `(R14)`: `σ_{n+1, m+2} → (σ_{n+1, m+1} ⊗ id_1) ; (id_{m+1} ⊗ τ_{n+2})`. -/
  | swap_reduce (n m : ℕ) :
      PermRootRule (symGen (n + 1) (m + 2))
        (Term.seq
          (Term.par (symGen (n + 1) (m + 1)) (Term.id 1))
          (Term.par (Term.id (m + 1)) (tobogganTerm (n + 2)))
          (by simp; omega))
  /-- `(R15)`: `L^{k₁}_{ℓ₁}(τ_{d₁}) ; L^{k₂}_{ℓ₂}(τ_{d₂}) →`
  `L^{k₂}_{ℓ₂}(τ_{d₂}) ; L^{k₁+1}_{ℓ₁-1}(τ_{d₁})` if `d₁ ≥ 2`, `d₂ ≥ 2`, `k₂ ≤ k₁`, and
  `k₁ + d₁ < k₂ + d₂`. -/
  | layer_nat (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (hle : k₂ ≤ k₁) (hlt : k₁ + d₁ < k₂ + d₂) :
      PermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
        (Term.seq (tobogganLayer k₂ ℓ₂ d₂) (tobogganLayer (k₁ + 1) (ℓ₁ - 1) d₁)
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            rw [tobogganLayer_cod (show 1 ≤ d₂ by omega),
              tobogganLayer_dom (show 1 ≤ d₁ by omega)]
            omega))
  /-- `(R16)`: right-contextualized `(R15)`. -/
  | layer_nat_ctx (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (t : Term symSignature)
      (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (h2t : (tobogganLayer k₂ ℓ₂ d₂).cod = t.dom)
      (hle : k₂ ≤ k₁) (hlt : k₁ + d₁ < k₂ + d₂) :
      PermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (Term.seq (tobogganLayer k₂ ℓ₂ d₂) t h2t)
          (by simp [hmatch]))
        (Term.seq (tobogganLayer k₂ ℓ₂ d₂)
          (Term.seq (tobogganLayer (k₁ + 1) (ℓ₁ - 1) d₁) t
            (by
              rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
                tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
              rw [tobogganLayer_cod (show 1 ≤ d₂ by omega)] at h2t
              rw [tobogganLayer_cod (show 1 ≤ d₁ by omega)]
              omega))
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            simp only [Term.dom_seq, tobogganLayer_cod (show 1 ≤ d₂ by omega),
              tobogganLayer_dom (show 1 ≤ d₁ by omega)]
            omega))
  /-- `(R17)`: `L^{k₁}_{ℓ₁}(τ_{d₁}) ; L^{k₂}_{ℓ₂}(τ_{d₂}) →`
  `L^{k₂}_{ℓ₂+1}(τ_{d₂-1}) ; L^{k₁+1}_{ℓ₁}(τ_{d₁-1})` if `d₁ ≥ 2`, `d₂ ≥ 2`, `k₂ ≤ k₁`,
  `k₂ + d₂ ≤ k₁ + d₁`, and `k₁ + 1 < k₂ + d₂`. -/
  | layer_con (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (hle1 : k₂ ≤ k₁) (hle2 : k₂ + d₂ ≤ k₁ + d₁) (hlt : k₁ + 1 < k₂ + d₂) :
      PermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
        (Term.seq (tobogganLayer k₂ (ℓ₂ + 1) (d₂ - 1)) (tobogganLayer (k₁ + 1) ℓ₁ (d₁ - 1))
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            rw [tobogganLayer_cod (show 1 ≤ d₂ - 1 by omega),
              tobogganLayer_dom (show 1 ≤ d₁ - 1 by omega)]
            omega))
  /-- `(R18)`: right-contextualized `(R17)`. -/
  | layer_con_ctx (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (t : Term symSignature)
      (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (h2t : (tobogganLayer k₂ ℓ₂ d₂).cod = t.dom)
      (hle1 : k₂ ≤ k₁) (hle2 : k₂ + d₂ ≤ k₁ + d₁) (hlt : k₁ + 1 < k₂ + d₂) :
      PermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (Term.seq (tobogganLayer k₂ ℓ₂ d₂) t h2t)
          (by simp [hmatch]))
        (Term.seq (tobogganLayer k₂ (ℓ₂ + 1) (d₂ - 1))
          (Term.seq (tobogganLayer (k₁ + 1) ℓ₁ (d₁ - 1)) t
            (by
              rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
                tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
              rw [tobogganLayer_cod (show 1 ≤ d₂ by omega)] at h2t
              rw [tobogganLayer_cod (show 1 ≤ d₁ - 1 by omega)]
              omega))
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            simp only [Term.dom_seq, tobogganLayer_cod (show 1 ≤ d₂ - 1 by omega),
              tobogganLayer_dom (show 1 ≤ d₁ - 1 by omega)]
            omega))
  /-- `(R19)`: `L^{k₁}_{ℓ₁}(τ_{d₁}) ; L^{k₂}_{ℓ₂}(τ_{d₂}) → L^{k₂}_{ℓ₁}(τ_{d₁+d₂-1})`
  if `d₁ ≥ 2`, `d₂ ≥ 2`, and `k₁ + 1 = k₂ + d₂`. -/
  | layer_fus (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (heq : k₁ + 1 = k₂ + d₂) :
      PermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
        (tobogganLayer k₂ ℓ₁ (d₁ + d₂ - 1))
  /-- `(R20)`: right-contextualized `(R19)`. -/
  | layer_fus_ctx (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (t : Term symSignature)
      (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (h2t : (tobogganLayer k₂ ℓ₂ d₂).cod = t.dom)
      (heq : k₁ + 1 = k₂ + d₂) :
      PermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (Term.seq (tobogganLayer k₂ ℓ₂ d₂) t h2t)
          (by simp [hmatch]))
        (Term.seq (tobogganLayer k₂ ℓ₁ (d₁ + d₂ - 1)) t
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            rw [tobogganLayer_cod (show 1 ≤ d₂ by omega)] at h2t
            rw [tobogganLayer_cod (show 1 ≤ d₁ + d₂ - 1 by omega)]
            omega))
  /-- `(R21)`: `L^{k₁}_{ℓ₁}(τ_{d₁}) ; L^{k₂}_{ℓ₂}(τ_{d₂}) →`
  `L^{k₂}_{ℓ₂}(τ_{d₂}) ; L^{k₁}_{ℓ₁}(τ_{d₁})` if `d₁ ≥ 2`, `d₂ ≥ 2`, and `k₂ + d₂ ≤ k₁`
  (equivalently `k₁ > k₂ + d₂ - 1`). -/
  | layer_com (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (hge : k₂ + d₂ ≤ k₁) :
      PermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
        (Term.seq (tobogganLayer k₂ ℓ₂ d₂) (tobogganLayer k₁ ℓ₁ d₁)
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            rw [tobogganLayer_cod (show 1 ≤ d₂ by omega),
              tobogganLayer_dom (show 1 ≤ d₁ by omega)]
            omega))
  /-- `(R22)` (repaired from verbatim `main.tex:816`): right-contextualized `(R21)`. -/
  | layer_com_ctx (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (t : Term symSignature)
      (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (h2t : (tobogganLayer k₂ ℓ₂ d₂).cod = t.dom)
      (hge : k₂ + d₂ ≤ k₁) :
      PermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (Term.seq (tobogganLayer k₂ ℓ₂ d₂) t h2t)
          (by simp [hmatch]))
        (Term.seq (tobogganLayer k₂ ℓ₂ d₂)
          (Term.seq (tobogganLayer k₁ ℓ₁ d₁) t
            (by
              rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
                tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
              rw [tobogganLayer_cod (show 1 ≤ d₂ by omega)] at h2t
              rw [tobogganLayer_cod (show 1 ≤ d₁ by omega)]
              omega))
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            simp only [Term.dom_seq, tobogganLayer_cod (show 1 ≤ d₂ by omega),
              tobogganLayer_dom (show 1 ≤ d₁ by omega)]
            omega))

/-- Single-step rewrite relation `→_{R₀}` on `⟨Σ₀⟩`. -/
abbrev PermStep : Term symSignature → Term symSignature → Prop :=
  CtxStep PermRootRule

/-- Restriction of `→_{R₀}` to preprocessed terms `⟨Σ₀⟩^pp`. -/
@[expose]
def PermStepPP (a b : PreprocessedTerm symSignature) : Prop :=
  PermStep a.toTerm b.toTerm

/-- Characterization of `PermStepPP` in terms of `PermStep`. -/
theorem permStepPP_iff (a b : PreprocessedTerm symSignature) :
    PermStepPP a b ↔ PermStep a.toTerm b.toTerm := Iff.rfl

namespace PermRootRule

/-- Every rule of `R₀` preserves domain. -/
theorem dom_eq {t₁ t₂ : Term symSignature} (h : PermRootRule t₁ t₂) : t₁.dom = t₂.dom := by
  cases h with
  | common hc => exact hc.dom_eq
  | swap_zero_left n => simp
  | swap_zero_right n => simp
  | swap_reduce n m => simp; omega
  | layer_nat _ _ d₁ _ _ d₂ hd₁ hd₂ hmatch _ _
  | layer_nat_ctx _ _ d₁ _ _ d₂ _ hd₁ hd₂ hmatch _ _ _ =>
    rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
    simp only [Term.dom_seq, tobogganLayer_dom (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ by omega)]
    omega
  | layer_con _ _ d₁ _ _ d₂ hd₁ hd₂ hmatch _ _ _
  | layer_con_ctx _ _ d₁ _ _ d₂ _ hd₁ hd₂ hmatch _ _ _ _ =>
    rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
    simp only [Term.dom_seq, tobogganLayer_dom (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ - 1 by omega)]
    omega
  | layer_fus _ _ d₁ _ _ d₂ hd₁ hd₂ hmatch heq
  | layer_fus_ctx _ _ d₁ _ _ d₂ _ hd₁ hd₂ hmatch _ heq =>
    rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
    simp only [Term.dom_seq, tobogganLayer_dom (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₁ + d₂ - 1 by omega)]
    omega
  | layer_com _ _ d₁ _ _ d₂ hd₁ hd₂ hmatch _
  | layer_com_ctx _ _ d₁ _ _ d₂ _ hd₁ hd₂ hmatch _ _ =>
    rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
    simp only [Term.dom_seq, tobogganLayer_dom (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ by omega)]
    omega

/-- Every rule of `R₀` preserves codomain. -/
theorem cod_eq {t₁ t₂ : Term symSignature} (h : PermRootRule t₁ t₂) : t₁.cod = t₂.cod := by
  rw [← t₁.sym_dom_eq_cod, ← t₂.sym_dom_eq_cod]
  exact h.dom_eq

/-- Every rule of `R₀` preserves the parallel-shielding invariant `RawTerm.Shielded`. -/
theorem preserves_shielded {L R : Bool} {t₁ t₂ : Term symSignature}
    (h : PermRootRule t₁ t₂) (hs : t₁.raw.Shielded L R) : t₂.raw.Shielded L R := by
  cases h with
  | common hc => exact hc.preserves_shielded hs
  | swap_zero_left _ => trivial
  | swap_zero_right _ => trivial
  | swap_reduce _ _ => exact ⟨⟨⟨hs.1, rfl⟩, trivial⟩, ⟨trivial, ⟨rfl, hs.2⟩⟩⟩
  | layer_nat _ _ _ _ _ _ _ _ _ _ _
  | layer_con _ _ _ _ _ _ _ _ _ _ _ _
  | layer_com _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, ⟨trivial, ⟨rfl, rfl⟩, trivial⟩⟩
  | layer_fus _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨trivial, ⟨rfl, rfl⟩, trivial⟩
  | layer_nat_ctx _ _ _ _ _ _ _ _ _ _ _ _ _
  | layer_con_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | layer_com_ctx _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, hs.2.2⟩⟩
  | layer_fus_ctx _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, hs.2.2⟩

end PermRootRule

/-- `PermStep` preserves `Term.IsPreprocessed` (`⟨Σ₀⟩^pp` is closed under `→_{R₀}`). -/
theorem PermStep.preserves_isPreprocessed {t₁ t₂ : Term symSignature}
    (h : PermStep t₁ t₂) (hpp : t₁.IsPreprocessed) : t₂.IsPreprocessed :=
  (Term.isPreprocessed_iff _).mpr
    (CtxStep.preserves_shielded PermRootRule.preserves_shielded h
      ((Term.isPreprocessed_iff _).mp hpp))

/-- Multi-step `PermStep` preserves `Term.IsPreprocessed`. -/
theorem PermStep.reflTransGen_preserves_isPreprocessed {t₁ t₂ : Term symSignature}
    (h : Relation.ReflTransGen PermStep t₁ t₂) (hpp : t₁.IsPreprocessed) : t₂.IsPreprocessed := by
  induction h with
  | refl => exact hpp
  | tail _ step ih => exact step.preserves_isPreprocessed ih

/-- The literal image of `preprocess` is not closed under `PermStep`: preprocessing
`id_1 ⊗ τ_2` reduces in one `(R6)` step to `L^1_0(τ_2)`, outside `Set.range preprocess`. -/
theorem permStep_not_closed_on_preprocess_image :
    ∃ u t : Term symSignature,
      PermStep (preprocess u) t ∧ ∀ v : Term symSignature, preprocess v ≠ t := by
  refine ⟨Term.par (Term.id 1) (Term.gen (toboggan 2)), tobogganLayer 1 0 2, ?_,
    (not_in_preprocess_image_of_nf (toboggan 2)).2⟩
  rw [preprocess_par, preprocess_id, preprocess_gen, tobogganLayer_eq, layerTerm_eq, layerTerm_eq]
  exact CtxStep.root (PermRootRule.common (CommonRootRule.id_par_id_ctx 1 0
    (Term.par (Term.gen (toboggan 2)) (Term.id 0))))

/-! ### Non-termination of Verbatim `(R22)` (`main.tex:816`) -/

/-- The verbatim root rules of `R₀` from `fig:permrs`, keeping the printed self-loop in `(R22)`
at `main.tex:816` (`L^{k₁}_{ℓ₁}(τ_{d₁}) ; (L^{k₂}_{ℓ₂}(τ_{d₂}) ; t) → L^{k₁}_{ℓ₁}(τ_{d₁}) ;
(L^{k₂}_{ℓ₂}(τ_{d₂}) ; t)`), and excluding the repaired `(R22)` swap rule. -/
inductive LiteralPermRootRule : Term symSignature → Term symSignature → Prop
  /-- One of the nine structural rules `(R1)–(R9)`. -/
  | common {t₁ t₂ : Term symSignature} :
      CommonRootRule symSignature t₁ t₂ → LiteralPermRootRule t₁ t₂
  /-- `(R12)`: `σ_{0, n} → id_n`. -/
  | swap_zero_left (n : ℕ) :
      LiteralPermRootRule (symGen 0 n) (Term.id n)
  /-- `(R13)`: `σ_{n, 0} → id_n`. -/
  | swap_zero_right (n : ℕ) :
      LiteralPermRootRule (symGen n 0) (Term.id n)
  /-- `(R14)`: `σ_{n+1, m+2} → (σ_{n+1, m+1} ⊗ id_1) ; (id_{m+1} ⊗ τ_{n+2})`. -/
  | swap_reduce (n m : ℕ) :
      LiteralPermRootRule (symGen (n + 1) (m + 2))
        (Term.seq
          (Term.par (symGen (n + 1) (m + 1)) (Term.id 1))
          (Term.par (Term.id (m + 1)) (tobogganTerm (n + 2)))
          (by simp; omega))
  /-- `(R15)`: `L^{k₁}_{ℓ₁}(τ_{d₁}) ; L^{k₂}_{ℓ₂}(τ_{d₂}) →`
  `L^{k₂}_{ℓ₂}(τ_{d₂}) ; L^{k₁+1}_{ℓ₁-1}(τ_{d₁})` if `d₁ ≥ 2`, `d₂ ≥ 2`, `k₂ ≤ k₁`, and
  `k₁ + d₁ < k₂ + d₂`. -/
  | layer_nat (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (hle : k₂ ≤ k₁) (hlt : k₁ + d₁ < k₂ + d₂) :
      LiteralPermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
        (Term.seq (tobogganLayer k₂ ℓ₂ d₂) (tobogganLayer (k₁ + 1) (ℓ₁ - 1) d₁)
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            rw [tobogganLayer_cod (show 1 ≤ d₂ by omega),
              tobogganLayer_dom (show 1 ≤ d₁ by omega)]
            omega))
  /-- `(R16)`: right-contextualized `(R15)`. -/
  | layer_nat_ctx (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (t : Term symSignature)
      (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (h2t : (tobogganLayer k₂ ℓ₂ d₂).cod = t.dom)
      (hle : k₂ ≤ k₁) (hlt : k₁ + d₁ < k₂ + d₂) :
      LiteralPermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (Term.seq (tobogganLayer k₂ ℓ₂ d₂) t h2t)
          (by simp [hmatch]))
        (Term.seq (tobogganLayer k₂ ℓ₂ d₂)
          (Term.seq (tobogganLayer (k₁ + 1) (ℓ₁ - 1) d₁) t
            (by
              rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
                tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
              rw [tobogganLayer_cod (show 1 ≤ d₂ by omega)] at h2t
              rw [tobogganLayer_cod (show 1 ≤ d₁ by omega)]
              omega))
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            simp only [Term.dom_seq, tobogganLayer_cod (show 1 ≤ d₂ by omega),
              tobogganLayer_dom (show 1 ≤ d₁ by omega)]
            omega))
  /-- `(R17)`: `L^{k₁}_{ℓ₁}(τ_{d₁}) ; L^{k₂}_{ℓ₂}(τ_{d₂}) →`
  `L^{k₂}_{ℓ₂+1}(τ_{d₂-1}) ; L^{k₁+1}_{ℓ₁}(τ_{d₁-1})` if `d₁ ≥ 2`, `d₂ ≥ 2`, `k₂ ≤ k₁`,
  `k₂ + d₂ ≤ k₁ + d₁`, and `k₁ + 1 < k₂ + d₂`. -/
  | layer_con (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (hle1 : k₂ ≤ k₁) (hle2 : k₂ + d₂ ≤ k₁ + d₁) (hlt : k₁ + 1 < k₂ + d₂) :
      LiteralPermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
        (Term.seq (tobogganLayer k₂ (ℓ₂ + 1) (d₂ - 1)) (tobogganLayer (k₁ + 1) ℓ₁ (d₁ - 1))
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            rw [tobogganLayer_cod (show 1 ≤ d₂ - 1 by omega),
              tobogganLayer_dom (show 1 ≤ d₁ - 1 by omega)]
            omega))
  /-- `(R18)`: right-contextualized `(R17)`. -/
  | layer_con_ctx (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (t : Term symSignature)
      (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (h2t : (tobogganLayer k₂ ℓ₂ d₂).cod = t.dom)
      (hle1 : k₂ ≤ k₁) (hle2 : k₂ + d₂ ≤ k₁ + d₁) (hlt : k₁ + 1 < k₂ + d₂) :
      LiteralPermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (Term.seq (tobogganLayer k₂ ℓ₂ d₂) t h2t)
          (by simp [hmatch]))
        (Term.seq (tobogganLayer k₂ (ℓ₂ + 1) (d₂ - 1))
          (Term.seq (tobogganLayer (k₁ + 1) ℓ₁ (d₁ - 1)) t
            (by
              rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
                tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
              rw [tobogganLayer_cod (show 1 ≤ d₂ by omega)] at h2t
              rw [tobogganLayer_cod (show 1 ≤ d₁ - 1 by omega)]
              omega))
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            simp only [Term.dom_seq, tobogganLayer_cod (show 1 ≤ d₂ - 1 by omega),
              tobogganLayer_dom (show 1 ≤ d₁ - 1 by omega)]
            omega))
  /-- `(R19)`: `L^{k₁}_{ℓ₁}(τ_{d₁}) ; L^{k₂}_{ℓ₂}(τ_{d₂}) → L^{k₂}_{ℓ₁}(τ_{d₁+d₂-1})`
  if `d₁ ≥ 2`, `d₂ ≥ 2`, and `k₁ + 1 = k₂ + d₂`. -/
  | layer_fus (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (heq : k₁ + 1 = k₂ + d₂) :
      LiteralPermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
        (tobogganLayer k₂ ℓ₁ (d₁ + d₂ - 1))
  /-- `(R20)`: right-contextualized `(R19)`. -/
  | layer_fus_ctx (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (t : Term symSignature)
      (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (h2t : (tobogganLayer k₂ ℓ₂ d₂).cod = t.dom)
      (heq : k₁ + 1 = k₂ + d₂) :
      LiteralPermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (Term.seq (tobogganLayer k₂ ℓ₂ d₂) t h2t)
          (by simp [hmatch]))
        (Term.seq (tobogganLayer k₂ ℓ₁ (d₁ + d₂ - 1)) t
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            rw [tobogganLayer_cod (show 1 ≤ d₂ by omega)] at h2t
            rw [tobogganLayer_cod (show 1 ≤ d₁ + d₂ - 1 by omega)]
            omega))
  /-- `(R21)`: `L^{k₁}_{ℓ₁}(τ_{d₁}) ; L^{k₂}_{ℓ₂}(τ_{d₂}) →`
  `L^{k₂}_{ℓ₂}(τ_{d₂}) ; L^{k₁}_{ℓ₁}(τ_{d₁})` if `d₁ ≥ 2`, `d₂ ≥ 2`, and `k₂ + d₂ ≤ k₁`
  (equivalently `k₁ > k₂ + d₂ - 1`). -/
  | layer_com (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (hge : k₂ + d₂ ≤ k₁) :
      LiteralPermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
        (Term.seq (tobogganLayer k₂ ℓ₂ d₂) (tobogganLayer k₁ ℓ₁ d₁)
          (by
            rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
              tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
            rw [tobogganLayer_cod (show 1 ≤ d₂ by omega),
              tobogganLayer_dom (show 1 ≤ d₁ by omega)]
            omega))
  /-- Verbatim `(R22)` (`main.tex:816`) with identical LHS and RHS. -/
  | literal_layer_com_ctx (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (t : Term symSignature)
      (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
      (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
      (h2t : (tobogganLayer k₂ ℓ₂ d₂).cod = t.dom)
      (hge : k₂ + d₂ ≤ k₁) :
      LiteralPermRootRule
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (Term.seq (tobogganLayer k₂ ℓ₂ d₂) t h2t)
          (by simp [hmatch]))
        (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (Term.seq (tobogganLayer k₂ ℓ₂ d₂) t h2t)
          (by simp [hmatch]))

/-- Contextual closure of `LiteralPermRootRule`. -/
abbrev LiteralPermStep : Term symSignature → Term symSignature → Prop :=
  CtxStep LiteralPermRootRule

/-- Restriction of `LiteralPermStep` to preprocessed terms `⟨Σ₀⟩^pp`. -/
@[expose]
def LiteralPermStepPP (a b : PreprocessedTerm symSignature) : Prop :=
  LiteralPermStep a.toTerm b.toTerm

/-- Characterization of `LiteralPermStepPP` in terms of `LiteralPermStep`. -/
theorem literalPermStepPP_iff (a b : PreprocessedTerm symSignature) :
    LiteralPermStepPP a b ↔ LiteralPermStep a.toTerm b.toTerm := Iff.rfl

private theorem not_terminating_of_loop {α : Type*} {R : α → α → Prop} {x : α} (hloop : R x x) :
    ¬ Relation.Terminating R := by
  intro hwf
  exact (hwf.apply x).rec (motive := fun y _ ↦ y = x → False)
    (fun y _ ih hy ↦ ih x (hy ▸ hloop) rfl) rfl

/-- Counterexample (`main.tex:816` vs `prop:permterminaison`): under the verbatim `(R22)`
rule of `main.tex:816`, the preprocessed 4-wire term
`L²₀(τ₂) ; (L⁰₂(τ₂) ; L⁰₂(τ₂))` reduces to itself in one step, refuting termination on `⟨Σ₀⟩`. -/
theorem not_terminating_literalPermStep : ¬ Relation.Terminating LiteralPermStep := by
  let t₀ : Term symSignature :=
    Term.seq (tobogganLayer 2 0 2)
      (Term.seq (tobogganLayer 0 2 2) (tobogganLayer 0 2 2) rfl) rfl
  have hloop : LiteralPermStep t₀ t₀ :=
    CtxStep.root (LiteralPermRootRule.literal_layer_com_ctx 2 0 2 0 2 2 (tobogganLayer 0 2 2)
      (by decide) (by decide) rfl rfl (by decide))
  exact not_terminating_of_loop hloop

/-- Counterexample (`main.tex:816` vs `prop:permterminaison`): non-termination persists
when restricted to preprocessed terms `⟨Σ₀⟩^pp`. -/
theorem not_terminating_literalPermStepPP : ¬ Relation.Terminating LiteralPermStepPP := by
  let t₀ : Term symSignature :=
    Term.seq (tobogganLayer 2 0 2)
      (Term.seq (tobogganLayer 0 2 2) (tobogganLayer 0 2 2) rfl) rfl
  have hpp : t₀.IsPreprocessed :=
    (Term.isPreprocessed_iff _).mpr
      ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩,
        ⟨⟨trivial, ⟨rfl, rfl⟩, trivial⟩, ⟨trivial, ⟨rfl, rfl⟩, trivial⟩⟩⟩
  have hloop : LiteralPermStepPP ⟨t₀, hpp⟩ ⟨t₀, hpp⟩ :=
    CtxStep.root (LiteralPermRootRule.literal_layer_com_ctx 2 0 2 0 2 2 (tobogganLayer 0 2 2)
      (by decide) (by decide) rfl rfl (by decide))
  exact not_terminating_of_loop hloop

/-! ### Proposition 4 (`prop:permsoundness`, `main.tex:704-709`): Soundness of `R₀` -/

private theorem tobogganLayer_eq_par (k ℓ d : ℕ) :
    tobogganLayer k ℓ d = Term.par (Term.id k) (Term.par (tobogganTerm d) (Term.id ℓ)) := rfl

private theorem permProEq_seq_id_left {n : ℕ} {t : Term symSignature} (h : n = t.dom) :
    PermProEq (Term.seq (Term.id n) t (by simp [h])) t := by
  subst h; exact ProEq.seq_id_left t

private theorem permProEq_seq_id_right {n : ℕ} {t : Term symSignature} (h : t.cod = n) :
    PermProEq (Term.seq t (Term.id n) (by simp [h])) t := by
  subst h; exact ProEq.seq_id_right t

private theorem permProEq_id_par_eq {a b c : ℕ} (h : a + b = c) :
    PermProEq (Term.par (Term.id a) (Term.id b)) (Term.id c) := by
  subst h; exact ProEq.symm (ProEq.id_par a b)

private theorem permProEq_layer_nest (k a b ℓ : ℕ) (x : Term symSignature) :
    PermProEq
      (Term.par (Term.id (k + a)) (Term.par x (Term.id (b + ℓ))))
      (Term.par (Term.id k) (Term.par (Term.par (Term.id a) (Term.par x (Term.id b)))
        (Term.id ℓ))) := by
  have h1 : PermProEq
      (Term.par (Term.id (k + a)) (Term.par x (Term.id (b + ℓ))))
      (Term.par (Term.par (Term.id k) (Term.id a))
        (Term.par x (Term.par (Term.id b) (Term.id ℓ)))) :=
    ProEq.par_congr (ProEq.id_par k a) (ProEq.par_right (ProEq.id_par b ℓ))
  have h2 : PermProEq
      (Term.par (Term.par (Term.id k) (Term.id a))
        (Term.par x (Term.par (Term.id b) (Term.id ℓ))))
      (Term.par (Term.id k)
        (Term.par (Term.id a) (Term.par x (Term.par (Term.id b) (Term.id ℓ))))) :=
    ProEq.par_assoc (Term.id k) (Term.id a) _
  have h3 : PermProEq
      (Term.par (Term.id a) (Term.par x (Term.par (Term.id b) (Term.id ℓ))))
      (Term.par (Term.par (Term.id a) (Term.par x (Term.id b))) (Term.id ℓ)) :=
    ProEq.trans (ProEq.par_right (ProEq.symm (ProEq.par_assoc x (Term.id b) (Term.id ℓ))))
      (ProEq.symm (ProEq.par_assoc (Term.id a) (Term.par x (Term.id b)) (Term.id ℓ)))
  exact ProEq.trans h1 (ProEq.trans h2 (ProEq.par_right h3))

private theorem permProEq_sandwich_seq (k ℓ : ℕ) {a b : Term symSignature} (h : a.cod = b.dom) :
    PermProEq
      (Term.seq (Term.par (Term.id k) (Term.par a (Term.id ℓ)))
        (Term.par (Term.id k) (Term.par b (Term.id ℓ))) (by simp [h]))
      (Term.par (Term.id k) (Term.par (Term.seq a b h) (Term.id ℓ))) :=
  ProEq.trans (ProEq.symm (ProEq.id_par_seq k _ _ (by simp [h])))
    (ProEq.par_right (ProEq.symm (ProEq.seq_par_id a b h ℓ)))

private theorem permProEq_layer_id_right (a : ℕ) (x : Term symSignature) :
    PermProEq (Term.par (Term.id a) (Term.par x (Term.id 0)))
      (Term.par (Term.id a) x) :=
  ProEq.par_right (ProEq.par_id_right x)

private theorem permProEq_layer_id_left (b : ℕ) (x : Term symSignature) :
    PermProEq (Term.par (Term.id 0) (Term.par x (Term.id b)))
      (Term.par x (Term.id b)) :=
  ProEq.par_id_left (Term.par x (Term.id b))

private theorem permProEq_disjoint_slide (k₁ ℓ₁ k₂ ℓ₂ : ℕ) (u v : Term symSignature)
    (hmatch : (Term.par (Term.id k₁) (Term.par u (Term.id ℓ₁))).cod =
      (Term.par (Term.id k₂) (Term.par v (Term.id ℓ₂))).dom)
    (hge : k₂ + v.dom ≤ k₁) :
    PermProEq
      (Term.seq
        (Term.par (Term.id k₁) (Term.par u (Term.id ℓ₁)))
        (Term.par (Term.id k₂) (Term.par v (Term.id ℓ₂))) hmatch)
      (Term.seq
        (Term.par (Term.id k₂) (Term.par v (Term.id ℓ₂)))
        (Term.par (Term.id k₁) (Term.par u (Term.id ℓ₁)))
        (by
          have hu := u.sym_dom_eq_cod
          have hv := v.sym_dom_eq_cod
          simp only [Term.cod_par, Term.cod_id, Term.dom_par, Term.dom_id] at hmatch ⊢
          omega)) := by
  have hu := u.sym_dom_eq_cod
  have hv := v.sym_dom_eq_cod
  have hm : k₁ + (u.cod + ℓ₁) = k₂ + (v.dom + ℓ₂) := by simpa using hmatch
  let d := k₁ - (k₂ + v.dom)
  have hk1 : k₂ + v.dom + d = k₁ := by omega
  have hk1' : k₂ + v.cod + d = k₁ := by omega
  have hℓ2 : d + u.cod + ℓ₁ = ℓ₂ := by omega
  have hℓ2' : d + u.dom + ℓ₁ = ℓ₂ := by omega
  have hd := ProEq.disjoint_slide (S := symSignature) (E := PropEq0) k₂ d ℓ₁ u v
  simpa only [hk1, hk1', hℓ2, hℓ2'] using hd

/-- Algebraic derivation of `(R14)` from `(10)` (`eq:symmetryinduct`) and `(7)`. -/
private theorem permProEq_swap_reduce (n m : ℕ) :
    PermProEq (symGen (n + 1) (m + 2))
      (Term.seq
        (Term.par (symGen (n + 1) (m + 1)) (Term.id 1))
        (Term.par (Term.id (m + 1)) (tobogganTerm (n + 2)))
        (by simp; omega)) := by
  have hind := ProEq.eq_extra (S := symSignature) (E := PropEq0)
    (PropEqGen.symmetry_induct (n + 1) 0 (m + 1) 1)
  have hf1 : PermProEq
      (Term.par (Term.par (Term.id (n + 1)) (symGen 0 (m + 1))) (Term.id 1))
      (Term.id ((n + 1) + (m + 1) + 1)) := by
    refine ProEq.trans
      (ProEq.par_left (ProEq.par_right (ProEq.eq_extra (PropEqGen.empty_left (m + 1))))) ?_
    exact ProEq.trans (ProEq.par_left (ProEq.symm (ProEq.id_par (n + 1) (m + 1))))
      (ProEq.symm (ProEq.id_par ((n + 1) + (m + 1)) 1))
  have hf2 : PermProEq
      (Term.par (symGen (n + 1) (m + 1)) (symGen 0 1))
      (Term.par (symGen (n + 1) (m + 1)) (Term.id 1)) :=
    ProEq.par_right (ProEq.eq_extra (PropEqGen.empty_left 1))
  have hf3 : PermProEq
      (Term.par (Term.par (Term.id (m + 1)) (symGen (n + 1) 1)) (Term.id 0))
      (Term.par (Term.id (m + 1)) (tobogganTerm (n + 2))) :=
    ProEq.par_id_right _
  have h12 : PermProEq
      (Term.seq
        (Term.par (Term.par (Term.id (n + 1)) (symGen 0 (m + 1))) (Term.id 1))
        (Term.par (symGen (n + 1) (m + 1)) (symGen 0 1))
        (by simp))
      (Term.par (symGen (n + 1) (m + 1)) (Term.id 1)) := by
    have hstep := ProEq.seq_congr (h₁ := by simp) (h₂ := by simp) hf1 hf2
    exact ProEq.trans hstep (permProEq_seq_id_left (by simp))
  refine ProEq.trans hind ?_
  exact ProEq.seq_congr (h₁ := by simp; omega) (h₂ := by simp; omega) h12 hf3

/-- Toboggan fusion: `(id_{p-1} ⊗ τ_q) ; (τ_p ⊗ id_{q-1}) = τ_{p+q-1}` for all `p, q ≥ 1`,
derived directly from `(10)` (`eq:symmetryinduct`) and `(7)`. -/
private theorem permProEq_toboggan_fus (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    PermProEq
      (Term.seq
        (Term.par (Term.id (p - 1)) (tobogganTerm q))
        (Term.par (tobogganTerm p) (Term.id (q - 1)))
        (by simp; omega))
      (tobogganTerm (p + q - 1)) := by
  have hind := ProEq.eq_extra (S := symSignature) (E := PropEq0)
    (PropEqGen.symmetry_induct (p - 1) (q - 1) 1 0)
  have hEq : symGen ((p - 1) + (q - 1)) (1 + 0) = tobogganTerm (p + q - 1) := by
    rw [tobogganTerm_eq_symGen]
    congr 1; omega
  rw [hEq] at hind
  have hf1 : PermProEq
      (Term.par (Term.par (Term.id (p - 1)) (symGen (q - 1) 1)) (Term.id 0))
      (Term.par (Term.id (p - 1)) (tobogganTerm q)) :=
    ProEq.par_id_right _
  have hf2 : PermProEq
      (Term.par (symGen (p - 1) 1) (symGen (q - 1) 0))
      (Term.par (tobogganTerm p) (Term.id (q - 1))) :=
    ProEq.par_right (ProEq.eq_extra (PropEqGen.empty_right (q - 1)))
  have hf3 : PermProEq
      (Term.par (Term.par (Term.id 1) (symGen (p - 1) 0)) (Term.id (q - 1)))
      (Term.id (1 + (p - 1) + (q - 1))) := by
    refine ProEq.trans
      (ProEq.par_left (ProEq.par_right (ProEq.eq_extra (PropEqGen.empty_right (p - 1))))) ?_
    exact ProEq.trans (ProEq.par_left (ProEq.symm (ProEq.id_par 1 (p - 1))))
      (ProEq.symm (ProEq.id_par (1 + (p - 1)) (q - 1)))
  have h12 := ProEq.seq_congr (h₁ := by simp; omega)
    (h₂ := by simp; omega) hf1 hf2
  have h123 := ProEq.seq_congr (h₁ := by simp; omega)
    (h₂ := by simp; omega) h12 hf3
  have hrid := permProEq_seq_id_right
    (t := Term.seq (Term.par (Term.id (p - 1)) (tobogganTerm q))
      (Term.par (tobogganTerm p) (Term.id (q - 1))) (by simp; omega))
    (n := 1 + (p - 1) + (q - 1)) (by simp; omega)
  exact ProEq.symm (ProEq.trans hind (ProEq.trans h123 hrid))

/-- Self-composition of a toboggan: `τ_{b+1} ; τ_{b+1} = (τ_b ⊗ id_1) ; (id_1 ⊗ τ_b)` for `b ≥ 1`,
derived from fusion, `(9)` (`eq:naturality`), and `(8)` (`eq:involution`). -/
private theorem permProEq_toboggan_sq (b : ℕ) (hb : 1 ≤ b) :
    PermProEq
      (Term.seq (tobogganTerm (b + 1)) (tobogganTerm (b + 1)) rfl)
      (Term.seq
        (Term.par (tobogganTerm b) (Term.id 1))
        (Term.par (Term.id 1) (tobogganTerm b))
        (by simp; omega)) := by
  have hfus : PermProEq
      (Term.seq (Term.par (Term.id (b - 1)) (tobogganTerm 2))
        (Term.par (tobogganTerm b) (Term.id 1)) (by simp))
      (tobogganTerm (b + 1)) := by
    have h := permProEq_toboggan_fus b 2 hb (by decide)
    have heq : b + 2 - 1 = b + 1 := by omega
    simpa [heq] using h
  have hnat : PermProEq
      (Term.seq (Term.par (tobogganTerm b) (Term.id 1)) (tobogganTerm (b + 1))
        (by simp; omega))
      (Term.seq (tobogganTerm (b + 1)) (Term.par (Term.id 1) (tobogganTerm b))
        (by simp; omega)) := by
    have h := ProEq.eq_extra (S := symSignature) (E := PropEq0)
      (PropEqGen.naturality (tobogganTerm b) 1)
    have hd : (tobogganTerm b).dom = b := by simp; omega
    have hc : (tobogganTerm b).cod = b := by simp; omega
    simp only [hd, hc] at h
    simpa only [tobogganTerm_eq_symGen, Nat.add_sub_cancel] using h
  have hinv : PermProEq
      (Term.seq (Term.par (Term.id (b - 1)) (tobogganTerm 2))
        (Term.par (Term.id (b - 1)) (tobogganTerm 2)) (by simp))
      (Term.id (b + 1)) := by
    have h2 : PermProEq (Term.seq (tobogganTerm 2) (tobogganTerm 2) rfl) (Term.id 2) :=
      ProEq.eq_extra (PropEqGen.involution 1 1)
    have h3 : PermProEq (Term.par (Term.id (b - 1)) (Term.id 2)) (Term.id (b + 1)) :=
      permProEq_id_par_eq (by omega)
    exact ProEq.trans (ProEq.symm (ProEq.id_par_seq (b - 1) _ _ rfl))
      (ProEq.trans (ProEq.par_right h2) h3)
  let A := Term.par (Term.id (b - 1)) (tobogganTerm 2)
  let B := Term.par (tobogganTerm b) (Term.id 1)
  let C := Term.par (Term.id 1) (tobogganTerm b)
  let T := tobogganTerm (b + 1)
  have hAB : A.cod = B.dom := by simp [A, B]
  have hBT : B.cod = T.dom := by simp [B, T]; omega
  have hTC : T.cod = C.dom := by simp [T, C]; omega
  have hAA : A.cod = A.dom := by simp [A]
  have hAT : A.cod = T.dom := by simp [A, T]; omega
  have hBC : B.cod = C.dom := by simp [B, C]; omega
  have h1 : PermProEq (Term.seq T T rfl) (Term.seq (Term.seq A B hAB) T (by simp [hBT])) :=
    ProEq.seq_left rfl (by simp [hBT]) (ProEq.symm hfus)
  have h2 : PermProEq (Term.seq (Term.seq A B hAB) T (by simp [hBT]))
      (Term.seq A (Term.seq T C hTC) (by simp [hAT])) :=
    ProEq.trans (ProEq.seq_assoc A B T hAB hBT)
      (ProEq.seq_right (by simp [hAB]) (by simp [hAT]) hnat)
  have h3 : PermProEq (Term.seq A (Term.seq T C hTC) (by simp [hAT]))
      (Term.seq (Term.seq A T hAT) C (by simp [hTC])) :=
    ProEq.symm (ProEq.seq_assoc A T C hAT hTC)
  have h4 : PermProEq (Term.seq A T hAT) B := by
    have h4a : PermProEq (Term.seq A T hAT) (Term.seq A (Term.seq A B hAB) (by simp [hAA])) :=
      ProEq.seq_right hAT (by simp [hAA]) (ProEq.symm hfus)
    have h4b : PermProEq (Term.seq A (Term.seq A B hAB) (by simp [hAA]))
        (Term.seq (Term.seq A A hAA) B (by simp [hAB])) :=
      ProEq.symm (ProEq.seq_assoc A A B hAA hAB)
    have h4c : PermProEq (Term.seq (Term.seq A A hAA) B (by simp [hAB]))
        (Term.seq (Term.id (b + 1)) B (by simp [B]; omega)) :=
      ProEq.seq_left (by simp [hAB]) (by simp [B]; omega) hinv
    have h4d : PermProEq (Term.seq (Term.id (b + 1)) B (by simp [B]; omega)) B :=
      permProEq_seq_id_left (by simp [B]; omega)
    exact ProEq.trans h4a (ProEq.trans h4b (ProEq.trans h4c h4d))
  exact ProEq.trans h1 (ProEq.trans h2 (ProEq.trans h3 (ProEq.seq_left (by simp [hTC]) hBC h4)))

/-- Core contraction identity on `a + b + c + 1` wires (`b ≥ 1`):
`(id_a ⊗ τ_{b+c+1}) ; (τ_{a+b+1} ⊗ id_c) = (τ_{a+b} ⊗ id_{c+1}) ; (id_{a+1} ⊗ τ_{b+c})`. -/
private theorem permProEq_toboggan_con_core (a b c : ℕ) (hb : 1 ≤ b) :
    PermProEq
      (Term.seq
        (Term.par (Term.id a) (tobogganTerm (b + c + 1)))
        (Term.par (tobogganTerm (a + b + 1)) (Term.id c))
        (by simp; omega))
      (Term.seq
        (Term.par (tobogganTerm (a + b)) (Term.id (c + 1)))
        (Term.par (Term.id (a + 1)) (tobogganTerm (b + c)))
        (by simp; omega)) := by
  let F1 := Term.par (Term.id (a + b)) (tobogganTerm (c + 1))
  let F2 := Term.par (Term.id a) (Term.par (tobogganTerm b) (Term.id (c + 1)))
  let F3 := Term.par (Term.id (a + 1)) (Term.par (tobogganTerm b) (Term.id c))
  let F4 := Term.par (tobogganTerm (a + 1)) (Term.id (b + c))
  let M := Term.par (Term.id a) (Term.par (tobogganTerm (b + 1)) (Term.id c))
  have hL1 : PermProEq (Term.par (Term.id a) (tobogganTerm (b + c + 1)))
      (Term.seq F1 M (by simp [F1, M]; omega)) := by
    have hfus : PermProEq (Term.seq (Term.par (Term.id b) (tobogganTerm (c + 1)))
        (Term.par (tobogganTerm (b + 1)) (Term.id c)) (by simp; omega))
        (tobogganTerm (b + c + 1)) := by
      have h := permProEq_toboggan_fus (b + 1) (c + 1) (by omega) (by omega)
      have heq : (b + 1) + (c + 1) - 1 = b + c + 1 := by omega
      simpa [heq] using h
    refine ProEq.trans (ProEq.par_right (ProEq.symm hfus)) ?_
    refine ProEq.trans (ProEq.id_par_seq a _ _ (by simp; omega)) ?_
    exact ProEq.seq_left (by simp; omega) (by simp [F1]; omega)
      (ProEq.par_id_id_left a b _)
  have hL2 : PermProEq (Term.par (tobogganTerm (a + b + 1)) (Term.id c))
      (Term.seq M F4 (by simp [M, F4]; omega)) := by
    have hfus : PermProEq (Term.seq (Term.par (Term.id a) (tobogganTerm (b + 1)))
        (Term.par (tobogganTerm (a + 1)) (Term.id b)) (by simp; omega))
        (tobogganTerm (a + b + 1)) := by
      have h := permProEq_toboggan_fus (a + 1) (b + 1) (by omega) (by omega)
      have heq : (a + 1) + (b + 1) - 1 = a + b + 1 := by omega
      simpa [heq] using h
    refine ProEq.trans (ProEq.par_left (ProEq.symm hfus)) ?_
    refine ProEq.trans (ProEq.seq_par_id _ _ (by simp; omega) c) ?_
    refine ProEq.seq_congr (h₁ := by simp; omega)
      (h₂ := by simp [M, F4]; omega) (ProEq.par_assoc _ _ _) ?_
    exact ProEq.trans (ProEq.par_assoc _ _ _) (ProEq.par_right (ProEq.symm (ProEq.id_par b c)))
  have hMM : PermProEq (Term.seq M M (by simp [M]))
      (Term.seq F2 F3 (by simp [F2, F3]; omega)) := by
    refine ProEq.trans (permProEq_sandwich_seq a c rfl) ?_
    refine ProEq.trans (ProEq.par_right (ProEq.par_left (permProEq_toboggan_sq b hb))) ?_
    refine ProEq.trans (ProEq.par_right (ProEq.seq_par_id _ _ (by simp; omega) c)) ?_
    refine ProEq.trans (ProEq.id_par_seq a _ _ (by simp; omega)) ?_
    refine ProEq.seq_congr (h₁ := by simp; omega)
      (h₂ := by simp [F2, F3]; omega) ?_ ?_
    · exact ProEq.par_right (ProEq.trans (ProEq.par_assoc _ _ _)
        (ProEq.par_right (permProEq_id_par_eq (by omega))))
    · exact ProEq.trans (ProEq.par_right (ProEq.par_assoc _ _ _))
        (ProEq.par_id_id_left a 1 _)
  have h12_slide : PermProEq (Term.seq F1 F2 (by simp [F1, F2]; omega))
      (Term.seq F2 F1 (by simp [F1, F2]; omega)) := by
    have hF1 : PermProEq F1 (Term.par (Term.id (a + b)) (Term.par (tobogganTerm (c + 1))
        (Term.id 0))) :=
      ProEq.par_right (ProEq.symm (ProEq.par_id_right _))
    have hd := permProEq_disjoint_slide (a + b) 0 a (c + 1) (tobogganTerm (c + 1))
      (tobogganTerm b) (by simp; omega) (by simp; omega)
    exact ProEq.trans (ProEq.seq_left (by simp [F1, F2]; omega)
        (by simp [F2]; omega) hF1)
      (ProEq.trans hd (ProEq.seq_right (by simp; omega)
        (by simp [F1]; omega) (ProEq.symm hF1)))
  have h34_slide : PermProEq (Term.seq F3 F4 (by simp [F3, F4]; omega))
      (Term.seq F4 F3 (by simp [F3, F4]; omega)) := by
    have hF4 : PermProEq F4 (Term.par (Term.id 0) (Term.par (tobogganTerm (a + 1))
        (Term.id (b + c)))) :=
      ProEq.symm (ProEq.par_id_left _)
    have hd := permProEq_disjoint_slide (a + 1) c 0 (b + c) (tobogganTerm b)
      (tobogganTerm (a + 1)) (by simp; omega) (by simp)
    exact ProEq.trans (ProEq.seq_right (by simp [F3, F4]; omega)
        (by simp [F3]; omega) hF4)
      (ProEq.trans hd (ProEq.seq_left (by simp; omega)
        (by simp [F4]; omega) (ProEq.symm hF4)))
  have h14_slide : PermProEq (Term.seq F1 F4 (by simp [F1, F4]; omega))
      (Term.seq F4 F1 (by simp [F1, F4]; omega)) := by
    have hF1 : PermProEq F1 (Term.par (Term.id (a + b)) (Term.par (tobogganTerm (c + 1))
        (Term.id 0))) :=
      ProEq.par_right (ProEq.symm (ProEq.par_id_right _))
    have hF4 : PermProEq F4 (Term.par (Term.id 0) (Term.par (tobogganTerm (a + 1))
        (Term.id (b + c)))) :=
      ProEq.symm (ProEq.par_id_left _)
    have hd := permProEq_disjoint_slide (a + b) 0 0 (b + c) (tobogganTerm (c + 1))
      (tobogganTerm (a + 1)) (by simp; omega) (by simp; omega)
    exact ProEq.trans (ProEq.seq_congr (h₁ := by simp [F1, F4]; omega)
        (h₂ := by simp; omega) hF1 hF4)
      (ProEq.trans hd (ProEq.seq_congr (h₁ := by simp; omega)
        (h₂ := by simp [F1, F4]; omega) (ProEq.symm hF4) (ProEq.symm hF1)))
  have h24 : PermProEq (Term.seq F2 F4 (by simp [F2, F4]; omega))
      (Term.par (tobogganTerm (a + b)) (Term.id (c + 1))) := by
    have hF2 : PermProEq F2
        (Term.par (Term.par (Term.id a) (tobogganTerm b)) (Term.id (c + 1))) :=
      ProEq.symm (ProEq.par_assoc _ _ _)
    have hF4 : PermProEq F4
        (Term.par (Term.par (tobogganTerm (a + 1)) (Term.id (b - 1))) (Term.id (c + 1))) := by
      have heq : b - 1 + (c + 1) = b + c := by omega
      exact ProEq.trans (ProEq.par_right (heq ▸ ProEq.id_par (b - 1) (c + 1)))
        (ProEq.symm (ProEq.par_assoc _ _ _))
    have hfus : PermProEq (Term.seq (Term.par (Term.id a) (tobogganTerm b))
        (Term.par (tobogganTerm (a + 1)) (Term.id (b - 1))) (by simp; omega))
        (tobogganTerm (a + b)) := by
      have h := permProEq_toboggan_fus (a + 1) b (by omega) hb
      have heq : (a + 1) + b - 1 = a + b := by omega
      simpa [heq] using h
    refine ProEq.trans (ProEq.seq_congr (h₁ := by simp [F2, F4]; omega)
      (h₂ := by simp; omega) hF2 hF4) ?_
    exact ProEq.trans (ProEq.symm (ProEq.seq_par_id _ _ (by simp; omega) (c + 1)))
      (ProEq.par_left hfus)
  have h13 : PermProEq (Term.seq F1 F3 (by simp [F1, F3]; omega))
      (Term.par (Term.id (a + 1)) (tobogganTerm (b + c))) := by
    have hF1 : PermProEq F1
        (Term.par (Term.id (a + 1)) (Term.par (Term.id (b - 1)) (tobogganTerm (c + 1)))) := by
      have heq : a + 1 + (b - 1) = a + b := by omega
      exact ProEq.trans (ProEq.par_left (heq ▸ ProEq.id_par (a + 1) (b - 1)))
        (ProEq.par_assoc _ _ _)
    have hfus : PermProEq (Term.seq (Term.par (Term.id (b - 1)) (tobogganTerm (c + 1)))
        (Term.par (tobogganTerm b) (Term.id c)) (by simp; omega))
        (tobogganTerm (b + c)) := by
      have h := permProEq_toboggan_fus b (c + 1) hb (by omega)
      have heq : b + (c + 1) - 1 = b + c := by omega
      simpa [heq] using h
    refine ProEq.trans (ProEq.seq_left (by simp [F1, F3]; omega)
      (by simp [F3]; omega) hF1) ?_
    exact ProEq.trans (ProEq.symm (ProEq.id_par_seq (a + 1) _ _ (by simp; omega)))
      (ProEq.par_right hfus)
  have h1M : F1.cod = M.dom := by simp [F1, M]; omega
  have hMM' : M.cod = M.dom := by simp [M]
  have hM4 : M.cod = F4.dom := by simp [M, F4]; omega
  have h12' : F1.cod = F2.dom := by simp [F1, F2]; omega
  have h23' : F2.cod = F3.dom := by simp [F2, F3]; omega
  have h34' : F3.cod = F4.dom := by simp [F3, F4]; omega
  have h21' : F2.cod = F1.dom := by simp [F1, F2]; omega
  have h43' : F4.cod = F3.dom := by simp [F3, F4]; omega
  have h14' : F1.cod = F4.dom := by simp [F1, F4]; omega
  have h24' : F2.cod = F4.dom := by simp [F2, F4]; omega
  have h41' : F4.cod = F1.dom := by simp [F1, F4]; omega
  have h13' : F1.cod = F3.dom := by simp [F1, F3]; omega
  have hstep1 := ProEq.seq_congr (h₁ := by simp; omega)
    (h₂ := by simp [hMM']) hL1 hL2
  have hstep2 : PermProEq
      (Term.seq (Term.seq F1 M h1M) (Term.seq M F4 hM4) (by simp [hMM']))
      (Term.seq (Term.seq F1 F2 h12') (Term.seq F3 F4 h34') (by simp [h23'])) := by
    have ha := ProEq.seq_assoc (E := PropEq0) F1 M (Term.seq M F4 hM4) h1M (by simp [hMM'])
    have hb : PermProEq (Term.seq F1 (Term.seq M (Term.seq M F4 hM4) (by simp [hMM'])) h1M)
        (Term.seq F1 (Term.seq (Term.seq M M hMM') F4 (by simp [hM4])) h1M) :=
      ProEq.seq_right _ _ (ProEq.symm (ProEq.seq_assoc M M F4 hMM' hM4))
    have hc := ProEq.seq_right (u := F1) (v₁ := Term.seq (Term.seq M M hMM') F4 (by simp [hM4]))
      (v₂ := Term.seq (Term.seq F2 F3 h23') F4 (by simp [h34'])) h1M h12'
      (ProEq.seq_left (by simp [hM4]) (by simp [h34']) hMM)
    have hd : PermProEq (Term.seq F1 (Term.seq (Term.seq F2 F3 h23') F4 (by simp [h34'])) h12')
        (Term.seq F1 (Term.seq F2 (Term.seq F3 F4 h34') h23') h12') :=
      ProEq.seq_right _ _ (ProEq.seq_assoc F2 F3 F4 h23' h34')
    have he := ProEq.symm (ProEq.seq_assoc (E := PropEq0) F1 F2 (Term.seq F3 F4 h34') h12'
      (by simp [h23']))
    exact ProEq.trans ha (ProEq.trans hb (ProEq.trans hc (ProEq.trans hd he)))
  have hstep3 : PermProEq
      (Term.seq (Term.seq F1 F2 h12') (Term.seq F3 F4 h34') (by simp [h23']))
      (Term.seq (Term.seq F2 F4 h24') (Term.seq F1 F3 h13') (by simp [h41'])) := by
    have ha := ProEq.seq_congr (h₁ := by simp [h23']) (h₂ := by simp [h14']) h12_slide h34_slide
    have hb := ProEq.seq_assoc (E := PropEq0) F2 F1 (Term.seq F4 F3 h43') h21' (by simp [h14'])
    have hc : PermProEq (Term.seq F2 (Term.seq F1 (Term.seq F4 F3 h43') (by simp [h14'])) h21')
        (Term.seq F2 (Term.seq (Term.seq F1 F4 h14') F3 (by simp [h43'])) h21') :=
      ProEq.seq_right _ _ (ProEq.symm (ProEq.seq_assoc F1 F4 F3 h14' h43'))
    have hd := ProEq.seq_right (u := F2) (v₁ := Term.seq (Term.seq F1 F4 h14') F3 (by simp [h43']))
      (v₂ := Term.seq (Term.seq F4 F1 h41') F3 (by simp [h13'])) h21' h24'
      (ProEq.seq_left (by simp [h43']) (by simp [h13']) h14_slide)
    have he : PermProEq (Term.seq F2 (Term.seq (Term.seq F4 F1 h41') F3 (by simp [h13'])) h24')
        (Term.seq F2 (Term.seq F4 (Term.seq F1 F3 h13') h41') h24') :=
      ProEq.seq_right _ _ (ProEq.seq_assoc F4 F1 F3 h41' h13')
    have hf := ProEq.symm (ProEq.seq_assoc (E := PropEq0) F2 F4 (Term.seq F1 F3 h13') h24'
      (by simp [h41']))
    exact ProEq.trans ha (ProEq.trans hb (ProEq.trans hc (ProEq.trans hd (ProEq.trans he hf))))
  have hstep4 := ProEq.seq_congr (h₁ := by simp [h41'])
    (h₂ := by simp; omega) h24 h13
  exact ProEq.trans hstep1 (ProEq.trans hstep2 (ProEq.trans hstep3 hstep4))

private theorem permProEq_layer_nat (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
    (hle : k₂ ≤ k₁) (hlt : k₁ + d₁ < k₂ + d₂) :
    PermProEq
      (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
      (Term.seq (tobogganLayer k₂ ℓ₂ d₂) (tobogganLayer (k₁ + 1) (ℓ₁ - 1) d₁)
        (by
          rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
            tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
          rw [tobogganLayer_cod (show 1 ≤ d₂ by omega),
            tobogganLayer_dom (show 1 ≤ d₁ by omega)]
          omega)) := by
  have hm : k₁ + d₁ + ℓ₁ = k₂ + d₂ + ℓ₂ := by
    simpa [tobogganLayer_cod (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ by omega)] using hmatch
  let a := k₁ - k₂
  let b := k₂ + d₂ - 1 - (k₁ + d₁)
  let t := tobogganLayer a b d₁
  have ht_dom : t.dom = d₂ - 1 := by simp only [t, tobogganLayer_dom (show 1 ≤ d₁ by omega)]; omega
  have ht_cod : t.cod = d₂ - 1 := by simp only [t, tobogganLayer_cod (show 1 ≤ d₁ by omega)]; omega
  have hnat : PermProEq
      (Term.seq (Term.par t (Term.id 1)) (tobogganTerm d₂) (by simp [ht_cod]))
      (Term.seq (tobogganTerm d₂) (Term.par (Term.id 1) t)
        (by simp [ht_dom]; omega)) := by
    have h := ProEq.eq_extra (S := symSignature) (E := PropEq0) (PropEqGen.naturality t 1)
    simp only [ht_dom, ht_cod] at h
    exact h
  have hL1 : PermProEq (tobogganLayer k₁ ℓ₁ d₁)
      (Term.par (Term.id k₂) (Term.par (Term.par t (Term.id 1)) (Term.id ℓ₂))) := by
    have hk : k₁ = k₂ + a := by omega
    have hℓ : ℓ₁ = b + (1 + ℓ₂) := by omega
    have h1 := permProEq_layer_nest k₂ a b (1 + ℓ₂) (tobogganTerm d₁)
    rw [← tobogganLayer_eq_par, ← tobogganLayer_eq_par, ← hk, ← hℓ] at h1
    have h2 : PermProEq
        (Term.par (Term.id k₂) (Term.par t (Term.id (1 + ℓ₂))))
        (Term.par (Term.id k₂) (Term.par (Term.par t (Term.id 1)) (Term.id ℓ₂))) :=
      ProEq.par_right (ProEq.trans (ProEq.par_right (ProEq.id_par 1 ℓ₂))
        (ProEq.symm (ProEq.par_assoc t (Term.id 1) (Term.id ℓ₂))))
    exact ProEq.trans h1 h2
  have hR2 : PermProEq
      (Term.par (Term.id k₂) (Term.par (Term.par (Term.id 1) t) (Term.id ℓ₂)))
      (tobogganLayer (k₁ + 1) (ℓ₁ - 1) d₁) := by
    have hk : k₁ + 1 = (k₂ + 1) + a := by omega
    have hℓ : ℓ₁ - 1 = b + ℓ₂ := by omega
    have h1 : PermProEq
        (Term.par (Term.id k₂) (Term.par (Term.par (Term.id 1) t) (Term.id ℓ₂)))
        (Term.par (Term.id (k₂ + 1)) (Term.par t (Term.id ℓ₂))) :=
      ProEq.trans (ProEq.par_right (ProEq.par_assoc (Term.id 1) t (Term.id ℓ₂)))
        (ProEq.par_id_id_left k₂ 1 _)
    have h2 := ProEq.symm (permProEq_layer_nest (k₂ + 1) a b ℓ₂ (tobogganTerm d₁))
    rw [← tobogganLayer_eq_par, ← tobogganLayer_eq_par, ← hk, ← hℓ] at h2
    exact ProEq.trans h1 h2
  have hmid : PermProEq
      (Term.seq (Term.par (Term.id k₂) (Term.par (Term.par t (Term.id 1)) (Term.id ℓ₂)))
        (tobogganLayer k₂ ℓ₂ d₂)
        (by rw [tobogganLayer_dom (show 1 ≤ d₂ by omega)]; simp [ht_cod]; omega))
      (Term.seq (tobogganLayer k₂ ℓ₂ d₂)
        (Term.par (Term.id k₂) (Term.par (Term.par (Term.id 1) t) (Term.id ℓ₂)))
        (by rw [tobogganLayer_cod (show 1 ≤ d₂ by omega)]; simp [ht_dom]; omega)) := by
    refine ProEq.trans (permProEq_sandwich_seq k₂ ℓ₂
      (a := Term.par t (Term.id 1)) (b := tobogganTerm d₂) (by simp [ht_cod])) ?_
    refine ProEq.trans (ProEq.par_right (ProEq.par_left hnat)) ?_
    exact ProEq.symm (permProEq_sandwich_seq k₂ ℓ₂
      (a := tobogganTerm d₂) (b := Term.par (Term.id 1) t)
      (by simp [ht_dom]; omega))
  exact ProEq.trans (ProEq.seq_left hmatch _ hL1) (ProEq.trans hmid (ProEq.seq_right _ _ hR2))

private theorem permProEq_layer_con (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
    (hle1 : k₂ ≤ k₁) (hle2 : k₂ + d₂ ≤ k₁ + d₁) (hlt : k₁ + 1 < k₂ + d₂) :
    PermProEq
      (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
      (Term.seq (tobogganLayer k₂ (ℓ₂ + 1) (d₂ - 1)) (tobogganLayer (k₁ + 1) ℓ₁ (d₁ - 1))
        (by
          rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
            tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
          rw [tobogganLayer_cod (show 1 ≤ d₂ - 1 by omega),
            tobogganLayer_dom (show 1 ≤ d₁ - 1 by omega)]
          omega)) := by
  have hm : k₁ + d₁ + ℓ₁ = k₂ + d₂ + ℓ₂ := by
    simpa [tobogganLayer_cod (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ by omega)] using hmatch
  let a := k₁ - k₂
  let b := k₂ + d₂ - 1 - k₁
  let c := k₁ + d₁ - (k₂ + d₂)
  have hb : 1 ≤ b := by omega
  have hd1_eq : b + c + 1 = d₁ := by omega
  have hd2_eq : a + b + 1 = d₂ := by omega
  have hd1m : b + c = d₁ - 1 := by omega
  have hd2m : a + b = d₂ - 1 := by omega
  have hk1_eq : k₂ + a = k₁ := by omega
  have hℓ2_eq : c + ℓ₁ = ℓ₂ := by omega
  have hL1 : PermProEq (tobogganLayer k₁ ℓ₁ d₁)
      (Term.par (Term.id k₂) (Term.par (Term.par (Term.id a) (tobogganTerm (b + c + 1)))
        (Term.id ℓ₁))) := by
    have h1 := permProEq_layer_nest k₂ a 0 ℓ₁ (tobogganTerm d₁)
    rw [← tobogganLayer_eq_par, hk1_eq, Nat.zero_add] at h1
    have h2 : PermProEq (Term.par (Term.id a) (Term.par (tobogganTerm d₁) (Term.id 0)))
        (Term.par (Term.id a) (tobogganTerm d₁)) :=
      permProEq_layer_id_right a _
    refine ProEq.trans h1 ?_
    simpa only [hd1_eq] using ProEq.par_right (ProEq.par_left h2)
  have hL2 : PermProEq (tobogganLayer k₂ ℓ₂ d₂)
      (Term.par (Term.id k₂) (Term.par (Term.par (tobogganTerm (a + b + 1)) (Term.id c))
        (Term.id ℓ₁))) := by
    have h1 := permProEq_layer_nest k₂ 0 c ℓ₁ (tobogganTerm d₂)
    rw [← tobogganLayer_eq_par, Nat.add_zero, hℓ2_eq] at h1
    have h2 : PermProEq (Term.par (Term.id 0) (Term.par (tobogganTerm d₂) (Term.id c)))
        (Term.par (tobogganTerm d₂) (Term.id c)) :=
      permProEq_layer_id_left c _
    refine ProEq.trans h1 ?_
    simpa only [hd2_eq] using ProEq.par_right (ProEq.par_left h2)
  have hR1 : PermProEq
      (Term.par (Term.id k₂) (Term.par (Term.par (tobogganTerm (a + b)) (Term.id (c + 1)))
        (Term.id ℓ₁)))
      (tobogganLayer k₂ (ℓ₂ + 1) (d₂ - 1)) := by
    have h1 := permProEq_layer_nest k₂ 0 (c + 1) ℓ₁ (tobogganTerm (d₂ - 1))
    have hℓ : c + 1 + ℓ₁ = ℓ₂ + 1 := by omega
    rw [← tobogganLayer_eq_par, Nat.add_zero, hℓ] at h1
    have h2 : PermProEq (Term.par (tobogganTerm (d₂ - 1)) (Term.id (c + 1)))
        (Term.par (Term.id 0) (Term.par (tobogganTerm (d₂ - 1)) (Term.id (c + 1)))) :=
      ProEq.symm (permProEq_layer_id_left (c + 1) _)
    exact ProEq.trans (by simpa only [hd2m] using ProEq.par_right (ProEq.par_left h2))
      (ProEq.symm h1)
  have hR2 : PermProEq
      (Term.par (Term.id k₂) (Term.par (Term.par (Term.id (a + 1)) (tobogganTerm (b + c)))
        (Term.id ℓ₁)))
      (tobogganLayer (k₁ + 1) ℓ₁ (d₁ - 1)) := by
    have h1 := permProEq_layer_nest k₂ (a + 1) 0 ℓ₁ (tobogganTerm (d₁ - 1))
    have hk : k₂ + (a + 1) = k₁ + 1 := by omega
    rw [← tobogganLayer_eq_par, hk, Nat.zero_add] at h1
    have h2 : PermProEq (Term.par (Term.id (a + 1)) (tobogganTerm (d₁ - 1)))
        (Term.par (Term.id (a + 1)) (Term.par (tobogganTerm (d₁ - 1)) (Term.id 0))) :=
      ProEq.symm (permProEq_layer_id_right (a + 1) _)
    exact ProEq.trans (by simpa only [hd1m] using ProEq.par_right (ProEq.par_left h2))
      (ProEq.symm h1)
  have hmid : PermProEq
      (Term.seq
        (Term.par (Term.id k₂) (Term.par (Term.par (Term.id a) (tobogganTerm (b + c + 1)))
          (Term.id ℓ₁)))
        (Term.par (Term.id k₂) (Term.par (Term.par (tobogganTerm (a + b + 1)) (Term.id c))
          (Term.id ℓ₁))) (by simp; omega))
      (Term.seq
        (Term.par (Term.id k₂) (Term.par (Term.par (tobogganTerm (a + b)) (Term.id (c + 1)))
          (Term.id ℓ₁)))
        (Term.par (Term.id k₂) (Term.par (Term.par (Term.id (a + 1)) (tobogganTerm (b + c)))
          (Term.id ℓ₁))) (by simp; omega)) := by
    refine ProEq.trans (permProEq_sandwich_seq k₂ ℓ₁ (by simp; omega)) ?_
    refine ProEq.trans (ProEq.par_right (ProEq.par_left (permProEq_toboggan_con_core a b c hb))) ?_
    exact ProEq.symm (permProEq_sandwich_seq k₂ ℓ₁ (by simp; omega))
  exact ProEq.trans (ProEq.seq_congr hmatch (by simp; omega) hL1 hL2)
    (ProEq.trans hmid (ProEq.seq_congr (by simp; omega) _ hR1 hR2))

private theorem permProEq_layer_fus (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
    (heq : k₁ + 1 = k₂ + d₂) :
    PermProEq
      (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
      (tobogganLayer k₂ ℓ₁ (d₁ + d₂ - 1)) := by
  have hm : k₁ + d₁ + ℓ₁ = k₂ + d₂ + ℓ₂ := by
    simpa [tobogganLayer_cod (show 1 ≤ d₁ by omega),
      tobogganLayer_dom (show 1 ≤ d₂ by omega)] using hmatch
  have hk1 : k₂ + (d₂ - 1) = k₁ := by omega
  have hℓ2 : (d₁ - 1) + ℓ₁ = ℓ₂ := by omega
  have hL1 : PermProEq (tobogganLayer k₁ ℓ₁ d₁)
      (Term.par (Term.id k₂) (Term.par (Term.par (Term.id (d₂ - 1)) (tobogganTerm d₁))
        (Term.id ℓ₁))) := by
    have h1 := permProEq_layer_nest k₂ (d₂ - 1) 0 ℓ₁ (tobogganTerm d₁)
    rw [← tobogganLayer_eq_par, hk1, Nat.zero_add] at h1
    exact ProEq.trans h1 (ProEq.par_right (ProEq.par_left (permProEq_layer_id_right (d₂ - 1) _)))
  have hL2 : PermProEq (tobogganLayer k₂ ℓ₂ d₂)
      (Term.par (Term.id k₂) (Term.par (Term.par (tobogganTerm d₂) (Term.id (d₁ - 1)))
        (Term.id ℓ₁))) := by
    have h1 := permProEq_layer_nest k₂ 0 (d₁ - 1) ℓ₁ (tobogganTerm d₂)
    rw [← tobogganLayer_eq_par, Nat.add_zero, hℓ2] at h1
    exact ProEq.trans h1 (ProEq.par_right (ProEq.par_left (permProEq_layer_id_left (d₁ - 1) _)))
  have hfus : PermProEq
      (Term.seq (Term.par (Term.id (d₂ - 1)) (tobogganTerm d₁))
        (Term.par (tobogganTerm d₂) (Term.id (d₁ - 1))) (by simp; omega))
      (tobogganTerm (d₁ + d₂ - 1)) := by
    have h := permProEq_toboggan_fus d₂ d₁ (by omega) (by omega)
    have hc : d₂ + d₁ - 1 = d₁ + d₂ - 1 := by omega
    simpa only [hc] using h
  refine ProEq.trans (ProEq.seq_congr hmatch (by simp; omega) hL1 hL2) ?_
  refine ProEq.trans (permProEq_sandwich_seq k₂ ℓ₁ (by simp; omega)) ?_
  exact ProEq.par_right (ProEq.par_left hfus)

private theorem permProEq_layer_com (k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ : ℕ) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hmatch : (tobogganLayer k₁ ℓ₁ d₁).cod = (tobogganLayer k₂ ℓ₂ d₂).dom)
    (hge : k₂ + d₂ ≤ k₁) :
    PermProEq
      (Term.seq (tobogganLayer k₁ ℓ₁ d₁) (tobogganLayer k₂ ℓ₂ d₂) hmatch)
      (Term.seq (tobogganLayer k₂ ℓ₂ d₂) (tobogganLayer k₁ ℓ₁ d₁)
        (by
          rw [tobogganLayer_cod (show 1 ≤ d₁ by omega),
            tobogganLayer_dom (show 1 ≤ d₂ by omega)] at hmatch
          rw [tobogganLayer_cod (show 1 ≤ d₂ by omega),
            tobogganLayer_dom (show 1 ≤ d₁ by omega)]
          omega)) :=
  permProEq_disjoint_slide k₁ ℓ₁ k₂ ℓ₂ (tobogganTerm d₁) (tobogganTerm d₂) hmatch
    (by simp; omega)

private theorem permProEq_ctx_of_pair {a b c d t : Term symSignature}
    (hab : a.cod = b.dom) (hbt : b.cod = t.dom) (hcd : c.cod = d.dom) (hdt : d.cod = t.dom)
    (hpair : PermProEq (Term.seq a b hab) (Term.seq c d hcd)) :
    PermProEq
      (Term.seq a (Term.seq b t hbt) (by simp [hab]))
      (Term.seq c (Term.seq d t hdt) (by simp [hcd])) :=
  ProEq.trans (ProEq.symm (ProEq.seq_assoc a b t hab hbt))
    (ProEq.trans (ProEq.seq_left (by simp [hbt]) (by simp [hdt]) hpair)
      (ProEq.seq_assoc c d t hcd hdt))

/-- Every root rule of `R₀` is sound in `PRO_{Σ₀, E₀}`. -/
theorem PermRootRule.permProEq {t₁ t₂ : Term symSignature} (h : PermRootRule t₁ t₂) :
    PermProEq t₁ t₂ := by
  cases h with
  | common hc => exact hc.proEq
  | swap_zero_left n => exact ProEq.eq_extra (PropEqGen.empty_left n)
  | swap_zero_right n => exact ProEq.eq_extra (PropEqGen.empty_right n)
  | swap_reduce n m => exact permProEq_swap_reduce n m
  | layer_nat k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hle hlt =>
    exact permProEq_layer_nat k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hle hlt
  | layer_nat_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ t hd₁ hd₂ hmatch h2t hle hlt =>
    exact permProEq_ctx_of_pair hmatch h2t _ _
      (permProEq_layer_nat k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hle hlt)
  | layer_con k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hle1 hle2 hlt =>
    exact permProEq_layer_con k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hle1 hle2 hlt
  | layer_con_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ t hd₁ hd₂ hmatch h2t hle1 hle2 hlt =>
    exact permProEq_ctx_of_pair hmatch h2t _ _
      (permProEq_layer_con k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hle1 hle2 hlt)
  | layer_fus k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch heq =>
    exact permProEq_layer_fus k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch heq
  | layer_fus_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ t hd₁ hd₂ hmatch h2t heq =>
    exact ProEq.trans (ProEq.symm (ProEq.seq_assoc _ _ t hmatch h2t))
      (ProEq.seq_left (by simp [h2t]) _
        (permProEq_layer_fus k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch heq))
  | layer_com k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hge =>
    exact permProEq_layer_com k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hge
  | layer_com_ctx k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ t hd₁ hd₂ hmatch h2t hge =>
    exact permProEq_ctx_of_pair hmatch h2t _ _
      (permProEq_layer_com k₁ ℓ₁ d₁ k₂ ℓ₂ d₂ hd₁ hd₂ hmatch hge)

/-- **Proposition 4** (`prop:permsoundness`, `main.tex:704-709`):
`t₁ →*_{R₀} t₂ → PRO_{Σ₀, E₀} ⊢ t₁ = t₂` for all terms `t₁, t₂ ∈ ⟨Σ₀⟩` (in particular
for `t₁, t₂ ∈ ⟨Σ₀⟩^pp`). -/
theorem perm_soundness {t₁ t₂ : Term symSignature}
    (h : Relation.ReflTransGen PermStep t₁ t₂) :
    PermProEq t₁ t₂ :=
  CtxStep.reflTransGen_proEq PermRootRule.permProEq h

/-- Bidirectional soundness: `t₁ ↔*_{R₀} t₂ → PRO_{Σ₀, E₀} ⊢ t₁ = t₂`. -/
theorem perm_soundness_eqv {t₁ t₂ : Term symSignature}
    (h : Relation.EqvGen PermStep t₁ t₂) :
    PermProEq t₁ t₂ := by
  induction h with
  | rel _ _ hstep => exact CtxStep.proEq PermRootRule.permProEq hstep
  | refl t => exact ProEq.refl t
  | symm _ _ _ ih => exact ProEq.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact ProEq.trans ih1 ih2

end Papers.arxiv_2602_11035
