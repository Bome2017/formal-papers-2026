module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Condrey, "Privacy-Preserving Proof of
   Human Authorship via Zero-Knowledge Process Attestation", arXiv:2603.00179 (v3),
   https://arxiv.org/abs/2603.00179. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ComputationalIndistinguishability
public import PaperLib.InformationTheory.Renyi.Entropy

import PaperLib.Computability.Circuit.Defs.Combinators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shared Cryptographic Definitions, Product Indistinguishability, and Privacy Dimensions

This module provides the shared definitions and computational-indistinguishability infrastructure
for the Lean 4 formalization of `paper.tex` (`arXiv:2603.00179v3`),

1. **Product ensembles and computational indistinguishability**: builds on the canonical
   `Computability.IsNegligible`, `Computability.distinguishingAdvantage`,
   `Computability.ComputationallyIndistinguishable`, and `PMF.prod` carriers, proving that
   independent bitstring concatenation `pmfProdBits` preserves non-uniform polynomial-size circuit
   indistinguishability (`computationallyIndistinguishable_pmfProdBits`) via circuit input
   hardwiring and averaging.
2. **Privacy dimensions for process attestation** (Section III.B, Definitions 1–4):
   - `HasBehavioralPrivacy`
   - `HasTemporalPrivacy`
   - `HasContentPrivacy`
   - `HasUnlinkability`
3. **ZK-PoP checkpoint data structures** (Section IV.C):
   `CheckpointPublicInput` and `CheckpointWitness` carrying the exact public inputs
   $(h_i, R_i, h_{i-1}, d_i, \boldsymbol{\mu}, \boldsymbol{\sigma})$ and private witness
   $(\mathbf{f}_i, \{s_j\}_{j=0}^N, \tau_{i-1}, \tau_i, \mathbf{r}_i, \delta_i)$.

## Main declarations

* `Papers.arxiv_2603_00179.pmfProdBits`, `Papers.arxiv_2603_00179.pmfProdBits_apply`,
  `Papers.arxiv_2603_00179.computationallyIndistinguishable_of_eq`,
  `Papers.arxiv_2603_00179.hasCircuitSize_fixLeft`,
  `Papers.arxiv_2603_00179.computationallyIndistinguishable_pmfProdBits`.
* `Papers.arxiv_2603_00179.HasBehavioralPrivacy`, `Papers.arxiv_2603_00179.HasTemporalPrivacy`,
  `Papers.arxiv_2603_00179.HasContentPrivacy`, `Papers.arxiv_2603_00179.HasUnlinkability`,
  and their `_def`, `_iff`, `_of_eq`, and `_of_simulator` theorems.
* `Papers.arxiv_2603_00179.CheckpointPublicInput`,
  `Papers.arxiv_2603_00179.CheckpointWitness`.

## Source correspondence

* Section III.B (`\label{sec:privacy-requirements}`, lines 159–182):
  - Definition 1 (`\label{def:behavioral-privacy}`, lines 163–167): `HasBehavioralPrivacy`,
    `hasBehavioralPrivacy_iff_ne`, `hasBehavioralPrivacy_of_eq_on`,
    `hasBehavioralPrivacy_of_simulator`.
  - Definition 2 (`\label{def:temporal-privacy}`, lines 169–172): `HasTemporalPrivacy`,
    `hasTemporalPrivacy_of_duration_only`, `hasTemporalPrivacy_of_simulator`.
  - Definition 3 (`\label{def:content-privacy}`, lines 174–177): `HasContentPrivacy`,
    `hasContentPrivacy_of_factorsThrough`, `hasContentPrivacy_of_simulator`.
  - Definition 4 (`\label{def:unlinkability}`, lines 179–182): `HasUnlinkability`,
    `hasUnlinkability_of_author_indep`.
* Section IV.C (`\label{sec:construction}`, lines 329–344):
  `CheckpointPublicInput`, `CheckpointWitness`.
-/

public section

noncomputable section

open Computability
open scoped ENNReal

namespace Papers.arxiv_2603_00179

/-! ### Bitstring Product Ensembles and Computational Indistinguishability -/

/-- Independent concatenation of two bitstring distributions $P : \mathrm{PMF}\,(\alpha \to
\mathrm{Bool})$ and $Q : \mathrm{PMF}\,(\beta \to \mathrm{Bool})$ into a single bitstring
distribution on $(\alpha \oplus \beta) \to \mathrm{Bool}$ via `PMF.prod` and `Sum.elim`. -/
def pmfProdBits {α β : Type*} (P : PMF (α → Bool)) (Q : PMF (β → Bool)) :
    PMF ((α ⊕ β) → Bool) :=
  (P.prod Q).map fun p ↦ Sum.elim p.1 p.2

/-- Definitional unfolding of `pmfProdBits`. -/
theorem pmfProdBits_def {α β : Type*} (P : PMF (α → Bool)) (Q : PMF (β → Bool)) :
    pmfProdBits P Q = (P.prod Q).map fun p ↦ Sum.elim p.1 p.2 := by rfl

private lemma sum_elim_eq_iff {α β : Type*} (v : (α ⊕ β) → Bool) (x : α → Bool) (y : β → Bool) :
    v = Sum.elim x y ↔ x = v ∘ Sum.inl ∧ y = v ∘ Sum.inr := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; funext s; cases s <;> rfl

/-- Pointwise evaluation of `pmfProdBits`:
$(P \otimes Q)(v) = P(v \circ \mathrm{inl}) \cdot Q(v \circ \mathrm{inr})$. -/
@[simp]
theorem pmfProdBits_apply {α β : Type*} (P : PMF (α → Bool)) (Q : PMF (β → Bool))
    (v : (α ⊕ β) → Bool) :
    pmfProdBits P Q v = P (v ∘ Sum.inl) * Q (v ∘ Sum.inr) := by
  classical
  rw [pmfProdBits_def, PMF.map_apply]
  have hsingle : ∀ p : (α → Bool) × (β → Bool),
      p ≠ (v ∘ Sum.inl, v ∘ Sum.inr) →
        (if v = Sum.elim p.1 p.2 then (P.prod Q) p else 0) = 0 := by
    intro ⟨x, y⟩ hne
    rw [ite_eq_right_iff]
    intro hv
    rcases (sum_elim_eq_iff v x y).mp hv with ⟨rfl, rfl⟩
    exact absurd rfl hne
  rw [tsum_eq_single (v ∘ Sum.inl, v ∘ Sum.inr) hsingle]
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := (sum_elim_eq_iff v _ _).mpr ⟨rfl, rfl⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hv), PMF.prod_apply]

/-- Pointwise equality of two bitstring ensembles implies `ComputationallyIndistinguishable`. -/
theorem computationallyIndistinguishable_of_eq {α : ℕ → Type*}
    {X Y : (lam : ℕ) → PMF (α lam → Bool)} (h : ∀ lam, X lam = Y lam) :
    ComputationallyIndistinguishable X Y := by
  have hfun : X = Y := funext h
  subst hfun
  exact ComputationallyIndistinguishable.refl X

/-- Hardwiring any fixed Boolean assignment $\omega : \alpha \to \mathrm{Bool}$ to the left input
summand of a Boolean function over $\alpha \oplus \beta$ preserves De Morgan circuit size bounds. -/
theorem hasCircuitSize_fixLeft {α β : Type*} {C : ((α ⊕ β) → Bool) → Bool} {s : ℕ}
    (hC : BooleanCircuit.HasCircuitSize C s) (ω : α → Bool) :
    BooleanCircuit.HasCircuitSize (fun y ↦ C (Sum.elim ω y)) s := by
  obtain ⟨C₀, hs, hc⟩ := hC
  have hswap : BooleanCircuit.HasCircuitSize (fun v : (β ⊕ α) → Bool ↦ C (v ∘ Sum.swap)) s :=
    ⟨C₀.mapInput Sum.swap, by simpa [BooleanCircuit.Circuit.size_mapInput] using hs,
      fun v ↦ (C₀.eval_mapInput Sum.swap v).trans (hc (v ∘ Sum.swap))⟩
  have hfix := Computability.hasCircuitSize_fixCoins hswap ω
  have heq : (fun y : β → Bool ↦ C ((Sum.elim y ω) ∘ Sum.swap)) = fun y ↦ C (Sum.elim ω y) := by
    funext y; congr 1; funext s; cases s <;> rfl
  rwa [heq] at hfix

private lemma pmfProdBits_map_eq_bind_right {α β γ : Type*} (P : PMF (α → Bool))
    (Q : PMF (β → Bool)) (f : ((α ⊕ β) → Bool) → γ) :
    (pmfProdBits P Q).map f = Q.bind fun ω ↦ P.map fun x ↦ f (Sum.elim x ω) := by
  classical
  have hprod : P.prod Q = Q.bind fun ω ↦ P.map fun x ↦ (x, ω) := by
    ext ⟨x, ω⟩
    rw [PMF.prod_apply, PMF.bind_apply, tsum_eq_single ω]
    · rw [PMF.map_apply, tsum_eq_single x]
      · simp [mul_comm]
      · intro x' hx'; simp [hx'.symm]
    · intro ω' hω'
      rw [PMF.map_apply]
      simp [hω'.symm]
  rw [pmfProdBits_def, hprod, PMF.map_comp, PMF.map_bind]
  congr 1; funext ω; rw [PMF.map_comp]; rfl

private lemma pmfProdBits_map_eq_bind_left {α β γ : Type*} (P : PMF (α → Bool))
    (Q : PMF (β → Bool)) (f : ((α ⊕ β) → Bool) → γ) :
    (pmfProdBits P Q).map f = P.bind fun ω ↦ Q.map fun y ↦ f (Sum.elim ω y) := by
  classical
  have hprod : P.prod Q = P.bind fun ω ↦ Q.map fun y ↦ (ω, y) := by
    ext ⟨ω, y⟩
    rw [PMF.prod_apply, PMF.bind_apply, tsum_eq_single ω]
    · rw [PMF.map_apply, tsum_eq_single y]
      · simp
      · intro y' hy'; simp [hy'.symm]
    · intro ω' hω'
      rw [PMF.map_apply]
      simp [hω'.symm]
  rw [pmfProdBits_def, hprod, PMF.map_comp, PMF.map_bind]
  congr 1; funext ω; rw [PMF.map_comp]; rfl

private lemma exists_right_fixing_ge_prod_advantage {α β : Type*} [Finite β]
    (P Q : PMF (α → Bool)) (R : PMF (β → Bool)) (D : ((α ⊕ β) → Bool) → Bool) :
    ∃ ω : β → Bool,
      Computability.distinguishingAdvantage (pmfProdBits P R) (pmfProdBits Q R) D ≤
        Computability.distinguishingAdvantage P Q (fun x ↦ D (Sum.elim x ω)) := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  obtain ⟨ω₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ω : β → Bool ↦ Computability.distinguishingAdvantage P Q (fun x ↦ D (Sum.elim x ω)))
    Finset.univ_nonempty
  refine ⟨ω₀, ?_⟩
  rw [Computability.distinguishingAdvantage_def,
    pmfProdBits_map_eq_bind_right P R D, pmfProdBits_map_eq_bind_right Q R D,
    PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ ENNReal.mul_ne_top (R.apply_ne_top ω) ((P.map _).apply_ne_top _)),
    ENNReal.toReal_sum (fun ω _ ↦ ENNReal.mul_ne_top (R.apply_ne_top ω) ((Q.map _).apply_ne_top _)),
    ← Finset.sum_sub_distrib]
  have hsum_one : ∑ ω : β → Bool, (R ω).toReal = 1 := R.sum_toReal_eq_one
  calc |∑ ω : β → Bool,
          ((R ω * (P.map fun x ↦ D (Sum.elim x ω)) true).toReal -
            (R ω * (Q.map fun x ↦ D (Sum.elim x ω)) true).toReal)|
      = |∑ ω : β → Bool, (R ω).toReal *
          (((P.map fun x ↦ D (Sum.elim x ω)) true).toReal -
            ((Q.map fun x ↦ D (Sum.elim x ω)) true).toReal)| := by
        congr 1
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub]
    _ ≤ ∑ ω : β → Bool, |(R ω).toReal *
          (((P.map fun x ↦ D (Sum.elim x ω)) true).toReal -
            ((Q.map fun x ↦ D (Sum.elim x ω)) true).toReal)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω : β → Bool, (R ω).toReal *
          Computability.distinguishingAdvantage P Q (fun x ↦ D (Sum.elim x ω)) :=
        Finset.sum_congr rfl fun ω _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
            Computability.distinguishingAdvantage_def]
    _ ≤ ∑ ω : β → Bool, (R ω).toReal *
          Computability.distinguishingAdvantage P Q (fun x ↦ D (Sum.elim x ω₀)) :=
        Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (hmax ω (Finset.mem_univ ω)) ENNReal.toReal_nonneg
    _ = Computability.distinguishingAdvantage P Q (fun x ↦ D (Sum.elim x ω₀)) := by
        rw [← Finset.sum_mul, hsum_one, one_mul]

private lemma exists_left_fixing_ge_prod_advantage {α β : Type*} [Finite α]
    (R : PMF (α → Bool)) (P Q : PMF (β → Bool)) (D : ((α ⊕ β) → Bool) → Bool) :
    ∃ ω : α → Bool,
      Computability.distinguishingAdvantage (pmfProdBits R P) (pmfProdBits R Q) D ≤
        Computability.distinguishingAdvantage P Q (fun y ↦ D (Sum.elim ω y)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨ω₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ω : α → Bool ↦ Computability.distinguishingAdvantage P Q (fun y ↦ D (Sum.elim ω y)))
    Finset.univ_nonempty
  refine ⟨ω₀, ?_⟩
  rw [Computability.distinguishingAdvantage_def,
    pmfProdBits_map_eq_bind_left R P D, pmfProdBits_map_eq_bind_left R Q D,
    PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ ENNReal.mul_ne_top (R.apply_ne_top ω) ((P.map _).apply_ne_top _)),
    ENNReal.toReal_sum (fun ω _ ↦ ENNReal.mul_ne_top (R.apply_ne_top ω) ((Q.map _).apply_ne_top _)),
    ← Finset.sum_sub_distrib]
  have hsum_one : ∑ ω : α → Bool, (R ω).toReal = 1 := R.sum_toReal_eq_one
  calc |∑ ω : α → Bool,
          ((R ω * (P.map fun y ↦ D (Sum.elim ω y)) true).toReal -
            (R ω * (Q.map fun y ↦ D (Sum.elim ω y)) true).toReal)|
      = |∑ ω : α → Bool, (R ω).toReal *
          (((P.map fun y ↦ D (Sum.elim ω y)) true).toReal -
            ((Q.map fun y ↦ D (Sum.elim ω y)) true).toReal)| := by
        congr 1
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub]
    _ ≤ ∑ ω : α → Bool, |(R ω).toReal *
          (((P.map fun y ↦ D (Sum.elim ω y)) true).toReal -
            ((Q.map fun y ↦ D (Sum.elim ω y)) true).toReal)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω : α → Bool, (R ω).toReal *
          Computability.distinguishingAdvantage P Q (fun y ↦ D (Sum.elim ω y)) :=
        Finset.sum_congr rfl fun ω _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
            Computability.distinguishingAdvantage_def]
    _ ≤ ∑ ω : α → Bool, (R ω).toReal *
          Computability.distinguishingAdvantage P Q (fun y ↦ D (Sum.elim ω₀ y)) :=
        Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (hmax ω (Finset.mem_univ ω)) ENNReal.toReal_nonneg
    _ = Computability.distinguishingAdvantage P Q (fun y ↦ D (Sum.elim ω₀ y)) := by
        rw [← Finset.sum_mul, hsum_one, one_mul]

/-- **Independent product preservation for non-uniform computational indistinguishability**:
if $X_1 \approx_c Y_1$ and $X_2 \approx_c Y_2$ against polynomial-size Boolean circuits, then
their independent bitstring concatenations `pmfProdBits (X₁ lam) (X₂ lam)` and
`pmfProdBits (Y₁ lam) (Y₂ lam)` are computationally indistinguishable. -/
theorem computationallyIndistinguishable_pmfProdBits {α β : ℕ → Type*}
    [∀ lam, Finite (α lam)] [∀ lam, Finite (β lam)]
    {X₁ Y₁ : (lam : ℕ) → PMF (α lam → Bool)} {X₂ Y₂ : (lam : ℕ) → PMF (β lam → Bool)}
    (h₁ : ComputationallyIndistinguishable X₁ Y₁)
    (h₂ : ComputationallyIndistinguishable X₂ Y₂) :
    ComputationallyIndistinguishable
      (fun lam ↦ pmfProdBits (X₁ lam) (X₂ lam))
      (fun lam ↦ pmfProdBits (Y₁ lam) (Y₂ lam)) := by
  rw [Computability.computationallyIndistinguishable_iff] at h₁ h₂ ⊢
  intro p D hsize
  have hexR := fun lam ↦ exists_right_fixing_ge_prod_advantage (X₁ lam) (Y₁ lam) (X₂ lam) (D lam)
  have hexL := fun lam ↦ exists_left_fixing_ge_prod_advantage (Y₁ lam) (X₂ lam) (Y₂ lam) (D lam)
  have hneg₁ : Computability.IsNegligible fun lam ↦
      Computability.distinguishingAdvantage (X₁ lam) (Y₁ lam)
        (fun x ↦ D lam (Sum.elim x (hexR lam).choose)) :=
    h₁ p (fun lam x ↦ D lam (Sum.elim x (hexR lam).choose))
      (fun lam ↦ Computability.hasCircuitSize_fixCoins (hsize lam) _)
  have hneg₂ : Computability.IsNegligible fun lam ↦
      Computability.distinguishingAdvantage (X₂ lam) (Y₂ lam)
        (fun y ↦ D lam (Sum.elim (hexL lam).choose y)) :=
    h₂ p (fun lam y ↦ D lam (Sum.elim (hexL lam).choose y))
      (fun lam ↦ hasCircuitSize_fixLeft (hsize lam) _)
  refine (hneg₁.add hneg₂).mono ⟨0, fun lam _ ↦ ?_⟩
  rw [abs_of_nonneg (Computability.distinguishingAdvantage_nonneg _ _ _),
    abs_of_nonneg (add_nonneg (Computability.distinguishingAdvantage_nonneg _ _ _)
      (Computability.distinguishingAdvantage_nonneg _ _ _))]
  exact (Computability.distinguishingAdvantage_triangle
    (pmfProdBits (X₁ lam) (X₂ lam)) (pmfProdBits (Y₁ lam) (X₂ lam))
    (pmfProdBits (Y₁ lam) (Y₂ lam)) (D lam)).trans
    (add_le_add (hexR lam).choose_spec (hexL lam).choose_spec)

/-! ### Section III.B: Privacy Dimensions for Process Attestation (Definitions 1–4) -/

/-- **Definition 1 (`\label{def:behavioral-privacy}`, Behavioral Privacy)**: for any public
statement $x$ and any two behavioral feature vectors $\mathbf{f}, \mathbf{f}' \in \mathbb{R}^m$
both satisfying the attestation predicate $P(x, \cdot)$, the resulting proof ensembles
$\{\mathsf{Prove}(\lambda, x, \mathbf{f})\}$ and $\{\mathsf{Prove}(\lambda, x, \mathbf{f}')\}$ are
computationally indistinguishable against polynomial-size (equivalently, randomized polynomial-size)
adversaries. -/
def HasBehavioralPrivacy {X : Type*} {ProofBits : ℕ → Type*} {m : ℕ}
    (P : X → (Fin m → ℝ) → Prop)
    (prove : (lam : ℕ) → X → (Fin m → ℝ) → PMF (ProofBits lam → Bool)) : Prop :=
  ∀ (x : X) (f f' : Fin m → ℝ), P x f → P x f' →
    ComputationallyIndistinguishable (fun lam ↦ prove lam x f) (fun lam ↦ prove lam x f')

/-- Definitional unfolding of `HasBehavioralPrivacy`. -/
theorem hasBehavioralPrivacy_def {X : Type*} {ProofBits : ℕ → Type*} {m : ℕ}
    (P : X → (Fin m → ℝ) → Prop)
    (prove : (lam : ℕ) → X → (Fin m → ℝ) → PMF (ProofBits lam → Bool)) :
    HasBehavioralPrivacy P prove =
      ∀ (x : X) (f f' : Fin m → ℝ), P x f → P x f' →
        ComputationallyIndistinguishable (fun lam ↦ prove lam x f) (fun lam ↦ prove lam x f') := by
  rfl

/-- Logical characterization of `HasBehavioralPrivacy`. -/
@[simp, grind =]
theorem hasBehavioralPrivacy_iff {X : Type*} {ProofBits : ℕ → Type*} {m : ℕ}
    (P : X → (Fin m → ℝ) → Prop)
    (prove : (lam : ℕ) → X → (Fin m → ℝ) → PMF (ProofBits lam → Bool)) :
    HasBehavioralPrivacy P prove ↔
      ∀ (x : X) (f f' : Fin m → ℝ), P x f → P x f' →
        ComputationallyIndistinguishable (fun lam ↦ prove lam x f) (fun lam ↦ prove lam x f') := by
  rfl

/-- Equivalence of `HasBehavioralPrivacy` with the quantifier restricted to distinct feature
vectors $\mathbf{f} \ne \mathbf{f}'$ (matching the wording of Definition 1, line 165). -/
theorem hasBehavioralPrivacy_iff_ne {X : Type*} {ProofBits : ℕ → Type*} {m : ℕ}
    (P : X → (Fin m → ℝ) → Prop)
    (prove : (lam : ℕ) → X → (Fin m → ℝ) → PMF (ProofBits lam → Bool)) :
    HasBehavioralPrivacy P prove ↔
      ∀ (x : X) (f f' : Fin m → ℝ), f ≠ f' → P x f → P x f' →
        ComputationallyIndistinguishable (fun lam ↦ prove lam x f) (fun lam ↦ prove lam x f') := by
  refine ⟨fun h x f f' _ hf hf' ↦ h x f f' hf hf', fun h x f f' hf hf' ↦ ?_⟩
  rcases eq_or_ne f f' with rfl | hne
  · exact ComputationallyIndistinguishable.refl _
  · exact h x f f' hne hf hf'

/-- Any prover whose output distribution on valid behavioral witnesses depends only on $x$
satisfies `HasBehavioralPrivacy`. -/
theorem hasBehavioralPrivacy_of_eq_on {X : Type*} {ProofBits : ℕ → Type*} {m : ℕ}
    {P : X → (Fin m → ℝ) → Prop}
    {prove : (lam : ℕ) → X → (Fin m → ℝ) → PMF (ProofBits lam → Bool)}
    (h : ∀ lam x f f', P x f → P x f' → prove lam x f = prove lam x f') :
    HasBehavioralPrivacy P prove := by
  exact fun x f f' hf hf' ↦ computationallyIndistinguishable_of_eq fun lam ↦ h lam x f f' hf hf'

/-- Any prover whose transcript on valid witnesses $(x, \mathbf{f})$ is computationally
indistinguishable from a witness-independent simulator $\mathcal{S}(\lambda, x)$ satisfies
`HasBehavioralPrivacy`. -/
theorem hasBehavioralPrivacy_of_simulator {X : Type*} {ProofBits : ℕ → Type*} {m : ℕ}
    {P : X → (Fin m → ℝ) → Prop}
    {prove : (lam : ℕ) → X → (Fin m → ℝ) → PMF (ProofBits lam → Bool)}
    (sim : (lam : ℕ) → X → PMF (ProofBits lam → Bool))
    (hsim : ∀ x f, P x f →
      ComputationallyIndistinguishable (fun lam ↦ prove lam x f) (fun lam ↦ sim lam x)) :
    HasBehavioralPrivacy P prove := by
  exact fun x f f' hf hf' ↦ (hsim x f hf).trans (hsim x f' hf').symm

/-- **Definition 2 (`\label{def:temporal-privacy}`, Temporal Privacy)**: for any start timestamp
$t_0 \in \mathbb{R}$, temporal shift $\Delta \in \mathbb{R}$, and claimed duration $d \in
\mathbb{N}$, proofs generated at $t_0$ and $t_0 + \Delta$ for the same claimed duration $d$ are
computationally indistinguishable. -/
def HasTemporalPrivacy {ProofBits : ℕ → Type*}
    (proveTime : (lam : ℕ) → ℝ → ℕ → PMF (ProofBits lam → Bool)) : Prop :=
  ∀ (t₀ Δ : ℝ) (d : ℕ),
    ComputationallyIndistinguishable (fun lam ↦ proveTime lam t₀ d)
      (fun lam ↦ proveTime lam (t₀ + Δ) d)

/-- Definitional unfolding of `HasTemporalPrivacy`. -/
theorem hasTemporalPrivacy_def {ProofBits : ℕ → Type*}
    (proveTime : (lam : ℕ) → ℝ → ℕ → PMF (ProofBits lam → Bool)) :
    HasTemporalPrivacy proveTime =
      ∀ (t₀ Δ : ℝ) (d : ℕ),
        ComputationallyIndistinguishable (fun lam ↦ proveTime lam t₀ d)
          (fun lam ↦ proveTime lam (t₀ + Δ) d) := by rfl

/-- Logical characterization of `HasTemporalPrivacy`. -/
@[simp, grind =]
theorem hasTemporalPrivacy_iff {ProofBits : ℕ → Type*}
    (proveTime : (lam : ℕ) → ℝ → ℕ → PMF (ProofBits lam → Bool)) :
    HasTemporalPrivacy proveTime ↔
      ∀ (t₀ Δ : ℝ) (d : ℕ),
        ComputationallyIndistinguishable (fun lam ↦ proveTime lam t₀ d)
          (fun lam ↦ proveTime lam (t₀ + Δ) d) := by rfl

/-- Any prover whose distribution is invariant under timestamp translation for fixed claimed
duration $d$ satisfies `HasTemporalPrivacy`. -/
theorem hasTemporalPrivacy_of_duration_only {ProofBits : ℕ → Type*}
    {proveTime : (lam : ℕ) → ℝ → ℕ → PMF (ProofBits lam → Bool)}
    (h : ∀ lam t₁ t₂ d, proveTime lam t₁ d = proveTime lam t₂ d) :
    HasTemporalPrivacy proveTime := by
  exact fun t₀ Δ d ↦ computationallyIndistinguishable_of_eq fun lam ↦ h lam t₀ (t₀ + Δ) d

/-- Any prover whose transcript at start timestamp $t$ and duration $d$ is computationally
indistinguishable from a timestamp-independent simulator $\mathcal{S}(\lambda, d)$ satisfies
`HasTemporalPrivacy`. -/
theorem hasTemporalPrivacy_of_simulator {ProofBits : ℕ → Type*}
    {proveTime : (lam : ℕ) → ℝ → ℕ → PMF (ProofBits lam → Bool)}
    (sim : (lam : ℕ) → ℕ → PMF (ProofBits lam → Bool))
    (hsim : ∀ t d,
      ComputationallyIndistinguishable (fun lam ↦ proveTime lam t d) (fun lam ↦ sim lam d)) :
    HasTemporalPrivacy proveTime := by
  exact fun t₀ Δ d ↦ (hsim t₀ d).trans (hsim (t₀ + Δ) d).symm

/-- **Definition 3 (`\label{def:content-privacy}`, Content Privacy)**: for any two intermediate
edit histories $\mathrm{tr}_1, \mathrm{tr}_2$ sharing the same final content hash
$\mathsf{finalHash}(\mathrm{tr}_1) = \mathsf{finalHash}(\mathrm{tr}_2)$, the resulting proof
ensembles are computationally indistinguishable. -/
def HasContentPrivacy {Trace Digest : Type*} {ProofBits : ℕ → Type*}
    (finalHash : Trace → Digest)
    (proveContent : (lam : ℕ) → Trace → PMF (ProofBits lam → Bool)) : Prop :=
  ∀ tr₁ tr₂ : Trace, finalHash tr₁ = finalHash tr₂ →
    ComputationallyIndistinguishable (fun lam ↦ proveContent lam tr₁)
      (fun lam ↦ proveContent lam tr₂)

/-- Definitional unfolding of `HasContentPrivacy`. -/
theorem hasContentPrivacy_def {Trace Digest : Type*} {ProofBits : ℕ → Type*}
    (finalHash : Trace → Digest)
    (proveContent : (lam : ℕ) → Trace → PMF (ProofBits lam → Bool)) :
    HasContentPrivacy finalHash proveContent =
      ∀ tr₁ tr₂ : Trace, finalHash tr₁ = finalHash tr₂ →
        ComputationallyIndistinguishable (fun lam ↦ proveContent lam tr₁)
          (fun lam ↦ proveContent lam tr₂) := by rfl

/-- Logical characterization of `HasContentPrivacy`. -/
@[simp, grind =]
theorem hasContentPrivacy_iff {Trace Digest : Type*} {ProofBits : ℕ → Type*}
    (finalHash : Trace → Digest)
    (proveContent : (lam : ℕ) → Trace → PMF (ProofBits lam → Bool)) :
    HasContentPrivacy finalHash proveContent ↔
      ∀ tr₁ tr₂ : Trace, finalHash tr₁ = finalHash tr₂ →
        ComputationallyIndistinguishable (fun lam ↦ proveContent lam tr₁)
          (fun lam ↦ proveContent lam tr₂) := by rfl

/-- Any prover whose proof distribution factors through `finalHash` satisfies
`HasContentPrivacy`. -/
theorem hasContentPrivacy_of_factorsThrough {Trace Digest : Type*} {ProofBits : ℕ → Type*}
    {finalHash : Trace → Digest}
    {proveContent : (lam : ℕ) → Trace → PMF (ProofBits lam → Bool)}
    (sim : (lam : ℕ) → Digest → PMF (ProofBits lam → Bool))
    (h : ∀ lam tr, proveContent lam tr = sim lam (finalHash tr)) :
    HasContentPrivacy finalHash proveContent := by
  exact fun tr₁ tr₂ htr ↦ computationallyIndistinguishable_of_eq fun lam ↦ by rw [h, h, htr]

/-- Any prover whose transcript on edit history `tr` is computationally indistinguishable from a
simulator depending only on `finalHash tr` satisfies `HasContentPrivacy`. -/
theorem hasContentPrivacy_of_simulator {Trace Digest : Type*} {ProofBits : ℕ → Type*}
    {finalHash : Trace → Digest}
    {proveContent : (lam : ℕ) → Trace → PMF (ProofBits lam → Bool)}
    (sim : (lam : ℕ) → Digest → PMF (ProofBits lam → Bool))
    (hsim : ∀ tr,
      ComputationallyIndistinguishable (fun lam ↦ proveContent lam tr)
        (fun lam ↦ sim lam (finalHash tr))) :
    HasContentPrivacy finalHash proveContent := by
  exact fun tr₁ tr₂ htr ↦ (hsim tr₁).trans (by simpa only [htr] using (hsim tr₂).symm)

/-- **Definition 4 (`\label{def:unlinkability}`, Unlinkability)**: given two attestation sessions,
no polynomial-size (equivalently, randomized polynomial-size) adversary can distinguish whether
they belong to the same author $(a, a)$ or two authors $(a_1, a_2)$ with non-negligible advantage
in the security parameter $\lambda$. -/
def HasUnlinkability {Author : Type*} {TranscriptBits : ℕ → Type*}
    (sessionPair :
      (lam : ℕ) → Author → Author → PMF ((TranscriptBits lam ⊕ TranscriptBits lam) → Bool)) :
    Prop :=
  ∀ a a₁ a₂ : Author,
    ComputationallyIndistinguishable (fun lam ↦ sessionPair lam a a)
      (fun lam ↦ sessionPair lam a₁ a₂)

/-- Definitional unfolding of `HasUnlinkability`. -/
theorem hasUnlinkability_def {Author : Type*} {TranscriptBits : ℕ → Type*}
    (sessionPair :
      (lam : ℕ) → Author → Author → PMF ((TranscriptBits lam ⊕ TranscriptBits lam) → Bool)) :
    HasUnlinkability sessionPair =
      ∀ a a₁ a₂ : Author,
        ComputationallyIndistinguishable (fun lam ↦ sessionPair lam a a)
          (fun lam ↦ sessionPair lam a₁ a₂) := by rfl

/-- Logical characterization of `HasUnlinkability`. -/
@[simp, grind =]
theorem hasUnlinkability_iff {Author : Type*} {TranscriptBits : ℕ → Type*}
    (sessionPair :
      (lam : ℕ) → Author → Author → PMF ((TranscriptBits lam ⊕ TranscriptBits lam) → Bool)) :
    HasUnlinkability sessionPair ↔
      ∀ a a₁ a₂ : Author,
        ComputationallyIndistinguishable (fun lam ↦ sessionPair lam a a)
          (fun lam ↦ sessionPair lam a₁ a₂) := by rfl

/-- Any session-pair distribution independent of author identities satisfies `HasUnlinkability`. -/
theorem hasUnlinkability_of_author_indep {Author : Type*} {TranscriptBits : ℕ → Type*}
    {sessionPair :
      (lam : ℕ) → Author → Author → PMF ((TranscriptBits lam ⊕ TranscriptBits lam) → Bool)}
    (h : ∀ lam a₁ a₂ b₁ b₂, sessionPair lam a₁ a₂ = sessionPair lam b₁ b₂) :
    HasUnlinkability sessionPair := by
  exact fun a a₁ a₂ ↦ computationallyIndistinguishable_of_eq fun lam ↦ h lam a a a₁ a₂

/-! ### Section IV.C: ZK-PoP Checkpoint Public Inputs and Private Witnesses -/

/-- Public input tuple $\mathbf{x} = (h_i, R_i, h_{i-1}, d_i, \boldsymbol{\mu},
\boldsymbol{\sigma})$ for a single ZK-PoP checkpoint proof over $m$ behavioral features
(Section IV.C, lines 329–336). -/
@[ext]
structure CheckpointPublicInput (Digest : Type*) (m : ℕ) where
  /-- Current checkpoint hash $h_i \in \{0,1\}^{256}$. -/
  checkpointHash : Digest
  /-- Poseidon Merkle root $R_i \in \{0,1\}^{256}$ of the SWF intermediate states. -/
  swfChainRoot : Digest
  /-- Previous checkpoint hash $h_{i-1} \in \{0,1\}^{256}$. -/
  prevCheckpointHash : Digest
  /-- Claimed checkpoint duration $d_i \in \mathbb{N}$. -/
  claimedDuration : ℕ
  /-- Population feature mean vector $\boldsymbol{\mu} \in \mathbb{R}^m$. -/
  popMean : Fin m → ℝ
  /-- Population feature standard deviation vector $\boldsymbol{\sigma} \in \mathbb{R}^m$. -/
  popStd : Fin m → ℝ

/-- Private witness tuple $\mathbf{w} = (\mathbf{f}_i, \{s_j\}_{j=0}^N, \tau_{i-1}, \tau_i,
\mathbf{r}_i, \delta_i)$ for a ZK-PoP checkpoint circuit with $m$ behavioral features, $N$ SWF
steps, and Pedersen blinding randomness vector $\mathbf{r}_i$ (Section IV.C, lines 338–344). -/
@[ext]
structure CheckpointWitness (Digest State Rand : Type*) (m N : ℕ) where
  /-- Behavioral feature vector $\mathbf{f}_i = (f_1, \ldots, f_m) \in \mathbb{R}^m$. -/
  features : Fin m → ℝ
  /-- Sequential work function intermediate states $\{s_j\}_{j=0}^N$. -/
  swfStates : Fin (N + 1) → State
  /-- Previous checkpoint timestamp $\tau_{i-1} \in \mathbb{Z}$. -/
  prevTimestamp : ℤ
  /-- Current checkpoint timestamp $\tau_i \in \mathbb{Z}$. -/
  currTimestamp : ℤ
  /-- Pedersen commitment blinding randomness vector $\mathbf{r}_i = (r_{i,1}, \ldots, r_{i,m})$. -/
  randomness : Fin m → Rand
  /-- Content diff hash $\delta_i \in \{0,1\}^{256}$. -/
  contentDiffHash : Digest

end Papers.arxiv_2603_00179

end
