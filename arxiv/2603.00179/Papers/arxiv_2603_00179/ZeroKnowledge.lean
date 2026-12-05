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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2603_00179.Defs
public import Papers.arxiv_2603_00179.Commitment

import Mathlib.Data.Nat.Bitwise

/-!
# Zero-Knowledge and Unlinkability Analysis for ZK-PoP

Formalization of Section VI.A (Theorem 3) and Section VI.C (Theorem 5) of *Privacy-Preserving
Proof of Human Authorship via Zero-Knowledge
Process Attestation* (`arXiv:2603.00179v3`), proved under standard Lean axioms using
`Computability.ComputationallyIndistinguishable` and `pmfProdBits` from `Defs.lean` together with
Pedersen perfect hiding from `Commitment.lean`.

## Main declarations

* `zkpop_hybrid_distinguishingAdvantage_le`, `zkpop_zero_knowledge_of_hybrids`,
  `zkpop_three_negligible_hybrid_bound`: hybrid framework & $3 \cdot \negl(\lambda)$ bound.
* `zkpopTranscriptPMF`, `zkpopTranscriptPMF_hybrid1_eq_hybrid2`,
  `zkpopTranscriptPMF_computationallyIndistinguishable_sim`: independent transcript & Theorem 3.
* `zkpopCoupledTranscriptPMF`, `zkpopCoupledTranscriptPMF_hybrid0_eq_hybrid1`,
  `zkpopCoupledTranscriptPMF_hybrid1_eq_hybrid2`,
  `zkpopCoupledTranscriptPMF_hybrid2_indistinguishable`,
  `zkpopCoupledTranscriptPMF_computationallyIndistinguishable_sim`: commitment-coupled transcript
  with explicit dependence on $C$.
* `zkpopWitnessTranscriptPMF`, `zkpopWitnessTranscriptPMF_def`,
  `zkpopWitnessTranscriptPMF_computationallyIndistinguishable_sim`: witness-and-randomness-coupled
  transcript with explicit dependence on both $C$ and shared randomness $r$.
* `zkpopTranscriptPMF_has{Behavioral,Temporal,Content}Privacy`: privacy dimension corollaries.
* `unlinkability_of_simulated_and_independent_sessions`, `zkpop_unlinkability`,
  `duration_resolution_entropy_le`: Theorem 5 & duration bound.
* `encodeZMod7*`, `example_zkpop_zero_knowledge`, `example_zkpopCoupled_zero_knowledge`,
  `example_zkpopWitness_zero_knowledge`, `example_zkpop_unlinkability`:
  `Multiplicative (ZMod 7)` witnesses ($m = 12$).

## Source correspondence (`paper.tex`)

* Section VI.A, Theorem 3 (`\label{thm:zk}`, lines 515–526): `zkpop_hybrid_*`,
  `zkpop_three_negligible_hybrid_bound` (line 525), `zkpopTranscriptPMF*`,
  `zkpopCoupledTranscriptPMF*`, `zkpopWitnessTranscriptPMF*` (lines 522–524), and Section III.B
  Definitions 1–3 corollaries (lines 163–177: `zkpopTranscriptPMF_has*Privacy`).
* Section VI.C, Theorem 5 (`\label{thm:unlinkability}`, lines 550–557):
  `unlinkability_of_simulated_and_independent_sessions`, `zkpop_unlinkability` (independent
  uniformly random session nonces), and `duration_resolution_entropy_le` (line 556).
-/

public section

open Computability

namespace Papers.arxiv_2603_00179

/-! ### Section VI.A: Three-Step Hybrid Zero-Knowledge Framework -/

/-- Three-step triangle inequality for distinguishing advantage across a sequence of four
distributions $P_0, P_1, P_2, P_3$:
$\mathrm{Adv}_D(P_0, P_3) \le \mathrm{Adv}_D(P_0, P_1) + \mathrm{Adv}_D(P_1, P_2) +
\mathrm{Adv}_D(P_2, P_3)$. -/
theorem zkpop_hybrid_distinguishingAdvantage_le {α : Type*}
    (P₀ P₁ P₂ P₃ : PMF α) (D : α → Bool) :
    Computability.distinguishingAdvantage P₀ P₃ D ≤
      Computability.distinguishingAdvantage P₀ P₁ D +
      Computability.distinguishingAdvantage P₁ P₂ D +
      Computability.distinguishingAdvantage P₂ P₃ D :=
  (Computability.distinguishingAdvantage_triangle P₀ P₂ P₃ D).trans
    (add_le_add (Computability.distinguishingAdvantage_triangle P₀ P₁ P₂ D) le_rfl)

/-- Three-step hybrid zero-knowledge reduction: if $T_0 \equiv T_1$ (Step 1, perfect Groth16
simulation), $T_1 \equiv T_2$ (Step 2, perfect Pedersen hiding), and $T_2 \approx_c T_3$
(Step 3, Bulletproof HVZK), then every distinguisher has identical advantage on $(T_0, T_3)$ and
$(T_2, T_3)$, and $T_0 \approx_c T_3$. -/
theorem zkpop_zero_knowledge_of_hybrids {α : ℕ → Type*}
    {T₀ T₁ T₂ T₃ : (lam : ℕ) → PMF (α lam → Bool)}
    (h01 : ∀ lam, T₀ lam = T₁ lam)
    (h12 : ∀ lam, T₁ lam = T₂ lam)
    (h23 : Computability.ComputationallyIndistinguishable T₂ T₃) :
    (∀ lam D, Computability.distinguishingAdvantage (T₀ lam) (T₃ lam) D =
        Computability.distinguishingAdvantage (T₂ lam) (T₃ lam) D) ∧
      Computability.ComputationallyIndistinguishable T₀ T₃ := by
  refine ⟨fun lam D ↦ by rw [h01 lam, h12 lam], ?_⟩
  exact (computationallyIndistinguishable_of_eq h01).trans
    ((computationallyIndistinguishable_of_eq h12).trans h23)

/-- Explicit $3 \cdot \negl(\lambda)$ hybrid simulation-advantage bound (`paper.tex:525`): if a
nonnegative advantage sequence `adv` is bounded above by the sum of three component errors
$\varepsilon_1 + \varepsilon_2 + \varepsilon_3$ each bounded in magnitude by a single negligible
sequence `ε_bound`, then `adv lam ≤ 3 * ε_bound lam` for every `lam` and `adv` is negligible. -/
theorem zkpop_three_negligible_hybrid_bound
    {adv ε₁ ε₂ ε₃ ε_bound : ℕ → ℝ}
    (hadv_nonneg : ∀ lam, 0 ≤ adv lam)
    (hadv_le : ∀ lam, adv lam ≤ ε₁ lam + ε₂ lam + ε₃ lam)
    (h1 : ∀ lam, |ε₁ lam| ≤ ε_bound lam)
    (h2 : ∀ lam, |ε₂ lam| ≤ ε_bound lam)
    (h3 : ∀ lam, |ε₃ lam| ≤ ε_bound lam)
    (hbound_negl : Computability.IsNegligible ε_bound) :
    (∀ lam, adv lam ≤ 3 * ε_bound lam) ∧ Computability.IsNegligible adv := by
  have hle : ∀ lam, adv lam ≤ 3 * ε_bound lam := fun lam ↦ by
    have hsum := (hadv_le lam).trans (add_le_add (add_le_add ((le_abs_self _).trans (h1 lam))
      ((le_abs_self _).trans (h2 lam))) ((le_abs_self _).trans (h3 lam)))
    exact hsum.trans_eq (by rw [show (3 : ℝ) = (1 + 1) + 1 from by norm_num, add_mul, add_mul,
      one_mul])
  refine ⟨hle, (hbound_negl.const_mul 3).mono ⟨0, fun lam _ ↦ ?_⟩⟩
  rw [abs_of_nonneg (hadv_nonneg lam),
    abs_of_nonneg (mul_nonneg (by positivity) ((abs_nonneg (ε₁ lam)).trans (h1 lam)))]
  exact hle lam

/-! ### Section VI.A: Concrete ZK-PoP Transcript Distribution and Theorem 3 -/

/-- Joint bitstring distribution of a single ZK-PoP attestation transcript consisting of an
independent Groth16 proof, an encoded Pedersen vector commitment to $f \in \mathbb{Z}_q^m$ under
uniform randomness $r \leftarrow \mathbb{Z}_q^m$, and a Bulletproof range proof. -/
noncomputable def zkpopTranscriptPMF {G16Bits CommitBits BPBits G : Type*} [CommGroup G] {q m : ℕ}
    [NeZero q] (g h : G) (enc : (Fin m → G) → (CommitBits → Bool))
    (groth16 : PMF (G16Bits → Bool)) (f : Fin m → ZMod q)
    (bulletproof : PMF (BPBits → Bool)) :
    PMF ((G16Bits ⊕ (CommitBits ⊕ BPBits)) → Bool) :=
  pmfProdBits groth16
    (pmfProdBits
      (((PMF.uniformFintype (Fin m → ZMod q)).map (pedersenVectorCommitZMod g h f)).map enc)
      bulletproof)

/-- Definitional unfolding of `zkpopTranscriptPMF`. -/
theorem zkpopTranscriptPMF_def {G16Bits CommitBits BPBits G : Type*} [CommGroup G] {q m : ℕ}
    [NeZero q] (g h : G) (enc : (Fin m → G) → (CommitBits → Bool))
    (groth16 : PMF (G16Bits → Bool)) (f : Fin m → ZMod q)
    (bulletproof : PMF (BPBits → Bool)) :
    zkpopTranscriptPMF g h enc groth16 f bulletproof =
      pmfProdBits groth16
        (pmfProdBits
          (((PMF.uniformFintype (Fin m → ZMod q)).map (pedersenVectorCommitZMod g h f)).map enc)
          bulletproof) := by rfl

/-- Step 2 of Theorem 3: replacing the committed behavioral feature vector
$f \in \mathbb{Z}_q^m$ by the zero vector $0 \in \mathbb{Z}_q^m$ leaves `zkpopTranscriptPMF`
identically distributed by information-theoretic perfect hiding of Pedersen vector commitments. -/
theorem zkpopTranscriptPMF_hybrid1_eq_hybrid2 {G16Bits CommitBits BPBits G : Type*}
    [CommGroup G] [Fintype G] {q m : ℕ} [NeZero q] {g h : G}
    (hh : orderOf h = q) (hcard : Fintype.card G = q)
    (enc : (Fin m → G) → (CommitBits → Bool))
    (groth16 : PMF (G16Bits → Bool)) (f : Fin m → ZMod q)
    (bulletproof : PMF (BPBits → Bool)) :
    zkpopTranscriptPMF g h enc groth16 f bulletproof =
      zkpopTranscriptPMF g h enc groth16 (0 : Fin m → ZMod q) bulletproof := by
  rw [zkpopTranscriptPMF_def, zkpopTranscriptPMF_def,
    pedersenVectorCommitZMod_perfectly_hiding hh hcard g f (0 : Fin m → ZMod q)]

/-- **Theorem 3 (`\label{thm:zk}`, Computational Zero-Knowledge)**: if the Groth16 proof is
perfectly simulated (`hG16`), the Pedersen commitment group has order $q = |G|$ with
$\mathrm{ord}(h) = q$ (`hh`, `hcard`), and the Bulletproof range proof is computationally
indistinguishable from a simulator (`hBP`), then the real ZK-PoP transcript distribution is
computationally indistinguishable from the witness-independent simulated transcript with zero
Pedersen commitments. -/
theorem zkpopTranscriptPMF_computationallyIndistinguishable_sim
    {G16Bits CommitBits BPBits G : ℕ → Type*}
    [∀ lam, CommGroup (G lam)] [∀ lam, Fintype (G lam)]
    [∀ lam, Finite (G16Bits lam)] [∀ lam, Finite (CommitBits lam)] [∀ lam, Finite (BPBits lam)]
    {q : ℕ → ℕ} [∀ lam, NeZero (q lam)] {m : ℕ}
    (g h : ∀ lam, G lam)
    (hh : ∀ lam, orderOf (h lam) = q lam)
    (hcard : ∀ lam, Fintype.card (G lam) = q lam)
    (enc : ∀ lam, (Fin m → G lam) → (CommitBits lam → Bool))
    (realGroth16 simGroth16 : (lam : ℕ) → PMF (G16Bits lam → Bool))
    (f : ∀ lam, Fin m → ZMod (q lam))
    (realBulletproof simBulletproof : (lam : ℕ) → PMF (BPBits lam → Bool))
    (hG16 : ∀ lam, realGroth16 lam = simGroth16 lam)
    (hBP : Computability.ComputationallyIndistinguishable realBulletproof simBulletproof) :
    Computability.ComputationallyIndistinguishable
      (fun lam ↦ zkpopTranscriptPMF (g lam) (h lam) (enc lam)
        (realGroth16 lam) (f lam) (realBulletproof lam))
      (fun lam ↦ zkpopTranscriptPMF (g lam) (h lam) (enc lam)
        (simGroth16 lam) (0 : Fin m → ZMod (q lam)) (simBulletproof lam)) := by
  have h01 : ∀ lam,
      zkpopTranscriptPMF (g lam) (h lam) (enc lam)
          (realGroth16 lam) (f lam) (realBulletproof lam) =
        zkpopTranscriptPMF (g lam) (h lam) (enc lam)
          (simGroth16 lam) (f lam) (realBulletproof lam) :=
    fun lam ↦ by rw [hG16 lam]
  have h12 : ∀ lam,
      zkpopTranscriptPMF (g lam) (h lam) (enc lam)
          (simGroth16 lam) (f lam) (realBulletproof lam) =
        zkpopTranscriptPMF (g lam) (h lam) (enc lam)
          (simGroth16 lam) (0 : Fin m → ZMod (q lam)) (realBulletproof lam) :=
    fun lam ↦ zkpopTranscriptPMF_hybrid1_eq_hybrid2 (hh lam) (hcard lam)
      (enc lam) (simGroth16 lam) (f lam) (realBulletproof lam)
  have h23 : Computability.ComputationallyIndistinguishable
      (fun lam ↦ zkpopTranscriptPMF (g lam) (h lam) (enc lam)
        (simGroth16 lam) (0 : Fin m → ZMod (q lam)) (realBulletproof lam))
      (fun lam ↦ zkpopTranscriptPMF (g lam) (h lam) (enc lam)
        (simGroth16 lam) (0 : Fin m → ZMod (q lam)) (simBulletproof lam)) := by
    simp only [zkpopTranscriptPMF_def]
    exact computationallyIndistinguishable_pmfProdBits
      (ComputationallyIndistinguishable.refl _)
      (computationallyIndistinguishable_pmfProdBits
        (ComputationallyIndistinguishable.refl _) hBP)
  exact (zkpop_zero_knowledge_of_hybrids h01 h12 h23).2

/-! ### Section VI.A: Commitment-Coupled ZK-PoP Transcripts (Theorem 3, v3 Refinement) -/

private lemma distinguishingAdvantage_bind_le_max {ι α : Type*} [Finite ι] [Nonempty ι]
    (μ : PMF ι) (P Q : ι → PMF α) (D : α → Bool) :
    ∃ i₀ : ι,
      Computability.distinguishingAdvantage (μ.bind P) (μ.bind Q) D ≤
        Computability.distinguishingAdvantage (P i₀) (Q i₀) D := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : ι ↦ Computability.distinguishingAdvantage (P i) (Q i) D) Finset.univ_nonempty
  refine ⟨i₀, ?_⟩
  have hbind : ∀ R : ι → PMF α, (((μ.bind R).map D) true).toReal =
      ∑ i : ι, (μ i).toReal * (((R i).map D) true).toReal := fun R ↦ by
    rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    · exact fun i _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top i) (((R i).map D).apply_ne_top true)
  rw [Computability.distinguishingAdvantage_def, hbind P, hbind Q, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ ↦ (mul_sub (μ i).toReal _ _).symm]
  calc |∑ i : ι, (μ i).toReal * ((((P i).map D) true).toReal - (((Q i).map D) true).toReal)|
      ≤ ∑ i : ι, |(μ i).toReal * ((((P i).map D) true).toReal - (((Q i).map D) true).toReal)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, (μ i).toReal * Computability.distinguishingAdvantage (P i) (Q i) D :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
            Computability.distinguishingAdvantage_def]
    _ ≤ ∑ i : ι, (μ i).toReal * Computability.distinguishingAdvantage (P i₀) (Q i₀) D :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hmax i (Finset.mem_univ i)) ENNReal.toReal_nonneg
    _ = Computability.distinguishingAdvantage (P i₀) (Q i₀) D := by
        rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun i _ ↦ μ.apply_ne_top i),
          show ∑ i : ι, μ i = 1 from by simpa [tsum_fintype] using μ.tsum_coe,
          ENNReal.toReal_one, one_mul]

private lemma pmfProdBits_pure_left {α β : Type*} (x₀ : α → Bool) (R : PMF (β → Bool)) :
    pmfProdBits (PMF.pure x₀) R = R.map (fun y ↦ Sum.elim x₀ y) := by
  classical
  ext v
  rw [pmfProdBits_apply, PMF.map_apply, PMF.pure_apply]
  split_ifs with hv
  · rw [one_mul]
    have hiff : ∀ y : β → Bool, v = Sum.elim x₀ y ↔ y = v ∘ Sum.inr := fun y ↦
      ⟨fun h ↦ funext fun b ↦ (congr_fun h (Sum.inr b)).symm, fun h ↦ funext fun s ↦ by
        cases s with | inl a => exact congr_fun hv a | inr b => exact (congr_fun h b).symm⟩
    simp_rw [hiff, tsum_ite_eq]
  · rw [zero_mul]
    simp_rw [show ∀ y : β → Bool, (if v = Sum.elim x₀ y then R y else 0) = 0 from fun y ↦ by
      split_ifs with h; exacts [absurd (funext fun a ↦ congr_fun h (Sum.inl a)) hv, rfl], tsum_zero]

private lemma distinguishingAdvantage_pure_left {α β : Type*} (x₀ : α → Bool)
    (P Q : PMF (β → Bool)) (D : ((α ⊕ β) → Bool) → Bool) :
    Computability.distinguishingAdvantage (pmfProdBits (PMF.pure x₀) P)
        (pmfProdBits (PMF.pure x₀) Q) D =
      Computability.distinguishingAdvantage P Q (fun y ↦ D (Sum.elim x₀ y)) := by
  rw [pmfProdBits_pure_left, pmfProdBits_pure_left,
    Computability.distinguishingAdvantage_def, Computability.distinguishingAdvantage_def,
    PMF.map_comp, PMF.map_comp]; rfl

private lemma pmfProdBits_eq_bind_left {α β : Type*} (R : PMF (α → Bool)) (P : PMF (β → Bool)) :
    pmfProdBits R P = R.bind (fun ω ↦ P.map (fun y ↦ Sum.elim ω y)) := by
  classical
  ext v
  rw [pmfProdBits_apply, PMF.bind_apply, tsum_eq_single (v ∘ Sum.inl)]
  · congr 1; rw [← pmfProdBits_pure_left (v ∘ Sum.inl) P, pmfProdBits_apply, PMF.pure_apply]; simp
  · intro ω hω; rw [PMF.map_apply]
    simp_rw [show ∀ y : β → Bool, (if v = Sum.elim ω y then P y else 0) = 0 from fun y ↦ by
      split_ifs with h
      exacts [absurd (funext fun a ↦ (congr_fun h (Sum.inl a)).symm) hω, rfl], tsum_zero, mul_zero]

private lemma exists_left_fixing_ge_prod_advantage {α β : Type*} [Finite α]
    (R : PMF (α → Bool)) (P Q : PMF (β → Bool)) (D : ((α ⊕ β) → Bool) → Bool) :
    ∃ ω : α → Bool,
      Computability.distinguishingAdvantage (pmfProdBits R P) (pmfProdBits R Q) D ≤
        Computability.distinguishingAdvantage P Q (fun y ↦ D (Sum.elim ω y)) := by
  rw [pmfProdBits_eq_bind_left R P, pmfProdBits_eq_bind_left R Q]
  obtain ⟨ω₀, hω₀⟩ := distinguishingAdvantage_bind_le_max R
    (fun ω ↦ P.map (fun y ↦ Sum.elim ω y)) (fun ω ↦ Q.map (fun y ↦ Sum.elim ω y)) D
  refine ⟨ω₀, hω₀.trans_eq ?_⟩
  rw [Computability.distinguishingAdvantage_def, Computability.distinguishingAdvantage_def,
    PMF.map_comp, PMF.map_comp]; rfl

/-- Commitment-coupled ZK-PoP transcript distribution where Groth16 and Bulletproof proofs take the
sampled Pedersen vector commitment $C \in G^m$ as public input. -/
noncomputable def zkpopCoupledTranscriptPMF {G16Bits CommitBits BPBits G : Type*}
    [CommGroup G] {q m : ℕ} [NeZero q] (g h : G) (enc : (Fin m → G) → (CommitBits → Bool))
    (groth16 : (Fin m → G) → PMF (G16Bits → Bool)) (f : Fin m → ZMod q)
    (bulletproof : (Fin m → G) → PMF (BPBits → Bool)) :
    PMF ((CommitBits ⊕ (G16Bits ⊕ BPBits)) → Bool) :=
  ((PMF.uniformFintype (Fin m → ZMod q)).map (pedersenVectorCommitZMod g h f)).bind fun C ↦
    pmfProdBits (PMF.pure (enc C)) (pmfProdBits (groth16 C) (bulletproof C))

/-- Definitional unfolding of `zkpopCoupledTranscriptPMF`. -/
theorem zkpopCoupledTranscriptPMF_def {G16Bits CommitBits BPBits G : Type*}
    [CommGroup G] {q m : ℕ} [NeZero q] (g h : G) (enc : (Fin m → G) → (CommitBits → Bool))
    (groth16 : (Fin m → G) → PMF (G16Bits → Bool)) (f : Fin m → ZMod q)
    (bulletproof : (Fin m → G) → PMF (BPBits → Bool)) :
    zkpopCoupledTranscriptPMF g h enc groth16 f bulletproof =
      ((PMF.uniformFintype (Fin m → ZMod q)).map (pedersenVectorCommitZMod g h f)).bind
        fun C ↦ pmfProdBits (PMF.pure (enc C)) (pmfProdBits (groth16 C) (bulletproof C)) := by rfl

/-- Step 1 (`paper.tex:522`): replacing `realGroth16` with `simGroth16` on every $C \in G^m$
leaves `zkpopCoupledTranscriptPMF` identically distributed. -/
theorem zkpopCoupledTranscriptPMF_hybrid0_eq_hybrid1 {G16Bits CommitBits BPBits G : Type*}
    [CommGroup G] {q m : ℕ} [NeZero q] (g h : G) (enc : (Fin m → G) → (CommitBits → Bool))
    (realGroth16 simGroth16 : (Fin m → G) → PMF (G16Bits → Bool)) (f : Fin m → ZMod q)
    (bulletproof : (Fin m → G) → PMF (BPBits → Bool)) (hG16 : ∀ C, realGroth16 C = simGroth16 C) :
    zkpopCoupledTranscriptPMF g h enc realGroth16 f bulletproof =
      zkpopCoupledTranscriptPMF g h enc simGroth16 f bulletproof := by
  simp only [zkpopCoupledTranscriptPMF_def, hG16]

/-- Step 2 (`paper.tex:523`): by `pedersenVectorCommitZMod_perfectly_hiding`, replacing $f$ by $0$
leaves the commitment distribution unchanged, so invoking `simGroth16` on the simulated commitment
$C$ preserves the joint coupled transcript distribution. -/
theorem zkpopCoupledTranscriptPMF_hybrid1_eq_hybrid2 {G16Bits CommitBits BPBits G : Type*}
    [CommGroup G] [Fintype G] {q m : ℕ} [NeZero q] {g h : G}
    (hh : orderOf h = q) (hcard : Fintype.card G = q)
    (enc : (Fin m → G) → (CommitBits → Bool))
    (simGroth16 : (Fin m → G) → PMF (G16Bits → Bool)) (f : Fin m → ZMod q)
    (bulletproof : (Fin m → G) → PMF (BPBits → Bool)) :
    zkpopCoupledTranscriptPMF g h enc simGroth16 f bulletproof =
      zkpopCoupledTranscriptPMF g h enc simGroth16 (0 : Fin m → ZMod q) bulletproof := by
  rw [zkpopCoupledTranscriptPMF_def, zkpopCoupledTranscriptPMF_def,
    pedersenVectorCommitZMod_perfectly_hiding hh hcard g f (0 : Fin m → ZMod q)]

/-- Step 3 (`paper.tex:524`): uniform-in-$C$ Bulletproof indistinguishability implies computational
indistinguishability of the commitment-coupled transcripts under `simGroth16`. -/
theorem zkpopCoupledTranscriptPMF_hybrid2_indistinguishable
    {G16Bits CommitBits BPBits G : ℕ → Type*}
    [∀ lam, CommGroup (G lam)] [∀ lam, Finite (G lam)] [∀ lam, Finite (G16Bits lam)]
    {q : ℕ → ℕ} [∀ lam, NeZero (q lam)] {m : ℕ}
    (g h : ∀ lam, G lam) (enc : ∀ lam, (Fin m → G lam) → (CommitBits lam → Bool))
    (simGroth16 : (lam : ℕ) → (Fin m → G lam) → PMF (G16Bits lam → Bool))
    (realBulletproof simBulletproof : (lam : ℕ) → (Fin m → G lam) → PMF (BPBits lam → Bool))
    (hBP : ∀ c : (lam : ℕ) → Fin m → G lam, Computability.ComputationallyIndistinguishable
      (fun lam ↦ realBulletproof lam (c lam)) (fun lam ↦ simBulletproof lam (c lam))) :
    Computability.ComputationallyIndistinguishable
      (fun lam ↦ zkpopCoupledTranscriptPMF (g lam) (h lam) (enc lam)
        (simGroth16 lam) (0 : Fin m → ZMod (q lam)) (realBulletproof lam))
      (fun lam ↦ zkpopCoupledTranscriptPMF (g lam) (h lam) (enc lam)
        (simGroth16 lam) (0 : Fin m → ZMod (q lam)) (simBulletproof lam)) := by
  rw [Computability.computationallyIndistinguishable_iff]
  intro p D hsize
  have hmaxC := fun lam ↦ distinguishingAdvantage_bind_le_max
    ((PMF.uniformFintype (Fin m → ZMod (q lam))).map
      (pedersenVectorCommitZMod (g lam) (h lam) (0 : Fin m → ZMod (q lam))))
    (fun C ↦ pmfProdBits (PMF.pure (enc lam C))
      (pmfProdBits (simGroth16 lam C) (realBulletproof lam C)))
    (fun C ↦ pmfProdBits (PMF.pure (enc lam C))
      (pmfProdBits (simGroth16 lam C) (simBulletproof lam C))) (D lam)
  let c₀ : (lam : ℕ) → Fin m → G lam := fun lam ↦ (hmaxC lam).choose
  have hfixL := fun lam ↦ exists_left_fixing_ge_prod_advantage
    (simGroth16 lam (c₀ lam)) (realBulletproof lam (c₀ lam)) (simBulletproof lam (c₀ lam))
    (fun y ↦ D lam (Sum.elim (enc lam (c₀ lam)) y))
  let D' : (lam : ℕ) → (BPBits lam → Bool) → Bool :=
    fun lam bp ↦ D lam (Sum.elim (enc lam (c₀ lam)) (Sum.elim (hfixL lam).choose bp))
  refine (Computability.computationallyIndistinguishable_iff.mp (hBP c₀) p D' fun lam ↦
    hasCircuitSize_fixLeft (hasCircuitSize_fixLeft (hsize lam) (enc lam (c₀ lam)))
      (hfixL lam).choose).mono ⟨0, fun lam _ ↦ ?_⟩
  rw [abs_of_nonneg (Computability.distinguishingAdvantage_nonneg _ _ _),
    abs_of_nonneg (Computability.distinguishingAdvantage_nonneg _ _ _)]
  exact (hmaxC lam).choose_spec.trans
    ((distinguishingAdvantage_pure_left _ _ _ _).le.trans (hfixL lam).choose_spec)

/-- **Theorem 3 (`\label{thm:zk}`, Commitment-Coupled Computational Zero-Knowledge)**: combines
Steps 1–3 when both Groth16 and Bulletproof proofs depend explicitly on the sampled Pedersen
commitment vector $C$. -/
theorem zkpopCoupledTranscriptPMF_computationallyIndistinguishable_sim
    {G16Bits CommitBits BPBits G : ℕ → Type*}
    [∀ lam, CommGroup (G lam)] [∀ lam, Fintype (G lam)] [∀ lam, Finite (G16Bits lam)]
    {q : ℕ → ℕ} [∀ lam, NeZero (q lam)] {m : ℕ}
    (g h : ∀ lam, G lam) (hh : ∀ lam, orderOf (h lam) = q lam)
    (hcard : ∀ lam, Fintype.card (G lam) = q lam)
    (enc : ∀ lam, (Fin m → G lam) → (CommitBits lam → Bool))
    (realGroth16 simGroth16 : (lam : ℕ) → (Fin m → G lam) → PMF (G16Bits lam → Bool))
    (f : ∀ lam, Fin m → ZMod (q lam))
    (realBulletproof simBulletproof : (lam : ℕ) → (Fin m → G lam) → PMF (BPBits lam → Bool))
    (hG16 : ∀ lam C, realGroth16 lam C = simGroth16 lam C)
    (hBP : ∀ c : (lam : ℕ) → Fin m → G lam, Computability.ComputationallyIndistinguishable
      (fun lam ↦ realBulletproof lam (c lam)) (fun lam ↦ simBulletproof lam (c lam))) :
    Computability.ComputationallyIndistinguishable
      (fun lam ↦ zkpopCoupledTranscriptPMF (g lam) (h lam) (enc lam)
        (realGroth16 lam) (f lam) (realBulletproof lam))
      (fun lam ↦ zkpopCoupledTranscriptPMF (g lam) (h lam) (enc lam)
        (simGroth16 lam) (0 : Fin m → ZMod (q lam)) (simBulletproof lam)) :=
  (zkpop_zero_knowledge_of_hybrids
    (fun lam ↦ zkpopCoupledTranscriptPMF_hybrid0_eq_hybrid1 (g lam) (h lam) (enc lam)
      (realGroth16 lam) (simGroth16 lam) (f lam) (realBulletproof lam) (hG16 lam))
    (fun lam ↦ zkpopCoupledTranscriptPMF_hybrid1_eq_hybrid2 (hh lam) (hcard lam) (enc lam)
      (simGroth16 lam) (f lam) (realBulletproof lam))
    (zkpopCoupledTranscriptPMF_hybrid2_indistinguishable g h enc simGroth16
      realBulletproof simBulletproof hBP)).2

/-! ### Section VI.A: Witness-and-Randomness-Coupled ZK-PoP Transcripts (Theorem 3) -/

/-- Witness-and-randomness-coupled ZK-PoP transcript distribution where Groth16 and Bulletproof
provers genuinely receive both the sampled Pedersen commitment vector $C = g^f h^r \in G^m$ and
the shared Pedersen blinding randomness $r \in \mathbb{Z}_q^m$ used to compute $C$. -/
noncomputable def zkpopWitnessTranscriptPMF {G16Bits CommitBits BPBits G : Type*}
    [CommGroup G] {q m : ℕ} [NeZero q] (g h : G) (enc : (Fin m → G) → (CommitBits → Bool))
    (groth16 : (Fin m → G) → (Fin m → ZMod q) → PMF (G16Bits → Bool)) (f : Fin m → ZMod q)
    (bulletproof : (Fin m → G) → (Fin m → ZMod q) → PMF (BPBits → Bool)) :
    PMF ((CommitBits ⊕ (G16Bits ⊕ BPBits)) → Bool) :=
  (PMF.uniformFintype (Fin m → ZMod q)).bind fun r ↦
    let C := pedersenVectorCommitZMod g h f r
    pmfProdBits (PMF.pure (enc C)) (pmfProdBits (groth16 C r) (bulletproof C r))

/-- Definitional unfolding of `zkpopWitnessTranscriptPMF`. -/
theorem zkpopWitnessTranscriptPMF_def {G16Bits CommitBits BPBits G : Type*}
    [CommGroup G] {q m : ℕ} [NeZero q] (g h : G) (enc : (Fin m → G) → (CommitBits → Bool))
    (groth16 : (Fin m → G) → (Fin m → ZMod q) → PMF (G16Bits → Bool)) (f : Fin m → ZMod q)
    (bulletproof : (Fin m → G) → (Fin m → ZMod q) → PMF (BPBits → Bool)) :
    zkpopWitnessTranscriptPMF g h enc groth16 f bulletproof =
      (PMF.uniformFintype (Fin m → ZMod q)).bind fun r ↦
        let C := pedersenVectorCommitZMod g h f r
        pmfProdBits (PMF.pure (enc C)) (pmfProdBits (groth16 C r) (bulletproof C r)) := by rfl

/-- **Theorem 3 (`\label{thm:zk}`, Witness-and-Randomness-Coupled Computational Zero-Knowledge)**:
combining Groth16 zero-knowledge (`hG16`), Bulletproof zero-knowledge over `(C, r)` (`hBP`), and
Pedersen perfect hiding (`hh`, `hcard`), the witness-and-randomness-coupled real transcript is
computationally indistinguishable from the commitment-coupled simulated transcript on zero feature
vectors `0`. -/
theorem zkpopWitnessTranscriptPMF_computationallyIndistinguishable_sim
    {G16Bits CommitBits BPBits G : ℕ → Type*}
    [∀ lam, CommGroup (G lam)] [∀ lam, Fintype (G lam)] [∀ lam, Finite (G16Bits lam)]
    {q : ℕ → ℕ} [∀ lam, NeZero (q lam)] {m : ℕ}
    (g h : ∀ lam, G lam) (hh : ∀ lam, orderOf (h lam) = q lam)
    (hcard : ∀ lam, Fintype.card (G lam) = q lam)
    (enc : ∀ lam, (Fin m → G lam) → (CommitBits lam → Bool))
    (realGroth16 :
      (lam : ℕ) → (Fin m → G lam) → (Fin m → ZMod (q lam)) → PMF (G16Bits lam → Bool))
    (simGroth16 : (lam : ℕ) → (Fin m → G lam) → PMF (G16Bits lam → Bool))
    (f : ∀ lam, Fin m → ZMod (q lam))
    (realBulletproof :
      (lam : ℕ) → (Fin m → G lam) → (Fin m → ZMod (q lam)) → PMF (BPBits lam → Bool))
    (simBulletproof : (lam : ℕ) → (Fin m → G lam) → PMF (BPBits lam → Bool))
    (hG16 : ∀ lam C r, realGroth16 lam C r = simGroth16 lam C)
    (hBP : ∀ r : (lam : ℕ) → Fin m → ZMod (q lam),
      Computability.ComputationallyIndistinguishable
        (fun lam ↦ realBulletproof lam
          (pedersenVectorCommitZMod (g lam) (h lam) (f lam) (r lam)) (r lam))
        (fun lam ↦ simBulletproof lam
          (pedersenVectorCommitZMod (g lam) (h lam) (f lam) (r lam)))) :
    Computability.ComputationallyIndistinguishable
      (fun lam ↦ zkpopWitnessTranscriptPMF (g lam) (h lam) (enc lam)
        (realGroth16 lam) (f lam) (realBulletproof lam))
      (fun lam ↦ zkpopCoupledTranscriptPMF (g lam) (h lam) (enc lam)
        (simGroth16 lam) (0 : Fin m → ZMod (q lam)) (simBulletproof lam)) := by
  have h01 : ∀ lam,
      zkpopWitnessTranscriptPMF (g lam) (h lam) (enc lam)
          (realGroth16 lam) (f lam) (realBulletproof lam) =
        zkpopWitnessTranscriptPMF (g lam) (h lam) (enc lam)
          (fun C _ ↦ simGroth16 lam C) (f lam) (realBulletproof lam) := fun lam ↦ by
    simp only [zkpopWitnessTranscriptPMF_def, hG16 lam]
  have h12 : Computability.ComputationallyIndistinguishable
      (fun lam ↦ zkpopWitnessTranscriptPMF (g lam) (h lam) (enc lam)
        (fun C _ ↦ simGroth16 lam C) (f lam) (realBulletproof lam))
      (fun lam ↦ zkpopWitnessTranscriptPMF (g lam) (h lam) (enc lam)
        (fun C _ ↦ simGroth16 lam C) (f lam) (fun C _ ↦ simBulletproof lam C)) := by
    rw [Computability.computationallyIndistinguishable_iff]
    simp only [zkpopWitnessTranscriptPMF_def]
    intro p D hsize
    have hmaxR := fun lam ↦ distinguishingAdvantage_bind_le_max
      (PMF.uniformFintype (Fin m → ZMod (q lam)))
      (fun r ↦
        let C := pedersenVectorCommitZMod (g lam) (h lam) (f lam) r
        pmfProdBits (PMF.pure (enc lam C))
          (pmfProdBits (simGroth16 lam C) (realBulletproof lam C r)))
      (fun r ↦
        let C := pedersenVectorCommitZMod (g lam) (h lam) (f lam) r
        pmfProdBits (PMF.pure (enc lam C))
          (pmfProdBits (simGroth16 lam C) (simBulletproof lam C)))
      (D lam)
    let r₀ : (lam : ℕ) → Fin m → ZMod (q lam) := fun lam ↦ (hmaxR lam).choose
    let c₀ : (lam : ℕ) → Fin m → G lam :=
      fun lam ↦ pedersenVectorCommitZMod (g lam) (h lam) (f lam) (r₀ lam)
    have hfixL := fun lam ↦ exists_left_fixing_ge_prod_advantage
      (simGroth16 lam (c₀ lam)) (realBulletproof lam (c₀ lam) (r₀ lam))
      (simBulletproof lam (c₀ lam)) (fun y ↦ D lam (Sum.elim (enc lam (c₀ lam)) y))
    let D' : (lam : ℕ) → (BPBits lam → Bool) → Bool :=
      fun lam bp ↦ D lam (Sum.elim (enc lam (c₀ lam)) (Sum.elim (hfixL lam).choose bp))
    refine (Computability.computationallyIndistinguishable_iff.mp (hBP r₀) p D' fun lam ↦
      hasCircuitSize_fixLeft (hasCircuitSize_fixLeft (hsize lam) (enc lam (c₀ lam)))
        (hfixL lam).choose).mono ⟨0, fun lam _ ↦ ?_⟩
    rw [abs_of_nonneg (Computability.distinguishingAdvantage_nonneg _ _ _),
      abs_of_nonneg (Computability.distinguishingAdvantage_nonneg _ _ _)]
    exact (hmaxR lam).choose_spec.trans
      ((distinguishingAdvantage_pure_left _ _ _ _).le.trans (hfixL lam).choose_spec)
  have h23 : ∀ lam,
      zkpopWitnessTranscriptPMF (g lam) (h lam) (enc lam)
          (fun C _ ↦ simGroth16 lam C) (f lam) (fun C _ ↦ simBulletproof lam C) =
        zkpopCoupledTranscriptPMF (g lam) (h lam) (enc lam)
          (simGroth16 lam) (0 : Fin m → ZMod (q lam)) (simBulletproof lam) := fun lam ↦ by
    rw [zkpopWitnessTranscriptPMF_def,
      ← zkpopCoupledTranscriptPMF_hybrid1_eq_hybrid2 (hh lam) (hcard lam) (enc lam)
        (simGroth16 lam) (f lam) (simBulletproof lam),
      zkpopCoupledTranscriptPMF_def, PMF.bind_map]
    rfl
  exact (computationallyIndistinguishable_of_eq h01).trans
    (h12.trans (computationallyIndistinguishable_of_eq h23))

/-! ### Privacy Dimension Corollaries for the ZK-PoP Transcript -/

/-- Behavioral privacy (`HasBehavioralPrivacy`, Definition 1) for `zkpopTranscriptPMF`: any two
valid behavioral feature vectors produce computationally indistinguishable ZK-PoP transcripts
whenever the Groth16 and Bulletproof components admit witness-independent simulators. -/
theorem zkpopTranscriptPMF_hasBehavioralPrivacy
    {X : Type*} {G16Bits CommitBits BPBits G : ℕ → Type*}
    [∀ lam, CommGroup (G lam)] [∀ lam, Fintype (G lam)]
    [∀ lam, Finite (G16Bits lam)] [∀ lam, Finite (CommitBits lam)] [∀ lam, Finite (BPBits lam)]
    {q : ℕ → ℕ} [∀ lam, NeZero (q lam)] {m : ℕ}
    (P : X → (Fin m → ℝ) → Prop)
    (g h : ∀ lam, G lam)
    (hh : ∀ lam, orderOf (h lam) = q lam)
    (hcard : ∀ lam, Fintype.card (G lam) = q lam)
    (enc : ∀ lam, (Fin m → G lam) → (CommitBits lam → Bool))
    (quantize : ∀ lam, (Fin m → ℝ) → (Fin m → ZMod (q lam)))
    (realGroth16 : (lam : ℕ) → X → (Fin m → ℝ) → PMF (G16Bits lam → Bool))
    (simGroth16 : (lam : ℕ) → X → PMF (G16Bits lam → Bool))
    (realBulletproof : (lam : ℕ) → X → (Fin m → ℝ) → PMF (BPBits lam → Bool))
    (simBulletproof : (lam : ℕ) → X → PMF (BPBits lam → Bool))
    (hG16 : ∀ x f, P x f → ∀ lam, realGroth16 lam x f = simGroth16 lam x)
    (hBP : ∀ x f, P x f → Computability.ComputationallyIndistinguishable
      (fun lam ↦ realBulletproof lam x f) (fun lam ↦ simBulletproof lam x)) :
    HasBehavioralPrivacy P fun lam x f ↦
      zkpopTranscriptPMF (g lam) (h lam) (enc lam)
        (realGroth16 lam x f) (quantize lam f) (realBulletproof lam x f) :=
  hasBehavioralPrivacy_of_simulator
    (fun lam x ↦ zkpopTranscriptPMF (g lam) (h lam) (enc lam)
      (simGroth16 lam x) (0 : Fin m → ZMod (q lam)) (simBulletproof lam x))
    (fun x f hf ↦ zkpopTranscriptPMF_computationallyIndistinguishable_sim
      g h hh hcard enc (fun lam ↦ realGroth16 lam x f) (fun lam ↦ simGroth16 lam x)
      (fun lam ↦ quantize lam f) (fun lam ↦ realBulletproof lam x f)
      (fun lam ↦ simBulletproof lam x) (hG16 x f hf) (hBP x f hf))

/-- Temporal privacy (`HasTemporalPrivacy`, Definition 2) for `zkpopTranscriptPMF`: transcripts
generated at shifted start timestamps for the same claimed duration $d$ are computationally
indistinguishable when the Groth16 and Bulletproof components admit duration-only simulators. -/
theorem zkpopTranscriptPMF_hasTemporalPrivacy
    {G16Bits CommitBits BPBits G : ℕ → Type*}
    [∀ lam, CommGroup (G lam)] [∀ lam, Fintype (G lam)]
    [∀ lam, Finite (G16Bits lam)] [∀ lam, Finite (CommitBits lam)] [∀ lam, Finite (BPBits lam)]
    {q : ℕ → ℕ} [∀ lam, NeZero (q lam)] {m : ℕ}
    (g h : ∀ lam, G lam)
    (hh : ∀ lam, orderOf (h lam) = q lam)
    (hcard : ∀ lam, Fintype.card (G lam) = q lam)
    (enc : ∀ lam, (Fin m → G lam) → (CommitBits lam → Bool))
    (features : (lam : ℕ) → ℝ → ℕ → Fin m → ZMod (q lam))
    (realGroth16 : (lam : ℕ) → ℝ → ℕ → PMF (G16Bits lam → Bool))
    (simGroth16 : (lam : ℕ) → ℕ → PMF (G16Bits lam → Bool))
    (realBulletproof : (lam : ℕ) → ℝ → ℕ → PMF (BPBits lam → Bool))
    (simBulletproof : (lam : ℕ) → ℕ → PMF (BPBits lam → Bool))
    (hG16 : ∀ t d lam, realGroth16 lam t d = simGroth16 lam d)
    (hBP : ∀ t d, Computability.ComputationallyIndistinguishable
      (fun lam ↦ realBulletproof lam t d) (fun lam ↦ simBulletproof lam d)) :
    HasTemporalPrivacy fun lam t d ↦
      zkpopTranscriptPMF (g lam) (h lam) (enc lam)
        (realGroth16 lam t d) (features lam t d) (realBulletproof lam t d) :=
  hasTemporalPrivacy_of_simulator
    (fun lam d ↦ zkpopTranscriptPMF (g lam) (h lam) (enc lam)
      (simGroth16 lam d) (0 : Fin m → ZMod (q lam)) (simBulletproof lam d))
    (fun t d ↦ zkpopTranscriptPMF_computationallyIndistinguishable_sim
      g h hh hcard enc (fun lam ↦ realGroth16 lam t d) (fun lam ↦ simGroth16 lam d)
      (fun lam ↦ features lam t d) (fun lam ↦ realBulletproof lam t d)
      (fun lam ↦ simBulletproof lam d) (hG16 t d) (hBP t d))

/-- Content privacy (`HasContentPrivacy`, Definition 3) for `zkpopTranscriptPMF`: edit histories
with the same final document hash produce computationally indistinguishable ZK-PoP transcripts
when the Groth16 and Bulletproof components admit simulators depending only on `finalHash`. -/
theorem zkpopTranscriptPMF_hasContentPrivacy
    {Trace Digest : Type*} {G16Bits CommitBits BPBits G : ℕ → Type*}
    [∀ lam, CommGroup (G lam)] [∀ lam, Fintype (G lam)]
    [∀ lam, Finite (G16Bits lam)] [∀ lam, Finite (CommitBits lam)] [∀ lam, Finite (BPBits lam)]
    {q : ℕ → ℕ} [∀ lam, NeZero (q lam)] {m : ℕ}
    (finalHash : Trace → Digest)
    (g h : ∀ lam, G lam)
    (hh : ∀ lam, orderOf (h lam) = q lam)
    (hcard : ∀ lam, Fintype.card (G lam) = q lam)
    (enc : ∀ lam, (Fin m → G lam) → (CommitBits lam → Bool))
    (features : (lam : ℕ) → Trace → Fin m → ZMod (q lam))
    (realGroth16 : (lam : ℕ) → Trace → PMF (G16Bits lam → Bool))
    (simGroth16 : (lam : ℕ) → Digest → PMF (G16Bits lam → Bool))
    (realBulletproof : (lam : ℕ) → Trace → PMF (BPBits lam → Bool))
    (simBulletproof : (lam : ℕ) → Digest → PMF (BPBits lam → Bool))
    (hG16 : ∀ tr lam, realGroth16 lam tr = simGroth16 lam (finalHash tr))
    (hBP : ∀ tr, Computability.ComputationallyIndistinguishable
      (fun lam ↦ realBulletproof lam tr) (fun lam ↦ simBulletproof lam (finalHash tr))) :
    HasContentPrivacy finalHash fun lam tr ↦
      zkpopTranscriptPMF (g lam) (h lam) (enc lam)
        (realGroth16 lam tr) (features lam tr) (realBulletproof lam tr) :=
  hasContentPrivacy_of_simulator
    (fun lam dig ↦ zkpopTranscriptPMF (g lam) (h lam) (enc lam)
      (simGroth16 lam dig) (0 : Fin m → ZMod (q lam)) (simBulletproof lam dig))
    (fun tr ↦ zkpopTranscriptPMF_computationallyIndistinguishable_sim
      g h hh hcard enc (fun lam ↦ realGroth16 lam tr) (fun lam ↦ simGroth16 lam (finalHash tr))
      (fun lam ↦ features lam tr) (fun lam ↦ realBulletproof lam tr)
      (fun lam ↦ simBulletproof lam (finalHash tr)) (hG16 tr) (hBP tr))

/-! ### Section VI.C: Unlinkability (Theorem 5) -/

/-- General two-session unlinkability reduction: if two independent session transcript families are
each computationally indistinguishable from author-independent simulators `sim₁` and `sim₂`, then
their independent concatenation satisfies `HasUnlinkability`. -/
theorem unlinkability_of_simulated_and_independent_sessions
    {Author : Type*} {TranscriptBits : ℕ → Type*} [∀ lam, Finite (TranscriptBits lam)]
    {session₁ session₂ : (lam : ℕ) → Author → PMF (TranscriptBits lam → Bool)}
    (sim₁ sim₂ : (lam : ℕ) → PMF (TranscriptBits lam → Bool))
    (h₁ : ∀ a, Computability.ComputationallyIndistinguishable (fun lam ↦ session₁ lam a) sim₁)
    (h₂ : ∀ a, Computability.ComputationallyIndistinguishable (fun lam ↦ session₂ lam a) sim₂) :
    HasUnlinkability (fun lam a₁ a₂ ↦ pmfProdBits (session₁ lam a₁) (session₂ lam a₂)) := by
  rw [hasUnlinkability_iff]
  intro a a₁ a₂
  have hsame : Computability.ComputationallyIndistinguishable
      (fun lam ↦ pmfProdBits (session₁ lam a) (session₂ lam a))
      (fun lam ↦ pmfProdBits (sim₁ lam) (sim₂ lam)) :=
    computationallyIndistinguishable_pmfProdBits (h₁ a) (h₂ a)
  have hdiff : Computability.ComputationallyIndistinguishable
      (fun lam ↦ pmfProdBits (session₁ lam a₁) (session₂ lam a₂))
      (fun lam ↦ pmfProdBits (sim₁ lam) (sim₂ lam)) :=
    computationallyIndistinguishable_pmfProdBits (h₁ a₁) (h₂ a₂)
  exact hsame.trans hdiff.symm

/-- **Theorem 5 (`\label{thm:unlinkability}`, Unlinkability, `paper.tex:550-557`)**: under
independent, uniformly random session nonces (making per-session public inputs $(R_i, h_i)$ and
commitment randomness statistically independent across sessions), two independent ZK-PoP
attestation sessions whose author-dependent feature vectors, Groth16 proofs, and Bulletproof
range proofs match author-independent simulators satisfy `HasUnlinkability`. -/
theorem zkpop_unlinkability
    {Author : Type*} {G16Bits CommitBits BPBits G : ℕ → Type*}
    [∀ lam, CommGroup (G lam)] [∀ lam, Fintype (G lam)]
    [∀ lam, Finite (G16Bits lam)] [∀ lam, Finite (CommitBits lam)] [∀ lam, Finite (BPBits lam)]
    {q : ℕ → ℕ} [∀ lam, NeZero (q lam)] {m : ℕ}
    (g h : ∀ lam, G lam)
    (hh : ∀ lam, orderOf (h lam) = q lam)
    (hcard : ∀ lam, Fintype.card (G lam) = q lam)
    (enc : ∀ lam, (Fin m → G lam) → (CommitBits lam → Bool))
    (realG16₁ realG16₂ : (lam : ℕ) → Author → PMF (G16Bits lam → Bool))
    (simG16₁ simG16₂ : (lam : ℕ) → PMF (G16Bits lam → Bool))
    (f₁ f₂ : (lam : ℕ) → Author → Fin m → ZMod (q lam))
    (realBP₁ realBP₂ : (lam : ℕ) → Author → PMF (BPBits lam → Bool))
    (simBP₁ simBP₂ : (lam : ℕ) → PMF (BPBits lam → Bool))
    (hG16₁ : ∀ a lam, realG16₁ lam a = simG16₁ lam)
    (hG16₂ : ∀ a lam, realG16₂ lam a = simG16₂ lam)
    (hBP₁ : ∀ a, Computability.ComputationallyIndistinguishable (fun lam ↦ realBP₁ lam a) simBP₁)
    (hBP₂ : ∀ a, Computability.ComputationallyIndistinguishable (fun lam ↦ realBP₂ lam a) simBP₂) :
    HasUnlinkability fun lam a₁ a₂ ↦
      pmfProdBits
        (zkpopTranscriptPMF (g lam) (h lam) (enc lam)
          (realG16₁ lam a₁) (f₁ lam a₁) (realBP₁ lam a₁))
        (zkpopTranscriptPMF (g lam) (h lam) (enc lam)
          (realG16₂ lam a₂) (f₂ lam a₂) (realBP₂ lam a₂)) :=
  unlinkability_of_simulated_and_independent_sessions
    (fun lam ↦ zkpopTranscriptPMF (g lam) (h lam) (enc lam)
      (simG16₁ lam) (0 : Fin m → ZMod (q lam)) (simBP₁ lam))
    (fun lam ↦ zkpopTranscriptPMF (g lam) (h lam) (enc lam)
      (simG16₂ lam) (0 : Fin m → ZMod (q lam)) (simBP₂ lam))
    (fun a ↦ zkpopTranscriptPMF_computationallyIndistinguishable_sim
      g h hh hcard enc (fun lam ↦ realG16₁ lam a) simG16₁ (fun lam ↦ f₁ lam a)
      (fun lam ↦ realBP₁ lam a) simBP₁ (hG16₁ a) (hBP₁ a))
    (fun a ↦ zkpopTranscriptPMF_computationallyIndistinguishable_sim
      g h hh hcard enc (fun lam ↦ realG16₂ lam a) simG16₂ (fun lam ↦ f₂ lam a)
      (fun lam ↦ realBP₂ lam a) simBP₂ (hG16₂ a) (hBP₂ a))

/-- Auxiliary duration-signal entropy bound (`paper.tex:556`): any distribution `p` over
$k \ge 1$ duration bins of resolution $r > 0$ covering $[0, T_{\max}]$ ($k \cdot r \le T_{\max}$)
has Shannon entropy in bits at most $\log_2(T_{\max} / r)$. -/
theorem duration_resolution_entropy_le {k : ℕ} [NeZero k] (p : PMF (Fin k))
    {Tmax r : ℝ} (hr : 0 < r) (hk : (k : ℝ) * r ≤ Tmax) :
    InformationTheory.pmfShannonEntropyReal p / Real.log 2 ≤ Real.logb 2 (Tmax / r) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard : InformationTheory.pmfShannonEntropyReal p ≤ Real.log (k : ℝ) := by
    simpa using InformationTheory.pmfShannonEntropyReal_le_log_card p
  rw [Real.logb]
  exact div_le_div_of_nonneg_right
    (hcard.trans (Real.log_le_log hk_pos ((le_div_iff₀ hr).mpr hk))) hlog2.le

/-! ### Intended-Domain Non-Vacuity Witnesses on `Multiplicative (ZMod 7)` -/

/-- Three-bit binary encoder for elements of the prime-order group `Multiplicative (ZMod 7)`. -/
def encodeZMod7 (x : Multiplicative (ZMod 7)) (b : Fin 3) : Bool :=
  Nat.testBit (Multiplicative.toAdd x).val b.val

/-- Definitional unfolding of `encodeZMod7`. -/
theorem encodeZMod7_def :
    encodeZMod7 = fun x b ↦ Nat.testBit (Multiplicative.toAdd x).val b.val := by rfl

/-- Pointwise evaluation of `encodeZMod7`. -/
@[simp]
theorem encodeZMod7_apply (x : Multiplicative (ZMod 7)) (b : Fin 3) :
    encodeZMod7 x b = Nat.testBit (Multiplicative.toAdd x).val b.val := by rfl

/-- The 3-bit binary encoder `encodeZMod7` on `Multiplicative (ZMod 7)` is injective. -/
theorem encodeZMod7_injective : Function.Injective encodeZMod7 := by
  intro x y hxy
  have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 3
    · exact congr_fun hxy ⟨k, hk⟩
    · have hpow : 7 ≤ 2 ^ k :=
        (show 7 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
      have hx : (Multiplicative.toAdd x).val < 2 ^ k :=
        lt_of_lt_of_le (ZMod.val_lt (Multiplicative.toAdd x)) hpow
      have hy : (Multiplicative.toAdd y).val < 2 ^ k :=
        lt_of_lt_of_le (ZMod.val_lt (Multiplicative.toAdd y)) hpow
      rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]
  exact Multiplicative.toAdd.injective (ZMod.val_injective 7 hval)

/-- Bitstring encoder for $m$-dimensional commitment vectors over `Multiplicative (ZMod 7)`. -/
def encodeZMod7Vec {m : ℕ} (v : Fin m → Multiplicative (ZMod 7)) (idx : Fin m × Fin 3) : Bool :=
  encodeZMod7 (v idx.1) idx.2

/-- Definitional unfolding of `encodeZMod7Vec`. -/
theorem encodeZMod7Vec_def {m : ℕ} :
    encodeZMod7Vec (m := m) = fun v idx ↦ encodeZMod7 (v idx.1) idx.2 := by rfl

/-- Pointwise evaluation of `encodeZMod7Vec`. -/
@[simp]
theorem encodeZMod7Vec_apply {m : ℕ} (v : Fin m → Multiplicative (ZMod 7)) (idx : Fin m × Fin 3) :
    encodeZMod7Vec v idx = encodeZMod7 (v idx.1) idx.2 := by rfl

/-- The vector bitstring encoder `encodeZMod7Vec` is injective for every feature dimension $m$. -/
theorem encodeZMod7Vec_injective {m : ℕ} : Function.Injective (encodeZMod7Vec (m := m)) := by
  intro v₁ v₂ h
  funext j
  exact encodeZMod7_injective (funext fun b ↦ congr_fun h (j, b))

/-- Concrete non-vacuity instantiation of Theorem 3 on the prime-order group
`Multiplicative (ZMod 7)` with generators `exampleGeneratorG`, `exampleGeneratorH`, the injective
3-bit encoder `encodeZMod7Vec`, and $m = 12$ behavioral features. -/
theorem example_zkpop_zero_knowledge (f : ℕ → Fin 12 → ZMod 7) :
    Computability.ComputationallyIndistinguishable
      (fun lam ↦ zkpopTranscriptPMF exampleGeneratorG exampleGeneratorH
        (encodeZMod7Vec (m := 12)) (PMF.uniformFintype (Fin 8 → Bool)) (f lam)
        (PMF.uniformFintype (Fin 8 → Bool)))
      (fun _ ↦ zkpopTranscriptPMF exampleGeneratorG exampleGeneratorH
        (encodeZMod7Vec (m := 12)) (PMF.uniformFintype (Fin 8 → Bool)) (0 : Fin 12 → ZMod 7)
        (PMF.uniformFintype (Fin 8 → Bool))) :=
  zkpopTranscriptPMF_computationallyIndistinguishable_sim
    (G := fun _ ↦ Multiplicative (ZMod 7)) (q := fun _ ↦ 7)
    (fun _ ↦ exampleGeneratorG) (fun _ ↦ exampleGeneratorH)
    (fun _ ↦ orderOf_exampleGeneratorH) (fun _ ↦ card_multiplicative_zmod_seven)
    (fun _ ↦ encodeZMod7Vec (m := 12))
    (fun _ ↦ PMF.uniformFintype (Fin 8 → Bool)) (fun _ ↦ PMF.uniformFintype (Fin 8 → Bool))
    f (fun _ ↦ PMF.uniformFintype (Fin 8 → Bool)) (fun _ ↦ PMF.uniformFintype (Fin 8 → Bool))
    (fun _ ↦ rfl) (Computability.ComputationallyIndistinguishable.refl _)

/-- Concrete non-vacuity instantiation of commitment-coupled Theorem 3 on
`Multiplicative (ZMod 7)` ($m = 12$ features) where both Groth16 and Bulletproof distributions
genuinely depend on the sampled Pedersen commitment vector $C$ via `encodeZMod7Vec`. -/
theorem example_zkpopCoupled_zero_knowledge (f : ℕ → Fin 12 → ZMod 7) :
    Computability.ComputationallyIndistinguishable
      (fun lam ↦ zkpopCoupledTranscriptPMF exampleGeneratorG exampleGeneratorH
        (encodeZMod7Vec (m := 12))
        (fun C ↦ pmfProdBits (PMF.pure (encodeZMod7Vec (m := 12) C))
          (PMF.uniformFintype (Fin 8 → Bool)))
        (f lam)
        (fun C ↦ pmfProdBits (PMF.pure fun j : Fin 12 ↦ encodeZMod7 (C j) 0)
          (PMF.uniformFintype (Fin 8 → Bool))))
      (fun _ ↦ zkpopCoupledTranscriptPMF exampleGeneratorG exampleGeneratorH
        (encodeZMod7Vec (m := 12))
        (fun C ↦ pmfProdBits (PMF.pure (encodeZMod7Vec (m := 12) C))
          (PMF.uniformFintype (Fin 8 → Bool)))
        (0 : Fin 12 → ZMod 7)
        (fun C ↦ pmfProdBits (PMF.pure fun j : Fin 12 ↦ encodeZMod7 (C j) 0)
          (PMF.uniformFintype (Fin 8 → Bool)))) := by
  let g16 := fun (_ : ℕ) C ↦
    pmfProdBits (PMF.pure (encodeZMod7Vec (m := 12) C)) (PMF.uniformFintype (Fin 8 → Bool))
  let bp := fun (_ : ℕ) (C : Fin 12 → Multiplicative (ZMod 7)) ↦ pmfProdBits
    (PMF.pure fun j : Fin 12 ↦ encodeZMod7 (C j) 0) (PMF.uniformFintype (Fin 8 → Bool))
  exact zkpopCoupledTranscriptPMF_computationallyIndistinguishable_sim
    (G := fun _ ↦ Multiplicative (ZMod 7)) (q := fun _ ↦ 7) (fun _ ↦ exampleGeneratorG)
    (fun _ ↦ exampleGeneratorH) (fun _ ↦ orderOf_exampleGeneratorH)
    (fun _ ↦ card_multiplicative_zmod_seven) (fun _ ↦ encodeZMod7Vec (m := 12)) g16 g16 f bp bp
    (fun _ _ ↦ rfl) (fun _ ↦ Computability.ComputationallyIndistinguishable.refl _)

private lemma map_uniformFintype_equiv {β : Type*} [Fintype β] [Nonempty β] (e : β ≃ β) :
    (PMF.uniformFintype β).map e = PMF.uniformFintype β := by
  classical
  ext y
  rw [PMF.map_apply, PMF.uniformFintype_apply]
  have hiff : ∀ a : β, y = e a ↔ a = e.symm y := fun a ↦ by
    rw [Equiv.eq_symm_apply, eq_comm]
  simp_rw [hiff, PMF.uniformFintype_apply, tsum_ite_eq]

private def xorMaskEquiv {α : Type*} (b : α → Bool) : (α → Bool) ≃ (α → Bool) where
  toFun mask j := xor (mask j) (b j)
  invFun mask j := xor (mask j) (b j)
  left_inv mask := funext fun j ↦ by dsimp only; cases mask j <;> cases b j <;> rfl
  right_inv mask := funext fun j ↦ by dsimp only; cases mask j <;> cases b j <;> rfl

/-- Concrete non-vacuity instantiation of witness-and-randomness-coupled Theorem 3 on
`Multiplicative (ZMod 7)` ($m = 12$ features) where both `realGroth16` and
`realBulletproof` genuinely depend on both the sampled Pedersen commitment vector $C$ and the shared
Pedersen blinding randomness $r$. -/
theorem example_zkpopWitness_zero_knowledge (f : ℕ → Fin 12 → ZMod 7) :
    Computability.ComputationallyIndistinguishable
      (fun lam ↦ zkpopWitnessTranscriptPMF exampleGeneratorG exampleGeneratorH
        (encodeZMod7Vec (m := 12))
        (fun C r ↦ pmfProdBits (PMF.pure (encodeZMod7Vec (m := 12) C))
          ((PMF.uniformFintype (Fin 12 → Bool)).map fun mask j ↦
            xor (mask j) (Nat.testBit (r j).val 1)))
        (f lam)
        (fun C r ↦ pmfProdBits (PMF.pure fun j : Fin 12 ↦ encodeZMod7 (C j) 0)
          ((PMF.uniformFintype (Fin 12 → Bool)).map fun mask j ↦
            xor (mask j) (Nat.testBit (r j).val 0))))
      (fun _ ↦ zkpopCoupledTranscriptPMF exampleGeneratorG exampleGeneratorH
        (encodeZMod7Vec (m := 12))
        (fun C ↦ pmfProdBits (PMF.pure (encodeZMod7Vec (m := 12) C))
          (PMF.uniformFintype (Fin 12 → Bool)))
        (0 : Fin 12 → ZMod 7)
        (fun C ↦ pmfProdBits (PMF.pure fun j : Fin 12 ↦ encodeZMod7 (C j) 0)
          (PMF.uniformFintype (Fin 12 → Bool)))) := by
  let g16Real := fun (_ : ℕ) (C : Fin 12 → Multiplicative (ZMod 7)) (r : Fin 12 → ZMod 7) ↦
    pmfProdBits (PMF.pure (encodeZMod7Vec (m := 12) C))
      ((PMF.uniformFintype (Fin 12 → Bool)).map fun mask j ↦
        xor (mask j) (Nat.testBit (r j).val 1))
  let g16Sim := fun (_ : ℕ) (C : Fin 12 → Multiplicative (ZMod 7)) ↦
    pmfProdBits (PMF.pure (encodeZMod7Vec (m := 12) C)) (PMF.uniformFintype (Fin 12 → Bool))
  let bpReal := fun (_ : ℕ) (C : Fin 12 → Multiplicative (ZMod 7)) (r : Fin 12 → ZMod 7) ↦
    pmfProdBits (PMF.pure fun j : Fin 12 ↦ encodeZMod7 (C j) 0)
      ((PMF.uniformFintype (Fin 12 → Bool)).map fun mask j ↦
        xor (mask j) (Nat.testBit (r j).val 0))
  let bpSim := fun (_ : ℕ) (C : Fin 12 → Multiplicative (ZMod 7)) ↦ pmfProdBits
    (PMF.pure fun j : Fin 12 ↦ encodeZMod7 (C j) 0) (PMF.uniformFintype (Fin 12 → Bool))
  exact zkpopWitnessTranscriptPMF_computationallyIndistinguishable_sim
    (G := fun _ ↦ Multiplicative (ZMod 7)) (q := fun _ ↦ 7) (fun _ ↦ exampleGeneratorG)
    (fun _ ↦ exampleGeneratorH) (fun _ ↦ orderOf_exampleGeneratorH)
    (fun _ ↦ card_multiplicative_zmod_seven) (fun _ ↦ encodeZMod7Vec (m := 12))
    g16Real g16Sim f bpReal bpSim
    (fun _ C r ↦ by
      dsimp only [g16Real, g16Sim]
      rw [show (fun mask j ↦ xor (mask j) (Nat.testBit (r j).val 1)) =
          ⇑(xorMaskEquiv fun j ↦ Nat.testBit (r j).val 1) from rfl,
        map_uniformFintype_equiv])
    (fun r ↦ computationallyIndistinguishable_of_eq fun lam ↦ by
      dsimp only [bpReal, bpSim]
      rw [show (fun mask j ↦ xor (mask j) (Nat.testBit (r lam j).val 0)) =
          ⇑(xorMaskEquiv fun j ↦ Nat.testBit (r lam j).val 0) from rfl,
        map_uniformFintype_equiv])

/-- Concrete non-vacuity instantiation of Theorem 5 on
`Multiplicative (ZMod 7)` with generators `exampleGeneratorG`, `exampleGeneratorH`, $m = 12$
behavioral features, and two distinct author profiles (`false` and `true`). -/
theorem example_zkpop_unlinkability :
    HasUnlinkability (Author := Bool) fun _ a₁ a₂ ↦
      pmfProdBits
        (zkpopTranscriptPMF exampleGeneratorG exampleGeneratorH
          (encodeZMod7Vec (m := 12)) (PMF.uniformFintype (Fin 8 → Bool))
          (fun j : Fin 12 ↦ if a₁ then (j.val + 1 : ZMod 7) else (2 * j.val + 3 : ZMod 7))
          (PMF.uniformFintype (Fin 8 → Bool)))
        (zkpopTranscriptPMF exampleGeneratorG exampleGeneratorH
          (encodeZMod7Vec (m := 12)) (PMF.uniformFintype (Fin 8 → Bool))
          (fun j : Fin 12 ↦ if a₂ then (3 * j.val + 2 : ZMod 7) else (j.val + 5 : ZMod 7))
          (PMF.uniformFintype (Fin 8 → Bool))) := by
  let u := PMF.uniformFintype (Fin 8 → Bool)
  exact zkpop_unlinkability (G := fun _ ↦ Multiplicative (ZMod 7)) (q := fun _ ↦ 7)
    (fun _ ↦ exampleGeneratorG) (fun _ ↦ exampleGeneratorH)
    (fun _ ↦ orderOf_exampleGeneratorH) (fun _ ↦ card_multiplicative_zmod_seven)
    (fun _ ↦ encodeZMod7Vec (m := 12)) (fun _ _ ↦ u) (fun _ _ ↦ u) (fun _ ↦ u) (fun _ ↦ u)
    (fun _ (a : Bool) j ↦ if a then (j.val + 1 : ZMod 7) else (2 * j.val + 3 : ZMod 7))
    (fun _ (a : Bool) j ↦ if a then (3 * j.val + 2 : ZMod 7) else (j.val + 5 : ZMod 7))
    (fun _ _ ↦ u) (fun _ _ ↦ u) (fun _ ↦ u) (fun _ ↦ u) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ Computability.ComputationallyIndistinguishable.refl _)
    (fun _ ↦ Computability.ComputationallyIndistinguishable.refl _)

end Papers.arxiv_2603_00179
