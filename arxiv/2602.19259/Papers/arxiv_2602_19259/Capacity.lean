module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Hashemian, "Quantum Sketches,
   Hashing, and Approximate Nearest Neighbors", arXiv:2602.19259,
   https://arxiv.org/abs/2602.19259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19259.Defs
public import Papers.arxiv_2602_19259.Nayak
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Capacity Viewpoint: VC-Dimension Lower Bound for Decision Quantum Sketches

This module formalizes Section 4 (Capacity viewpoint) and Proposition 1 (`\label{prop:vc}`,
`main.tex:363-396`) of Sajjad Hashemian, *Quantum Sketches, Hashing, and Approximate Nearest
Neighbors* (`arXiv:2602.19259`).

## Main definitions

* `Papers.arxiv_2602_19259.nearIndicator`: decision near-neighbor indicator
  `Near_r(P, q) = 1[∃ p ∈ P, dist(p, q) ≤ r]` (`main.tex:370`).
* `Papers.arxiv_2602_19259.nearConceptClass`: induced Boolean concept class
  `ℱ = {f_P : P ∈ 𝒫}` as a `Cslib.MachineLearning.PACLearning.ConceptClass` (`main.tex:373`).

## Main results

* `Papers.arxiv_2602_19259.vc_shattering_quantum_sketch_lower_bound`: Proposition 1
  (`\label{prop:vc}`, `main.tex:375-389`), shattered-set form: if `ℱ` shatters a finite query set
  `W` of size `t`, any `m`-qubit quantum sketch answering `Near_r(P, q)` on `W` with probability
  at least `p ≥ 1 / 2` satisfies `(1 - h(p)) * t ≤ m`.
* `Papers.arxiv_2602_19259.vcDim_quantum_sketch_lower_bound`: Proposition 1 in terms of the
  extended VC dimension `Cslib.MachineLearning.PACLearning.evcDim`: if `VCdim(ℱ) ≥ t`, any
  `m`-qubit quantum sketch answering `Near_r(P, q)` on all queries with probability at least
  `p ≥ 1 / 2` satisfies `(1 - h(p)) * t ≤ m`.
-/

public section

namespace Papers.arxiv_2602_19259

open Cslib.MachineLearning.PACLearning

section Capacity

variable {X : Type*} [PseudoMetricSpace X]

/-- Decision near-neighbor indicator `Near_r(P, q) := 1[∃ p ∈ P, dist(p, q) ≤ r]`
(`main.tex:370`). -/
noncomputable def nearIndicator (r : ℝ) (P : Finset X) (q : X) : Bool :=
  @decide (∃ p ∈ P, dist p q ≤ r) (Classical.propDecidable _)

/-- `nearIndicator r P q = true` iff some point `p ∈ P` has `dist p q ≤ r`. -/
theorem nearIndicator_eq_true_iff (r : ℝ) (P : Finset X) (q : X) :
    nearIndicator r P q = true ↔ ∃ p ∈ P, dist p q ≤ r := by
  unfold nearIndicator
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `nearIndicator r P q = false` iff every point `p ∈ P` has `r < dist p q`. -/
theorem nearIndicator_eq_false_iff (r : ℝ) (P : Finset X) (q : X) :
    nearIndicator r P q = false ↔ ∀ p ∈ P, r < dist p q := by
  unfold nearIndicator
  rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
  push Not
  rfl

/-- The Boolean concept class `ℱ = {q ↦ Near_r(P, q) : P ∈ Pset}` induced by a dataset family
`Pset` (`main.tex:372-373`), represented via `Cslib.MachineLearning.PACLearning.ConceptClass`. -/
def nearConceptClass (r : ℝ) (Pset : Set (Finset X)) : ConceptClass X Bool :=
  {f : X → Bool | ∃ P ∈ Pset, f = nearIndicator r P}

/-- Membership characterization for `nearConceptClass r Pset`. -/
theorem mem_nearConceptClass_iff {r : ℝ} {Pset : Set (Finset X)} {f : X → Bool} :
    f ∈ nearConceptClass r Pset ↔ ∃ P ∈ Pset, f = nearIndicator r P :=
  Iff.rfl

/-- **Proposition 1 (`\label{prop:vc}`, `main.tex:375-389`), shattered-set form**: if
`nearConceptClass r Pset` shatters a finite set `W` of queries, then any `m`-qubit decision quantum
sketch answering `Near_r(P, q)` correctly on every `P ∈ Pset` and `q ∈ W` with probability at least
`p ≥ 1 / 2` satisfies `(1 - h(p)) * W.card ≤ m`. -/
theorem vc_shattering_quantum_sketch_lower_bound {r p : ℝ} {m : ℕ}
    (hp : 1 / 2 ≤ p) {Pset : Set (Finset X)} {W : Finset X}
    (hshat : SetShatters (nearConceptClass r Pset) (W : Set X))
    (S : DecisionQuantumSketch Pset X m)
    (hsucc : ∀ (P : Pset) (q : X), q ∈ W →
      p ≤ (S.decode q).densityProb (S.encode P) (nearIndicator r P.1 q)) :
    (1 - binaryEntropy p) * (W.card : ℝ) ≤ (m : ℝ) := by
  let t : ℕ := W.card
  let e : Fin t ≃ W := W.equivFin.symm
  have hex (x : Fin t → Bool) :
      ∃ P : Pset, ∀ i : Fin t, nearIndicator r P.1 (e i).1 = x i := by
    let target : Set X := {q : X | ∃ hq : q ∈ W, x (e.symm ⟨q, hq⟩) = true}
    have hsub : target ⊆ (W : Set X) := by
      rintro q ⟨hq, _⟩
      exact Finset.mem_coe.mpr hq
    obtain ⟨f, ⟨P, hP, rfl⟩, hInter⟩ := hshat target hsub
    refine ⟨⟨P, hP⟩, fun i ↦ ?_⟩
    have hmem_iff : nearIndicator r P (e i).1 = true ↔ x i = true := by
      have hmem : (e i).1 ∈ (nearIndicator r P ⁻¹' {true}) ∩ (W : Set X) ↔ (e i).1 ∈ target :=
        Set.ext_iff.mp hInter (e i).1
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
        target, Set.mem_ofPred_eq] at hmem
      constructor
      · intro h
        obtain ⟨hq, hx⟩ := hmem.mp ⟨h, (e i).2⟩
        have hEq : (⟨(e i).1, hq⟩ : W) = e i := Subtype.ext rfl
        rw [hEq, e.symm_apply_apply] at hx
        exact hx
      · intro hx
        exact (hmem.mpr ⟨(e i).2, by rwa [Subtype.coe_eta, e.symm_apply_apply]⟩).1
    cases h1 : nearIndicator r P (e i).1 <;> cases h2 : x i <;> simp_all
  choose P_of hP_of using hex
  let Q : QRAC t m p :=
    { encode := fun x ↦ S.encode (P_of x)
      isDensityMatrix_encode := fun x ↦ S.isDensityMatrix_encode (P_of x)
      decode := fun i ↦ S.decode (e i).1
      success_prob := fun x i ↦ by
        rw [← hP_of x i]
        exact hsucc (P_of x) (e i).1 (e i).2 }
  exact nayak_qrac_lower_bound hp Q

/-- **Proposition 1 (`\label{prop:vc}`, `main.tex:375-389`), VC-dimension form**: if
`VCdim(nearConceptClass r Pset) ≥ t`, then any `m`-qubit decision quantum sketch answering
`Near_r(P, q)` on every `P ∈ Pset` and `q : X` with probability at least `p ≥ 1 / 2` satisfies
`(1 - h(p)) * t ≤ m`. -/
theorem vcDim_quantum_sketch_lower_bound {r p : ℝ} {t m : ℕ}
    (hp : 1 / 2 ≤ p) {Pset : Set (Finset X)}
    (hvc : (t : ℕ∞) ≤ evcDim (nearConceptClass r Pset))
    (S : DecisionQuantumSketch Pset X m)
    (hsucc : ∀ (P : Pset) (q : X),
      p ≤ (S.decode q).densityProb (S.encode P) (nearIndicator r P.1 q)) :
    (1 - binaryEntropy p) * (t : ℝ) ≤ (m : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  have hnot_le : ¬ evcDim (nearConceptClass r Pset) ≤ ((t - 1 : ℕ) : ℕ∞) := by
    intro hle
    have hlt : ((t - 1 : ℕ) : ℕ∞) < (t : ℕ∞) := by exact_mod_cast Nat.sub_lt ht_pos zero_lt_one
    exact not_lt_of_ge (hvc.trans hle) hlt
  rw [evcDim_le_iff] at hnot_le
  push Not at hnot_le
  obtain ⟨W, hshat, hcard_gt⟩ := hnot_le
  have ht_le_card : t ≤ W.card := by
    have : t - 1 < W.card := by exact_mod_cast hcard_gt
    omega
  obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq ht_le_card
  have hshat' : SetShatters (nearConceptClass r Pset) (W' : Set X) :=
    hshat.subset (Finset.coe_subset.mpr hW'sub)
  have hlb := vc_shattering_quantum_sketch_lower_bound hp hshat' S
    (fun P q _ ↦ hsucc P q)
  rwa [hW'card] at hlb

end Capacity

end Papers.arxiv_2602_19259
