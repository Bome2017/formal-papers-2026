module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.GroundStateResponse
public import Papers.arxiv_2610_25249.MultiCommutator

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.ConditionalExpectationTwirl
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Operator-Norm and Localization Bounds for NEASS Response Maps

Provides the SLT multicommutator operator-norm bound (`norm_iterComm_slt_le`), the nested
commutator bridge (`iterComm_eq_neassIterComm`), and the norm and conditional-expectation
localization bounds for the `j`-th order NEASS response maps (`QuantumSpin.neassResponseMap`,
`neassResponseMap_bounds`) used in Theorem 6.1 (`main.tex` lines 1389–1399) of
Henheik–Lemm–Wessel (`arXiv:2610.25249v1`), under standard Lean axioms. Source discrepancies: None.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Multicommutator Operator-Norm Bound for SLT Interactions -/

section IterCommNormBound

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := Finset.mem_insert_self a s
    exact mul_le_mul (hfg a ha0)
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a ha0).trans (hfg a ha0))

private lemma localHamiltonian_univ_eq_sum' {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S) :
    Φ.localHamiltonian Finset.univ = ∑ Z : Finset Λ, localEmbed (Finset.subset_univ Z) (Φ Z) := by
  rw [TauCeti.QuantumSpin.Interaction.localHamiltonian_def]
  have h : (∑ X ∈ (Finset.univ : Finset Λ).powerset.attach,
        inclusion (Finset.mem_powerset.1 X.2) (Φ X)) =
      ∑ X ∈ (Finset.univ : Finset Λ).powerset, localEmbed (Finset.subset_univ X) (Φ X) :=
    Finset.sum_attach _ (fun X => localEmbed (Finset.subset_univ X) (Φ X))
  simpa [Finset.powerset_univ] using h

private lemma sum_biUnion_le_of_nonneg' {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

private lemma card_union_biUnion_le' {Λ : Type*} [DecidableEq Λ] {X : Finset Λ}
    (hX : 1 ≤ X.card) :
    ∀ {r : ℕ} (Z : Fin r → Finset Λ), (∀ j : Fin r, 1 ≤ (Z j).card) →
      ((X ∪ Finset.univ.biUnion Z).card : ℝ) ≤
        (2 : ℝ) ^ r * (X.card : ℝ) * ∏ j : Fin r, ((Z j).card : ℝ)
  | 0, _, _ => by simp
  | m + 1, Z, hZ => by
    have hsplit : X ∪ Finset.univ.biUnion Z =
        (X ∪ Finset.univ.biUnion (fun j : Fin m => Z j.castSucc)) ∪ Z (Fin.last m) := by
      ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim (fun hx => Or.inl (Or.inl hx)) fun ⟨j, hxj⟩ =>
        Fin.lastCases Or.inr (fun i hxi => Or.inl (Or.inr ⟨i, hxi⟩)) j hxj,
        fun h => h.elim (fun h' => h'.elim Or.inl fun ⟨i, hxi⟩ => Or.inr ⟨i.castSucc, hxi⟩)
          fun hlast => Or.inr ⟨Fin.last m, hlast⟩⟩
    let S_m := X ∪ Finset.univ.biUnion (fun j : Fin m => Z j.castSucc)
    have hSm : 0 < S_m.card := hX.trans (Finset.card_le_card Finset.subset_union_left)
    have hlast : 0 < (Z (Fin.last m)).card := hZ (Fin.last m)
    have hunion_nat : (S_m ∪ Z (Fin.last m)).card ≤ 2 * S_m.card * (Z (Fin.last m)).card := by
      have hu := Finset.card_union_le S_m (Z (Fin.last m))
      have h1 := Nat.le_mul_of_pos_right S_m.card hlast
      have h2 := Nat.le_mul_of_pos_left (Z (Fin.last m)).card hSm
      linarith
    have ih := card_union_biUnion_le' hX (fun j : Fin m => Z j.castSucc) (fun j => hZ j.castSucc)
    have h1 : ((X ∪ Finset.univ.biUnion Z).card : ℝ) ≤
        2 * (S_m.card : ℝ) * ((Z (Fin.last m)).card : ℝ) := by
      rw [hsplit]; exact_mod_cast hunion_nat
    exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih zero_le_two)
      (Nat.cast_nonneg _))).trans_eq (by rw [pow_succ', Fin.prod_univ_castSucc]; ring)

private def PrefixChain' {Λ : Type*} [DecidableEq Λ] (X : Finset Λ) {r : ℕ}
    (Z : Fin r → Finset Λ) : Prop :=
  ∀ l : Fin r, ¬Disjoint (Z l) (X ∪ (Finset.univ.filter fun j : Fin r => j < l).biUnion Z)

private lemma prefixChain'_snoc_iff {Λ : Type*} [DecidableEq Λ] (X : Finset Λ) {m : ℕ}
    (Z' : Fin m → Finset Λ) (U : Finset Λ) :
    PrefixChain' X (Fin.snoc Z' U) ↔
      PrefixChain' X Z' ∧ ¬Disjoint U (X ∪ Finset.univ.biUnion Z') := by
  have hfl : (Finset.univ.filter fun j : Fin (m + 1) => j < Fin.last m).biUnion (Fin.snoc Z' U) =
      Finset.univ.biUnion Z' := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj, hxj⟩ => ⟨⟨j.1, hj⟩, ?_⟩,
      fun ⟨q, hxq⟩ => ⟨q.castSucc, Fin.castSucc_lt_last q, by simpa using hxq⟩⟩
    have heq : j = (⟨j.1, hj⟩ : Fin m).castSucc := Fin.ext rfl
    rwa [heq, Fin.snoc_castSucc] at hxj
  have hfc : ∀ i : Fin m,
      (Finset.univ.filter fun j : Fin (m + 1) => j < i.castSucc).biUnion (Fin.snoc Z' U) =
      (Finset.univ.filter fun q : Fin m => q < i).biUnion Z' := fun i => by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj, hxj⟩ => ⟨⟨j.1, Nat.lt_trans hj i.2⟩, hj, ?_⟩, fun ⟨q, hq, hxq⟩ =>
      ⟨q.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hq, by simpa using hxq⟩⟩
    have heq : j = (⟨j.1, Nat.lt_trans hj i.2⟩ : Fin m).castSucc := Fin.ext rfl
    rwa [heq, Fin.snoc_castSucc] at hxj
  exact ⟨fun h => ⟨fun i => by simpa [Fin.snoc_castSucc, hfc i] using h i.castSucc,
      by simpa [Fin.snoc_last, hfl] using h (Fin.last m)⟩,
    fun ⟨hp, hl⟩ l => Fin.lastCases (by rwa [Fin.snoc_last, hfl])
      (fun i => by rw [Fin.snoc_castSucc, hfc i]; exact hp i) l⟩

private lemma split_prefixChain_weight_sum {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {X : Finset Λ} {m k : ℕ}
    [DecidablePred (PrefixChain' X (r := m))] [DecidablePred (PrefixChain' X (r := m + 1))]
    (w : Fin (m + 1) → Finset Λ → ℝ) :
    (∑ Z ∈ Finset.univ.filter (PrefixChain' X),
      (∏ j : Fin (m + 1), w j (Z j)) * (∏ j : Fin (m + 1), ((Z j).card : ℝ) ^ (k - (m + 1)))) =
    ∑ Z' ∈ Finset.univ.filter (PrefixChain' X),
      ((∏ j : Fin m, w j.castSucc (Z' j)) * (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - (m + 1)))) *
      ∑ U ∈ Finset.univ.filter (fun U => ¬Disjoint U (X ∪ Finset.univ.biUnion Z')),
        w (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)) := by
  classical
  symm; simp_rw [Finset.mul_sum]
  refine (Finset.sum_sigma' (β := ℝ) _ _ _).trans (Finset.sum_bij'
    (fun (p : Σ _ : Fin m → Finset Λ, Finset Λ) _ => Fin.snoc p.1 p.2)
    (fun Z _ => ⟨fun j : Fin m => Z j.castSucc, Z (Fin.last m)⟩)
    (fun p hp => by
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (prefixChain'_snoc_iff X p.1 p.2).mpr ⟨hp.1.2, hp.2.2⟩⟩)
    (fun Z hZ => by
      rw [Finset.mem_filter] at hZ
      have hsnoc : Fin.snoc (fun j : Fin m => Z j.castSucc) (Z (Fin.last m)) = Z :=
        funext fun j => Fin.lastCases (by simp) (fun _ => by simp) j
      rw [← hsnoc, prefixChain'_snoc_iff] at hZ
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ.2.2⟩⟩)
    (fun _ _ => Sigma.ext (funext fun _ => by simp) (by simp))
    (fun _ _ => funext fun j => Fin.lastCases (by simp) (fun _ => by simp) j)
    (fun _ _ => by simp only [Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]; ring))

private lemma inner_prefixChain_norm_le {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] (G : SimpleGraph Λ) {b p M₀ : ℝ}
    (hM₀_pos : 0 < M₀) {k m : ℕ} (hm1 : m + 1 ≤ k)
    (hmom : ∀ (z : Λ) (Z : Finset Λ), z ∈ Z →
      (Z.card : ℝ) ^ k * stretchedExp b p (finsetDiam G Z) ≤ M₀)
    {X : Finset Λ} (hX : 1 ≤ X.card) (Ψ : TauCeti.QuantumSpin.Interaction ℂ Λ S)
    (Z' : Fin m → Finset Λ) (hZ' : PrefixChain' X Z') :
    (∑ U ∈ Finset.univ.filter (fun U => ¬Disjoint U (X ∪ Finset.univ.biUnion Z')),
      ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1))) ≤
    ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p Ψ * ∏ j : Fin m, ((Z' j).card : ℝ) := by
  classical
  let S_prev := X ∪ Finset.univ.biUnion Z'
  have hsub : Finset.univ.filter (fun U : Finset Λ => ¬Disjoint U S_prev) ⊆
      S_prev.biUnion (fun z => Finset.univ.filter (fun U : Finset Λ => z ∈ U)) := fun U hU => by
    obtain ⟨_, z, hzU, hzS⟩ := (Finset.mem_filter.mp hU).imp_right Finset.not_disjoint_iff.mp
    exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzU⟩⟩
  have hterm : ∀ z ∈ S_prev, ∀ U ∈ Finset.univ.filter (fun U : Finset Λ => z ∈ U),
      ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1)) ≤
        (‖Ψ U‖ / stretchedExp b p (finsetDiam G U)) * M₀ := fun z _ U hU => by
    rw [Finset.mem_filter] at hU
    have hU1 : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨z, hU.2⟩)
    have hpos : 0 < stretchedExp b p (finsetDiam G U) :=
      QuantumSpin.stretchedExp_pos b p _
    have hmomU : stretchedExp b p (finsetDiam G U) * (U.card : ℝ) ^ (k - (m + 1)) ≤ M₀ :=
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (Nat.sub_le k (m + 1))) hpos.le).trans_eq
        (by ring)).trans (hmom z U hU.2)
    rw [show ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1)) =
      (‖Ψ U‖ / stretchedExp b p (finsetDiam G U)) *
        (stretchedExp b p (finsetDiam G U) * (U.card : ℝ) ^ (k - (m + 1))) by
      rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']]
    exact mul_le_mul_of_nonneg_left hmomU (div_nonneg (norm_nonneg _) hpos.le)
  have hsum_U :
      (∑ U ∈ Finset.univ.filter (fun U : Finset Λ => ¬Disjoint U S_prev),
        ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1))) ≤ (S_prev.card : ℝ) * (sltNorm G b p Ψ * M₀) := by
    have hnn : ∀ U : Finset Λ, 0 ≤ ‖Ψ U‖ * (U.card : ℝ) ^ (k - (m + 1)) := fun _ =>
      mul_nonneg (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ => hnn U).trans
      (sum_biUnion_le_of_nonneg' S_prev _ _ hnn)).trans ((Finset.sum_le_sum fun z hz => ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
    refine ((Finset.sum_le_sum fun U hU => hterm z hz U hU).trans_eq
      (Finset.sum_mul ..).symm).trans (mul_le_mul_of_nonneg_right ?_ hM₀_pos.le)
    refine le_trans (le_of_eq (QuantumSpin.siteSltNorm_def G b p Ψ z).symm) ?_
    exact QuantumSpin.siteSltNorm_le_sltInteractionNorm G b p Ψ z
  have hZ'_card : ∀ j : Fin m, 1 ≤ (Z' j).card := fun j => by
    obtain ⟨z, hz, _⟩ := Finset.not_disjoint_iff.mp (hZ' j); exact Finset.card_pos.mpr ⟨z, hz⟩
  have hS_prev_card : (S_prev.card : ℝ) ≤
      (2 : ℝ) ^ k * (X.card : ℝ) * ∏ j : Fin m, ((Z' j).card : ℝ) :=
    (card_union_biUnion_le' hX Z' hZ'_card).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_of_succ_le hm1))
          (Nat.cast_nonneg _)) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
  exact (hsum_U.trans (mul_le_mul_of_nonneg_right hS_prev_card
    (mul_nonneg (QuantumSpin.sltInteractionNorm_nonneg G b p _) hM₀_pos.le))).trans_eq (by ring)

private lemma sum_prefixChain_norm_le {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] (G : SimpleGraph Λ) {b p M₀ : ℝ}
    (hM₀_pos : 0 < M₀) {k : ℕ}
    (hmom : ∀ (z : Λ) (Z : Finset Λ), z ∈ Z →
      (Z.card : ℝ) ^ k * stretchedExp b p (finsetDiam G Z) ≤ M₀)
    {X : Finset Λ} (hX : 1 ≤ X.card) :
    ∀ {r : ℕ}, r ≤ k → [DecidablePred (PrefixChain' X (r := r))] →
      ∀ (Φ : Fin r → TauCeti.QuantumSpin.Interaction ℂ Λ S),
      ∑ Z ∈ Finset.univ.filter (PrefixChain' X),
        (∏ j : Fin r, ‖Φ j (Z j)‖) * (∏ j : Fin r, ((Z j).card : ℝ) ^ (k - r)) ≤
      ((2 : ℝ) ^ k * M₀) ^ r * (X.card : ℝ) ^ r * ∏ j : Fin r, sltNorm G b p (Φ j)
  | 0, _, _, _ => by
    have huniv : (Finset.univ.filter (PrefixChain' X) : Finset (Fin 0 → Finset Λ)) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ l => l.elim0
    rw [huniv]; simp
  | m + 1, hm1, _, Φ => by
    classical
    let Φ' : Fin m → TauCeti.QuantumSpin.Interaction ℂ Λ S := fun j => Φ j.castSucc
    have hexp : k - (m + 1) + 1 = k - m := by omega
    have hstep :
        (∑ Z ∈ Finset.univ.filter (PrefixChain' X),
          (∏ j : Fin (m + 1), ‖Φ j (Z j)‖) *
            (∏ j : Fin (m + 1), ((Z j).card : ℝ) ^ (k - (m + 1)))) ≤
        ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) *
          ∑ Z' ∈ Finset.univ.filter (PrefixChain' X),
            (∏ j : Fin m, ‖Φ' j (Z' j)‖) * (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - m)) := by
      rw [split_prefixChain_weight_sum (fun j U => ‖Φ j U‖), Finset.mul_sum]
      refine Finset.sum_le_sum fun Z' hZ' => ?_
      refine (mul_le_mul_of_nonneg_left (inner_prefixChain_norm_le G hM₀_pos hm1 hmom hX
        (Φ (Fin.last m)) Z' (Finset.mem_filter.mp hZ').2)
        (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _))).trans_eq ?_
      have hprod : (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - (m + 1))) *
          (∏ j : Fin m, ((Z' j).card : ℝ)) = ∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - m) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by rw [← pow_succ, hexp]
      rw [← hprod]; ring
    have ih := sum_prefixChain_norm_le G hM₀_pos hmom hX (Nat.le_of_succ_le hm1) Φ'
    have hcoeff_nn : 0 ≤ ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hM₀_pos.le)
        (Nat.cast_nonneg _)) (QuantumSpin.sltInteractionNorm_nonneg G b p _)
    exact (hstep.trans (mul_le_mul_of_nonneg_left ih hcoeff_nn)).trans_eq
      (by rw [pow_succ', pow_succ', Fin.prod_univ_castSucc]; dsimp [Φ']; ring)

/-- Operator-norm bound for nested commutators of `(b, p)`-localized SLT Hamiltonians with a local
observable `A ∈ A_X`:
`‖iterComm (fun l => H_{Φ_l}(Λ)) (ι_X A)‖ ≤ C_k (∏ l, ‖Φ_l‖_{b,p}) ‖A‖ |X|^k`. -/
theorem norm_iterComm_slt_le {D k : ℕ} {Cvol b p : ℝ}
    (hCvol : 0 ≤ Cvol) (hb : 0 < b) (hp0 : 0 < p) (_hp1 : p ≤ 1) :
    ∃ C_k > 0, ∀ {Λ : Type u} {S : Type v} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph Λ),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ : Fin k → TauCeti.QuantumSpin.Interaction ℂ Λ S)
        {X : Finset Λ} (hX : X ⊆ Finset.univ) (A : LocalAlg S X),
      ‖iterComm (fun l => (Φ l).localHamiltonian Finset.univ) (localEmbed hX A)‖ ≤
        C_k * (∏ l : Fin k, sltNorm G b p (Φ l)) * ‖A‖ * (X.card : ℝ) ^ k := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, fun {Λ S} _ _ _ _ _ _ G _ _ Φ {X} hX A => ?_⟩
    simp only [iterComm_zero, Finset.univ_eq_empty, Finset.prod_empty, pow_zero, one_mul, mul_one]
    exact QuantumSpin.l2_opNorm_inclusion_le hX A
  | succ k' =>
    let k := k' + 1
    obtain ⟨M₀, hM₀_pos, hmom⟩ := stretchedExp_moment_bound.{u} (D := D) hCvol hb hp0 k
    let C_k : ℝ := (2 : ℝ) ^ k * ((2 : ℝ) ^ k * M₀) ^ k
    have hCk_pos : 0 < C_k := by positivity
    refine ⟨C_k, hCk_pos, fun {Λ S} _ _ _ _ _ _ G _ hvol Φ {X} hX A => ?_⟩
    classical
    let term : (Fin k → Finset Λ) → LocalAlg S Finset.univ := fun Z =>
      iterComm (fun j => localEmbed (Finset.subset_univ (Z j)) (Φ j (Z j))) (localEmbed hX A)
    have hexpand :
        iterComm (fun l => (Φ l).localHamiltonian Finset.univ) (localEmbed hX A) =
        ∑ Z ∈ Finset.univ.filter (PrefixChain' X), term Z := by
      have hH : (fun l => (Φ l).localHamiltonian Finset.univ) =
          fun l => ∑ U ∈ (Finset.univ : Finset (Finset Λ)),
            localEmbed (Finset.subset_univ U) (Φ l U) :=
        funext fun l => localHamiltonian_univ_eq_sum' (Φ l)
      have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Finset Λ))) =
          Finset.univ := by ext Z; simp
      have hzero : (∑ Z ∈ Finset.univ.filter (fun Z => ¬PrefixChain' X Z), term Z) = 0 :=
        Finset.sum_eq_zero fun Z hZ => by
          have hnot := (Finset.mem_filter.mp hZ).2
          dsimp [PrefixChain'] at hnot; rw [not_forall] at hnot
          obtain ⟨l, hl⟩ := hnot; rw [not_not] at hl
          exact iterComm_localEmbed_eq_zero_of_disjoint hX A Z (fun j => Φ j (Z j)) hl
      rw [hH, iterComm_sum, hpi, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (PrefixChain' X) term, hzero, add_zero]
    by_cases hX_empty : X = ∅
    · subst hX_empty
      have hchain_empty : Finset.univ.filter (PrefixChain' (∅ : Finset Λ) (r := k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro Z _ hZ; have hzero := hZ ⟨0, Nat.succ_pos k'⟩
        have hfe : (Finset.univ.filter fun j : Fin k => j < ⟨0, Nat.succ_pos k'⟩) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ => not_lt.mpr (Nat.zero_le j.1)
        rw [hfe, Finset.biUnion_empty, Finset.union_empty] at hzero
        exact hzero (disjoint_empty_right _)
      rw [hexpand, hchain_empty, Finset.sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCk_pos.le
        (Finset.prod_nonneg fun _ _ => QuantumSpin.sltInteractionNorm_nonneg G b p _))
        (norm_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)
    · have hX_card : 1 ≤ X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX_empty)
      have hterm_norm : ∀ Z : Fin k → Finset Λ,
          ‖term Z‖ ≤ (2 : ℝ) ^ k * ‖A‖ * ∏ j : Fin k, ‖Φ j (Z j)‖ := fun Z =>
        ((norm_iterComm_le _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => norm_nonneg _)
            fun j _ => QuantumSpin.l2_opNorm_inclusion_le (Finset.subset_univ (Z j)) (Φ j (Z j)))
            (pow_nonneg zero_le_two _))
          (QuantumSpin.l2_opNorm_inclusion_le hX A) (norm_nonneg _)
          (mul_nonneg (pow_nonneg zero_le_two _)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)))).trans_eq (by ring)
      have hprefix := sum_prefixChain_norm_le G hM₀_pos (fun z Z hz => hmom G hvol z Z hz)
        hX_card (r := k) le_rfl Φ
      simp only [Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one] at hprefix
      rw [hexpand]
      exact (((norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ => hterm_norm Z)).trans
        ((le_of_eq (Finset.mul_sum ..).symm).trans
          (mul_le_mul_of_nonneg_left hprefix
            (mul_nonneg (pow_nonneg zero_le_two _) (norm_nonneg _))))).trans_eq
        (by dsimp [C_k]; ring)

end IterCommNormBound

/-! ### 2. NEASS Response Maps and Localization Bounds -/

section NeassResponseMap

private def responseIndexSet (n m k : ℕ) : Finset (Fin m → Fin n) :=
  (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin n))).filter
    (fun μ => ∑ l : Fin m, ((μ l : ℕ) + 1) = k)

/-- Equivalence between `iterComm` on `LocalAlg S Y` and `QuantumSpin.neassIterComm`. -/
theorem iterComm_eq_neassIterComm {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {Y : Finset Λ} :
    ∀ {k : ℕ} (A : Fin k → LocalAlg S Y) (O : LocalAlg S Y),
      iterComm A O = QuantumSpin.neassIterComm A O
  | 0, _, _ => by rw [iterComm_zero, QuantumSpin.neassIterComm_zero]
  | _ + 1, A, O => by
    rw [iterComm_succ, QuantumSpin.neassIterComm_succ, comm_def, iterComm_eq_neassIterComm]

private lemma norm_response_sum_le {Λ S : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype S]
    [DecidableEq S] {n k : ℕ}
    (T : LocalAlg S (Finset.univ : Finset Λ) →ₗ[ℂ] LocalAlg S (Finset.univ : Finset Λ))
    (A_gen : Fin n → LocalAlg S (Finset.univ : Finset Λ))
    (O : LocalAlg S (Finset.univ : Finset Λ))
    (M : ℕ → ℝ) (hM_nn : ∀ m, 0 ≤ M m) (S_fac : ℝ) (hS_nn : 0 ≤ S_fac)
    (hterm : ∀ m ∈ Finset.Icc 1 k, ∀ μ ∈ responseIndexSet n m k,
      ‖T (iterComm (fun l => A_gen (μ l)) O)‖ ≤ M m * S_fac) :
    ‖T (∑ m ∈ Finset.Icc 1 k, ((-Complex.I) ^ m / (m.factorial : ℂ)) •
          ∑ μ ∈ responseIndexSet n m k, iterComm (fun l => A_gen (μ l)) O)‖ ≤
      (∑ m ∈ Finset.Icc 1 k, (1 / (m.factorial : ℝ)) * (n : ℝ) ^ m * M m) * S_fac := by
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [map_smul, norm_smul, norm_div, norm_pow, norm_neg, Complex.norm_I, one_pow,
    Complex.norm_natCast, map_sum]
  have hcard : ((responseIndexSet n m k).card : ℝ) ≤ (n : ℝ) ^ m := by
    have hle := Finset.card_filter_le
      (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin n)))
      (fun μ => ∑ l : Fin m, ((μ l : ℕ) + 1) = k)
    rw [Fintype.card_piFinset] at hle; simp only [Finset.card_univ, Fintype.card_fin,
      Finset.prod_const] at hle; exact_mod_cast hle
  have hinner : ‖∑ μ ∈ responseIndexSet n m k, T (iterComm (fun l => A_gen (μ l)) O)‖ ≤
      (n : ℝ) ^ m * (M m * S_fac) :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun μ hμ => hterm m hm μ hμ)).trans
      ((le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hcard (mul_nonneg (hM_nn m) hS_nn)))
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)

/-- Uniform operator-norm and conditional-expectation localization bounds for the `j`-th order
NEASS response maps `QuantumSpin.neassResponseMap`. -/
theorem neassResponseMap_bounds {n D : ℕ} {Cvol b' p' C_A : ℝ}
    (hCvol : 0 ≤ Cvol) (hb'0 : 0 < b') (hb'1 : b' < 1)
    (hp'0 : 0 < p') (hp'1 : p' ≤ 1) (hCA : 0 ≤ C_A) :
    ∃ C_K : ℕ → ℝ, (∀ j, 0 < C_K j) ∧
      ∀ {Λ : Type u} {S : Type v} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
        [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph Λ),
        G.Connected → IsVolumeGrowthGraph G D Cvol →
        ∀ (Φ_A : Fin n → TauCeti.QuantumSpin.Interaction ℂ Λ S),
          (∀ μ, sltNorm G 1 p' (Φ_A μ) ≤ C_A) →
          ∀ (X : Finset Λ), IsConnectedSubgraph G X →
          ∀ (A : LocalAlg S X) (j : ℕ), j ≤ n →
            ‖QuantumSpin.neassResponseMap (fun μ => (Φ_A μ).localHamiltonian Finset.univ) j
                (localEmbed (Finset.subset_univ X) A)‖ ≤
              C_K j * ‖A‖ * (X.card : ℝ) ^ j ∧
            ∀ (r : ℝ), 0 < r →
              ‖(1 - condExp (Finset.subset_univ (fattening G X r)))
                  (QuantumSpin.neassResponseMap (fun μ => (Φ_A μ).localHamiltonian Finset.univ) j
                    (localEmbed (Finset.subset_univ X) A))‖ ≤
                C_K j * ‖A‖ * (X.card : ℝ) ^ j * stretchedExp b' p' r := by
  choose Cnorm hCnorm_pos hCnorm using
    fun m : ℕ => norm_iterComm_slt_le.{u, v} (D := D) (k := m) hCvol zero_lt_one hp'0 hp'1
  choose Ccomm hCcomm_pos hCcomm using fun m : ℕ =>
    (if hm : 1 ≤ m then
      let ⟨C, hC_pos, hC⟩ :=
        norm_comm_iterComm_le.{u, v} (D := D) (k := m) hCvol hb'0 hb'1 hp'0 hp'1 hm
      ⟨C, hC_pos, fun _ => hC⟩
    else ⟨1, zero_lt_one, fun h => absurd h hm⟩ :
      ∃ C > 0, 1 ≤ m → ∀ {Λ : Type u} {S : Type v} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
        [Fintype S] [DecidableEq S] (G : SimpleGraph Λ), G.Connected →
          IsVolumeGrowthGraph G D Cvol →
        ∀ {X Y : Finset Λ} (hX : X ⊆ Finset.univ) (hY : Y ⊆ Finset.univ), Disjoint X Y →
        ∀ (Φ : Fin m →
          TauCeti.QuantumSpin.Interaction ℂ Λ S) (O : LocalAlg S X) (Otilde : LocalAlg S Y),
        ‖comm (iterComm (fun l => (Φ l).localHamiltonian Finset.univ) (localEmbed hX O))
          (localEmbed hY Otilde)‖ ≤ C * ‖O‖ * ‖Otilde‖ * (X.card : ℝ) ^ m *
          stretchedExp b' p' (setDist G X Y) * ∏ l : Fin m, sltNorm G 1 p' (Φ l))
  let M_const : ℕ → ℝ := fun m => max (Cnorm m) (Ccomm m)
  have hM_pos : ∀ m, 0 < M_const m := fun m => lt_max_of_lt_left (hCnorm_pos m)
  let C_K : ℕ → ℝ := fun j =>
    1 + ∑ m ∈ Finset.Icc 1 j, (1 / (m.factorial : ℝ)) * (n : ℝ) ^ m * (M_const m * C_A ^ m)
  have hCK_pos : ∀ j, 0 < C_K j := fun j => by
    have hnn : 0 ≤ ∑ m ∈ Finset.Icc 1 j,
        (1 / (m.factorial : ℝ)) * (n : ℝ) ^ m * (M_const m * C_A ^ m) :=
      Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (mul_nonneg (hM_pos m).le (pow_nonneg hCA m))
    dsimp [C_K]; linarith
  refine ⟨C_K, hCK_pos, ?_⟩
  intro Λ S _ _ _ _ _ _ G hG hvol Φ_A hΦ_A X hXconn A j _hj
  have hX_ne : X.Nonempty := by obtain ⟨⟨x₀, hx₀⟩⟩ := hXconn.nonempty; exact ⟨x₀, hx₀⟩
  have hX_card1 : (1 : ℝ) ≤ (X.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hX_ne)
  cases j with
  | zero =>
    refine ⟨?_, fun r hr => ?_⟩
    · rw [QuantumSpin.neassResponseMap_zero, pow_zero, mul_one]
      have h1 : (1 : ℝ) ≤ C_K 0 := by dsimp [C_K]; simp
      exact (QuantumSpin.l2_opNorm_inclusion_le (Finset.subset_univ X) A).trans
        ((one_mul ‖A‖).symm.le.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg A)))
    · rw [QuantumSpin.neassResponseMap_zero, LinearMap.sub_apply, one_apply_eq_self]
      have hfact : localEmbed (Finset.subset_univ X) A =
          localEmbed (Finset.subset_univ (fattening G X r))
            (localEmbed (QuantumSpin.subset_fattening G hr.le) A) :=
        (TauCeti.QuantumSpin.inclusion_inclusion (QuantumSpin.subset_fattening G hr.le)
          (Finset.subset_univ _) A).symm
      rw [hfact, condExp_localEmbed, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hCK_pos 0).le (norm_nonneg A))
        (pow_nonneg (Nat.cast_nonneg _) _)) (QuantumSpin.stretchedExp_pos b' p' r).le
  | succ j' =>
    let k := j' + 1
    let A_gen : Fin n → LocalAlg S (Finset.univ : Finset Λ) :=
      fun μ => (Φ_A μ).localHamiltonian Finset.univ
    have hprod_CA : ∀ (m : ℕ) (μ : Fin m → Fin n),
        (∏ l : Fin m, sltNorm G 1 p' (Φ_A (μ l))) ≤ C_A ^ m := fun m μ =>
      (prod_le_prod_nonneg Finset.univ _ _
        (fun _ _ => QuantumSpin.sltInteractionNorm_nonneg G 1 p' _)
        (fun l _ => hΦ_A (μ l))).trans_eq (by simp)
    have hsum_le_CK :
        (∑ m ∈ Finset.Icc 1 k, (1 / (m.factorial : ℝ)) * (n : ℝ) ^ m * (M_const m * C_A ^ m)) ≤
          C_K k := by dsimp [C_K]; linarith
    have hM_CA_nn : ∀ m, 0 ≤ M_const m * C_A ^ m := fun m =>
      mul_nonneg (hM_pos m).le (pow_nonneg hCA m)
    have hAX_nn : 0 ≤ ‖A‖ * (X.card : ℝ) ^ k :=
      mul_nonneg (norm_nonneg A) (pow_nonneg (Nat.cast_nonneg _) _)
    refine ⟨?_, fun r hr => ?_⟩
    · rw [QuantumSpin.neassResponseMap_succ]
      simp_rw [← iterComm_eq_neassIterComm]
      have hbound := norm_response_sum_le (k := k) (LinearMap.id (R := ℂ)) A_gen
        (localEmbed (Finset.subset_univ X) A) (fun m => M_const m * C_A ^ m) hM_CA_nn
        (‖A‖ * (X.card : ℝ) ^ k) hAX_nn (fun m hm μ _ => by
          rw [LinearMap.id_apply]
          exact ((hCnorm m G hG hvol (fun l => Φ_A (μ l)) (Finset.subset_univ X) A).trans
            (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) (hprod_CA m μ)
              (Finset.prod_nonneg fun _ _ => QuantumSpin.sltInteractionNorm_nonneg G 1 p' _)
              (hM_pos m).le) (norm_nonneg A))
              (pow_le_pow_right₀ hX_card1 (Finset.mem_Icc.mp hm).2)
                (pow_nonneg (Nat.cast_nonneg _) _)
              (mul_nonneg (hM_CA_nn m) (norm_nonneg A)))).trans_eq (by ring))
      change ‖(LinearMap.id (R := ℂ)) (∑ m ∈ Finset.Icc 1 k,
          ((-Complex.I) ^ m / (m.factorial : ℂ)) • ∑ μ ∈ responseIndexSet n m k,
            iterComm (fun l => A_gen (μ l)) (localEmbed (Finset.subset_univ X) A))‖ ≤ _
      exact hbound.trans ((mul_le_mul_of_nonneg_right hsum_le_CK hAX_nn).trans_eq (by ring))
    · let Xr := fattening G X r
      let Y := Finset.univ \ Xr
      by_cases hY_empty : Y = ∅
      · have hXr_univ : Xr = Finset.univ :=
          Finset.Subset.antisymm (Finset.subset_univ _)
            (Finset.sdiff_eq_empty_iff_subset.mp hY_empty)
        have hcond_id : ∀ O : LocalAlg S (Finset.univ : Finset Λ),
            (1 - condExp (Finset.subset_univ Xr)) O = 0 := fun O => by
          have hcongr : ∀ {Z : Finset Λ} (hZ : Z = Finset.univ) (hsub : Z ⊆ Finset.univ),
              condExp hsub O = condExp (subset_refl Finset.univ) O := fun hZ _ => by
            subst hZ; rfl
          rw [LinearMap.sub_apply, one_apply_eq_self, hcongr hXr_univ (Finset.subset_univ Xr),
            condExp_apply, TauCeti.QuantumSpin.expectation_self,
            TauCeti.QuantumSpin.inclusion_self]
          simp
        rw [hcond_id, norm_zero]
        exact (mul_nonneg (mul_nonneg (hCK_pos k).le hAX_nn)
          (QuantumSpin.stretchedExp_pos b' p' r).le).trans_eq (by ring)
      · have hY_ne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY_empty
        have hdisjXY : Disjoint X Y :=
          Finset.disjoint_of_subset_left
            (QuantumSpin.subset_fattening G hr.le) disjoint_sdiff_self_right
        have hchi_le : stretchedExp b' p' (setDist G X Y) ≤ stretchedExp b' p' r :=
          QuantumSpin.stretchedExp_anti hb'0.le hp'0.le hr.le
            (QuantumSpin.le_setDist_sdiff_fattening G hX_ne hY_ne)
        have hS_nn : 0 ≤ ‖A‖ * (X.card : ℝ) ^ k * stretchedExp b' p' r :=
          mul_nonneg hAX_nn (QuantumSpin.stretchedExp_pos b' p' r).le
        rw [QuantumSpin.neassResponseMap_succ]
        simp_rw [← iterComm_eq_neassIterComm]
        have hbound := norm_response_sum_le (k := k) (1 - condExp (Finset.subset_univ Xr)) A_gen
          (localEmbed (Finset.subset_univ X) A) (fun m => M_const m * C_A ^ m) hM_CA_nn
          (‖A‖ * (X.card : ℝ) ^ k * stretchedExp b' p' r) hS_nn (fun m hm μ _ => by
            let O := iterComm (fun l => A_gen (μ l)) (localEmbed (Finset.subset_univ X) A)
            change ‖(1 - condExp (Finset.subset_univ Xr)) O‖ ≤ _
            rw [LinearMap.sub_apply, one_apply_eq_self]
            refine QuantumSpin.l2_opNorm_sub_inclusion_expectation_le (Finset.subset_univ Xr) O
              fun U => ?_
            have hMA : 0 ≤ M_const m * ‖A‖ := mul_nonneg (hM_pos m).le (norm_nonneg A)
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right (Cnorm m) _)
              (norm_nonneg A)) (QuantumSpin.l2_opNorm_unitary_le_one U) (norm_nonneg _) hMA
            have h2 := mul_le_mul h1 (pow_le_pow_right₀ hX_card1 (Finset.mem_Icc.mp hm).2)
              (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hMA zero_le_one)
            have h3 := mul_le_mul h2 hchi_le (QuantumSpin.stretchedExp_pos b' p' _).le
              (mul_nonneg (mul_nonneg hMA zero_le_one) (pow_nonneg (Nat.cast_nonneg _) _))
            have h4 := mul_le_mul h3 (hprod_CA m μ)
              (Finset.prod_nonneg fun _ _ => QuantumSpin.sltInteractionNorm_nonneg G 1 p' _)
              (mul_nonneg (mul_nonneg (mul_nonneg hMA zero_le_one)
                (pow_nonneg (Nat.cast_nonneg _) _)) (QuantumSpin.stretchedExp_pos b' p' r).le)
            exact ((hCcomm m (Finset.mem_Icc.mp hm).1 G hG hvol (Finset.subset_univ X)
              (Finset.subset_univ Y) hdisjXY (fun l => Φ_A (μ l)) A
              (U : Matrix (Y → S) (Y → S) ℂ)).trans h4).trans_eq (by ring))
        change ‖(1 - condExp (Finset.subset_univ Xr)) (∑ m ∈ Finset.Icc 1 k,
            ((-Complex.I) ^ m / (m.factorial : ℂ)) • ∑ μ ∈ responseIndexSet n m k,
              iterComm (fun l => A_gen (μ l)) (localEmbed (Finset.subset_univ X) A))‖ ≤ _
        exact hbound.trans ((mul_le_mul_of_nonneg_right hsum_le_CK hS_nn).trans_eq (by ring))

end NeassResponseMap

end Papers.arxiv_2610_25249
