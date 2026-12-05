module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2604_11212.LinearRepresentations
public import Papers.arxiv_2604_11212.SoficMeasures

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Stochastic Linear Presentations and Forward Direction of Theorem 3.1

This module formalizes stochastic linear presentations (conditions (i)–(iii) of Theorem 3.1),
the forward direction of Theorem 3.1, and the Cesàro fixed-point and word-sum
infrastructure used in the converse normalization (`StochasticNormalization.lean`) of Marie-Pierre
Béal, Vincent Jugé, Eugene Gilburg, Jean Mairesse, and Dominique Perrin, *Sofic measures*
(`arXiv:2604.11212v2`, Section 3).

## Main declarations

* `Papers.arxiv_2604_11212.IsStochasticPresentation`: conditions (i)–(iii) of Theorem 3.1
  (`M = ∑ a, φ(a)` is stochastic, `λ` is a probability distribution, `γ = (1, …, 1)^t`, and
  `λ M = λ`).
* `Papers.arxiv_2604_11212.theoremHP_forward`: every invariant sofic morphism measure on a
  subshift `Y` admits a non-negative linear representation satisfying conditions (i)–(iii).
* `Papers.arxiv_2604_11212.theoremHP_forward_of_isSoficMeasure`: specialization of
  `theoremHP_forward` to `IsSoficMeasure Y ν`.
* `Papers.arxiv_2604_11212.exists_cesaro_fixedPoint`: Cesàro averaging subsequence fixed-point
  lemma for bounded linear orbits in `Fin m → ℝ`.

## Source correspondence
* `soficMeasures.tex`, Section 3:
  - Theorem 3.1 (`\label{theoremHP}`, lines 322–348): `IsStochasticPresentation`,
    `theoremHP_forward`, `theoremHP_forward_of_isSoficMeasure`.
  - Cesàro averaging framework (`\label{theoremHP}`, lines 363–373): `exists_cesaro_fixedPoint`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set SymbolicDynamics.FullShift Topology

namespace Papers.arxiv_2604_11212

/-! ### 1. Stochastic Linear Presentations and Forward Direction of Theorem 3.1 -/

section TheoremHPForward

/-- Conditions (i)–(iii) of Theorem 3.1 for a linear representation
`(λ, φ, γ)` of dimension `n`:
(i) `M = ∑ a, φ(a)` is row-stochastic,
(ii) `λ` is a probability distribution and `γ = (1, …, 1)^t`,
(iii) `λ M = λ`. -/
def IsStochasticPresentation {A : Type*} [Fintype A] {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) : Prop :=
  IsNonnegRep rep ∧
  ProbabilityTheory.IsStochasticMatrix (∑ a : A, rep.transition a) ∧
  ProbabilityTheory.IsProbDist rep.init ∧
  (∀ j : Fin n, rep.final j = 1) ∧
  ProbabilityTheory.IsStationaryMeasure (∑ a : A, rep.transition a) rep.init

/-- Definitional characterization of `IsStochasticPresentation`. -/
theorem isStochasticPresentation_iff {A : Type*} [Fintype A] {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) :
    IsStochasticPresentation rep ↔
      IsNonnegRep rep ∧
      ProbabilityTheory.IsStochasticMatrix (∑ a : A, rep.transition a) ∧
      ProbabilityTheory.IsProbDist rep.init ∧
      (∀ j : Fin n, rep.final j = 1) ∧
      ProbabilityTheory.IsStationaryMeasure (∑ a : A, rep.transition a) rep.init :=
  Iff.rfl

private lemma markovWordFun_ofFn_snoc {B' : Type*} {v' : B' → ℝ} {M' : Matrix B' B' ℝ}
    {m : ℕ} (hm : 0 < m) (u : Fin m → B') (b : B') :
    markovWordFun v' M' (List.ofFn u ++ [b]) =
      markovWordFun v' M' (List.ofFn u) * M' (u ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) b := by
  have hne : List.ofFn u ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  cases hL : List.ofFn u with
  | nil => exact absurd hL hne
  | cons c cs =>
    rw [markovWordFun_append_singleton]
    dsimp only
    congr 2
    have hgetLast : ∀ (l : List B') (d : B') (hl : 0 < l.length),
        l.getLastD d = l[l.length - 1]'(by omega) := by
      intro l d hl
      induction l generalizing d with
      | nil => simp at hl
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => exact ih x (by simp)
    rw [hgetLast (c :: cs) c (by simp)]
    simp only [← hL, List.length_ofFn, List.getElem_ofFn]

/-- Helper computing `rep.evalVec` for the linear representation associated with a `1`-block
Markov presentation `(v', M', f)`. -/
private lemma oneBlockRep_evalVec_eq {A B' : Type*} [Fintype B'] [DecidableEq B'] [DecidableEq A]
    (v' : B' → ℝ) (M' : Matrix B' B' ℝ) (f : B' → A) (hp : IsMarkovPairUnrestricted v' M')
    {w : List A} (hw : 0 < w.length) :
    let n := Fintype.card B'
    let e : Fin n ≃ B' := (Fintype.equivFin B').symm
    let rep : TauCeti.LinearRepresentation A (Fin n) ℝ :=
      { init := fun i ↦ v' (e i)
        transition := fun a ↦ Matrix.of fun i j ↦ if f (e j) = a then M' (e i) (e j) else 0
        final := fun _ ↦ 1 }
    ∀ j : Fin n,
      rep.evalVec w j =
        ∑ u ∈ Finset.univ.filter (fun u : Fin w.length → B' ↦
          (∀ (i : ℕ) (hi : i < w.length), f (u ⟨i, hi⟩) = w[i]) ∧
          u ⟨w.length - 1, Nat.sub_lt hw Nat.one_pos⟩ = e j),
          markovWordFun v' M' (List.ofFn u) := by
  classical
  intro n e rep
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w a ih =>
    intro j
    rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
    have hphi_apply : ∀ i j : Fin n,
        rep.transition a i j = if f (e j) = a then M' (e i) (e j) else 0 := fun _ _ ↦ rfl
    simp only [Matrix.vecMul, dotProduct, hphi_apply, mul_ite, mul_zero]
    let P_wa : Finset (Fin (w ++ [a]).length → B') :=
      Finset.univ.filter fun u ↦
        (∀ (i : ℕ) (hi : i < (w ++ [a]).length), f (u ⟨i, hi⟩) = (w ++ [a])[i]) ∧
        u ⟨(w ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ = e j
    by_cases hfj : f (e j) = a
    · simp only [hfj, ↓reduceIte]
      by_cases hwnil : w = []
      · subst hwnil
        have hlam : ∀ i : Fin n, rep.evalVec [] i = v' (e i) := fun i ↦ by
          rw [TauCeti.LinearRepresentation.evalVec_nil]
        simp_rw [hlam]
        rw [e.sum_comp (fun b ↦ v' b * M' b (e j))]
        have hstat : ∑ b : B', v' b * M' b (e j) = v' (e j) := by
          simpa [Matrix.vecMul, dotProduct] using congrFun hp.stationary (e j)
        rw [hstat]
        have hP_wa : P_wa = {fun _ ↦ e j} := by
          ext u
          simp only [P_wa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hlast⟩
            ext ⟨idx, hidx⟩
            have hi0 : idx = 0 := by simp at hidx; omega
            subst hi0
            exact hlast
          · rintro rfl
            refine ⟨fun i hi ↦ ?_, rfl⟩
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simpa using hfj
        have heq_p :
            (∑ u ∈ Finset.univ.filter (fun u : Fin ([] ++ [a]).length → B' ↦
              (∀ (i : ℕ) (hi : i < ([] ++ [a]).length), f (u ⟨i, hi⟩) = ([] ++ [a])[i]) ∧
              u ⟨([] ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ = e j),
              markovWordFun v' M' (List.ofFn u)) =
            ∑ u ∈ P_wa, markovWordFun v' M' (List.ofFn u) := by
          congr 1
        rw [heq_p, hP_wa, Finset.sum_singleton]
        simp [List.ofFn_succ, List.ofFn_zero]
      · have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hwnil
        rw [Finset.sum_congr rfl fun k _ ↦ by rw [ih hw_pos k]]
        let P_w (k : Fin n) : Finset (Fin w.length → B') :=
          Finset.univ.filter fun u ↦
            (∀ (i : ℕ) (hi : i < w.length), f (u ⟨i, hi⟩) = w[i]) ∧
            u ⟨w.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩ = e k
        have hswap :
            ∑ k : Fin n, (∑ u ∈ P_w k, markovWordFun v' M' (List.ofFn u)) * M' (e k) (e j) =
              ∑ k : Fin n, ∑ u ∈ P_w k, markovWordFun v' M' (List.ofFn u ++ [e j]) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hlast_u : u ⟨w.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩ = e k := by
            dsimp only [P_w] at hu
            exact (Finset.mem_filter.mp hu).2.2
          rw [markovWordFun_ofFn_snoc hw_pos u (e j), hlast_u]
        rw [hswap]
        symm
        have heq_p :
            (∑ u ∈ Finset.univ.filter (fun u : Fin (w ++ [a]).length → B' ↦
              (∀ (i : ℕ) (hi : i < (w ++ [a]).length), f (u ⟨i, hi⟩) = (w ++ [a])[i]) ∧
              u ⟨(w ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ = e j),
              markovWordFun v' M' (List.ofFn u)) =
            ∑ u ∈ P_wa, markovWordFun v' M' (List.ofFn u) := by
          congr 1
        have hsig : (∑ k : Fin n, ∑ u ∈ P_w k, markovWordFun v' M' (List.ofFn u ++ [e j])) =
            ∑ p ∈ Finset.univ.sigma P_w, markovWordFun v' M' (List.ofFn p.2 ++ [e j]) :=
          Finset.sum_sigma' (s := Finset.univ) (t := P_w)
            (f := fun _ u ↦ markovWordFun v' M' (List.ofFn u ++ [e j]))
        rw [heq_p, hsig]
        refine Finset.sum_bij
          (fun (u' : Fin (w ++ [a]).length → B') _ ↦
            ⟨e.symm (u' ⟨w.length - 1, by simp⟩),
              fun idx : Fin w.length ↦ u' ⟨idx.1, by simp⟩⟩)
          ?_ ?_ ?_ ?_
        · intro u' hu'
          simp only [P_wa, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
          simp only [Finset.mem_sigma, Finset.mem_univ, P_w, Finset.mem_filter, true_and]
          refine ⟨fun i hi ↦ ?_, by simp⟩
          have h1 := hu'.1 i (by simp; omega)
          rwa [List.getElem_append_left hi] at h1
        · intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' := (Finset.mem_filter.mp hu₁).2.2
          have hu₂' := (Finset.mem_filter.mp hu₂).2.2
          have h2 : (fun idx : Fin w.length ↦ u₁ ⟨idx.1, by simp⟩) =
              fun idx : Fin w.length ↦ u₂ ⟨idx.1, by simp⟩ := by
            have := Sigma.ext_iff.mp heq
            exact eq_of_heq this.2
          ext ⟨idx, hidx⟩
          by_cases hlt : idx < w.length
          · exact congrFun h2 ⟨idx, hlt⟩
          · have hlast_idx : idx = (w ++ [a]).length - 1 := by simp at hidx ⊢; omega
            subst hlast_idx
            exact hu₁'.trans hu₂'.symm
        · rintro ⟨k, u⟩ hku
          simp only [Finset.mem_sigma, Finset.mem_univ, P_w, Finset.mem_filter, true_and] at hku
          let u' : Fin (w ++ [a]).length → B' :=
            fun idx ↦ if h : idx.1 < w.length then u ⟨idx.1, h⟩ else e j
          refine ⟨u', ?_, ?_⟩
          · simp only [P_wa, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i hi ↦ ?_, ?_⟩
            · by_cases hlt : i < w.length
              · simp only [u', hlt, ↓reduceDIte]
                rw [List.getElem_append_left hlt]
                exact hku.1 i hlt
              · obtain rfl : i = w.length := by simp at hi; omega
                simp only [u', hlt, ↓reduceDIte]
                rw [List.getElem_append_right (le_refl _)]
                simp [hfj]
            · have hnot : ¬ ((w ++ [a]).length - 1 < w.length) := by simp
              simp only [u', hnot, ↓reduceDIte]
          · have hk_eq : e.symm (u' ⟨w.length - 1, by simp⟩) = k := by
              have hlt : w.length - 1 < w.length := Nat.sub_lt hw_pos Nat.one_pos
              simp only [u', hlt, ↓reduceDIte, hku.2, Equiv.symm_apply_apply]
            refine Sigma.ext hk_eq (heq_of_eq (funext fun idx ↦ ?_))
            simp only [u', idx.2, ↓reduceDIte]
        · intro u' hu'
          have hu'_last : u' ⟨(w ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ = e j :=
            (Finset.mem_filter.mp hu').2.2
          congr 1
          refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
          by_cases hlt : idx < w.length
          · rw [List.getElem_ofFn,
              List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt),
              List.getElem_ofFn]
          · obtain rfl : idx = w.length := by simp at h₁; omega
            rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
            simpa [List.length_append, List.length_singleton] using hu'_last
    · simp only [hfj, ↓reduceIte, Finset.sum_const_zero]
      symm
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      exfalso
      apply hfj
      obtain ⟨hu1, hu2⟩ := (Finset.mem_filter.mp hu).2
      have hlast := hu1 ((w ++ [a]).length - 1) (Nat.sub_lt (by simp) Nat.one_pos)
      rw [hu2] at hlast
      have hget : (w ++ [a])[(w ++ [a]).length - 1]'(Nat.sub_lt (by simp) Nat.one_pos) = a := by
        simp
      exact hlast.trans hget

/-- **Forward direction of Theorem 3.1**: every invariant sofic morphism
measure `ν` on a subshift `Y` admits a non-negative linear representation `(λ, φ, γ)` satisfying
conditions (i)–(iii). -/
theorem theoremHP_forward {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A] {Y : Subshift A ℤ} {ν : Measure Y}
    (hν : IsSoficMorphismMeasure Y ν) :
    ∃ (n : ℕ) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ),
      0 < n ∧ IsStochasticPresentation rep ∧ ∀ w : List A, rep.eval w = wordMeasure ν w := by
  classical
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  obtain ⟨B', tB', dB', mB', bB', ftB', v', M', f, μ', ϕ', hp', hμ'_inv, hμ'_word,
    hϕ'_mor, hϕ'_oneBlock, rfl⟩ := exists_oneBlock_sofic_presentation hν
  have : SecondCountableTopology B' := Finite.toSecondCountableTopology
  let n := Fintype.card B'
  let e : Fin n ≃ B' := (Fintype.equivFin B').symm
  let rep : TauCeti.LinearRepresentation A (Fin n) ℝ :=
    { init := fun i ↦ v' (e i)
      transition := fun a ↦ Matrix.of fun i j ↦ if f (e j) = a then M' (e i) (e j) else 0
      final := fun _ ↦ 1 }
  have hsum_phi : (∑ a : A, rep.transition a) = Matrix.of fun i j ↦ M' (e i) (e j) := by
    ext i j
    rw [Matrix.sum_apply]
    simp [rep]
  have hnonneg : IsNonnegRep rep := by
    refine ⟨fun i ↦ hp'.probDist.nonneg (e i), fun a i j ↦ ?_, fun _ ↦ zero_le_one⟩
    dsimp only [rep, Matrix.of_apply]
    split_ifs
    · exact hp'.stochasticMat.nonneg _ _
    · exact le_refl 0
  have hM_stoch : ProbabilityTheory.IsStochasticMatrix (∑ a : A, rep.transition a) := by
    rw [hsum_phi]
    refine ⟨fun i j ↦ hp'.stochasticMat.nonneg (e i) (e j), fun i ↦ ?_⟩
    simpa [Matrix.of_apply, e.sum_comp] using hp'.stochasticMat.row_sum (e i)
  have hlam_stoch : ProbabilityTheory.IsProbDist rep.init := by
    refine ⟨fun i ↦ hp'.probDist.nonneg (e i), ?_⟩
    simpa [rep, e.sum_comp] using hp'.probDist.sum_eq_one
  have hlam_stat : ProbabilityTheory.IsStationaryMeasure (∑ a : A, rep.transition a) rep.init := by
    rw [hsum_phi]
    ext j
    have hst := congrFun hp'.stationary (e j)
    simpa [Matrix.vecMul, dotProduct, rep, Matrix.of_apply,
      e.sum_comp (fun b : B' ↦ v' b * M' b (e j))] using hst
  have hcard_pos : 0 < n := by
    by_contra h0
    have hemp : IsEmpty B' := Fintype.card_eq_zero_iff.mp (by omega)
    have hsum0 : ∑ b : B', v' b = 0 := Finset.sum_eq_zero fun b _ ↦ hemp.elim b
    linarith [hp'.probDist.sum_eq_one]
  refine ⟨n, rep, hcard_pos, ⟨hnonneg, hM_stoch, hlam_stoch, fun _ ↦ rfl, hlam_stat⟩, fun w ↦ ?_⟩
  rw [rep.eval_def, wordMeasure_map_oneBlock hμ'_inv f hϕ'_mor.1 hϕ'_oneBlock w]
  simp only [dotProduct, rep, mul_one]
  cases w with
  | nil =>
    rw [TauCeti.LinearRepresentation.evalVec_nil]
    have hL : (∑ i : Fin n, v' (e i)) = 1 := by
      simpa [e.sum_comp] using hp'.probDist.sum_eq_one
    have hI : IsEmpty (Fin ([] : List A).length) := ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩
    have : Unique (Fin ([] : List A).length → B') := Pi.uniqueOfIsEmpty _
    have hR : (∑ u : Fin ([] : List A).length → B',
        if List.ofFn (fun i ↦ f (u i)) = [] then wordMeasure μ' (List.ofFn u) else 0) = 1 := by
      rw [Fintype.sum_unique]
      simp [List.ofFn_zero, hμ'_word []]
    exact hL.trans hR.symm
  | cons a w' =>
    have hw : 0 < (a :: w').length := by simp
    rw [Finset.sum_congr rfl fun j _ ↦ oneBlockRep_evalVec_eq v' M' f hp' hw j]
    let P_all : Finset (Fin (a :: w').length → B') :=
      Finset.univ.filter fun u ↦ List.ofFn (fun i ↦ f (u i)) = a :: w'
    have hsum_all :
        (∑ u : Fin (a :: w').length → B',
          if List.ofFn (fun i ↦ f (u i)) = a :: w' then wordMeasure μ' (List.ofFn u) else 0) =
        ∑ u ∈ P_all, markovWordFun v' M' (List.ofFn u) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ hμ'_word (List.ofFn u)
    rw [hsum_all, ← Finset.sum_fiberwise P_all
      (fun u : Fin (a :: w').length → B' ↦
        e.symm (u ⟨(a :: w').length - 1, Nat.sub_lt hw Nat.one_pos⟩))
      (fun u ↦ markovWordFun v' M' (List.ofFn u))]
    have hP_all_eq : P_all = Finset.univ.filter (fun u : Fin (a :: w').length → B' ↦
        ∀ (i : ℕ) (hi : i < (a :: w').length), f (u ⟨i, hi⟩) = (a :: w')[i]) := by
      ext u
      simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i hi
        have hget := congrArg (fun l : List A ↦ l[i]?) h
        simp only [List.getElem?_ofFn, hi, ↓reduceDIte, List.getElem?_eq_getElem] at hget
        exact Option.some.inj hget
      · intro h
        refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
        simp only [List.getElem_ofFn]
        exact h i hi₂
    rw [hP_all_eq]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr (by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_eq]
      rfl) fun _ _ ↦ rfl

/-- Corollary of `theoremHP_forward` for `IsSoficMeasure Y ν`. -/
theorem theoremHP_forward_of_isSoficMeasure {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A] {Y : Subshift A ℤ} {ν : Measure Y}
    (hν : IsSoficMeasure Y ν) :
    ∃ (n : ℕ) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ),
      0 < n ∧ IsStochasticPresentation rep ∧ ∀ w : List A, rep.eval w = wordMeasure ν w :=
  theoremHP_forward hν.toUnrestricted.toMorphism

end TheoremHPForward

/-! ### 2. Cesàro Averaging and Word-Sum Infrastructure -/

section CesaroInfrastructure

lemma continuous_sum_fin {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

/-- Linear Cesàro limit fixed-point lemma: if `vec : ℕ → (Fin m → ℝ)` satisfies
`0 ≤ vec t i ≤ C` for all `t, i` and `vec (t + 1) = step (vec t)` for a linear endomorphism
`step : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)`, then there exist `x : Fin m → ℝ` and a strictly monotone
subsequence `φ : ℕ → ℕ` such that `step x = x` and the Cesàro averages
`K ↦ (1 / (K + 1 : ℝ)) • ∑ t ∈ Finset.range (K + 1), vec t` converge to `x` along `φ`. -/
lemma exists_cesaro_fixedPoint {m : ℕ} (step : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (vec : ℕ → (Fin m → ℝ)) (C : ℝ) (_hC : 0 ≤ C)
    (hbound : ∀ (t : ℕ) (i : Fin m), 0 ≤ vec t i ∧ vec t i ≤ C)
    (hrec : ∀ t : ℕ, vec (t + 1) = step (vec t)) :
    ∃ (x : Fin m → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i : Fin m, 0 ≤ x i ∧ x i ≤ C) ∧
      step x = x ∧
      Tendsto (fun r : ℕ ↦
        (1 / ((φ r : ℝ) + 1)) • ∑ t ∈ Finset.range (φ r + 1), vec t) atTop (nhds x) := by
  let avg : ℕ → (Fin m → ℝ) := fun K ↦
    (1 / ((K : ℝ) + 1)) • ∑ t ∈ Finset.range (K + 1), vec t
  let box : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) C
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have havg_mem : ∀ K : ℕ, avg K ∈ box := by
    intro K i _
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    simp only [avg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Set.mem_Icc]
    refine ⟨mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ (hbound t i).1), ?_⟩
    have hsum_le : ∑ t ∈ Finset.range (K + 1), vec t i ≤ ((K : ℝ) + 1) * C := by
      calc ∑ t ∈ Finset.range (K + 1), vec t i
        _ ≤ ∑ _t ∈ Finset.range (K + 1), C :=
          Finset.sum_le_sum fun t _ ↦ (hbound t i).2
        _ = ((K + 1 : ℕ) : ℝ) * C := by simp
        _ = ((K : ℝ) + 1) * C := by push_cast; ring
    calc 1 / ((K : ℝ) + 1) * ∑ t ∈ Finset.range (K + 1), vec t i
      _ ≤ 1 / ((K : ℝ) + 1) * (((K : ℝ) + 1) * C) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C := by field_simp
  obtain ⟨x, hx_box, φ, hφ_mono, hφ_tend⟩ := hbox_comp.tendsto_subseq havg_mem
  have hdiff_zero : ∀ i : Fin m,
      Tendsto (fun K : ℕ ↦ step (avg K) i - avg K i) atTop (nhds 0) := by
    intro i
    have htel : ∀ K : ℕ,
        step (avg K) i - avg K i = (1 / ((K : ℝ) + 1)) * (vec (K + 1) i - vec 0 i) := by
      intro K
      have hstep_avg :
          step (avg K) = (1 / ((K : ℝ) + 1)) • ∑ t ∈ Finset.range (K + 1), vec (t + 1) := by
        dsimp only [avg]
        rw [map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        exact (hrec t).symm
      rw [hstep_avg]
      simp only [avg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sub]
      congr 1
      have hsum_tel :
          ∑ t ∈ Finset.range (K + 1), vec (t + 1) i - ∑ t ∈ Finset.range (K + 1), vec t i =
            vec (K + 1) i - vec 0 i := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        ring
      exact hsum_tel
    simp_rw [htel]
    have h0 : Tendsto (fun K : ℕ ↦ C / ((K : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hneg0 : Tendsto (fun K : ℕ ↦ -(C / ((K : ℝ) + 1))) atTop (nhds 0) := by
      simpa using h0.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg0 h0 (fun K ↦ ?_) (fun K ↦ ?_)
    · have hKpos : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
      have h1 : -C ≤ vec (K + 1) i - vec 0 i := by
        linarith [(hbound (K + 1) i).1, (hbound 0 i).2]
      calc -(C / ((K : ℝ) + 1)) = (1 / ((K : ℝ) + 1)) * (-C) := by ring
        _ ≤ (1 / ((K : ℝ) + 1)) * (vec (K + 1) i - vec 0 i) :=
          mul_le_mul_of_nonneg_left h1 hKpos
    · have hKpos : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
      have h2 : vec (K + 1) i - vec 0 i ≤ C := by
        linarith [(hbound (K + 1) i).2, (hbound 0 i).1]
      calc (1 / ((K : ℝ) + 1)) * (vec (K + 1) i - vec 0 i)
        _ ≤ (1 / ((K : ℝ) + 1)) * C := mul_le_mul_of_nonneg_left h2 hKpos
        _ = C / ((K : ℝ) + 1) := by ring
  have hstep_cont : Continuous step := LinearMap.continuous_of_finiteDimensional step
  have hstep_tend : Tendsto (fun r : ℕ ↦ step (avg (φ r))) atTop (nhds (step x)) :=
    (hstep_cont.tendsto x).comp hφ_tend
  have hfix : step x = x := by
    ext i
    have h1 := (tendsto_pi_nhds.mp hstep_tend) i
    have h2 := (tendsto_pi_nhds.mp hφ_tend) i
    have h3 := (hdiff_zero i).comp hφ_mono.tendsto_atTop
    have h4 := h1.sub h2
    exact sub_eq_zero.mp (tendsto_nhds_unique h4 h3)
  exact ⟨x, φ, hφ_mono, fun i ↦ hx_box i trivial, hfix, hφ_tend⟩

lemma vecMul_nonneg {m : ℕ} {v : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hv : ∀ i, 0 ≤ v i) (hM : ∀ i j, 0 ≤ M i j) (j : Fin m) : 0 ≤ Matrix.vecMul v M j := by
  dsimp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (hM i j)

lemma mulVec_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ j, 0 ≤ v j) (i : Fin m) : 0 ≤ Matrix.mulVec M v i := by
  dsimp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hv j)

lemma matrixPow_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : Fin m) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih i r) (hM r j)

lemma sum_matrixWord_ofFn {A : Type*} [Fintype A] {m : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin m) ℝ) (k : ℕ) :
    ∑ w : Fin k → A, rep.matrixWord (List.ofFn w) = (∑ a : A, rep.transition a) ^ k := by
  induction k with
  | zero =>
    have : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    simp [List.ofFn_zero]
  | succ k ih =>
    rw [pow_succ', ← ih]
    refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) ↦ A)
      (fun p ↦ rep.matrixWord (List.ofFn (Fin.cons p.1 p.2)))
      (fun w ↦ rep.matrixWord (List.ofFn w))
      (fun _ ↦ rfl)).symm.trans ?_
    rw [Fintype.sum_prod_type]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      TauCeti.LinearRepresentation.matrixWord_cons, ← Finset.mul_sum, ← Finset.sum_mul]

lemma sum_wordMeasure_ofFn {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A]
    {Y : Subshift A ℤ} {ν : Measure Y}
    (hν : IsShiftInvariantMeasure Y ν) (k : ℕ) :
    ∑ w : Fin k → A, wordMeasure ν (List.ofFn w) = 1 := by
  induction k with
  | zero =>
    have : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    simp only [List.ofFn_zero]
    exact wordMeasure_nil hν
  | succ k ih =>
    refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) ↦ A)
      (fun p ↦ wordMeasure ν (List.ofFn (Fin.cons p.1 p.2)))
      (fun w ↦ wordMeasure ν (List.ofFn w))
      (fun _ ↦ rfl)).symm.trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_congr rfl fun w' _ ↦ (wordMeasure_eq_sum_prepend hν (List.ofFn w')).symm]
    exact ih

lemma sum_wordMeasure_append_ofFn {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A]
    {Y : Subshift A ℤ} {ν : Measure Y}
    (hν : IsShiftInvariantMeasure Y ν) (u : List A) (k : ℕ) :
    ∑ w : Fin k → A, wordMeasure ν (u ++ List.ofFn w) = wordMeasure ν u := by
  induction k generalizing u with
  | zero =>
    have : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    simp [List.ofFn_zero]
  | succ k ih =>
    refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) ↦ A)
      (fun p ↦ wordMeasure ν (u ++ List.ofFn (Fin.cons p.1 p.2)))
      (fun w ↦ wordMeasure ν (u ++ List.ofFn w))
      (fun _ ↦ rfl)).symm.trans ?_
    rw [Fintype.sum_prod_type]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have hswap : ∀ a : A, ∑ x : Fin k → A, wordMeasure ν (u ++ a :: List.ofFn x) =
        wordMeasure ν (u ++ [a]) := fun a ↦ by
      simpa [List.append_assoc] using ih (u ++ [a])
    rw [Finset.sum_congr rfl fun a _ ↦ hswap a]
    exact (wordMeasure_eq_sum_append hν u).symm

lemma sum_wordMeasure_ofFn_append {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A]
    {Y : Subshift A ℤ} {ν : Measure Y}
    (hν : IsShiftInvariantMeasure Y ν) (k : ℕ) (u : List A) :
    ∑ w : Fin k → A, wordMeasure ν (List.ofFn w ++ u) = wordMeasure ν u := by
  induction k generalizing u with
  | zero =>
    have : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    simp [List.ofFn_zero]
  | succ k ih =>
    refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) ↦ A)
      (fun p ↦ wordMeasure ν (List.ofFn (Fin.cons p.1 p.2) ++ u))
      (fun w ↦ wordMeasure ν (List.ofFn w ++ u))
      (fun _ ↦ rfl)).symm.trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.cons_append]
    rw [Finset.sum_congr rfl fun w' _ ↦
      (wordMeasure_eq_sum_prepend hν (List.ofFn w' ++ u)).symm]
    exact ih u

lemma exists_pos_of_sum_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hpos : 0 < ∑ i ∈ s, f i) :
    ∃ i ∈ s, 0 < f i := by
  by_contra hall
  push Not at hall
  have hle : ∑ i ∈ s, f i ≤ 0 := Finset.sum_nonpos hall
  linarith

end CesaroInfrastructure

end Papers.arxiv_2604_11212
