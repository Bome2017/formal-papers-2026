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

public import Papers.arxiv_2604_11212.StochasticNormalization

/-!
# Theorem 3.1: Linear Representation Characterization of Sofic Measures

This module completes the proof of Theorem 3.1 in Section 3 of Marie-Pierre
Béal, Vincent Jugé, Eugene Gilburg, Jean Mairesse, and Dominique Perrin, *Sofic measures*
(`arXiv:2604.11212v2`).

## Main declarations

* `Papers.arxiv_2604_11212.normalizedMarkovVec`,
  `Papers.arxiv_2604_11212.normalizedMarkovMat`: the Markov pair `(v, N)` on `Fin n × A`
  associated to a stochastic linear presentation `rep`, defined by
  `v (j, b) = (rep.evalVec [b]) j` and `N (i, a) (j, b) = rep.transition b i j`.
* `Papers.arxiv_2604_11212.isMarkovPairUnrestricted_normalizedMarkov`: proof that `(v, N)` is
  an unrestricted Markov pair whenever `IsStochasticPresentation rep`.
* `Papers.arxiv_2604_11212.theoremHP_converse_morphism` and
  `Papers.arxiv_2604_11212.theoremHP_morphism`: converse and full equivalence for
  `IsSoficMorphismMeasure Y ν` on any subshift `Y`.
* `Papers.arxiv_2604_11212.theoremHP_converse_sofic` and
  `Papers.arxiv_2604_11212.theoremHP_sofic`: converse and full equivalence for
  `IsSoficMeasureUnrestricted Y ν` when `Y` is a sofic subshift (`Y.IsSofic`), constructed via the
  disjoint-union SFT combining `markovSubshift N` with an SFT cover `X₀` of `Y`.

## Source correspondence

* `soficMeasures.tex`, Section 3:
  - Theorem 3.1 (`\label{theoremHP}`, lines 322–388): `normalizedMarkovVec`,
    `normalizedMarkovMat`, `isMarkovPairUnrestricted_normalizedMarkov`,
    `theoremHP_converse_morphism`, `theoremHP_morphism`, `theoremHP_converse_sofic`,
    `theoremHP_sofic`.
-/

public section

noncomputable section

open Filter MeasureTheory Set SymbolicDynamics.FullShift Topology

namespace Papers.arxiv_2604_11212

section NormalizedMarkovConstruction

/-- Stationary initial distribution `v_{(j, b)} = (λ φ(b))_j` on `Fin n × A` associated with a
linear representation `rep` of dimension `n`. -/
@[expose] def normalizedMarkovVec {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (p : Fin n × A) : ℝ :=
  (rep.evalVec [p.2]) p.1

/-- Definitional expansion of `normalizedMarkovVec`. -/
theorem normalizedMarkovVec_def {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) :
    normalizedMarkovVec rep = fun p ↦ (rep.evalVec [p.2]) p.1 :=
  rfl

/-- Pointwise evaluation of `normalizedMarkovVec`. -/
@[simp, grind =]
theorem normalizedMarkovVec_apply {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (p : Fin n × A) :
    normalizedMarkovVec rep p = (rep.evalVec [p.2]) p.1 :=
  rfl

/-- Stochastic transition matrix `N_{(i, a), (j, b)} = φ(b)_{i, j}` on `Fin n × A` associated with
a linear representation `rep` of dimension `n`. -/
@[expose] def normalizedMarkovMat {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) :
    Matrix (Fin n × A) (Fin n × A) ℝ :=
  Matrix.of fun p q ↦ rep.transition q.2 p.1 q.1

/-- Definitional expansion of `normalizedMarkovMat`. -/
theorem normalizedMarkovMat_def {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) :
    normalizedMarkovMat rep = Matrix.of fun p q ↦ rep.transition q.2 p.1 q.1 :=
  rfl

/-- Entrywise evaluation of `normalizedMarkovMat`. -/
@[simp, grind =]
theorem normalizedMarkovMat_apply {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (p q : Fin n × A) :
    normalizedMarkovMat rep p q = rep.transition q.2 p.1 q.1 :=
  rfl

/-- Summing `normalizedMarkovVec rep (i, a)` over `a : A` recovers `rep.init i` when `rep.init` is
stationary for `∑ a, rep.transition a`. -/
theorem sum_normalizedMarkovVec_snd {A : Type*} [Fintype A] {n : ℕ}
    {rep : TauCeti.LinearRepresentation A (Fin n) ℝ}
    (hstat : ProbabilityTheory.IsStationaryMeasure (∑ a : A, rep.transition a) rep.init)
    (i : Fin n) :
    ∑ a : A, normalizedMarkovVec rep (i, a) = rep.init i := by
  simp only [normalizedMarkovVec_apply, TauCeti.LinearRepresentation.evalVec_singleton,
    TauCeti.LinearRepresentation.stepVec_def, Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  have h1 : ∑ j : Fin n, ∑ a : A, rep.init j * rep.transition a j i =
      ∑ j : Fin n, rep.init j * (∑ a : A, rep.transition a) j i := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sum_apply, Finset.mul_sum]
  rw [h1]
  simpa [Matrix.vecMul, dotProduct] using congrFun hstat i

/-- When `rep` is a stochastic presentation, `(normalizedMarkovVec rep, normalizedMarkovMat rep)`
is an unrestricted Markov pair on `Fin n × A`. -/
theorem isMarkovPairUnrestricted_normalizedMarkov {A : Type*} [Fintype A] {n : ℕ}
    {rep : TauCeti.LinearRepresentation A (Fin n) ℝ} (hrep : IsStochasticPresentation rep) :
    IsMarkovPairUnrestricted (normalizedMarkovVec rep) (normalizedMarkovMat rep) := by
  rcases hrep with ⟨hnonneg, hM_stoch, hinit_prob, _, hstat⟩
  refine ⟨⟨fun ⟨i, a⟩ ↦ ?_, ?_⟩, ⟨fun p q ↦ hnonneg.2.1 q.2 p.1 q.1, fun ⟨i, a⟩ ↦ ?_⟩, ?_⟩
  · simp only [normalizedMarkovVec_apply, TauCeti.LinearRepresentation.evalVec_singleton,
      TauCeti.LinearRepresentation.stepVec_def, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hnonneg.1 r) (hnonneg.2.1 a r i)
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun i _ ↦ sum_normalizedMarkovVec_snd hstat i]
    exact hinit_prob.sum_eq_one
  · rw [Fintype.sum_prod_type]
    simp only [normalizedMarkovMat_apply]
    have hswap : (∑ j : Fin n, ∑ b : A, rep.transition b i j) =
        ∑ j : Fin n, (∑ b : A, rep.transition b) i j :=
      Finset.sum_congr rfl fun j _ ↦ (Matrix.sum_apply i j Finset.univ rep.transition).symm
    rw [hswap]
    exact hM_stoch.row_sum i
  · ext ⟨j, b⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, normalizedMarkovMat_apply]
    have hfac : ∀ i : Fin n,
        (∑ a : A, normalizedMarkovVec rep (i, a) * rep.transition b i j) =
          (∑ a : A, normalizedMarkovVec rep (i, a)) * rep.transition b i j :=
      fun i ↦ (Finset.sum_mul Finset.univ (fun a ↦ normalizedMarkovVec rep (i, a))
        (rep.transition b i j)).symm
    rw [Finset.sum_congr rfl fun i _ ↦ hfac i]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [sum_normalizedMarkovVec_snd hstat i]]
    simp [normalizedMarkovVec_apply, TauCeti.LinearRepresentation.stepVec_def, Matrix.vecMul,
      dotProduct]

private lemma markovWordFun_normalized_ofFn_snoc {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) {m : ℕ} (hm : 0 < m)
    (u : Fin m → Fin n × A) (q : Fin n × A) :
    markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep) (List.ofFn u ++ [q]) =
      markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep) (List.ofFn u) *
        rep.transition q.2 (u ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1 q.1 := by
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
    have hgetLast : ∀ (l : List (Fin n × A)) (d : Fin n × A) (hl : 0 < l.length),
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

private lemma evalVec_eq_sum_normalizedMarkov {A : Type*} [DecidableEq A] [Fintype A] {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) {w : List A} (hw : 0 < w.length)
    (j : Fin n) :
    rep.evalVec w j =
      ∑ u ∈ Finset.univ.filter (fun u : Fin w.length → Fin n × A ↦
        (∀ (i : ℕ) (hi : i < w.length), (u ⟨i, hi⟩).2 = w[i]) ∧
        (u ⟨w.length - 1, Nat.sub_lt hw Nat.one_pos⟩).1 = j),
        markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep) (List.ofFn u) := by
  classical
  induction w using List.reverseRecOn generalizing j with
  | nil => simp at hw
  | append_singleton w a ih =>
    let P_wa : Finset (Fin (w ++ [a]).length → Fin n × A) :=
      Finset.univ.filter fun u ↦
        (∀ (i : ℕ) (hi : i < (w ++ [a]).length), (u ⟨i, hi⟩).2 = (w ++ [a])[i]) ∧
        (u ⟨(w ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩).1 = j
    by_cases hwnil : w = []
    · subst hwnil
      have hP_wa : P_wa = {fun _ ↦ (j, a)} := by
        ext u
        simp only [P_wa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hsnd, hfst⟩
          funext ⟨idx, hidx⟩
          have hi0 : idx = 0 := by simp at hidx; omega
          subst hi0
          have hidx_eq : (⟨([] ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ :
              Fin ([] ++ [a]).length) = ⟨0, hidx⟩ := Fin.ext (by simp)
          rw [hidx_eq] at hfst
          exact Prod.ext hfst (by simpa using hsnd 0 hidx)
        · rintro rfl
          refine ⟨fun i hi ↦ ?_, rfl⟩
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          rfl
      change rep.evalVec ([] ++ [a]) j =
        ∑ u ∈ P_wa,
          markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep) (List.ofFn u)
      rw [hP_wa, Finset.sum_singleton]
      simp [List.ofFn_succ, List.ofFn_zero, normalizedMarkovVec_apply]
    · rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
      simp only [Matrix.vecMul, dotProduct]
      have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hwnil
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [ih hw_pos k]]
      let P_w (k : Fin n) : Finset (Fin w.length → Fin n × A) :=
        Finset.univ.filter fun u ↦
          (∀ (i : ℕ) (hi : i < w.length), (u ⟨i, hi⟩).2 = w[i]) ∧
          (u ⟨w.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩).1 = k
      have hswap :
          ∑ k : Fin n,
              (∑ u ∈ P_w k, markovWordFun (normalizedMarkovVec rep)
                (normalizedMarkovMat rep) (List.ofFn u)) * rep.transition a k j =
            ∑ k : Fin n, ∑ u ∈ P_w k,
              markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep)
                (List.ofFn u ++ [(j, a)]) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hlast_u : (u ⟨w.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩).1 = k := by
          dsimp only [P_w] at hu
          exact (Finset.mem_filter.mp hu).2.2
        rw [markovWordFun_normalized_ofFn_snoc rep hw_pos u (j, a), hlast_u]
      rw [hswap]
      symm
      have heq_p :
          (∑ u ∈ Finset.univ.filter (fun u : Fin (w ++ [a]).length → Fin n × A ↦
            (∀ (i : ℕ) (hi : i < (w ++ [a]).length), (u ⟨i, hi⟩).2 = (w ++ [a])[i]) ∧
            (u ⟨(w ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩).1 = j),
            markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep)
              (List.ofFn u)) =
          ∑ u ∈ P_wa,
            markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep) (List.ofFn u) := by
        congr 1
      have hsig :
          (∑ k : Fin n, ∑ u ∈ P_w k,
            markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep)
              (List.ofFn u ++ [(j, a)])) =
          ∑ p ∈ Finset.univ.sigma P_w,
            markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep)
              (List.ofFn p.2 ++ [(j, a)]) :=
        Finset.sum_sigma' (s := Finset.univ) (t := P_w)
          (f := fun _ u ↦ markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep)
            (List.ofFn u ++ [(j, a)]))
      rw [heq_p, hsig]
      refine Finset.sum_bij
        (fun (u' : Fin (w ++ [a]).length → Fin n × A) _ ↦
          ⟨(u' ⟨w.length - 1, by simp⟩).1, fun idx : Fin w.length ↦ u' ⟨idx.1, by simp⟩⟩)
        ?_ ?_ ?_ ?_
      · intro u' hu'
        simp only [P_wa, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
        simp only [Finset.mem_sigma, Finset.mem_univ, P_w, Finset.mem_filter, true_and]
        refine ⟨fun i hi ↦ ?_, trivial⟩
        have h1 := hu'.1 i (by simp; omega)
        rwa [List.getElem_append_left hi] at h1
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁' := (Finset.mem_filter.mp hu₁).2
        have hu₂' := (Finset.mem_filter.mp hu₂).2
        have h2 : (fun idx : Fin w.length ↦ u₁ ⟨idx.1, by simp⟩) =
            fun idx : Fin w.length ↦ u₂ ⟨idx.1, by simp⟩ := by
          have := Sigma.ext_iff.mp heq
          exact eq_of_heq this.2
        funext ⟨idx, hidx⟩
        refine Prod.ext ?_ ?_
        · by_cases hlt : idx < w.length
          · exact congrArg Prod.fst (congrFun h2 ⟨idx, hlt⟩)
          · have hlast_idx : idx = (w ++ [a]).length - 1 := by simp at hidx ⊢; omega
            subst hlast_idx
            exact hu₁'.2.trans hu₂'.2.symm
        · by_cases hlt : idx < w.length
          · exact congrArg Prod.snd (congrFun h2 ⟨idx, hlt⟩)
          · have hlast_idx : idx = (w ++ [a]).length - 1 := by simp at hidx ⊢; omega
            subst hlast_idx
            exact (hu₁'.1 _ hidx).trans (hu₂'.1 _ hidx).symm
      · rintro ⟨k, u⟩ hku
        simp only [Finset.mem_sigma, Finset.mem_univ, P_w, Finset.mem_filter, true_and] at hku
        let u' : Fin (w ++ [a]).length → Fin n × A :=
          fun idx ↦ if h : idx.1 < w.length then u ⟨idx.1, h⟩ else (j, a)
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
              simp
          · have hnot : ¬ ((w ++ [a]).length - 1 < w.length) := by simp
            simp only [u', hnot, ↓reduceDIte]
        · have hk_eq : (u' ⟨w.length - 1, by simp⟩).1 = k := by
            have hlt : w.length - 1 < w.length := Nat.sub_lt hw_pos Nat.one_pos
            simp only [u', hlt, ↓reduceDIte, hku.2]
          refine Sigma.ext hk_eq (heq_of_eq (funext fun idx ↦ ?_))
          simp only [u', idx.2, ↓reduceDIte]
      · intro u' hu'
        have hu'_1 : (u' ⟨(w ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩).1 = j :=
          (Finset.mem_filter.mp hu').2.2
        have hu'_2 : (u' ⟨(w ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩).2 = a := by
          have hget := (Finset.mem_filter.mp hu').2.1 ((w ++ [a]).length - 1)
            (Nat.sub_lt (by simp) Nat.one_pos)
          simpa using hget
        have hu'_pair :
            u' ⟨(w ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ = (j, a) :=
          Prod.ext hu'_1 hu'_2
        congr 1
        refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
        by_cases hlt : idx < w.length
        · rw [List.getElem_ofFn,
            List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt),
            List.getElem_ofFn]
        · obtain rfl : idx = w.length := by simp at h₁; omega
          rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
          simpa [List.length_append, List.length_singleton] using hu'_pair

private lemma eval_eq_sum_normalizedMarkov {A : Type*} [DecidableEq A] [Fintype A] {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hfinal : ∀ j : Fin n, rep.final j = 1) (a : A) (w' : List A) :
    rep.eval (a :: w') =
      ∑ u : Fin (a :: w').length → Fin n × A,
        if List.ofFn (fun i ↦ (u i).2) = a :: w'
        then markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep) (List.ofFn u)
        else 0 := by
  classical
  have hw : 0 < (a :: w').length := by simp
  rw [TauCeti.LinearRepresentation.eval_def]
  simp only [dotProduct]
  have hfinal_sum : (∑ j : Fin n, rep.evalVec (a :: w') j * rep.final j) =
      ∑ j : Fin n, rep.evalVec (a :: w') j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hfinal j, mul_one]
  rw [hfinal_sum, Finset.sum_congr rfl fun j _ ↦ evalVec_eq_sum_normalizedMarkov rep hw j]
  let P_all : Finset (Fin (a :: w').length → Fin n × A) :=
    Finset.univ.filter fun u ↦ List.ofFn (fun i ↦ (u i).2) = a :: w'
  have hP_all_eq : P_all = Finset.univ.filter (fun u : Fin (a :: w').length → Fin n × A ↦
      ∀ (i : ℕ) (hi : i < (a :: w').length), (u ⟨i, hi⟩).2 = (a :: w')[i]) := by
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
  symm
  rw [← Finset.sum_filter]
  have hfib := Finset.sum_fiberwise P_all
    (fun u : Fin (a :: w').length → Fin n × A ↦
      (u ⟨(a :: w').length - 1, Nat.sub_lt hw Nat.one_pos⟩).1)
    (fun u ↦ markovWordFun (normalizedMarkovVec rep) (normalizedMarkovMat rep) (List.ofFn u))
  rw [← hfib, hP_all_eq]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr (by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun _ _ ↦ rfl

private lemma markovWordFun_comp_equiv {B₁ B₂ : Type*} (e : B₁ ≃ B₂) (v : B₂ → ℝ)
    (M : Matrix B₂ B₂ ℝ) (w : List B₁) :
    markovWordFun (v ∘ e) (M.submatrix e e) w = markovWordFun v M (w.map e) := by
  cases w with
  | nil => simp
  | cons a u =>
    simp only [List.map_cons, markovWordFun_cons, Function.comp_apply]
    congr 1
    induction u generalizing a with
    | nil => simp
    | cons b u ih =>
      simp only [List.map_cons, markovTransitionProd_cons, Matrix.submatrix_apply]
      rw [ih b]

private lemma isMarkovPairUnrestricted_comp_equiv {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {v : B₂ → ℝ} {M : Matrix B₂ B₂ ℝ} (hp : IsMarkovPairUnrestricted v M) (e : B₁ ≃ B₂) :
    IsMarkovPairUnrestricted (v ∘ e) (M.submatrix e e) := by
  refine ⟨hp.probDist.comp_equiv e,
    ⟨fun i j ↦ hp.stochasticMat.nonneg (e i) (e j), fun i ↦ ?_⟩, ?_⟩
  · simpa [Matrix.submatrix_apply, e.sum_comp] using hp.stochasticMat.row_sum (e i)
  · ext j
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply,
      e.sum_comp (fun x : B₂ ↦ v x * M x (e j))] using congrFun hp.stationary (e j)

private lemma markovTransitionProd_pos_of_steps {B : Type*} {M : Matrix B B ℝ} :
    ∀ (k : ℕ) (u : Fin (k + 1) → B),
      (∀ i : Fin k, 0 < M (u i.castSucc) (u i.succ)) →
      0 < markovTransitionProd M (u 0) (List.ofFn (Fin.tail u))
  | 0, u, _ => by
    have : IsEmpty (Fin 0) := inferInstance
    simp [List.ofFn_zero]
  | k + 1, u, h => by
    rw [List.ofFn_succ, markovTransitionProd_cons]
    refine mul_pos ?_ ?_
    · simpa [Fin.tail] using h 0
    · exact markovTransitionProd_pos_of_steps k (Fin.tail u) fun i ↦ by
        simpa [Fin.tail, Fin.succ] using h i.succ

private lemma oneBlock_snd_mem_of_markovSubshift {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [Fintype A]
    {Y : Subshift A ℤ} {ν : Measure Y}
    {n : ℕ} {rep : TauCeti.LinearRepresentation A (Fin n) ℝ}
    (hst : IsStochasticPresentation rep) (hinit_pos : ∀ i : Fin n, 0 < rep.init i)
    (heval : ∀ w : List A, rep.eval w = wordMeasure ν w)
    (z : ℤ → Fin n × A) (hz : z ∈ markovSubshift (normalizedMarkovMat rep)) :
    oneBlockCode Prod.snd z ∈ Y := by
  classical
  let v := normalizedMarkovVec rep
  let N := normalizedMarkovMat rep
  have hp := isMarkovPairUnrestricted_normalizedMarkov hst
  have hv_pos : ∀ r : ℤ, 0 < v (z r) := by
    intro r
    have hz_prev : 0 < N (z (r - 1)) (z r) := by
      have h := hz (r - 1)
      rwa [show (r - 1) + 1 = r by omega] at h
    simp only [N, normalizedMarkovMat_apply] at hz_prev
    have hprod : 0 < rep.init (z (r - 1)).1 * rep.transition (z r).2 (z (r - 1)).1 (z r).1 :=
      mul_pos (hinit_pos _) hz_prev
    simp only [v, normalizedMarkovVec_apply, TauCeti.LinearRepresentation.evalVec_singleton,
      TauCeti.LinearRepresentation.stepVec_def, Matrix.vecMul, dotProduct]
    exact lt_of_lt_of_le hprod (Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (hst.1.1 i) (hst.1.2.1 (z r).2 i (z r).1))
      (Finset.mem_univ (z (r - 1)).1))
  by_contra hy_not
  obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem Y.isClosed hy_not
  let a : ℤ := if hU : U.Nonempty then U.min' hU else 0
  let b : ℤ := if hU : U.Nonempty then U.max' hU else 0
  have hab : a ≤ b := by
    dsimp only [a, b]
    split_ifs with hU
    · exact U.min'_le _ (U.max'_mem hU)
    · exact le_rfl
  have hU_mem : ∀ k ∈ U, a ≤ k ∧ k ≤ b := by
    intro k hk
    have hU : U.Nonempty := ⟨k, hk⟩
    simp only [a, b, hU, ↓reduceDIte]
    exact ⟨U.min'_le k hk, U.le_max' k hk⟩
  let m : ℕ := (b - a + 1).toNat
  have hm_pos : 0 < m := by dsimp [m]; omega
  obtain ⟨m', hm_eq⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
  let u : Fin (m' + 1) → Fin n × A := fun t ↦ z (a + (t.1 : ℤ))
  have hm_word_pos : 0 < markovWordFun v N (List.ofFn u) := by
    rw [List.ofFn_succ, markovWordFun_cons]
    refine mul_pos (by simpa [u] using hv_pos a) ?_
    exact markovTransitionProd_pos_of_steps m' u fun t ↦ by
      have hz_t := hz (a + (t.1 : ℤ))
      simpa [N, u, add_assoc] using hz_t
  let w : List A := List.ofFn fun t : Fin (m' + 1) ↦ (u t).2
  have hword_pos : 0 < wordMeasure ν w := by
    rw [← heval w]
    let w_tail := List.ofFn (Fin.tail fun t : Fin (m' + 1) ↦ (u t).2)
    have hw_cons : w = (u 0).2 :: w_tail := by
      simp only [w, w_tail, List.ofFn_succ]
      rfl
    rw [hw_cons, eval_eq_sum_normalizedMarkov rep hst.2.2.2.1]
    let u' : Fin ((u 0).2 :: w_tail).length → Fin n × A :=
      fun idx ↦ u ⟨idx.1, by simpa [w_tail] using idx.2⟩
    have hu'_eq : List.ofFn (fun i ↦ (u' i).2) = (u 0).2 :: w_tail := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn, u']
      cases i with
      | zero => rfl
      | succ k => simp [w_tail, Fin.tail]
    have hle : markovWordFun v N (List.ofFn u') ≤
        ∑ x : Fin ((u 0).2 :: w_tail).length → Fin n × A,
          if List.ofFn (fun i ↦ (x i).2) = (u 0).2 :: w_tail
          then markovWordFun v N (List.ofFn x) else 0 := by
      have hterm : markovWordFun v N (List.ofFn u') =
          if List.ofFn (fun i ↦ (u' i).2) = (u 0).2 :: w_tail
          then markovWordFun v N (List.ofFn u') else 0 := by
        simp only [hu'_eq, ↓reduceIte]
      rw [hterm]
      refine Finset.single_le_sum
        (f := fun x : Fin ((u 0).2 :: w_tail).length → Fin n × A ↦
          if List.ofFn (fun i ↦ (x i).2) = (u 0).2 :: w_tail
          then markovWordFun v N (List.ofFn x) else 0)
        (fun x _ ↦ ?_) (Finset.mem_univ u')
      split_ifs
      · exact markovWordFun_nonneg hp _
      · exact le_rfl
    have hu_list : List.ofFn u' = List.ofFn u := by
      refine List.ext_getElem (by simp [w_tail]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn]
      rfl
    rw [hu_list] at hle
    exact lt_of_lt_of_le hm_word_pos hle
  have hw_lang : w ∈ subshiftLang Y := by
    by_contra hnot
    have h0 := wordMeasure_eq_zero_of_not_mem_subshiftLang ν hnot
    linarith
  obtain ⟨y', hy'⟩ := hw_lang
  let y_sh := Y.restrictShift (-a) y'
  refine hdisj.le_bot ⟨fun k hk ↦ ?_, y_sh.2⟩
  obtain ⟨hak, hkb⟩ := hU_mem k hk
  let idx : ℕ := (k - a).toNat
  have hidx_lt : idx < m' + 1 := by
    rw [← hm_eq]
    dsimp [idx, m]
    omega
  have hy'_idx := hy' idx (by simp [w, hidx_lt])
  simp only [w, List.getElem_ofFn, u] at hy'_idx
  have hcast1 : -a + k = (idx : ℤ) := by dsimp [idx]; omega
  have hcast2 : a + (idx : ℤ) = k := by dsimp [idx]; omega
  change y'.1 (-a + k) = (z k).2
  rw [hcast1, hy'_idx, hcast2]

end NormalizedMarkovConstruction

section TheoremHPConverse

universe u

/-- **Converse of Theorem 3.1 (`\label{theoremHP}`, morphism form)**: every shift-invariant
Borel probability measure `ν` on a subshift `Y` admitting a non-negative linear representation
is a sofic morphism measure (`IsSoficMorphismMeasure Y ν`). -/
theorem theoremHP_converse_morphism {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Finite A] {Y : Subshift A ℤ} {ν : Measure Y}
    (hν : IsShiftInvariantMeasure Y ν) {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (hnonneg : IsNonnegRep rep)
    (hrep : ∀ w : List A, rep.eval w = wordMeasure ν w) :
    IsSoficMorphismMeasure Y ν := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  obtain ⟨n', rep', hn', hst', hinit_pos', heval'⟩ :=
    exists_posInit_stochasticPresentation_of_nonneg hν rep hnonneg hrep
  have : IsProbabilityMeasure ν := hν.isProbability
  obtain ⟨y₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  let B₁ := Fin n' × A
  have : Nonempty B₁ := ⟨(⟨0, hn'⟩, y₀.1 0)⟩
  let B' : Type u := ULift.{u} (Fin (Fintype.card B₁))
  let _ : Inhabited B' := ⟨⟨⟨0, Fintype.card_pos⟩⟩⟩
  let e : B' ≃ B₁ := Equiv.ulift.trans (Fintype.equivFin B₁).symm
  let v := normalizedMarkovVec rep'
  let N := normalizedMarkovMat rep'
  have hp := isMarkovPairUnrestricted_normalizedMarkov hst'
  let v' : B' → ℝ := v ∘ e
  let N' : Matrix B' B' ℝ := N.submatrix e e
  have hp' := isMarkovPairUnrestricted_comp_equiv hp e
  let X' : Subshift B' ℤ := markovSubshift N'
  have hX'_sft : X'.IsOfFiniteType := isOfFiniteType_markovSubshift N'
  obtain ⟨μ', hμ'_inv, hμ'_word⟩ := exists_markovMeasure hp' X' le_rfl
  have hmem_Y : ∀ z : X', oneBlockCode (Prod.snd ∘ e) z.1 ∈ Y := by
    intro z
    have hzN : e ∘ z.1 ∈ markovSubshift N := fun i ↦ by
      simpa [N', Matrix.submatrix_apply] using z.2 i
    exact oneBlock_snd_mem_of_markovSubshift hst' hinit_pos' heval' (e ∘ z.1) hzN
  let ϕ' : X' → Y := fun z ↦ ⟨oneBlockCode (Prod.snd ∘ e) z.1, hmem_Y z⟩
  have hϕ'_cont : Continuous ϕ' :=
    ((continuous_oneBlockCode_of_discrete (Prod.snd ∘ e)).comp
      continuous_subtype_val).subtype_mk _
  have hϕ'_mor : X'.IsMorphism Y ϕ' :=
    ⟨hϕ'_cont, fun g z ↦ Subtype.ext (oneBlockCode_shift (Prod.snd ∘ e) g z.1)⟩
  have : SecondCountableTopology B' := Finite.toSecondCountableTopology
  have hmap_inv : IsShiftInvariantMeasure Y (μ'.map ϕ') :=
    isShiftInvariantMeasure_map hμ'_inv hϕ'_cont (hϕ'_mor.2 1)
  have hmap_word : ∀ w : List A, wordMeasure (μ'.map ϕ') w = wordMeasure ν w := by
    intro w
    cases w with
    | nil =>
      rw [wordMeasure_nil hmap_inv, wordMeasure_nil hν]
    | cons a w' =>
      rw [wordMeasure_map_oneBlock hμ'_inv (Prod.snd ∘ e) hϕ'_cont (fun _ _ ↦ rfl) (a :: w')]
      have hterm : ∀ u : Fin (a :: w').length → B',
          (if List.ofFn (fun i ↦ (Prod.snd ∘ e) (u i)) = a :: w'
           then wordMeasure μ' (List.ofFn u) else 0) =
          (if List.ofFn (fun i ↦ (e (u i)).2) = a :: w'
           then markovWordFun v N (List.ofFn (e ∘ u)) else 0) := by
        intro u
        rw [hμ'_word (List.ofFn u), markovWordFun_comp_equiv e v N (List.ofFn u), List.map_ofFn]
        rfl
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u]
      let eFun : (Fin (a :: w').length → B') ≃ (Fin (a :: w').length → B₁) :=
        Equiv.piCongrRight fun _ ↦ e
      rw [Fintype.sum_equiv eFun
        (fun u ↦ if List.ofFn (fun i ↦ (e (u i)).2) = a :: w'
          then markovWordFun v N (List.ofFn (e ∘ u)) else 0)
        (fun u₁ ↦ if List.ofFn (fun i ↦ (u₁ i).2) = a :: w'
          then markovWordFun v N (List.ofFn u₁) else 0)
        (fun u ↦ rfl)]
      rw [← eval_eq_sum_normalizedMarkov rep' hst'.2.2.2.1 a w']
      exact heval' (a :: w')
  obtain ⟨_, _, huniq⟩ := exists_unique_shiftInvariantMeasure_subshift Y
    ⟨wordMeasure_nonneg ν, wordMeasure_nil hν, wordMeasure_eq_sum_append hν,
      wordMeasure_eq_sum_prepend hν⟩
    fun w hw ↦ wordMeasure_eq_zero_of_not_mem_subshiftLang ν hw
  have hmap_eq : μ'.map ϕ' = ν :=
    (huniq (μ'.map ϕ') ⟨hmap_inv, hmap_word⟩).trans (huniq ν ⟨hν, fun _ ↦ rfl⟩).symm
  exact ⟨B', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, X', μ', ϕ', hX'_sft, ⟨hμ'_inv, v', N', hp', le_rfl, hμ'_word⟩, hϕ'_mor,
    hmap_eq⟩

/-- **Theorem 3.1 (`\label{theoremHP}`, morphism characterization)**: a shift-invariant Borel
probability measure `ν` on a subshift `Y` admits a non-negative linear representation if and
only if it is a sofic morphism measure; moreover, in that case it admits a stochastic linear
presentation satisfying conditions (i)–(iii). -/
theorem theoremHP_morphism {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A] {Y : Subshift A ℤ} {ν : Measure Y}
    (hν : IsShiftInvariantMeasure Y ν) :
    ((∃ (n : ℕ) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ),
        IsNonnegRep rep ∧ ∀ w : List A, rep.eval w = wordMeasure ν w) ↔
      IsSoficMorphismMeasure Y ν) ∧
    (IsSoficMorphismMeasure Y ν →
      ∃ (n : ℕ) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ),
        0 < n ∧ IsStochasticPresentation rep ∧ ∀ w : List A, rep.eval w = wordMeasure ν w) := by
  refine ⟨⟨?_, ?_⟩, fun hsof ↦ theoremHP_forward hsof⟩
  · rintro ⟨n, rep, hnonneg, heval⟩
    exact theoremHP_converse_morphism hν rep hnonneg heval
  · intro hsof
    obtain ⟨n, rep, _, hst, heval⟩ := theoremHP_forward hsof
    exact ⟨n, rep, hst.1, heval⟩

/-- **Converse of Theorem 3.1 (`\label{theoremHP}`, sofic subshift factor form)**: when `Y` is
a sofic subshift (`Y.IsSofic`), every shift-invariant Borel probability measure `ν` on `Y`
admitting a non-negative linear representation is an unrestricted sofic measure
(`IsSoficMeasureUnrestricted Y ν`) realized by a surjective factor map from an SFT. -/
theorem theoremHP_converse_sofic {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    {ν : Measure Y} (hν : IsShiftInvariantMeasure Y ν) {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (hnonneg : IsNonnegRep rep)
    (hrep : ∀ w : List A, rep.eval w = wordMeasure ν w) :
    IsSoficMeasureUnrestricted Y ν := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  obtain ⟨n', rep', hn', hst', hinit_pos', heval'⟩ :=
    exists_posInit_stochasticPresentation_of_nonneg hν rep hnonneg hrep
  have : IsProbabilityMeasure ν := hν.isProbability
  obtain ⟨y₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  let B₁ := Fin n' × A
  let _ : Inhabited B₁ := ⟨(⟨0, hn'⟩, y₀.1 0)⟩
  rcases hY with ⟨B₀, tB₀, dB₀, fB₀, iB₀, X₀, ψ₀, hX₀_sft, hψ₀_fac⟩
  have : Fintype B₀ := Fintype.ofFinite B₀
  obtain ⟨F₀, rfl⟩ := hX₀_sft
  have hX₀_ne : (Subshift.ofForbidden (↑F₀ : Set (Pattern B₀ ℤ)) : Set (ℤ → B₀)).Nonempty := by
    obtain ⟨x₀, _⟩ := hψ₀_fac.2 y₀
    exact ⟨x₀.1, x₀.2⟩
  have hF₀_supp_ne : ∀ p ∈ F₀, p.support.Nonempty := by
    intro p hp
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x₀, hx₀⟩ := hX₀_ne
    refine (Subshift.mem_ofForbidden_iff.mp hx₀) p (Finset.mem_coe.mpr hp) 0 ?_
    rw [Pattern.occursInAt_iff, hemp]
    intro h hh
    exact False.elim (Finset.notMem_empty h hh)
  let B := B₁ ⊕ B₀
  let _ : Inhabited B := ⟨.inl default⟩
  let v := normalizedMarkovVec rep'
  let N := normalizedMarkovMat rep'
  have hp := isMarkovPairUnrestricted_normalizedMarkov hst'
  let mkPat2 : B → B → Pattern B ℤ := fun b₁ b₂ ↦
    { config := fun z ↦ if z = 0 then b₁ else if z = 1 then b₂ else default
      support := {0, 1}
      condition := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [hz.1, hz.2] }
  have mkPat2_0 : ∀ b₁ b₂ : B, (mkPat2 b₁ b₂).config 0 = b₁ := fun b₁ b₂ ↦ by simp [mkPat2]
  have mkPat2_1 : ∀ b₁ b₂ : B, (mkPat2 b₁ b₂).config 1 = b₂ := fun b₁ b₂ ↦ by simp [mkPat2]
  let F_markov : Finset (Pattern B ℤ) :=
    (Finset.univ.filter fun p : B₁ × B₁ ↦ ¬ 0 < N p.1 p.2).image fun p ↦
      mkPat2 (.inl p.1) (.inl p.2)
  let F_crossLR : Finset (Pattern B ℤ) :=
    (Finset.univ : Finset (B₁ × B₀)).image fun p ↦ mkPat2 (.inl p.1) (.inr p.2)
  let F_crossRL : Finset (Pattern B ℤ) :=
    (Finset.univ : Finset (B₀ × B₁)).image fun p ↦ mkPat2 (.inr p.1) (.inl p.2)
  let F_X₀ : Finset (Pattern B ℤ) :=
    F₀.image fun p ↦ Pattern.fromConfig (fun g ↦ Sum.inr (p.config g)) p.support
  let F' : Finset (Pattern B ℤ) := F_markov ∪ F_crossLR ∪ F_crossRL ∪ F_X₀
  let X' : Subshift B ℤ := Subshift.ofForbidden (↑F' : Set (Pattern B ℤ))
  have hX'_sft : X'.IsOfFiniteType := ⟨F', rfl⟩
  have hX'_char : ∀ z : ℤ → B,
      z ∈ X' ↔
        (∃ x₁ : ℤ → B₁, x₁ ∈ markovSubshift N ∧ z = Sum.inl ∘ x₁) ∨
        (∃ x₀ : ℤ → B₀, x₀ ∈ Subshift.ofForbidden (↑F₀ : Set (Pattern B₀ ℤ)) ∧
          z = Sum.inr ∘ x₀) := by
    intro z
    constructor
    · intro hz
      rw [Subshift.mem_ofForbidden_iff] at hz
      have hconst_side : ∀ k : ℤ, (z k).isLeft = (z 0).isLeft := by
        have hstep : ∀ i : ℤ, (z i).isLeft = (z (i + 1)).isLeft := by
          intro i
          rcases hi0 : z i with p | q <;> rcases hi1 : z (i + 1) with p' | q'
          · rfl
          · exfalso
            refine hz (mkPat2 (.inl p) (.inr q')) ?_ i ?_
            · simp only [F', Finset.coe_union, Set.mem_union]
              left; left; right
              exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q'), Finset.mem_univ _, rfl⟩)
            · rw [Pattern.occursInAt_iff]
              intro h hh
              simp only [mkPat2, Finset.mem_insert, Finset.mem_singleton] at hh
              rcases hh with rfl | rfl
              · simp [hi0, mkPat2_0]
              · simp [hi1, mkPat2_1]
          · exfalso
            refine hz (mkPat2 (.inr q) (.inl p')) ?_ i ?_
            · simp only [F', Finset.coe_union, Set.mem_union]
              left; right
              exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(q, p'), Finset.mem_univ _, rfl⟩)
            · rw [Pattern.occursInAt_iff]
              intro h hh
              simp only [mkPat2, Finset.mem_insert, Finset.mem_singleton] at hh
              rcases hh with rfl | rfl
              · simp [hi0, mkPat2_0]
              · simp [hi1, mkPat2_1]
          · rfl
        have hnat : ∀ m : ℕ, (z (m : ℤ)).isLeft = (z 0).isLeft := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hs : (z ((m + 1 : ℕ) : ℤ)).isLeft = (z ((m : ℤ) + 1)).isLeft := by
              congr 2
            rw [hs, ← hstep (m : ℤ), ih]
        have hneg : ∀ m : ℕ, (z (-(m : ℤ))).isLeft = (z 0).isLeft := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hs : (-(m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
            rw [hstep (-(m + 1 : ℕ) : ℤ), hs, ih]
        intro k
        rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
        · exact hnat m
        · exact hneg m
      rcases hz0 : z 0 with p₀ | q₀
      · left
        let x₁ : ℤ → B₁ := fun k ↦ match z k with | .inl p => p | .inr _ => default
        have hz_eq : z = Sum.inl ∘ x₁ := by
          funext k
          have hL := hconst_side k
          rw [hz0] at hL
          rcases hk : z k with p | q
          · simp [x₁, hk]
          · simp [hk] at hL
        refine ⟨x₁, fun i ↦ ?_, hz_eq⟩
        by_contra hle
        refine hz (mkPat2 (.inl (x₁ i)) (.inl (x₁ (i + 1)))) ?_ i ?_
        · simp only [F', Finset.coe_union, Set.mem_union]
          left; left; left
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨(x₁ i, x₁ (i + 1)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩)
        · rw [Pattern.occursInAt_iff]
          intro h hh
          simp only [mkPat2, Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl
          · simp [hz_eq, mkPat2_0]
          · simp [hz_eq, mkPat2_1]
      · right
        let x₀ : ℤ → B₀ := fun k ↦ match z k with | .inr q => q | .inl _ => default
        have hz_eq : z = Sum.inr ∘ x₀ := by
          funext k
          have hL := hconst_side k
          rw [hz0] at hL
          rcases hk : z k with p | q
          · simp [hk] at hL
          · simp [x₀, hk]
        refine ⟨x₀, Subshift.mem_ofForbidden_iff.mpr fun p hp g hoc ↦ ?_, hz_eq⟩
        refine hz (Pattern.fromConfig (fun u ↦ Sum.inr (p.config u)) p.support) ?_ g ?_
        · simp only [F', Finset.coe_union, Set.mem_union]
          right
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩)
        · rw [Pattern.occursInAt_iff, Pattern.fromConfig_support]
          intro h hh
          rw [Pattern.fromConfig_config_of_mem _ _ hh, hz_eq]
          simp [Pattern.occursInAt_iff.mp hoc h hh]
    · rintro (⟨x₁, hx₁, rfl⟩ | ⟨x₀, hx₀, rfl⟩) <;> rw [Subshift.mem_ofForbidden_iff]
      · intro q hq g hoc
        simp only [F', Finset.coe_union, Set.mem_union, Finset.mem_coe, F_markov, F_crossLR,
          F_crossRL, F_X₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with (((⟨p, hp, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, hp, rfl⟩)
        · have h0 := Pattern.occursInAt_iff.mp hoc 0 (by simp [mkPat2])
          have h1 := Pattern.occursInAt_iff.mp hoc 1 (by simp [mkPat2])
          rw [mkPat2_0] at h0
          rw [mkPat2_1] at h1
          simp only [Function.comp_apply, add_zero] at h0 h1
          exact hp (Sum.inl.inj h0 ▸ Sum.inl.inj h1 ▸ hx₁ g)
        · have h1 := Pattern.occursInAt_iff.mp hoc 1 (by simp [mkPat2])
          rw [mkPat2_1] at h1
          exact absurd h1 (by simp)
        · have h0 := Pattern.occursInAt_iff.mp hoc 0 (by simp [mkPat2])
          rw [mkPat2_0] at h0
          exact absurd h0 (by simp)
        · obtain ⟨h, hh⟩ := hF₀_supp_ne p hp
          have hocc := Pattern.occursInAt_iff.mp hoc h (by simpa using hh)
          rw [Pattern.fromConfig_config_of_mem _ _ hh] at hocc
          exact absurd hocc (by simp)
      · intro q hq g hoc
        simp only [F', Finset.coe_union, Set.mem_union, Finset.mem_coe, F_markov, F_crossLR,
          F_crossRL, F_X₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with (((⟨p, _, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, hp, rfl⟩)
        · have h0 := Pattern.occursInAt_iff.mp hoc 0 (by simp [mkPat2])
          rw [mkPat2_0] at h0
          exact absurd h0 (by simp)
        · have h0 := Pattern.occursInAt_iff.mp hoc 0 (by simp [mkPat2])
          rw [mkPat2_0] at h0
          exact absurd h0 (by simp)
        · have h1 := Pattern.occursInAt_iff.mp hoc 1 (by simp [mkPat2])
          rw [mkPat2_1] at h1
          exact absurd h1 (by simp)
        · refine (Subshift.mem_ofForbidden_iff.mp hx₀) p (Finset.mem_coe.mpr hp) g ?_
          rw [Pattern.occursInAt_iff]
          intro h hh
          have hocc := Pattern.occursInAt_iff.mp hoc h (by simpa using hh)
          rw [Pattern.fromConfig_config_of_mem _ _ hh] at hocc
          exact Sum.inr.inj hocc
  let toX₁ : ∀ z : X', (z.1 0).isLeft → markovSubshift N := fun z hz ↦
    ⟨fun k ↦ match z.1 k with | .inl p => p | .inr _ => default, by
      rcases (hX'_char z.1).mp z.2 with ⟨x₁, hx₁, hx_eq⟩ | ⟨x₀, _, hx_eq⟩
      · have hfun : (fun k ↦ match z.1 k with | .inl p => p | .inr _ => default) = x₁ :=
          funext fun k ↦ by simp [hx_eq]
        rwa [hfun]
      · exfalso; simp [hx_eq] at hz⟩
  let toX₀ : ∀ z : X', ¬ (z.1 0).isLeft → Subshift.ofForbidden (↑F₀ : Set (Pattern B₀ ℤ)) :=
    fun z hz ↦ ⟨fun k ↦ match z.1 k with | .inr q => q | .inl _ => default, by
      rcases (hX'_char z.1).mp z.2 with ⟨x₁, _, hx_eq⟩ | ⟨x₀, hx₀, hx_eq⟩
      · exfalso; apply hz; simp [hx_eq]
      · have hfun : (fun k ↦ match z.1 k with | .inr q => q | .inl _ => default) = x₀ :=
          funext fun k ↦ by simp [hx_eq]
        rwa [hfun]⟩
  have hY_of_left : ∀ (z : X') (hz : (z.1 0).isLeft),
      oneBlockCode Prod.snd (toX₁ z hz).1 ∈ Y := fun z hz ↦
    oneBlock_snd_mem_of_markovSubshift hst' hinit_pos' heval' (toX₁ z hz).1 (toX₁ z hz).2
  let Φ' : X' → Y := fun z ↦
    if hz : (z.1 0).isLeft then ⟨oneBlockCode Prod.snd (toX₁ z hz).1, hY_of_left z hz⟩
    else ψ₀ (toX₀ z hz)
  have hΦ'_cont : Continuous Φ' := by
    let U_L : Set X' := {z : X' | (z.1 0).isLeft = true}
    have hUL_eq : U_L = (fun z : X' ↦ (z.1 0).isLeft) ⁻¹' {true} := by ext; simp [U_L]
    have hcont0 : Continuous (fun z : X' ↦ (z.1 0).isLeft) :=
      (continuous_of_discreteTopology (f := (Sum.isLeft : B → Bool))).comp
        ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)
    have hUL_open : IsOpen U_L := by
      rw [hUL_eq]
      exact (isOpen_discrete ({true} : Set Bool)).preimage hcont0
    have hUL_closed : IsClosed U_L := by
      rw [hUL_eq]
      exact (isClosed_discrete ({true} : Set Bool)).preimage hcont0
    have hUR_eq : U_Lᶜ = (fun z : X' ↦ (z.1 0).isLeft) ⁻¹' {false} := by ext; simp [U_L]
    have hUR_open : IsOpen U_Lᶜ := by
      rw [hUR_eq]
      exact (isOpen_discrete ({false} : Set Bool)).preimage hcont0
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : (z₀.1 0).isLeft
    · let fL : X' → Y := fun z ↦
        if hz : (z.1 0).isLeft then ⟨oneBlockCode Prod.snd (toX₁ z hz).1, hY_of_left z hz⟩
        else y₀
      have hfL_cont : Continuous fL := by
        let gL : X' → (ℤ → A) := fun z i ↦ match z.1 i with | .inl p => p.2 | .inr _ => y₀.1 i
        have hgL_cont : Continuous gL := by
          refine continuous_pi fun i ↦ ?_
          have hsingle : Continuous (fun b : B ↦ match b with | .inl p => p.2 | .inr _ => y₀.1 i) :=
            continuous_of_discreteTopology
          exact hsingle.comp ((continuous_apply i).comp continuous_subtype_val)
        have hfL_eq : (fun z : X' ↦ (fL z : ℤ → A)) = fun z ↦
            if (z.1 0).isLeft then oneBlockCode Prod.snd (fun k ↦
              match z.1 k with | .inl p => p | .inr _ => default) else y₀.1 := by
          ext z i
          dsimp only [fL]
          split_ifs <;> rfl
        have hcont_sub : Continuous (fun z : X' ↦
            if (z.1 0).isLeft then oneBlockCode Prod.snd (fun k ↦
              match z.1 k with | .inl p => p | .inr _ => default) else y₀.1) := by
          have heq_gL : (fun z : X' ↦
              if (z.1 0).isLeft then oneBlockCode Prod.snd (fun k ↦
                match z.1 k with | .inl p => p | .inr _ => default) else y₀.1) =
              fun z i ↦ if (z.1 0).isLeft then gL z i else y₀.1 i := by
            ext z i
            by_cases hz : (z.1 0).isLeft
            · simp only [hz, ↓reduceIte, oneBlockCode_apply, gL]
              rcases (hX'_char z.1).mp z.2 with ⟨x₁, _, hx_eq⟩ | ⟨x₀, _, hx_eq⟩
              · simp [hx_eq]
              · simp [hx_eq] at hz
            · simp [hz]
          rw [heq_gL]
          refine continuous_pi fun i ↦ ?_
          exact Continuous.if
            (fun a ha ↦ by
              have hcl : IsClopen {z : X' | (z.1 0).isLeft = true} := ⟨hUL_closed, hUL_open⟩
              rw [hcl.frontier_eq] at ha
              exact False.elim ha)
            (hgL_cont.comp continuous_id |> fun _ ↦ (continuous_apply i).comp hgL_cont)
            continuous_const
        rw [continuous_iff_continuousAt]
        intro z
        exact Continuous.continuousAt
          (by rw [← hfL_eq] at hcont_sub; exact hcont_sub.subtype_mk _)
      have hev : Φ' =ᶠ[nhds z₀] fL := by
        filter_upwards [hUL_open.mem_nhds hz₀] with z hz
        have hz' : (z.1 0).isLeft = true := hz
        dsimp only [Φ', fL]
        rw [dite_eq_left hz', dite_eq_left hz']
      exact (hfL_cont.continuousAt).congr_of_eventuallyEq hev
    · let gR : (U_Lᶜ : Set X') → Subshift.ofForbidden (↑F₀ : Set (Pattern B₀ ℤ)) := fun z ↦
        toX₀ z.1 z.2
      have hgR_cont : Continuous gR :=
        (continuous_pi fun i ↦
          (continuous_of_discreteTopology
            (f := fun b : B ↦ match b with | .inr q => q | .inl _ => default)).comp
            ((continuous_apply i).comp
              (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
      have hψgR : Continuous (ψ₀ ∘ gR) := hψ₀_fac.1.1.comp hgR_cont
      have hΦ'_on : ContinuousOn Φ' U_Lᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : U_Lᶜ.domRestrict Φ' = ψ₀ ∘ gR := by
          ext ⟨z, hz⟩ i
          have hz' : ¬ (z.1 0).isLeft = true := hz
          change (Φ' z).1 i = (ψ₀ (gR ⟨z, hz⟩)).1 i
          dsimp only [Φ', gR]
          rw [dite_eq_right hz']
        rw [heq]
        exact hψgR
      exact hΦ'_on.continuousAt (hUR_open.mem_nhds (by simpa [U_L] using hz₀))
  have hΦ'_comm : ∀ (g : ℤ) (z : X'), Φ' (X'.restrictShift g z) = Y.restrictShift g (Φ' z) := by
    intro g z
    rcases (hX'_char z.1).mp z.2 with ⟨x₁, hx₁, hx_eq⟩ | ⟨x₀, hx₀, hx_eq⟩
    · have hzL : (z.1 0).isLeft := by simp [hx_eq]
      have hgzL : ((X'.restrictShift g z).1 0).isLeft := by
        simp [Subshift.coe_restrictShift, shift_apply, hx_eq]
      ext i
      dsimp only [Φ']
      rw [dite_eq_left hgzL, dite_eq_left hzL]
      simp only [Subshift.coe_restrictShift, oneBlockCode_apply, shift_apply, toX₁, hx_eq,
        Function.comp_apply]
    · have hzR : ¬ (z.1 0).isLeft := by simp [hx_eq]
      have hgzR : ¬ ((X'.restrictShift g z).1 0).isLeft := by
        simp [Subshift.coe_restrictShift, shift_apply, hx_eq]
      have hx₀_eq : toX₀ (X'.restrictShift g z) hgzR =
          (Subshift.ofForbidden (↑F₀ : Set (Pattern B₀ ℤ))).restrictShift g (toX₀ z hzR) := by
        ext i
        simp [toX₀, Subshift.coe_restrictShift, shift_apply, hx_eq]
      dsimp only [Φ']
      rw [dite_eq_right hgzR, dite_eq_right hzR, hx₀_eq]
      exact hψ₀_fac.1.2 g (toX₀ z hzR)
  have hΦ'_surj : Function.Surjective Φ' := by
    intro y
    obtain ⟨x₀, hx₀⟩ := hψ₀_fac.2 y
    have hz_mem : Sum.inr ∘ x₀.1 ∈ X' := (hX'_char _).mpr (.inr ⟨x₀.1, x₀.2, rfl⟩)
    let z : X' := ⟨Sum.inr ∘ x₀.1, hz_mem⟩
    have hzR : ¬ (z.1 0).isLeft := by simp [z]
    refine ⟨z, ?_⟩
    have hto : toX₀ z hzR = x₀ := by ext i; simp [toX₀, z]
    simp [Φ', hzR, hto, hx₀]
  let v_B : B → ℝ := fun b ↦ match b with | .inl p => v p | .inr _ => 0
  let N_B : Matrix B B ℝ := Matrix.of fun b₁ b₂ ↦
    match b₁, b₂ with
    | .inl p, .inl q => N p q
    | .inl _, .inr _ => 0
    | .inr _, .inl q => v q
    | .inr _, .inr _ => 0
  have hp_B : IsMarkovPairUnrestricted v_B N_B := by
    refine ⟨⟨fun b ↦ ?_, ?_⟩, ⟨fun b₁ b₂ ↦ ?_, fun b₁ ↦ ?_⟩, ?_⟩
    · cases b with
      | inl p => exact hp.probDist.nonneg p
      | inr _ => exact le_rfl
    · rw [Fintype.sum_sum_type]
      simp only [v_B, Finset.sum_const_zero, add_zero]
      exact hp.probDist.sum_eq_one
    · cases b₁ <;> cases b₂ <;> simp only [N_B, Matrix.of_apply]
      · exact hp.stochasticMat.nonneg _ _
      · exact le_rfl
      · exact hp.probDist.nonneg _
      · exact le_rfl
    · rw [Fintype.sum_sum_type]
      cases b₁ with
      | inl p =>
        simp only [N_B, Matrix.of_apply, Finset.sum_const_zero, add_zero]
        exact hp.stochasticMat.row_sum p
      | inr _ =>
        simp only [N_B, Matrix.of_apply, Finset.sum_const_zero, add_zero]
        exact hp.probDist.sum_eq_one
    · ext b₂
      simp only [Matrix.vecMul, dotProduct]
      rw [Fintype.sum_sum_type]
      cases b₂ with
      | inl q =>
        have hsum : (∑ p : B₁, v p * N p q) = v q := by
          simpa [v, N, Matrix.vecMul, dotProduct] using congrFun hp.stationary q
        simpa [v_B, N_B] using hsum
      | inr _ => simp [v_B, N_B]
  have hsub_B : markovSubshift N_B ≤ X' := by
    intro z hz
    have hall_inl : ∀ i : ℤ, (z i).isLeft := by
      intro i
      have hpos := hz (i - 1)
      have hsub : i - 1 + 1 = i := by omega
      rw [hsub] at hpos
      cases hz_i : z i with
      | inl _ => simp
      | inr q =>
        cases hz_prev : z (i - 1) <;> simp [N_B, hz_i, hz_prev] at hpos
    let x₁ : ℤ → B₁ := fun i ↦ match z i with | .inl p => p | .inr _ => default
    have hz_eq : z = Sum.inl ∘ x₁ := by
      funext i
      have hL := hall_inl i
      cases hi : z i with
      | inl p => simp [x₁, hi]
      | inr q => simp [hi] at hL
    refine (hX'_char z).mpr (.inl ⟨x₁, fun i ↦ ?_, hz_eq⟩)
    have hpos := hz i
    simp only [hz_eq, Function.comp_apply, N_B, Matrix.of_apply] at hpos
    exact hpos
  let B' : Type u := ULift.{u} (Fin (Fintype.card B))
  have : Nonempty B := ⟨default⟩
  let _ : Inhabited B' := ⟨⟨⟨0, Fintype.card_pos⟩⟩⟩
  let e : B' ≃ B := Equiv.ulift.trans (Fintype.equivFin B).symm
  let v' : B' → ℝ := v_B ∘ e
  let N' : Matrix B' B' ℝ := N_B.submatrix e e
  have hp' := isMarkovPairUnrestricted_comp_equiv hp_B e
  let X'' : Subshift B' ℤ :=
    { carrier := {x : ℤ → B' | (e ∘ x) ∈ X'}
      isClosed := X'.isClosed.preimage
        (continuous_pi fun i ↦ continuous_of_discreteTopology.comp (continuous_apply i))
      mapsTo := fun k x hx ↦ by
        change (e ∘ shift k x) ∈ X'
        have heq : e ∘ shift k x = shift k (e ∘ x) := rfl
        rw [heq]
        exact X'.mapsTo k hx }
  have hX''_sft : X''.IsOfFiniteType := by
    let F'' : Finset (Pattern B' ℤ) :=
      F'.image fun p ↦ Pattern.fromConfig (fun g ↦ e.symm (p.config g)) p.support
    refine ⟨F'', ?_⟩
    ext x
    simp only [X'', Subshift.mem_ofForbidden_iff, F'', Finset.mem_coe,
      Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    change (e ∘ x) ∈ Subshift.ofForbidden (↑F' : Set (Pattern B ℤ)) ↔ _
    simp only [Subshift.mem_ofForbidden_iff, Finset.mem_coe, Pattern.occursInAt_iff,
      Pattern.fromConfig_support, Function.comp_apply]
    refine forall₂_congr fun p _ ↦ forall_congr' fun g ↦ not_congr <| forall₂_congr fun h hh ↦ ?_
    rw [Pattern.fromConfig_config_of_mem _ _ hh]
    exact ⟨fun heq ↦ by simpa using congrArg e.symm heq, fun heq ↦ by simpa using congrArg e heq⟩
  have hsub'' : markovSubshift N' ≤ X'' := by
    intro x hx
    change (e ∘ x) ∈ X'
    exact hsub_B fun i ↦ by simpa [N', Matrix.submatrix_apply] using hx i
  obtain ⟨μ'', hμ''_inv, hμ''_word⟩ := exists_markovMeasure hp' X'' hsub''
  let toX' : X'' → X' := fun x ↦ ⟨e ∘ x.1, x.2⟩
  have htoX'_cont : Continuous toX' :=
    (continuous_pi fun i ↦ continuous_of_discreteTopology.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  have htoX'_surj : Function.Surjective toX' := fun z ↦
    ⟨⟨e.symm ∘ z.1, by
      change (e ∘ (e.symm ∘ z.1)) ∈ X'
      have heq : e ∘ (e.symm ∘ z.1) = z.1 := funext fun i ↦ e.apply_symm_apply _
      rw [heq]
      exact z.2⟩,
      Subtype.ext (funext fun i ↦ e.apply_symm_apply (z.1 i))⟩
  let Φ'' : X'' → Y := Φ' ∘ toX'
  have hΦ''_fac : X''.IsFactorMap Y Φ'' :=
    ⟨⟨hΦ'_cont.comp htoX'_cont, fun g x ↦ by
      have hcomm : toX' (X''.restrictShift g x) = X'.restrictShift g (toX' x) := rfl
      simp only [Φ'', Function.comp_apply, hcomm, hΦ'_comm g (toX' x)]⟩,
      hΦ'_surj.comp htoX'_surj⟩
  have : SecondCountableTopology B' := Finite.toSecondCountableTopology
  have hmap_inv : IsShiftInvariantMeasure Y (μ''.map Φ'') :=
    isShiftInvariantMeasure_map hμ''_inv hΦ''_fac.1.1 (hΦ''_fac.1.2 1)
  have hmap_word : ∀ w : List A, wordMeasure (μ''.map Φ'') w = wordMeasure ν w := by
    intro w
    cases w with
    | nil =>
      rw [wordMeasure_nil hmap_inv, wordMeasure_nil hν]
    | cons a w' =>
      have : IsProbabilityMeasure μ'' := hμ''_inv.isProbability
      let U_R'' : Set X'' := ⋃ q : B₀, subshiftCylinder X'' [e.symm (.inr q)]
      have hUR_null : μ'' U_R'' = 0 := by
        refine measure_iUnion_null fun q ↦ ?_
        have hw0 : wordMeasure μ'' [e.symm (.inr q)] = 0 := by
          rw [hμ''_word [e.symm (.inr q)]]
          simp [v_B]
        rw [wordMeasure_def, measureReal_def] at hw0
        exact ((ENNReal.toReal_eq_zero_iff _).mp hw0).resolve_right (measure_ne_top μ'' _)
      let S₁ : Finset (Fin (a :: w').length → B₁) :=
        Finset.univ.filter fun u₁ ↦ List.ofFn (fun i ↦ (u₁ i).2) = a :: w'
      have hpre_eq : (Φ'' ⁻¹' subshiftCylinder Y (a :: w')) \ U_R'' =
          ⋃ u₁ ∈ S₁, subshiftCylinder X'' (List.ofFn fun i ↦ e.symm (.inl (u₁ i))) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_preimage, mem_subshiftCylinder_iff, mem_fullCylinder_iff,
          U_R'', Set.mem_iUnion, exists_prop, List.length_singleton, List.length_ofFn,
          List.getElem_ofFn, S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        constructor
        · rintro ⟨hxY, hxL⟩
          have hx_isL : ((toX' x).1 0).isLeft := by
            cases h0 : (toX' x).1 0 with
            | inl _ => simp
            | inr q =>
              exfalso
              refine hxL q fun i hi ↦ ?_
              have hi0 : i = 0 := by omega
              subst hi0
              exact e.eq_symm_apply.mpr (by simpa [toX'] using h0)
          have hϕ_eq : ∀ (i : ℕ) (_hi : i < (a :: w').length),
              (Φ'' x).1 (i : ℤ) = ((toX₁ (toX' x) hx_isL).1 (i : ℤ)).2 := fun i _ ↦ by
            dsimp only [Φ'', Function.comp_apply, Φ']
            rw [dite_eq_left hx_isL]
            rfl
          let u₁ : Fin (a :: w').length → B₁ := fun i ↦ (toX₁ (toX' x) hx_isL).1 (i.1 : ℤ)
          refine ⟨u₁, ?_, fun i hi ↦ ?_⟩
          · refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
            simp only [List.getElem_ofFn, u₁]
            rw [← hϕ_eq i hi₂]
            exact hxY i hi₂
          · rcases (hX'_char (toX' x).1).mp (toX' x).2 with ⟨x₁, _, hx_eq⟩ | ⟨x₀, _, hx_eq⟩
            · have h_i : (toX' x).1 (i : ℤ) = .inl (u₁ ⟨i, hi⟩) := by
                simp [u₁, toX₁, hx_eq]
              exact e.eq_symm_apply.mpr h_i
            · exfalso; simp [hx_eq] at hx_isL
        · rintro ⟨u₁, hu₁_eq, hxu⟩
          have hxL : ∀ q : B₀, ¬ ∀ (i : ℕ) (hi : i < 1), x.1 (i : ℤ) = e.symm (.inr q) := by
            intro q hq
            have h0 := hq 0 Nat.zero_lt_one
            have h0' := hxu 0 (by simp)
            have heq := congrArg e (h0.symm.trans h0')
            simp at heq
          have hx_isL : ((toX' x).1 0).isLeft := by
            have h0' := hxu 0 (by simp)
            have he0 : (toX' x).1 0 = .inl (u₁ ⟨0, by simp⟩) := by
              simpa [toX'] using congrArg e h0'
            simp [he0]
          refine ⟨fun i hi ↦ ?_, fun q hq ↦ hxL q fun i hi ↦ by simpa using hq i hi⟩
          have hi' := hxu i hi
          have he_i : (toX' x).1 (i : ℤ) = .inl (u₁ ⟨i, hi⟩) := by
            simpa [toX'] using congrArg e hi'
          have hϕ_i : (Φ'' x).1 (i : ℤ) = (u₁ ⟨i, hi⟩).2 := by
            dsimp only [Φ'', Function.comp_apply, Φ']
            rw [dite_eq_left hx_isL]
            simp [toX₁, he_i]
          rw [hϕ_i]
          have hget := congrArg (fun l : List A ↦ l[i]?) hu₁_eq
          simp only [List.getElem?_ofFn, hi, ↓reduceDIte, List.getElem?_eq_getElem] at hget
          exact Option.some.inj hget
      have hdisj : (S₁ : Set (Fin (a :: w').length → B₁)).PairwiseDisjoint
          (fun u₁ ↦ subshiftCylinder X'' (List.ofFn fun i ↦ e.symm (.inl (u₁ i)))) := by
        intro u₁ _ u₂ _ h12
        change Disjoint
          (subshiftCylinder X'' (List.ofFn fun i ↦ e.symm (.inl (u₁ i))))
          (subshiftCylinder X'' (List.ofFn fun i ↦ e.symm (.inl (u₂ i))))
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        apply h12
        funext i
        have h1 := hx₁ i.1 (by simp only [List.length_ofFn]; exact i.2)
        have h2 := hx₂ i.1 (by simp only [List.length_ofFn]; exact i.2)
        simp only [List.getElem_ofFn] at h1 h2
        exact Sum.inl.inj (e.symm.injective (h1.symm.trans h2))
      have hmeas : Measurable (Φ'') := hΦ''_fac.1.1.measurable
      have hdiff_eq : μ'' (Φ'' ⁻¹' subshiftCylinder Y (a :: w')) =
          μ'' ((Φ'' ⁻¹' subshiftCylinder Y (a :: w')) \ U_R'') :=
        (measure_sdiff_null hUR_null).symm
      rw [wordMeasure_def, measureReal_def,
        Measure.map_apply hmeas (measurableSet_subshiftCylinder Y (a :: w')), hdiff_eq, hpre_eq,
        ← measureReal_def, measureReal_biUnion_finset hdisj
          (fun u₁ _ ↦ measurableSet_subshiftCylinder X'' _)
          (fun u₁ _ ↦ measure_ne_top μ'' _)]
      have hterm : ∀ u₁ : Fin (a :: w').length → B₁,
          μ''.real (subshiftCylinder X'' (List.ofFn fun i ↦ e.symm (.inl (u₁ i)))) =
            markovWordFun v N (List.ofFn u₁) := by
        intro u₁
        change wordMeasure μ'' (List.ofFn fun i ↦ e.symm (.inl (u₁ i))) = _
        rw [hμ''_word, markovWordFun_comp_equiv e v_B N_B, List.map_ofFn]
        have hmap_eq : (List.ofFn (⇑e ∘ fun i ↦ e.symm (.inl (u₁ i)))) =
            (List.ofFn u₁).map Sum.inl := by
          rw [List.map_ofFn]
          congr 1
          funext i
          exact e.apply_symm_apply _
        rw [hmap_eq]
        cases hL : List.ofFn u₁ with
        | nil =>
          have : (List.ofFn u₁).length = 0 := by rw [hL]; rfl
          simp at this
        | cons p₁ ps =>
          clear hL
          simp only [List.map_cons, markovWordFun_cons, v_B]
          congr 1
          induction ps generalizing p₁ with
          | nil => simp
          | cons p₂ ps ih =>
            simp only [List.map_cons, markovTransitionProd_cons]
            rw [ih p₂]
            rfl
      rw [Finset.sum_congr rfl fun u₁ _ ↦ hterm u₁]
      dsimp only [S₁]
      rw [Finset.sum_filter]
      change ∑ u₁ : Fin (a :: w').length → B₁,
          (if List.ofFn (fun i ↦ (u₁ i).2) = a :: w' then markovWordFun v N (List.ofFn u₁) else 0) =
        wordMeasure ν (a :: w')
      rw [← eval_eq_sum_normalizedMarkov rep' hst'.2.2.2.1 a w']
      exact heval' (a :: w')
  obtain ⟨_, _, huniq⟩ := exists_unique_shiftInvariantMeasure_subshift Y
    ⟨wordMeasure_nonneg ν, wordMeasure_nil hν, wordMeasure_eq_sum_append hν,
      wordMeasure_eq_sum_prepend hν⟩
    fun w hw ↦ wordMeasure_eq_zero_of_not_mem_subshiftLang ν hw
  have hmap_eq : μ''.map Φ'' = ν :=
    (huniq (μ''.map Φ'') ⟨hmap_inv, hmap_word⟩).trans (huniq ν ⟨hν, fun _ ↦ rfl⟩).symm
  exact ⟨B', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, X'', μ'', Φ'', hX''_sft, ⟨hμ''_inv, v', N', hp', hsub'', hμ''_word⟩,
    hΦ''_fac, hmap_eq⟩

/-- **Theorem 3.1 (`\label{theoremHP}`, sofic subshift characterization)**: when `Y` is a sofic
subshift (`Y.IsSofic`), a shift-invariant Borel probability measure `ν` on `Y` admits a non-negative
linear representation if and only if it is an unrestricted sofic measure; moreover, in that case
it admits a stochastic linear presentation satisfying conditions (i)–(iii). -/
theorem theoremHP_sofic {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A] {Y : Subshift A ℤ} (hY : Y.IsSofic)
    {ν : Measure Y} (hν : IsShiftInvariantMeasure Y ν) :
    ((∃ (n : ℕ) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ),
        IsNonnegRep rep ∧ ∀ w : List A, rep.eval w = wordMeasure ν w) ↔
      IsSoficMeasureUnrestricted Y ν) ∧
    (IsSoficMeasureUnrestricted Y ν →
      ∃ (n : ℕ) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ),
        0 < n ∧ IsStochasticPresentation rep ∧ ∀ w : List A, rep.eval w = wordMeasure ν w) := by
  refine ⟨⟨?_, ?_⟩, fun hsof ↦ theoremHP_forward hsof.toMorphism⟩
  · rintro ⟨n, rep, hnonneg, heval⟩
    exact theoremHP_converse_sofic hY hν rep hnonneg heval
  · intro hsof
    obtain ⟨n, rep, _, hst, heval⟩ := theoremHP_forward hsof.toMorphism
    exact ⟨n, rep, hst.1, heval⟩

end TheoremHPConverse

end Papers.arxiv_2604_11212
