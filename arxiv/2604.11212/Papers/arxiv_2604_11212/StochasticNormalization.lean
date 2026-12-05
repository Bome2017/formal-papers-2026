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

public import Papers.arxiv_2604_11212.RepresentationEquivalence

/-!
# Stochastic Normalization of Non-Negative Linear Representations

This module formalizes the stochastic normalization step in the converse direction of Theorem
3.1 from Section 3 of Marie-Pierre Béal, Vincent Jugé, Eugene Gilburg, Jean
Mairesse, and Dominique Perrin, *Sofic measures* (`arXiv:2604.11212v2`).

## Main declarations

* `Papers.arxiv_2604_11212.exists_stochasticPresentation_of_nonneg`: every non-negative linear
  representation of a shift-invariant Borel probability measure `ν` can be replaced by an
  equivalent stochastic presentation `(λ', φ', 1)` satisfying conditions (i)–(iii) of Theorem 3.1.
* `Papers.arxiv_2604_11212.exists_posInit_stochasticPresentation_of_nonneg`: further restriction
  to the positive support of the stationary initial vector `λ'`, yielding an equivalent stochastic
  presentation with strictly positive initial probabilities `0 < rep'.init i` for all indices `i`.

## Source correspondence

* `soficMeasures.tex`, Section 3:
  - Proof of Theorem 3.1 (`\label{theoremHP}`, lines 350–374):
    `exists_stochasticPresentation_of_nonneg`, `exists_posInit_stochasticPresentation_of_nonneg`.
-/

public section

noncomputable section

open Filter MeasureTheory Set SymbolicDynamics.FullShift Topology

namespace Papers.arxiv_2604_11212

section StochasticNormalization

private lemma sum_dite_mem_univ_equiv {n : ℕ} (s : Finset (Fin n)) (e : Fin s.card ≃ s)
    (f : s → ℝ) :
    (∑ i : Fin n, if hi : i ∈ s then f ⟨i, hi⟩ else 0) = ∑ j : Fin s.card, f (e j) := by
  classical
  have h1 : (∑ i : Fin n, if hi : i ∈ s then f ⟨i, hi⟩ else 0) = ∑ x : s, f x := by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [hi],
      ← Finset.sum_attach s (fun i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0),
      Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
  rw [h1]
  exact (e.sum_comp f).symm

/-- Normalization step of Theorem 3.1: every non-negative linear
representation of a shift-invariant probability measure `ν` can be replaced by an equivalent
stochastic presentation `(λ', φ', 1)` satisfying conditions (i)–(iii). -/
theorem exists_stochasticPresentation_of_nonneg {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {ν : Measure Y} (hν_inv : IsShiftInvariantMeasure Y ν)
    {n : ℕ} (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (hnonneg : IsNonnegRep rep)
    (hrep : ∀ w : List A, rep.eval w = wordMeasure ν w) :
    ∃ (n' : ℕ) (rep' : TauCeti.LinearRepresentation A (Fin n') ℝ),
      0 < n' ∧ IsStochasticPresentation rep' ∧
        ∀ w : List A, rep'.eval w = wordMeasure ν w := by
  classical
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  let M : Matrix (Fin n) (Fin n) ℝ := ∑ a : A, rep.transition a
  have hM_nonneg : ∀ i j, 0 ≤ M i j := by
    intro i j
    dsimp only [M]
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun a _ ↦ hnonneg.2.1 a i j
  have hdot_Mpow : ∀ k : ℕ, dotProduct rep.init (Matrix.mulVec (M ^ k) rep.final) = 1 := by
    intro k
    dsimp only [M]
    rw [← sum_matrixWord_ofFn rep k]
    have hterm : ∀ w : Fin k → A,
        ∑ i : Fin n, rep.init i * ∑ j : Fin n, rep.matrixWord (List.ofFn w) i j *
          rep.final j = wordMeasure ν (List.ofFn w) := by
      intro w
      rw [← hrep (List.ofFn w), eval_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply]
    have h1 : ∀ i : Fin n,
        rep.init i * ∑ j : Fin n,
            (∑ w : Fin k → A, rep.matrixWord (List.ofFn w) i j) * rep.final j =
          ∑ w : Fin k → A, rep.init i *
            ∑ j : Fin n, rep.matrixWord (List.ofFn w) i j * rep.final j := by
      intro i
      have hinner : ∑ j : Fin n,
            (∑ w : Fin k → A, rep.matrixWord (List.ofFn w) i j) * rep.final j =
          ∑ w : Fin k → A, ∑ j : Fin n,
            rep.matrixWord (List.ofFn w) i j * rep.final j := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [hinner, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm,
      Finset.sum_congr rfl fun w _ ↦ hterm w]
    exact sum_wordMeasure_ofFn hν_inv k
  -- Step 1: Trim to reachable and co-reachable states.
  let trimPred : Fin n → Prop := fun q ↦
    (∃ k : ℕ, 0 < Matrix.vecMul rep.init (M ^ k) q) ∧
    (∃ l : ℕ, 0 < Matrix.mulVec (M ^ l) rep.final q)
  let I_trim : Finset (Fin n) := Finset.univ.filter trimPred
  have hI_nonempty : I_trim.Nonempty := by
    have hdot0 := hdot_Mpow 0
    simp only [pow_zero, Matrix.one_mulVec, dotProduct] at hdot0
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum0 : ∑ i : Fin n, rep.init i * rep.final i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : ¬ trimPred i := by
        intro hp
        have hi : i ∈ I_trim := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
        rw [hemp] at hi
        exact Finset.notMem_empty i hi
      by_cases hl : rep.init i = 0
      · simp [hl]
      · have hlpos : 0 < rep.init i := lt_of_le_of_ne (hnonneg.1 i) (Ne.symm hl)
        have hg0 : rep.final i = 0 := by
          by_contra hgne
          have hgpos : 0 < rep.final i := lt_of_le_of_ne (hnonneg.2.2 i) (Ne.symm hgne)
          apply hnot
          refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> simp [hlpos, hgpos]
        simp [hg0]
    linarith
  let n₁ : ℕ := I_trim.card
  have hn₁_pos : 0 < n₁ := Finset.card_pos.mpr hI_nonempty
  let e₁ : Fin n₁ ≃ I_trim := I_trim.equivFin.symm
  let ι₁ : Fin n₁ → Fin n := fun i ↦ (e₁ i).1
  let rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ :=
    { init := fun i ↦ rep.init (ι₁ i)
      transition := fun a ↦ Matrix.of fun i j ↦ rep.transition a (ι₁ i) (ι₁ j)
      final := fun i ↦ rep.final (ι₁ i) }
  have hrep₁_nonneg : IsNonnegRep rep₁ :=
    ⟨fun i ↦ hnonneg.1 (ι₁ i), fun a i j ↦ hnonneg.2.1 a (ι₁ i) (ι₁ j),
      fun i ↦ hnonneg.2.2 (ι₁ i)⟩
  have heval_trim : ∀ (w : List A) (i j : Fin n) (hi : i ∈ I_trim) (hj : j ∈ I_trim),
      rep.matrixWord w i j =
        rep₁.matrixWord w (e₁.symm ⟨i, hi⟩) (e₁.symm ⟨j, hj⟩) := by
    intro w
    induction w with
    | nil =>
      intro i j hi hj
      simp only [TauCeti.LinearRepresentation.matrixWord_nil, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : e₁.symm ⟨i, hi⟩ ≠ e₁.symm ⟨j, hj⟩ := fun h ↦
          hij (congrArg Subtype.val (e₁.symm.injective h))
        simp [hij, hne]
    | cons a u ih =>
      intro i j hi hj
      obtain ⟨⟨k, hk⟩, _⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨_, ⟨l, hl⟩⟩ := (Finset.mem_filter.mp hj).2
      simp only [TauCeti.LinearRepresentation.matrixWord_cons, Matrix.mul_apply, rep₁,
        Matrix.of_apply]
      have hterm_eq : ∀ r : Fin n,
          rep.transition a i r * rep.matrixWord u r j =
            if hr : r ∈ I_trim then
              rep.transition a i r *
                rep₁.matrixWord u (e₁.symm ⟨r, hr⟩) (e₁.symm ⟨j, hj⟩)
            else 0 := by
        intro r
        by_cases hr : r ∈ I_trim
        · simp only [hr, ↓reduceDIte]
          rw [ih r j hr hj]
        · simp only [hr, ↓reduceDIte]
          by_cases ha0 : rep.transition a i r = 0
          · simp [ha0]
          · have hapos : 0 < rep.transition a i r :=
              lt_of_le_of_ne (hnonneg.2.1 a i r) (Ne.symm ha0)
            by_cases hu0 : rep.matrixWord u r j = 0
            · simp [hu0]
            · exfalso
              apply hr
              have hupos : 0 < rep.matrixWord u r j :=
                lt_of_le_of_ne (hnonneg.matrixWord_nonneg u r j) (Ne.symm hu0)
              have hMr : 0 < M i r := by
                dsimp only [M]
                rw [Matrix.sum_apply]
                exact lt_of_lt_of_le hapos
                  (Finset.single_le_sum (fun b _ ↦ hnonneg.2.1 b i r) (Finset.mem_univ a))
              have hMpow_u : 0 < (M ^ u.length) r j := by
                dsimp only [M]
                rw [← sum_matrixWord_ofFn rep u.length, Matrix.sum_apply]
                let w_u : Fin u.length → A := fun idx ↦ u[idx.1]'idx.2
                have hw_eq : List.ofFn w_u = u := List.ofFn_getElem (xs := u)
                have hle : rep.matrixWord (List.ofFn w_u) r j ≤
                    ∑ w' : Fin u.length → A, rep.matrixWord (List.ofFn w') r j :=
                  Finset.single_le_sum (fun w' _ ↦ hnonneg.matrixWord_nonneg _ r j)
                    (Finset.mem_univ w_u)
                rw [hw_eq] at hle
                exact lt_of_lt_of_le hupos hle
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_univ r, ⟨⟨k + 1, ?_⟩, ⟨u.length + l, ?_⟩⟩⟩
              · rw [pow_succ, ← Matrix.vecMul_vecMul]
                dsimp only [Matrix.vecMul, dotProduct]
                have hi_pos : 0 < Matrix.vecMul rep.init (M ^ k) i * M i r := mul_pos hk hMr
                have hle_sum : Matrix.vecMul rep.init (M ^ k) i * M i r ≤
                    ∑ s : Fin n, Matrix.vecMul rep.init (M ^ k) s * M s r :=
                  Finset.single_le_sum (f := fun s ↦ Matrix.vecMul rep.init (M ^ k) s * M s r)
                    (fun s _ ↦ mul_nonneg
                      (vecMul_nonneg hnonneg.1 (matrixPow_nonneg hM_nonneg k) s) (hM_nonneg s r))
                    (Finset.mem_univ i)
                exact lt_of_lt_of_le hi_pos hle_sum
              · rw [pow_add, ← Matrix.mulVec_mulVec]
                dsimp only [Matrix.mulVec, dotProduct]
                have hj_pos : 0 < (M ^ u.length) r j * Matrix.mulVec (M ^ l) rep.final j :=
                  mul_pos hMpow_u hl
                have hle_sum : (M ^ u.length) r j * Matrix.mulVec (M ^ l) rep.final j ≤
                    ∑ s : Fin n, (M ^ u.length) r s * Matrix.mulVec (M ^ l) rep.final s :=
                  Finset.single_le_sum
                    (f := fun s ↦ (M ^ u.length) r s * Matrix.mulVec (M ^ l) rep.final s)
                    (fun s _ ↦ mul_nonneg (matrixPow_nonneg hM_nonneg u.length r s)
                      (mulVec_nonneg (matrixPow_nonneg hM_nonneg l) hnonneg.2.2 s))
                    (Finset.mem_univ j)
                exact lt_of_lt_of_le hj_pos hle_sum
      rw [Finset.sum_congr rfl fun r _ ↦ hterm_eq r]
      rw [sum_dite_mem_univ_equiv I_trim e₁ (fun x ↦
        rep.transition a i x.1 * rep₁.matrixWord u (e₁.symm x) (e₁.symm ⟨j, hj⟩))]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have hi_eq : ι₁ (e₁.symm ⟨i, hi⟩) = i := congrArg Subtype.val (e₁.apply_symm_apply ⟨i, hi⟩)
      simp only [rep₁, Equiv.symm_apply_apply, ι₁, hi_eq]
  have hrep₁_equiv : ∀ w : List A, rep₁.eval w = wordMeasure ν w := by
    intro w
    rw [← hrep w, eval_eq_sum, eval_eq_sum]
    have houter : ∀ i : Fin n,
        (∑ j : Fin n, rep.init i * rep.matrixWord w i j * rep.final j) =
          if hi : i ∈ I_trim then
            ∑ j : Fin n, rep.init i * rep.matrixWord w i j * rep.final j
          else 0 := by
      intro i
      by_cases hi : i ∈ I_trim
      · simp only [hi, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hl0 : rep.init i = 0
        · simp [hl0]
        · by_cases hw0 : rep.matrixWord w i j = 0
          · simp [hw0]
          · by_cases hg0 : rep.final j = 0
            · simp [hg0]
            · exfalso
              apply hi
              have hlpos : 0 < rep.init i := lt_of_le_of_ne (hnonneg.1 i) (Ne.symm hl0)
              have hwpos : 0 < rep.matrixWord w i j :=
                lt_of_le_of_ne (hnonneg.matrixWord_nonneg w i j) (Ne.symm hw0)
              have hgpos : 0 < rep.final j := lt_of_le_of_ne (hnonneg.2.2 j) (Ne.symm hg0)
              have hMpow_w : 0 < (M ^ w.length) i j := by
                dsimp only [M]
                rw [← sum_matrixWord_ofFn rep w.length, Matrix.sum_apply]
                let w_u : Fin w.length → A := fun idx ↦ w[idx.1]'idx.2
                have hw_eq : List.ofFn w_u = w := List.ofFn_getElem (xs := w)
                have hle : rep.matrixWord (List.ofFn w_u) i j ≤
                    ∑ w' : Fin w.length → A, rep.matrixWord (List.ofFn w') i j :=
                  Finset.single_le_sum (fun w' _ ↦ hnonneg.matrixWord_nonneg _ i j)
                    (Finset.mem_univ w_u)
                rw [hw_eq] at hle
                exact lt_of_lt_of_le hwpos hle
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, ⟨⟨0, by simp [hlpos]⟩, ⟨w.length, ?_⟩⟩⟩
              dsimp only [Matrix.mulVec, dotProduct]
              exact lt_of_lt_of_le (mul_pos hMpow_w hgpos)
                (Finset.single_le_sum (fun s _ ↦
                  mul_nonneg (matrixPow_nonneg hM_nonneg w.length i s) (hnonneg.2.2 s))
                  (Finset.mem_univ j))
    rw [Finset.sum_congr rfl fun i _ ↦ houter i]
    have houter_ite :
        (∑ i : Fin n, if _ : i ∈ I_trim then
          ∑ j : Fin n, rep.init i * rep.matrixWord w i j * rep.final j else 0) =
        ∑ i ∈ I_trim, ∑ j : Fin n, rep.init i * rep.matrixWord w i j * rep.final j := by
      have heq : (fun i : Fin n ↦ if _ : i ∈ I_trim then
          ∑ j : Fin n, rep.init i * rep.matrixWord w i j * rep.final j else 0) =
          fun i : Fin n ↦ if i ∈ I_trim then
          ∑ j : Fin n, rep.init i * rep.matrixWord w i j * rep.final j else 0 := by
        ext i; by_cases hi : i ∈ I_trim <;> simp [hi]
      rw [heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [houter_ite, ← Finset.sum_coe_sort I_trim, ← e₁.sum_comp]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have hi : ι₁ i' ∈ I_trim := (e₁ i').2
    have hinner : ∀ j : Fin n,
        rep.init (ι₁ i') * rep.matrixWord w (ι₁ i') j * rep.final j =
          if hj : j ∈ I_trim then
            rep.init (ι₁ i') * rep.matrixWord w (ι₁ i') j * rep.final j
          else 0 := by
      intro j
      by_cases hj : j ∈ I_trim
      · simp only [hj, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        by_cases hw0 : rep.matrixWord w (ι₁ i') j = 0
        · simp [hw0]
        · by_cases hg0 : rep.final j = 0
          · simp [hg0]
          · exfalso
            apply hj
            obtain ⟨⟨k, hk⟩, _⟩ := (Finset.mem_filter.mp hi).2
            have hwpos : 0 < rep.matrixWord w (ι₁ i') j :=
              lt_of_le_of_ne (hnonneg.matrixWord_nonneg w (ι₁ i') j) (Ne.symm hw0)
            have hgpos : 0 < rep.final j := lt_of_le_of_ne (hnonneg.2.2 j) (Ne.symm hg0)
            have hMpow_w : 0 < (M ^ w.length) (ι₁ i') j := by
              dsimp only [M]
              rw [← sum_matrixWord_ofFn rep w.length, Matrix.sum_apply]
              let w_u : Fin w.length → A := fun idx ↦ w[idx.1]'idx.2
              have hw_eq : List.ofFn w_u = w := List.ofFn_getElem (xs := w)
              have hle : rep.matrixWord (List.ofFn w_u) (ι₁ i') j ≤
                  ∑ w' : Fin w.length → A, rep.matrixWord (List.ofFn w') (ι₁ i') j :=
                Finset.single_le_sum (fun w' _ ↦ hnonneg.matrixWord_nonneg _ (ι₁ i') j)
                  (Finset.mem_univ w_u)
              rw [hw_eq] at hle
              exact lt_of_lt_of_le hwpos hle
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, ⟨⟨k + w.length, ?_⟩, ⟨0, by simp [hgpos]⟩⟩⟩
            rw [pow_add, ← Matrix.vecMul_vecMul]
            dsimp only [Matrix.vecMul, dotProduct]
            have hle_sum : Matrix.vecMul rep.init (M ^ k) (ι₁ i') * (M ^ w.length) (ι₁ i') j ≤
                ∑ s : Fin n, Matrix.vecMul rep.init (M ^ k) s * (M ^ w.length) s j :=
              Finset.single_le_sum
                (f := fun s ↦ Matrix.vecMul rep.init (M ^ k) s * (M ^ w.length) s j)
                (fun s _ ↦ mul_nonneg
                  (vecMul_nonneg hnonneg.1 (matrixPow_nonneg hM_nonneg k) s)
                  (matrixPow_nonneg hM_nonneg w.length s j)) (Finset.mem_univ (ι₁ i'))
            exact lt_of_lt_of_le (mul_pos hk hMpow_w) hle_sum
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
    have hinner_ite :
        (∑ j : Fin n, if _ : j ∈ I_trim then
          rep.init (ι₁ i') * rep.matrixWord w (ι₁ i') j * rep.final j else 0) =
        ∑ j ∈ I_trim, rep.init (ι₁ i') * rep.matrixWord w (ι₁ i') j * rep.final j := by
      have heq : (fun j : Fin n ↦ if _ : j ∈ I_trim then
          rep.init (ι₁ i') * rep.matrixWord w (ι₁ i') j * rep.final j else 0) =
          fun j : Fin n ↦ if j ∈ I_trim then
          rep.init (ι₁ i') * rep.matrixWord w (ι₁ i') j * rep.final j else 0 := by
        ext j; by_cases hj : j ∈ I_trim <;> simp [hj]
      rw [heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hinner_ite, ← Finset.sum_coe_sort I_trim, ← e₁.sum_comp]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hj : ι₁ j' ∈ I_trim := (e₁ j').2
    rw [heval_trim w (ι₁ i') (ι₁ j') hi hj]
    have hi_sym : e₁.symm ⟨ι₁ i', hi⟩ = i' := e₁.symm_apply_apply i'
    have hj_sym : e₁.symm ⟨ι₁ j', hj⟩ = j' := e₁.symm_apply_apply j'
    rw [hi_sym, hj_sym]
  -- Step 2: Right Cesàro eigenvector `γ'` on `rep₁`.
  let M₁ : Matrix (Fin n₁) (Fin n₁) ℝ := ∑ a : A, rep₁.transition a
  have hM₁_nonneg : ∀ i j, 0 ≤ M₁ i j := by
    intro i j
    dsimp only [M₁]
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun a _ ↦ hrep₁_nonneg.2.1 a i j
  have hreach₁ : ∀ i' : Fin n₁, ∃ k : ℕ, 0 < Matrix.vecMul rep₁.init (M₁ ^ k) i' := by
    intro i'
    obtain ⟨⟨k, hk⟩, _⟩ := (Finset.mem_filter.mp (e₁ i').2).2
    refine ⟨k, ?_⟩
    dsimp only [M] at hk
    rw [← sum_matrixWord_ofFn rep k] at hk
    simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply] at hk
    have hhk' : 0 < ∑ w : Fin k → A, ∑ i₀ : Fin n,
        rep.init i₀ * rep.matrixWord (List.ofFn w) i₀ (ι₁ i') := by
      have heq : (∑ i₀ : Fin n, rep.init i₀ *
          ∑ w : Fin k → A, rep.matrixWord (List.ofFn w) i₀ (ι₁ i')) =
          ∑ w : Fin k → A, ∑ i₀ : Fin n,
          rep.init i₀ * rep.matrixWord (List.ofFn w) i₀ (ι₁ i') := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rwa [← heq]
    obtain ⟨w, _, hw_pos⟩ := exists_pos_of_sum_pos Finset.univ _ hhk'
    obtain ⟨i₀, _, hi₀_pos⟩ := exists_pos_of_sum_pos Finset.univ _ hw_pos
    have hl0 : 0 < rep.init i₀ := pos_of_mul_pos_left hi₀_pos (hnonneg.matrixWord_nonneg _ _ _)
    have hev0 : 0 < rep.matrixWord (List.ofFn w) i₀ (ι₁ i') :=
      pos_of_mul_pos_right hi₀_pos (hnonneg.1 i₀)
    have hi₀_trim : i₀ ∈ I_trim := by
      obtain ⟨_, ⟨l, hl⟩⟩ := (Finset.mem_filter.mp (e₁ i').2).2
      have hMpow_w : 0 < (M ^ k) i₀ (ι₁ i') := by
        dsimp only [M]
        rw [← sum_matrixWord_ofFn rep k, Matrix.sum_apply]
        exact lt_of_lt_of_le hev0
          (Finset.single_le_sum (fun w' _ ↦ hnonneg.matrixWord_nonneg _ i₀ (ι₁ i'))
            (Finset.mem_univ w))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨⟨0, by simp [hl0]⟩, ⟨k + l, ?_⟩⟩⟩
      rw [pow_add, ← Matrix.mulVec_mulVec]
      dsimp only [Matrix.mulVec, dotProduct]
      have hle_sum : (M ^ k) i₀ (ι₁ i') * Matrix.mulVec (M ^ l) rep.final (ι₁ i') ≤
          ∑ s : Fin n, (M ^ k) i₀ s * Matrix.mulVec (M ^ l) rep.final s :=
        Finset.single_le_sum (f := fun s ↦ (M ^ k) i₀ s * Matrix.mulVec (M ^ l) rep.final s)
          (fun s _ ↦ mul_nonneg (matrixPow_nonneg hM_nonneg k i₀ s)
            (mulVec_nonneg (matrixPow_nonneg hM_nonneg l) hnonneg.2.2 s))
          (Finset.mem_univ (ι₁ i'))
      exact lt_of_lt_of_le (mul_pos hMpow_w hl) hle_sum
    have hev1 : 0 < rep₁.matrixWord (List.ofFn w) (e₁.symm ⟨i₀, hi₀_trim⟩) i' := by
      have heq := heval_trim (List.ofFn w) i₀ (ι₁ i') hi₀_trim (e₁ i').2
      have hsym : e₁.symm ⟨ι₁ i', (e₁ i').2⟩ = i' := e₁.symm_apply_apply i'
      rwa [heq, hsym] at hev0
    dsimp only [M₁]
    rw [← sum_matrixWord_ofFn rep₁ k]
    simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hlam_i0 : rep₁.init (e₁.symm ⟨i₀, hi₀_trim⟩) = rep.init i₀ :=
      congrArg rep.init (congrArg Subtype.val (e₁.apply_symm_apply ⟨i₀, hi₀_trim⟩))
    refine lt_of_lt_of_le (mul_pos hl0 hev1) ?_
    refine le_trans ?_ (Finset.single_le_sum
      (fun w' _ ↦ Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hrep₁_nonneg.1 s) (hrep₁_nonneg.matrixWord_nonneg _ s i'))
      (Finset.mem_univ w))
    rw [← hlam_i0]
    exact Finset.single_le_sum
      (fun s _ ↦ mul_nonneg (hrep₁_nonneg.1 s) (hrep₁_nonneg.matrixWord_nonneg _ s i'))
      (Finset.mem_univ (e₁.symm ⟨i₀, hi₀_trim⟩))
  have hdot_M₁pow : ∀ k : ℕ, dotProduct rep₁.init (Matrix.mulVec (M₁ ^ k) rep₁.final) = 1 := by
    intro k
    dsimp only [M₁]
    rw [← sum_matrixWord_ofFn rep₁ k]
    have hterm : ∀ w : Fin k → A,
        ∑ i : Fin n₁, rep₁.init i * ∑ j : Fin n₁, rep₁.matrixWord (List.ofFn w) i j *
          rep₁.final j = wordMeasure ν (List.ofFn w) := by
      intro w
      rw [← hrep₁_equiv (List.ofFn w), eval_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply]
    have h1 : ∀ i : Fin n₁,
        rep₁.init i * ∑ j : Fin n₁,
            (∑ w : Fin k → A, rep₁.matrixWord (List.ofFn w) i j) * rep₁.final j =
          ∑ w : Fin k → A, rep₁.init i *
            ∑ j : Fin n₁, rep₁.matrixWord (List.ofFn w) i j * rep₁.final j := by
      intro i
      have hinner : ∑ j : Fin n₁,
            (∑ w : Fin k → A, rep₁.matrixWord (List.ofFn w) i j) * rep₁.final j =
          ∑ w : Fin k → A, ∑ j : Fin n₁,
            rep₁.matrixWord (List.ofFn w) i j * rep₁.final j := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [hinner, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm,
      Finset.sum_congr rfl fun w _ ↦ hterm w]
    exact sum_wordMeasure_ofFn hν_inv k
  choose k_of hk_of using hreach₁
  let C_g : ℝ := (Finset.univ : Finset (Fin n₁)).sup'
    ⟨⟨0, hn₁_pos⟩, Finset.mem_univ _⟩ (fun i ↦ 1 / Matrix.vecMul rep₁.init (M₁ ^ k_of i) i)
  have hC_g_nonneg : 0 ≤ C_g := by
    have h0 := hk_of ⟨0, hn₁_pos⟩
    exact le_trans (by positivity) (Finset.le_sup'
      (fun i ↦ 1 / Matrix.vecMul rep₁.init (M₁ ^ k_of i) i)
      (Finset.mem_univ (⟨0, hn₁_pos⟩ : Fin n₁)))
  have hvec_g_bound : ∀ (t : ℕ) (i : Fin n₁),
      0 ≤ Matrix.mulVec (M₁ ^ t) rep₁.final i ∧ Matrix.mulVec (M₁ ^ t) rep₁.final i ≤ C_g := by
    intro t i
    refine ⟨?_, ?_⟩
    · dsimp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (matrixPow_nonneg hM₁_nonneg t i j) (hrep₁_nonneg.2.2 j)
    · have hc_pos : 0 < Matrix.vecMul rep₁.init (M₁ ^ k_of i) i := hk_of i
      have hle1 : Matrix.vecMul rep₁.init (M₁ ^ k_of i) i *
          Matrix.mulVec (M₁ ^ t) rep₁.final i ≤ 1 := by
        have hdot_le :
            Matrix.vecMul rep₁.init (M₁ ^ k_of i) i * Matrix.mulVec (M₁ ^ t) rep₁.final i ≤
              dotProduct (Matrix.vecMul rep₁.init (M₁ ^ k_of i))
                (Matrix.mulVec (M₁ ^ t) rep₁.final) :=
          Finset.single_le_sum
            (f := fun j ↦
              Matrix.vecMul rep₁.init (M₁ ^ k_of i) j * Matrix.mulVec (M₁ ^ t) rep₁.final j)
            (fun j _ ↦ mul_nonneg
              (vecMul_nonneg hrep₁_nonneg.1 (matrixPow_nonneg hM₁_nonneg (k_of i)) j)
              (mulVec_nonneg (matrixPow_nonneg hM₁_nonneg t) hrep₁_nonneg.2.2 j))
            (Finset.mem_univ i)
        calc Matrix.vecMul rep₁.init (M₁ ^ k_of i) i * Matrix.mulVec (M₁ ^ t) rep₁.final i
          _ ≤ dotProduct (Matrix.vecMul rep₁.init (M₁ ^ k_of i))
              (Matrix.mulVec (M₁ ^ t) rep₁.final) := hdot_le
          _ = dotProduct rep₁.init (Matrix.mulVec (M₁ ^ k_of i)
              (Matrix.mulVec (M₁ ^ t) rep₁.final)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
          _ = dotProduct rep₁.init (Matrix.mulVec (M₁ ^ (k_of i + t)) rep₁.final) := by
            rw [Matrix.mulVec_mulVec, ← pow_add]
          _ = 1 := hdot_M₁pow (k_of i + t)
      calc Matrix.mulVec (M₁ ^ t) rep₁.final i
        _ ≤ 1 / Matrix.vecMul rep₁.init (M₁ ^ k_of i) i := (le_div_iff₀' hc_pos).mpr hle1
        _ ≤ C_g := Finset.le_sup' (fun j ↦ 1 / Matrix.vecMul rep₁.init (M₁ ^ k_of j) j)
          (Finset.mem_univ i)
  obtain ⟨gam', phi_g, _, hgam'_bound, hgam'_fix, hgam'_tend⟩ :=
    exists_cesaro_fixedPoint (Matrix.mulVecLin M₁)
      (fun t ↦ Matrix.mulVec (M₁ ^ t) rep₁.final) C_g hC_g_nonneg hvec_g_bound
      (fun t ↦ by rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl)
  have hgam'_equiv : ∀ u : List A,
      dotProduct rep₁.init (Matrix.mulVec (rep₁.matrixWord u) gam') = wordMeasure ν u := by
    intro u
    have hstep_t : ∀ t : ℕ,
        dotProduct rep₁.init (Matrix.mulVec (rep₁.matrixWord u)
          (Matrix.mulVec (M₁ ^ t) rep₁.final)) = wordMeasure ν u := by
      intro t
      dsimp only [M₁]
      rw [← sum_matrixWord_ofFn rep₁ t, Matrix.mulVec_mulVec]
      have hterm : ∀ w : Fin t → A,
          ∑ i : Fin n₁, rep₁.init i *
            ∑ j : Fin n₁, (∑ r : Fin n₁,
              rep₁.matrixWord u i r *
                rep₁.matrixWord (List.ofFn w) r j) * rep₁.final j =
            wordMeasure ν (u ++ List.ofFn w) := by
        intro w
        rw [← hrep₁_equiv (u ++ List.ofFn w), eval_eq_sum]
        simp only [TauCeti.LinearRepresentation.matrixWord_append, Matrix.mul_apply,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun r _ ↦ by ring
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.sum_apply]
      have h1 : ∀ i : Fin n₁,
          (rep₁.init i * ∑ j : Fin n₁, (∑ r : Fin n₁,
            rep₁.matrixWord u i r *
              ∑ w : Fin t → A, rep₁.matrixWord (List.ofFn w) r j) * rep₁.final j) =
          ∑ w : Fin t → A, rep₁.init i * ∑ j : Fin n₁, (∑ r : Fin n₁,
            rep₁.matrixWord u i r *
              rep₁.matrixWord (List.ofFn w) r j) * rep₁.final j := by
        intro i
        have h2 : ∑ j : Fin n₁, (∑ r : Fin n₁,
              rep₁.matrixWord u i r *
                ∑ w : Fin t → A, rep₁.matrixWord (List.ofFn w) r j) * rep₁.final j =
            ∑ w : Fin t → A, ∑ j : Fin n₁, (∑ r : Fin n₁,
              rep₁.matrixWord u i r *
                rep₁.matrixWord (List.ofFn w) r j) * rep₁.final j := by
          have h3 : ∀ j : Fin n₁, (∑ r : Fin n₁,
                rep₁.matrixWord u i r *
                  ∑ w : Fin t → A, rep₁.matrixWord (List.ofFn w) r j) * rep₁.final j =
              ∑ w : Fin t → A, (∑ r : Fin n₁,
                rep₁.matrixWord u i r *
                  rep₁.matrixWord (List.ofFn w) r j) * rep₁.final j := by
            intro j
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_comm
          rw [Finset.sum_congr rfl fun j _ ↦ h3 j]
          exact Finset.sum_comm
        rw [h2, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm,
        Finset.sum_congr rfl fun w _ ↦ hterm w]
      exact sum_wordMeasure_append_ofFn hν_inv u t
    have havg_eq : ∀ K : ℕ,
        dotProduct rep₁.init (Matrix.mulVec (rep₁.matrixWord u)
          ((1 / ((K : ℝ) + 1)) • ∑ t ∈ Finset.range (K + 1),
            Matrix.mulVec (M₁ ^ t) rep₁.final)) = wordMeasure ν u := by
      intro K
      have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hrearr :
          dotProduct rep₁.init (Matrix.mulVec (rep₁.matrixWord u)
            ((1 / ((K : ℝ) + 1)) • ∑ t ∈ Finset.range (K + 1),
              Matrix.mulVec (M₁ ^ t) rep₁.final)) =
          (1 / ((K : ℝ) + 1)) * ∑ t ∈ Finset.range (K + 1),
            dotProduct rep₁.init (Matrix.mulVec (rep₁.matrixWord u)
              (Matrix.mulVec (M₁ ^ t) rep₁.final)) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          Matrix.mulVec_sum, dotProduct_sum]
      rw [hrearr, Finset.sum_congr rfl fun t _ ↦ hstep_t t]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    have hcont_f : Continuous (fun v : Fin n₁ → ℝ ↦
        dotProduct rep₁.init (Matrix.mulVec (rep₁.matrixWord u) v)) := by
      dsimp only [dotProduct, Matrix.mulVec]
      exact continuous_sum_fin _ _ fun i _ ↦
        continuous_const.mul (continuous_sum_fin _ _ fun j _ ↦
          continuous_const.mul (continuous_apply j))
    have htend_f := (hcont_f.tendsto gam').comp hgam'_tend
    have hconst : (fun v : Fin n₁ → ℝ ↦
          dotProduct rep₁.init (Matrix.mulVec (rep₁.matrixWord u) v)) ∘
        (fun r : ℕ ↦ (1 / ((phi_g r : ℝ) + 1)) • ∑ t ∈ Finset.range (phi_g r + 1),
          Matrix.mulVec (M₁ ^ t) rep₁.final) = fun _ ↦ wordMeasure ν u := by
      ext r
      exact havg_eq (phi_g r)
    rw [hconst] at htend_f
    exact tendsto_nhds_unique htend_f tendsto_const_nhds
  -- Restrict to positive coordinates of `gam'`.
  let I_pos : Finset (Fin n₁) := Finset.univ.filter fun i ↦ 0 < gam' i
  have hI_pos_ne : I_pos.Nonempty := by
    have h0 := hgam'_equiv []
    simp only [TauCeti.LinearRepresentation.matrixWord_nil, Matrix.one_mulVec, dotProduct,
      wordMeasure_nil hν_inv] at h0
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum0 : ∑ i : Fin n₁, rep₁.init i * gam' i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : ¬ 0 < gam' i := by
        intro hpos
        have hi : i ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        rw [hemp] at hi
        exact Finset.notMem_empty i hi
      have hγ0 : gam' i = 0 := le_antisymm (not_lt.mp hnot) (hgam'_bound i).1
      simp [hγ0]
    linarith
  let n₂ : ℕ := I_pos.card
  have hn₂_pos : 0 < n₂ := Finset.card_pos.mpr hI_pos_ne
  let e₂ : Fin n₂ ≃ I_pos := I_pos.equivFin.symm
  let ι₂ : Fin n₂ → Fin n₁ := fun i ↦ (e₂ i).1
  let γ₂ : Fin n₂ → ℝ := fun i ↦ gam' (ι₂ i)
  have hγ₂_pos : ∀ i : Fin n₂, 0 < γ₂ i := fun i ↦ (Finset.mem_filter.mp (e₂ i).2).2
  let rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ :=
    { init := fun i ↦ rep₁.init (ι₂ i)
      transition := fun a ↦ Matrix.of fun i j ↦ rep₁.transition a (ι₂ i) (ι₂ j)
      final := γ₂ }
  have hzero_col : ∀ (a : A) (i j : Fin n₁),
      gam' i = 0 → 0 < gam' j → rep₁.transition a i j = 0 := by
    intro a i j hi0 hjpos
    have hfix_i := congrFun hgam'_fix i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi0] at hfix_i
    have hprod0 : M₁ i j * gam' j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        mul_nonneg (hM₁_nonneg i r) (hgam'_bound r).1).mp hfix_i j (Finset.mem_univ j)
    have hM0 : M₁ i j = 0 := (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt hjpos)
    dsimp only [M₁] at hM0
    rw [Matrix.sum_apply] at hM0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hrep₁_nonneg.2.1 b i j).mp hM0 a
      (Finset.mem_univ a)
  have hcol0_of_gam0 : ∀ (v : List A) (r : Fin n₁),
      gam' r = 0 → Matrix.mulVec (rep₁.matrixWord v) gam' r = 0 := by
    intro v
    induction v with
    | nil => intro r hr; simpa using hr
    | cons b vs ihv =>
      intro r hr
      conv_lhs =>
        rw [TauCeti.LinearRepresentation.matrixWord_cons, ← Matrix.mulVec_mulVec, Matrix.mulVec]
        simp only [dotProduct]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hs0 : gam' s = 0
      · rw [ihv s hs0, mul_zero]
      · have hspos : 0 < gam' s := lt_of_le_of_ne (hgam'_bound s).1 (Ne.symm hs0)
        rw [hzero_col b r s hr hspos, zero_mul]
  have sum_dite_mem_univ : ∀ (s : Finset (Fin n₁)) (f : Fin n₁ → ℝ),
      (∑ i : Fin n₁, if _ : i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
    intro s f
    have heq : (fun i : Fin n₁ ↦ if _ : i ∈ s then f i else 0) =
        fun i : Fin n₁ ↦ if i ∈ s then f i else 0 := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcol_restrict : ∀ (w : List A) (i : Fin n₂),
      Matrix.mulVec (rep₁.matrixWord w) gam' (ι₂ i) =
        Matrix.mulVec (rep₂.matrixWord w) γ₂ i := by
    intro w
    induction w with
    | nil =>
      intro i
      simp [γ₂]
    | cons a u ih =>
      intro i
      conv_lhs =>
        rw [TauCeti.LinearRepresentation.matrixWord_cons, ← Matrix.mulVec_mulVec, Matrix.mulVec]
        simp only [dotProduct]
      have hterm : ∀ j : Fin n₁,
          rep₁.transition a (ι₂ i) j * Matrix.mulVec (rep₁.matrixWord u) gam' j =
            if hj : j ∈ I_pos then
              rep₁.transition a (ι₂ i) j * Matrix.mulVec (rep₁.matrixWord u) gam' j
            else 0 := by
        intro j
        by_cases hj : j ∈ I_pos
        · simp only [hj, ↓reduceDIte]
        · simp only [hj, ↓reduceDIte]
          have hj0 : gam' j = 0 :=
            le_antisymm (not_lt.mp fun hpos ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
              (hgam'_bound j).1
          rw [hcol0_of_gam0 u j hj0, mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum_dite_mem_univ]
      rw [← Finset.sum_coe_sort I_pos, ← e₂.sum_comp]
      conv_rhs =>
        rw [TauCeti.LinearRepresentation.matrixWord_cons, ← Matrix.mulVec_mulVec, Matrix.mulVec]
        simp only [dotProduct]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [ih j']
      rfl
  have hrep₂_equiv : ∀ u : List A, rep₂.eval u = wordMeasure ν u := by
    intro u
    rw [← hgam'_equiv u, eval_eq_dotProduct_colVec, colVec_def]
    simp only [dotProduct]
    have hterm : ∀ i : Fin n₁,
        rep₁.init i * Matrix.mulVec (rep₁.matrixWord u) gam' i =
          if hi : i ∈ I_pos then
            rep₁.init i * Matrix.mulVec (rep₁.matrixWord u) gam' i
          else 0 := by
      intro i
      by_cases hi : i ∈ I_pos
      · simp only [hi, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
        have hi0 : gam' i = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
            (hgam'_bound i).1
        rw [hcol0_of_gam0 u i hi0, mul_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, sum_dite_mem_univ]
    rw [← Finset.sum_coe_sort I_pos, ← e₂.sum_comp]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [hcol_restrict u i']
  have hM₂_fix : ∀ i : Fin n₂,
      ∑ j : Fin n₂, (∑ a : A, rep₂.transition a i j) * γ₂ j = γ₂ i := by
    intro i
    have hfix_i := congrFun hgam'_fix (ι₂ i)
    dsimp only [M₁] at hfix_i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply] at hfix_i
    have hterm : ∀ j : Fin n₁,
        (∑ a : A, rep₁.transition a (ι₂ i) j) * gam' j =
          if hj : j ∈ I_pos then (∑ a : A, rep₁.transition a (ι₂ i) j) * gam' j else 0 := by
      intro j
      by_cases hj : j ∈ I_pos
      · simp only [hj, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        have hj0 : gam' j = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
            (hgam'_bound j).1
        simp [hj0]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum_dite_mem_univ] at hfix_i
    rw [← Finset.sum_coe_sort I_pos, ← e₂.sum_comp] at hfix_i
    simpa [rep₂, γ₂] using hfix_i
  -- Step 3: Diagonal similarity `D_{i,i} = γ₂ i` + left Cesàro stationary vector `lam'`.
  let rep₃ : TauCeti.LinearRepresentation A (Fin n₂) ℝ :=
    { init := fun i ↦ rep₂.init i * γ₂ i
      transition := fun a ↦ Matrix.of fun i j ↦ (γ₂ i)⁻¹ * rep₂.transition a i j * γ₂ j
      final := fun _ ↦ 1 }
  have hrep₃_nonneg : IsNonnegRep rep₃ :=
    ⟨fun i ↦ mul_nonneg (hrep₁_nonneg.1 (ι₂ i)) (le_of_lt (hγ₂_pos i)),
      fun a i j ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt (hγ₂_pos i)))
        (hrep₁_nonneg.2.1 a (ι₂ i) (ι₂ j))) (le_of_lt (hγ₂_pos j)),
      fun _ ↦ zero_le_one⟩
  have heval₃ : ∀ (w : List A) (i j : Fin n₂),
      rep₃.matrixWord w i j =
        (γ₂ i)⁻¹ * rep₂.matrixWord w i j * γ₂ j := by
    intro w
    induction w with
    | nil =>
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [TauCeti.LinearRepresentation.matrixWord_nil, Matrix.one_apply, ↓reduceIte]
        rw [mul_one, inv_mul_cancel₀ (ne_of_gt (hγ₂_pos i))]
      · simp [hij]
    | cons a u ih =>
      intro i j
      simp only [TauCeti.LinearRepresentation.matrixWord_cons, Matrix.mul_apply, rep₃,
        Matrix.of_apply]
      rw [Finset.sum_congr rfl fun r _ ↦ by rw [ih r j]]
      calc ∑ r : Fin n₂,
            ((γ₂ i)⁻¹ * rep₂.transition a i r * γ₂ r) *
              ((γ₂ r)⁻¹ * rep₂.matrixWord u r j * γ₂ j)
        _ = (γ₂ i)⁻¹ * (∑ r : Fin n₂,
              rep₂.transition a i r * (γ₂ r * (γ₂ r)⁻¹) * rep₂.matrixWord u r j) * γ₂ j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (γ₂ i)⁻¹ * (∑ r : Fin n₂,
              rep₂.transition a i r * rep₂.matrixWord u r j) * γ₂ j := by
          congr 2
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_inv_cancel₀ (ne_of_gt (hγ₂_pos r)), mul_one]
  have hrep₃_equiv : ∀ w : List A, rep₃.eval w = wordMeasure ν w := by
    intro w
    rw [← hrep₂_equiv w, eval_eq_sum, eval_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heval₃ w i j]
    dsimp only [rep₃, rep₂]
    calc rep₁.init (ι₂ i) * γ₂ i * ((γ₂ i)⁻¹ * rep₂.matrixWord w i j * γ₂ j) * 1
      _ = rep₁.init (ι₂ i) * (γ₂ i * (γ₂ i)⁻¹) * rep₂.matrixWord w i j * γ₂ j := by
        ring
      _ = rep₁.init (ι₂ i) * rep₂.matrixWord w i j * γ₂ j := by
        rw [mul_inv_cancel₀ (ne_of_gt (hγ₂_pos i)), mul_one]
  let M₃ : Matrix (Fin n₂) (Fin n₂) ℝ := ∑ a : A, rep₃.transition a
  have hM₃_stoch : ProbabilityTheory.IsStochasticMatrix M₃ := by
    refine ⟨?_, ?_⟩
    · intro i j
      dsimp only [M₃]
      rw [Matrix.sum_apply]
      exact Finset.sum_nonneg fun a _ ↦ hrep₃_nonneg.2.1 a i j
    · intro i
      dsimp only [M₃]
      simp only [Matrix.sum_apply, rep₃, Matrix.of_apply]
      have hfac :
          (∑ j : Fin n₂, ∑ a : A, (γ₂ i)⁻¹ * rep₂.transition a i j * γ₂ j) =
            (γ₂ i)⁻¹ * ∑ j : Fin n₂, (∑ a : A, rep₂.transition a i j) * γ₂ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hfac, hM₂_fix i, inv_mul_cancel₀ (ne_of_gt (hγ₂_pos i))]
  have hlam₃_stoch : ProbabilityTheory.IsProbDist rep₃.init := by
    refine ⟨hrep₃_nonneg.1, ?_⟩
    have h0 := hrep₃_equiv []
    rw [eval_eq_sum, wordMeasure_nil hν_inv] at h0
    simp only [TauCeti.LinearRepresentation.matrixWord_nil, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, rep₃] at h0
    exact h0
  have hvec_l_stoch : ∀ t : ℕ, ProbabilityTheory.IsProbDist (Matrix.vecMul rep₃.init (M₃ ^ t)) := by
    intro t
    induction t with
    | zero => simpa using hlam₃_stoch
    | succ t ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [Matrix.vecMul, dotProduct]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ih.1 i) (hM₃_stoch.1 i j)
      · simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hM₃_stoch.2 i, mul_one]]
        exact ih.2
  obtain ⟨lam', phi_l, _, hlam'_bound, hlam'_fix, hlam'_tend⟩ :=
    exists_cesaro_fixedPoint (Matrix.vecMulLinear M₃)
      (fun t ↦ Matrix.vecMul rep₃.init (M₃ ^ t)) 1 zero_le_one
      (fun t i ↦ ⟨(hvec_l_stoch t).1 i, by
        have hle := Finset.single_le_sum (fun j _ ↦ (hvec_l_stoch t).1 j) (Finset.mem_univ i)
        linarith [(hvec_l_stoch t).2]⟩)
      (fun t ↦ by rw [pow_succ, ← Matrix.vecMul_vecMul]; rfl)
  have hlam'_stoch : ProbabilityTheory.IsProbDist lam' := by
    refine ⟨fun i ↦ (hlam'_bound i).1, ?_⟩
    have hsum_cont : Continuous (fun x : Fin n₂ → ℝ ↦ ∑ i : Fin n₂, x i) :=
      continuous_sum_fin _ _ fun i _ ↦ continuous_apply i
    have htend_s : Tendsto (fun r : ℕ ↦ ∑ i : Fin n₂,
        ((1 / ((phi_l r : ℝ) + 1)) • ∑ t ∈ Finset.range (phi_l r + 1),
          Matrix.vecMul rep₃.init (M₃ ^ t)) i) atTop (nhds (∑ i : Fin n₂, lam' i)) :=
      (hsum_cont.tendsto lam').comp hlam'_tend
    have hconst : (fun r : ℕ ↦ ∑ i : Fin n₂,
        ((1 / ((phi_l r : ℝ) + 1)) • ∑ t ∈ Finset.range (phi_l r + 1),
          Matrix.vecMul rep₃.init (M₃ ^ t)) i) = fun _ ↦ 1 := by
      ext r
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun t _ ↦ (hvec_l_stoch t).2]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [hconst] at htend_s
    exact tendsto_nhds_unique htend_s tendsto_const_nhds
  let rep_final : TauCeti.LinearRepresentation A (Fin n₂) ℝ :=
    { init := lam'
      transition := rep₃.transition
      final := fun _ ↦ 1 }
  have hfinal_equiv : ∀ u : List A, rep_final.eval u = wordMeasure ν u := by
    intro u
    have hstep_t : ∀ t : ℕ,
        dotProduct (Matrix.vecMul rep₃.init (M₃ ^ t)) (colVec rep₃ u) = wordMeasure ν u := by
      intro t
      have h1 : dotProduct (Matrix.vecMul rep₃.init (M₃ ^ t)) (colVec rep₃ u) =
          ∑ w : Fin t → A, rep₃.eval (List.ofFn w ++ u) := by
        dsimp only [M₃]
        rw [← sum_matrixWord_ofFn rep₃ t]
        simp only [dotProduct, Matrix.vecMul, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hswap_inner : ∀ i : Fin n₂,
            (∑ j : Fin n₂, ∑ w : Fin t → A,
              rep₃.init i * rep₃.matrixWord (List.ofFn w) i j * colVec rep₃ u j) =
            ∑ w : Fin t → A, ∑ j : Fin n₂,
              rep₃.init i * rep₃.matrixWord (List.ofFn w) i j * colVec rep₃ u j :=
          fun _ ↦ Finset.sum_comm
        rw [Finset.sum_congr rfl fun i _ ↦ hswap_inner i, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [eval_eq_dotProduct_colVec rep₃, colVec_append rep₃]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [h1]
      simp_rw [hrep₃_equiv]
      exact sum_wordMeasure_ofFn_append hν_inv t u
    have havg_eq : ∀ K : ℕ,
        dotProduct ((1 / ((K : ℝ) + 1)) • ∑ t ∈ Finset.range (K + 1),
          Matrix.vecMul rep₃.init (M₃ ^ t)) (colVec rep₃ u) = wordMeasure ν u := by
      intro K
      have hrearr :
          dotProduct ((1 / ((K : ℝ) + 1)) • ∑ t ∈ Finset.range (K + 1),
            Matrix.vecMul rep₃.init (M₃ ^ t)) (colVec rep₃ u) =
          (1 / ((K : ℝ) + 1)) * ∑ t ∈ Finset.range (K + 1),
            dotProduct (Matrix.vecMul rep₃.init (M₃ ^ t)) (colVec rep₃ u) := by
        simp only [dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrearr, Finset.sum_congr rfl fun t _ ↦ hstep_t t]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    have hcont_f : Continuous (fun x : Fin n₂ → ℝ ↦ dotProduct x (colVec rep₃ u)) := by
      dsimp only [dotProduct]
      exact continuous_sum_fin _ _ fun i _ ↦ (continuous_apply i).mul continuous_const
    have htend_f : Tendsto (fun r : ℕ ↦ dotProduct
        ((1 / ((phi_l r : ℝ) + 1)) • ∑ t ∈ Finset.range (phi_l r + 1),
          Matrix.vecMul rep₃.init (M₃ ^ t)) (colVec rep₃ u)) atTop
        (nhds (dotProduct lam' (colVec rep₃ u))) :=
      (hcont_f.tendsto lam').comp hlam'_tend
    have hconst : (fun r : ℕ ↦ dotProduct
        ((1 / ((phi_l r : ℝ) + 1)) • ∑ t ∈ Finset.range (phi_l r + 1),
          Matrix.vecMul rep₃.init (M₃ ^ t)) (colVec rep₃ u)) = fun _ ↦ wordMeasure ν u := by
      ext r
      exact havg_eq (phi_l r)
    rw [hconst] at htend_f
    rw [eval_eq_dotProduct_colVec rep_final]
    exact tendsto_nhds_unique htend_f tendsto_const_nhds
  exact ⟨n₂, rep_final, hn₂_pos,
    ⟨⟨hlam'_stoch.1, hrep₃_nonneg.2.1, fun _ ↦ zero_le_one⟩, hM₃_stoch, hlam'_stoch,
      fun _ ↦ rfl, hlam'_fix⟩, hfinal_equiv⟩

/-- Restricting a stochastic linear presentation `rep` to the positive support
`I_+ = {i | 0 < rep.init i}` yields an equivalent stochastic presentation with strictly positive
initial probabilities `0 < rep'.init i` for all `i`. -/
private lemma exists_posInit_of_stochasticPresentation {A : Type*} [Fintype A] {m : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin m) ℝ) (hst : IsStochasticPresentation rep) :
    ∃ (n' : ℕ) (rep' : TauCeti.LinearRepresentation A (Fin n') ℝ),
      0 < n' ∧ IsStochasticPresentation rep' ∧ (∀ i : Fin n', 0 < rep'.init i) ∧
        ∀ w : List A, rep'.eval w = rep.eval w := by
  classical
  rcases hst with ⟨hnonneg, hM_stoch, hinit_prob, hfinal_one, hinit_stat⟩
  let M : Matrix (Fin m) (Fin m) ℝ := ∑ a : A, rep.transition a
  let I_plus : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < rep.init i
  obtain ⟨i₀, hi₀⟩ := hinit_prob.exists_pos
  have hI_ne : I_plus.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let n' : ℕ := I_plus.card
  have hn' : 0 < n' := Finset.card_pos.mpr hI_ne
  let e : Fin n' ≃ I_plus := I_plus.equivFin.symm
  let ι : Fin n' → Fin m := fun i ↦ (e i).1
  let rep' : TauCeti.LinearRepresentation A (Fin n') ℝ :=
    { init := fun i ↦ rep.init (ι i)
      transition := fun a ↦ Matrix.of fun i j ↦ rep.transition a (ι i) (ι j)
      final := fun _ ↦ 1 }
  have hinit_pos : ∀ i : Fin n', 0 < rep'.init i :=
    fun i ↦ (Finset.mem_filter.mp (e i).2).2
  have hinit_zero_of_notMem : ∀ j : Fin m, j ∉ I_plus → rep.init j = 0 := by
    intro j hj
    have hnot : ¬ 0 < rep.init j := fun hpos ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (hnonneg.1 j)
  have hM_zero : ∀ i j : Fin m, 0 < rep.init i → j ∉ I_plus → M i j = 0 := by
    intro i j hipos hj
    have hj0 : rep.init j = 0 := hinit_zero_of_notMem j hj
    have hstat_j : ∑ r : Fin m, rep.init r * M r j = 0 := by
      simpa [M, Matrix.vecMul, dotProduct, hj0, Matrix.sum_apply] using congrFun hinit_stat j
    have hprod0 : rep.init i * M i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        mul_nonneg (hnonneg.1 r) (hM_stoch.nonneg r j)).mp hstat_j i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hipos)
  have htrans_zero : ∀ (a : A) (i j : Fin m),
      0 < rep.init i → j ∉ I_plus → rep.transition a i j = 0 := by
    intro a i j hipos hj
    have hM0 : M i j = 0 := hM_zero i j hipos hj
    dsimp only [M] at hM0
    rw [Matrix.sum_apply] at hM0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnonneg.2.1 b i j).mp hM0 a
      (Finset.mem_univ a)
  have hnonneg' : IsNonnegRep rep' :=
    ⟨fun i ↦ hnonneg.1 (ι i), fun a i j ↦ hnonneg.2.1 a (ι i) (ι j), fun _ ↦ zero_le_one⟩
  have hinit_prob' : ProbabilityTheory.IsProbDist rep'.init := by
    refine ⟨hnonneg'.1, ?_⟩
    dsimp only [rep']
    rw [e.sum_comp (fun x : I_plus ↦ rep.init x.1), Finset.sum_coe_sort I_plus]
    rw [Finset.sum_subset (Finset.subset_univ I_plus) fun j _ hj ↦ hinit_zero_of_notMem j hj]
    exact hinit_prob.sum_eq_one
  have hM'_stoch : ProbabilityTheory.IsStochasticMatrix (∑ a : A, rep'.transition a) := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.sum_apply]
      exact Finset.sum_nonneg fun a _ ↦ hnonneg'.2.1 a i j
    · simp only [Matrix.sum_apply, rep', Matrix.of_apply]
      have hcomm : ∀ j : Fin n', (∑ a : A, rep.transition a (ι i) (ι j)) = M (ι i) (ι j) :=
        fun j ↦ (Matrix.sum_apply (ι i) (ι j) Finset.univ rep.transition).symm
      rw [Finset.sum_congr rfl fun j _ ↦ hcomm j]
      rw [e.sum_comp (fun x : I_plus ↦ M (ι i) x.1), Finset.sum_coe_sort I_plus]
      rw [Finset.sum_subset (Finset.subset_univ I_plus) fun j _ hj ↦
        hM_zero (ι i) j (hinit_pos i) hj]
      exact hM_stoch.row_sum (ι i)
  have hstat' : ProbabilityTheory.IsStationaryMeasure (∑ a : A, rep'.transition a) rep'.init := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, rep', Matrix.of_apply]
    have hterm : ∀ i : Fin n',
        rep.init (ι i) * (∑ a : A, rep.transition a (ι i) (ι j)) =
          rep.init (ι i) * M (ι i) (ι j) := fun i ↦ by
      congr 1
      exact (Matrix.sum_apply (ι i) (ι j) Finset.univ rep.transition).symm
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    rw [e.sum_comp (fun x : I_plus ↦ rep.init x.1 * M x.1 (ι j)),
      Finset.sum_coe_sort I_plus (fun i ↦ rep.init i * M i (ι j))]
    rw [Finset.sum_subset (Finset.subset_univ I_plus) fun i _ hi ↦ by
      simp [hinit_zero_of_notMem i hi]]
    simpa [M, Matrix.vecMul, dotProduct, Matrix.sum_apply] using congrFun hinit_stat (ι j)
  have hevalVec_zero : ∀ (w : List A) (j : Fin m), j ∉ I_plus → rep.evalVec w j = 0 := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro j hj
      simpa using hinit_zero_of_notMem j hj
    | append_singleton w a ih =>
      intro j hj
      rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ I_plus
      · have hipos : 0 < rep.init i := (Finset.mem_filter.mp hi).2
        rw [htrans_zero a i j hipos hj, mul_zero]
      · rw [ih i hi, zero_mul]
  have hevalVec_eq : ∀ (w : List A) (j : Fin n'), rep'.evalVec w j = rep.evalVec w (ι j) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro j
      rfl
    | append_singleton w a ih =>
      intro j
      rw [evalVec_append_vecMul, evalVec_append_vecMul,
        TauCeti.LinearRepresentation.matrixWord_singleton,
        TauCeti.LinearRepresentation.matrixWord_singleton]
      simp only [Matrix.vecMul, dotProduct, rep', Matrix.of_apply]
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [ih i]]
      rw [e.sum_comp (fun x : I_plus ↦ rep.evalVec w x.1 * rep.transition a x.1 (ι j)),
        Finset.sum_coe_sort I_plus (fun i ↦ rep.evalVec w i * rep.transition a i (ι j))]
      exact Finset.sum_subset (Finset.subset_univ I_plus) fun i _ hi ↦ by
        rw [hevalVec_zero w i hi, zero_mul]
  have heval_eq : ∀ w : List A, rep'.eval w = rep.eval w := by
    intro w
    rw [TauCeti.LinearRepresentation.eval_def, TauCeti.LinearRepresentation.eval_def]
    simp only [dotProduct, rep', mul_one]
    rw [Finset.sum_congr rfl fun i _ ↦ hevalVec_eq w i]
    rw [e.sum_comp (fun x : I_plus ↦ rep.evalVec w x.1), Finset.sum_coe_sort I_plus]
    have heq_rhs : ∑ i : Fin m, rep.evalVec w i * rep.final i = ∑ i : Fin m, rep.evalVec w i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hfinal_one i, mul_one]
    rw [heq_rhs]
    exact Finset.sum_subset (Finset.subset_univ I_plus) fun i _ hi ↦ hevalVec_zero w i hi
  exact ⟨n', rep', hn', ⟨hnonneg', hM'_stoch, hinit_prob', fun _ ↦ rfl, hstat'⟩,
    hinit_pos, heval_eq⟩

/-- Strictly-positive-initial stochastic normalization of Theorem 3.1:
every non-negative linear representation of a shift-invariant probability measure `ν` admits an
equivalent stochastic presentation `(λ', φ', 1)` satisfying `0 < λ'_i` for every index `i`. -/
theorem exists_posInit_stochasticPresentation_of_nonneg {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {ν : Measure Y} (hν_inv : IsShiftInvariantMeasure Y ν)
    {n : ℕ} (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (hnonneg : IsNonnegRep rep)
    (hrep : ∀ w : List A, rep.eval w = wordMeasure ν w) :
    ∃ (n' : ℕ) (rep' : TauCeti.LinearRepresentation A (Fin n') ℝ),
      0 < n' ∧ IsStochasticPresentation rep' ∧ (∀ i : Fin n', 0 < rep'.init i) ∧
        ∀ w : List A, rep'.eval w = wordMeasure ν w := by
  obtain ⟨n₂, rep₂, _, hst₂, heval₂⟩ :=
    exists_stochasticPresentation_of_nonneg hν_inv rep hnonneg hrep
  obtain ⟨n', rep', hn', hst', hpos', heval'⟩ :=
    exists_posInit_of_stochasticPresentation rep₂ hst₂
  exact ⟨n', rep', hn', hst', hpos', fun w ↦ (heval' w).trans (heval₂ w)⟩

end StochasticNormalization

end Papers.arxiv_2604_11212
