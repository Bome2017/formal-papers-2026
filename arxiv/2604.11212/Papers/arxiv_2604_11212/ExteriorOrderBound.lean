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

public import Papers.arxiv_2604_11212.MarkovCriterion
public import Papers.arxiv_2604_11212.TheoremHP
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exterior-Algebra Markov Order Bound and Rank-`r` Generalization

This module formalizes Section 5 of Marie-Pierre Béal, Vincent
Jugé, Eugene Gilburg, Jean Mairesse, and Dominique Perrin, *Sofic measures* (`arXiv:2604.11212` v2)
using `exteriorPower` from `Mathlib` and `TauCeti`, under standard Lean axioms only:

* **Lemma 5.2 (`\label{lemma.exterior}`, lines 714–725)**:
  `exteriorPower_map_eq_zero_iff_finrank_range_lt`, `matrix_exteriorPowerMap_eq_zero_iff_rank_lt`,
  and `matrix_exteriorPowerMap_succ_eq_zero_iff_rank_le`.
* **Exterior-algebra rank-drop bound (lines 728–743, 755–767)**: `prod_rank_lt_choose_of_exists`.
* **Theorem 5.1 (`\label{theoremNew2}`, lines 689–692)**: `theoremNew2_rank`, `theoremNew2`,
  `theoremNew2_max`, and `theoremNew2_dim_one`.
* **Repaired Theorem 5.3 (`\label{theoremRankr}`, lines 747–767; `n.choose (r + 1)` for `rank ≤ r`,
  `n.choose r` for `rank < r`)**: `IsKStepOfRank`, `isKStepOfRank_iff_of_reduced`,
  `isKStepOfRank_one_iff_isKStepMarkov`, `theoremRankr_ge`, `theoremRankr`, `theoremRankr_strict`.
* **Stochastic presentations**: `exists_soficMeasureUnrestricted_of_isStochasticPresentation`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_11212

open MeasureTheory SymbolicDynamics.FullShift

/-! ### 1. Exterior-Power Rank Characterization (Lemma 5.2) -/

section LemmaExterior

/-- **Lemma 5.2 (`\label{lemma.exterior}`, linear-map version)**: the `r`-th exterior power
`exteriorPower.map r f` of a linear map `f : V →ₗ[K] W` out of a finite-dimensional vector space
vanishes if and only if the rank `finrank K (LinearMap.range f)` is strictly less than `r`. -/
theorem exteriorPower_map_eq_zero_iff_finrank_range_lt {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module.Finite K V]
    (f : V →ₗ[K] W) (r : ℕ) :
    exteriorPower.map r f = 0 ↔ Module.finrank K (LinearMap.range f) < r := by
  classical
  constructor
  · intro hzero
    by_contra hge
    push Not at hge
    let b := Module.finBasis K (LinearMap.range f)
    let u : Fin r → LinearMap.range f := fun i ↦ b (Fin.castLE hge i)
    let v : Fin r → V := fun i ↦ Classical.choose (u i).2
    have hfv : f ∘ v = fun i ↦ (u i : W) := by
      funext i
      exact Classical.choose_spec (u i).2
    have hu_li : LinearIndependent K u :=
      b.linearIndependent.comp (Fin.castLE hge) (Fin.castLE_injective hge)
    have hfv_li : LinearIndependent K (f ∘ v) := by
      rw [hfv]
      exact hu_li.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
    have hne : exteriorPower.ιMulti K r (f ∘ v) ≠ 0 :=
      (exteriorPower.ιMulti_ne_zero_iff (f ∘ v)).mpr hfv_li
    have heq : exteriorPower.map r f (exteriorPower.ιMulti K r v) = 0 := by
      rw [hzero, LinearMap.zero_apply]
    rw [exteriorPower.map_apply_ιMulti] at heq
    exact hne heq
  · intro hlt
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun v ↦ ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply,
      exteriorPower.map_apply_ιMulti]
    exact Submodule.ιMulti_eq_zero_of_finrank_lt (LinearMap.range f) Finset.univ
      (by simpa using hlt) (fun i _ ↦ ⟨v i, rfl⟩)

/-- **Lemma 5.2 (`\label{lemma.exterior}`, matrix version)**: for a matrix `M` over a field `K`,
the `r`-th exterior power `exteriorPower.map r M.mulVecLin` vanishes if and only if
`M.rank < r`. -/
theorem matrix_exteriorPowerMap_eq_zero_iff_rank_lt {K : Type*} [Field K] {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) K) (r : ℕ) :
    exteriorPower.map r M.mulVecLin = 0 ↔ M.rank < r := by
  simpa [Matrix.rank] using exteriorPower_map_eq_zero_iff_finrank_range_lt M.mulVecLin r

/-- **Lemma 5.2 (`\label{lemma.exterior}`, `≤ r` form)**: `exteriorPower.map (r + 1) M.mulVecLin`
vanishes if and only if `M.rank ≤ r`. -/
theorem matrix_exteriorPowerMap_succ_eq_zero_iff_rank_le {K : Type*} [Field K] {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) K) (r : ℕ) :
    exteriorPower.map (r + 1) M.mulVecLin = 0 ↔ M.rank ≤ r := by
  rw [matrix_exteriorPowerMap_eq_zero_iff_rank_lt, Nat.lt_succ_iff]

end LemmaExterior

/-! ### 2. Exterior-Algebra Matrix-Semigroup Rank-Drop Bound -/

section ExteriorRankDrop

/-- Functoriality of `exteriorPower.map r` on list products of square matrices. -/
private lemma exteriorPower_map_listProd_append {K : Type*} [Field K] {n r : ℕ}
    (u v : List (Matrix (Fin n) (Fin n) K)) :
    exteriorPower.map r (u ++ v).prod.mulVecLin =
      exteriorPower.map r u.prod.mulVecLin ∘ₗ exteriorPower.map r v.prod.mulVecLin := by
  rw [List.prod_append, Matrix.mulVecLin_mul, exteriorPower.map_comp]

/-- **Exterior-algebra matrix-semigroup rank-drop bound**: if `S` is a set of `n × n` matrices over
a field `K` and there exists `k` such that every product of `k` matrices in `S` has rank `< r`,
then every product of length at least `n.choose r` from `S` has rank `< r`. -/
theorem prod_rank_lt_choose_of_exists {K : Type*} [Field K] {n r : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) K))
    (hdrop : ∃ k : ℕ, ∀ w : List (Matrix (Fin n) (Fin n) K),
      w.length = k → (∀ M ∈ w, M ∈ S) → w.prod.rank < r) :
    ∀ w : List (Matrix (Fin n) (Fin n) K),
      n.choose r ≤ w.length → (∀ M ∈ w, M ∈ S) → w.prod.rank < r := by
  classical
  let k₀ : ℕ := Nat.find hdrop
  have hk₀ : ∀ w : List (Matrix (Fin n) (Fin n) K),
      w.length = k₀ → (∀ M ∈ w, M ∈ S) → w.prod.rank < r := Nat.find_spec hdrop
  let R : ℕ → Submodule K (⋀[K]^r (Fin n → K)) := fun j ↦
    ⨅ w : {w : List (Matrix (Fin n) (Fin n) K) // w.length = j ∧ ∀ M ∈ w, M ∈ S},
      LinearMap.ker (exteriorPower.map r w.1.prod.mulVecLin)
  have hmem_R : ∀ (j : ℕ) (x : ⋀[K]^r (Fin n → K)),
      x ∈ R j ↔ ∀ w : List (Matrix (Fin n) (Fin n) K),
        w.length = j → (∀ M ∈ w, M ∈ S) → exteriorPower.map r w.prod.mulVecLin x = 0 := by
    intro j x
    simp only [R, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, and_imp]
  have hR_mono : ∀ j : ℕ, R j ≤ R (j + 1) := by
    intro j x hx
    rw [hmem_R] at hx ⊢
    intro w hw_len hw_mem
    cases w with
    | nil => simp at hw_len
    | cons M u =>
      have hu_len : u.length = j := by simp at hw_len; omega
      have hu_mem : ∀ N ∈ u, N ∈ S := fun N hN ↦ hw_mem N (List.mem_cons_of_mem M hN)
      have hxu : exteriorPower.map r u.prod.mulVecLin x = 0 := hx u hu_len hu_mem
      rw [List.prod_cons, Matrix.mulVecLin_mul, exteriorPower.map_comp, LinearMap.comp_apply,
        hxu, map_zero]
  have hR_lt : ∀ j : ℕ, j < k₀ → R j < R (j + 1) := by
    intro j hj
    refine lt_of_le_of_ne (hR_mono j) fun heq ↦ ?_
    have hk₀_pred : k₀ - 1 < k₀ := by omega
    refine Nat.find_min hdrop hk₀_pred fun w hw_len hw_mem ↦ ?_
    rw [← matrix_exteriorPowerMap_eq_zero_iff_rank_lt]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.zero_apply]
    let u := w.take j
    let v := w.drop j
    have hu_len : u.length = j := by
      simp only [u, List.length_take, hw_len]
      omega
    have hv_len : v.length = k₀ - (j + 1) := by
      simp only [v, List.length_drop, hw_len]
      omega
    have hu_mem : ∀ M ∈ u, M ∈ S := fun M hM ↦ hw_mem M (List.mem_of_mem_take hM)
    have hv_mem : ∀ M ∈ v, M ∈ S := fun M hM ↦ hw_mem M (List.mem_of_mem_drop hM)
    have hvx_mem : exteriorPower.map r v.prod.mulVecLin x ∈ R (j + 1) := by
      rw [hmem_R]
      intro t ht_len ht_mem
      have htv_len : (t ++ v).length = k₀ := by
        simp only [List.length_append, ht_len, hv_len]
        omega
      have htv_mem : ∀ M ∈ t ++ v, M ∈ S := fun M hM ↦ by
        rcases List.mem_append.mp hM with h | h
        · exact ht_mem M h
        · exact hv_mem M h
      have hzero : exteriorPower.map r (t ++ v).prod.mulVecLin = 0 :=
        (matrix_exteriorPowerMap_eq_zero_iff_rank_lt _ r).mpr (hk₀ (t ++ v) htv_len htv_mem)
      rw [exteriorPower_map_listProd_append] at hzero
      exact LinearMap.congr_fun hzero x
    rw [← heq, hmem_R] at hvx_mem
    have hzero_uv := hvx_mem u hu_len hu_mem
    have hw_eq : u ++ v = w := List.take_append_drop j w
    rw [← hw_eq, exteriorPower_map_listProd_append, LinearMap.comp_apply]
    exact hzero_uv
  have hfinrank_ge : ∀ j : ℕ, j ≤ k₀ → j ≤ Module.finrank K (R j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj_lt : j < k₀ := by omega
      have h1 : j ≤ Module.finrank K (R j) := ih (by omega)
      have h2 : Module.finrank K (R j) < Module.finrank K (R (j + 1)) :=
        Submodule.finrank_lt_finrank_of_lt (hR_lt j hj_lt)
      omega
  have hk₀_le : k₀ ≤ n.choose r := by
    calc k₀
        ≤ Module.finrank K (R k₀) := hfinrank_ge k₀ le_rfl
      _ ≤ Module.finrank K (⋀[K]^r (Fin n → K)) := Submodule.finrank_le (R k₀)
      _ = (Module.finrank K (Fin n → K)).choose r := exteriorPower.finrank_eq K (Fin n → K) r
      _ = n.choose r := by rw [Module.finrank_fin_fun]
  intro w hw_len hw_mem
  have hk₀_le_w : k₀ ≤ w.length := hk₀_le.trans hw_len
  let u := w.take k₀
  let v := w.drop k₀
  have hu_len : u.length = k₀ := by
    simp only [u, List.length_take]
    omega
  have hu_mem : ∀ M ∈ u, M ∈ S := fun M hM ↦ hw_mem M (List.mem_of_mem_take hM)
  have hu_zero : exteriorPower.map r u.prod.mulVecLin = 0 :=
    (matrix_exteriorPowerMap_eq_zero_iff_rank_lt _ r).mpr (hk₀ u hu_len hu_mem)
  rw [← matrix_exteriorPowerMap_eq_zero_iff_rank_lt, ← List.take_append_drop k₀ w,
    exteriorPower_map_listProd_append, hu_zero, LinearMap.zero_comp]

/-- Multiplicative evaluation `rep.matrixWord w` agrees with `(w.map rep.transition).prod`. -/
private lemma matrixWord_eq_map_prod {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (w : List A) :
    rep.matrixWord w = (w.map rep.transition).prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- Applying `prod_rank_lt_choose_of_exists` to the transition matrices of a linear
representation `rep`. -/
private lemma matrixWord_rank_lt_choose_of_exists {A : Type*} {n r : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hk : ∃ k : ℕ, ∀ w : List A, w.length = k → (rep.matrixWord w).rank < r) :
    ∀ w : List A, n.choose r ≤ w.length → (rep.matrixWord w).rank < r := by
  classical
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := Set.range rep.transition
  have hdrop : ∃ k : ℕ, ∀ ms : List (Matrix (Fin n) (Fin n) ℝ),
      ms.length = k → (∀ M ∈ ms, M ∈ S) → ms.prod.rank < r := by
    obtain ⟨k, hk⟩ := hk
    refine ⟨k, fun ms hms_len hms_mem ↦ ?_⟩
    have hex : ∀ i : Fin ms.length, ∃ a : A, rep.transition a = ms[i.1] := fun i ↦
      hms_mem ms[i.1] (List.getElem_mem i.2)
    let w : List A := List.ofFn fun i : Fin ms.length ↦ Classical.choose (hex i)
    have hw_map : w.map rep.transition = ms := by
      refine List.ext_getElem (by simp [w]) fun i hi₁ hi₂ ↦ ?_
      simp only [w, List.getElem_map, List.getElem_ofFn]
      exact Classical.choose_spec (hex ⟨i, hi₂⟩)
    have hw_len : w.length = k := by simp [w, hms_len]
    rw [← hw_map, ← matrixWord_eq_map_prod]
    exact hk w hw_len
  intro w hw_len
  rw [matrixWord_eq_map_prod]
  exact prod_rank_lt_choose_of_exists S hdrop (w.map rep.transition) (by simpa using hw_len)
    (fun M hM ↦ by
      rcases List.mem_map.mp hM with ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩)

end ExteriorRankDrop

/-! ### 3. Sharp `n.choose 2` Markov Order Bound (Theorem 5.1) -/

section TheoremNew2

/-- **Theorem 5.1 (`\label{theoremNew2}`, matrix-rank form)**: if a linear representation
of dimension `n` has all word matrices of some length `k` of rank at most `1`, then every word
matrix of length at least `n.choose 2` has rank at most `1`. -/
theorem theoremNew2_rank {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hk : ∃ k : ℕ, ∀ w : List A, w.length = k → (rep.matrixWord w).rank ≤ 1) :
    ∀ w : List A, n.choose 2 ≤ w.length → (rep.matrixWord w).rank ≤ 1 := by
  have hk_lt : ∃ k : ℕ, ∀ w : List A, w.length = k → (rep.matrixWord w).rank < 2 := by
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, fun w hw ↦ Nat.lt_succ_of_le (hk w hw)⟩
  intro w hw
  exact Nat.lt_succ_iff.mp (matrixWord_rank_lt_choose_of_exists rep hk_lt w hw)

/-- **Theorem 5.1**: if an invariant sofic measure `μ` with minimal
(reduced) linear representation of dimension `n ≥ 2` is `k`-step Markov for some `k ≥ 1`, then
`μ` is `n.choose 2`-step Markov. -/
theorem theoremNew2 {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    {n : ℕ} (hn : 2 ≤ n) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w)
    {k : ℕ} (hk : 1 ≤ k) (hmarkov : IsKStepMarkovMeasureUnrestricted Y μ k) :
    IsKStepMarkovMeasureUnrestricted Y μ (n.choose 2) := by
  have hn_pos : 0 < n := by omega
  have hk_pos : 0 < k := by omega
  have hrank_k := (theoremHolland hμ hn_pos rep hred hrep hk_pos).mp hmarkov
  have hpos_choose : 0 < n.choose 2 := Nat.choose_pos hn
  refine (theoremHolland hμ hn_pos rep hred hrep hpos_choose).mpr fun w hw ↦ ?_
  exact theoremNew2_rank rep ⟨k, hrank_k⟩ w hw.ge

/-- **Theorem 5.1 (`n ≥ 1` unified form)**: if an invariant sofic measure `μ` with reduced linear
representation of dimension `n ≥ 1` is `k`-step Markov for some `k ≥ 1`, then `μ` is
`max 1 (n.choose 2)`-step Markov. -/
theorem theoremNew2_max {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    {n : ℕ} (hn : 1 ≤ n) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w)
    {k : ℕ} (hk : 1 ≤ k) (hmarkov : IsKStepMarkovMeasureUnrestricted Y μ k) :
    IsKStepMarkovMeasureUnrestricted Y μ (max 1 (n.choose 2)) := by
  have hn_pos : 0 < n := by omega
  have hk_pos : 0 < k := by omega
  have hrank_k := (theoremHolland hμ hn_pos rep hred hrep hk_pos).mp hmarkov
  have hpos_max : 0 < max 1 (n.choose 2) := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  refine (theoremHolland hμ hn_pos rep hred hrep hpos_max).mpr fun w hw ↦ ?_
  exact theoremNew2_rank rep ⟨k, hrank_k⟩ w (hw ▸ le_max_right 1 (n.choose 2))

/-- **Theorem 5.1 (`n = 1` case)**: every invariant sofic measure admitting a `1`-dimensional
reduced linear representation is automatically `1`-step Markov. -/
theorem theoremNew2_dim_one {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    (rep : TauCeti.LinearRepresentation A (Fin 1) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w) :
    IsOneStepMarkovMeasureUnrestricted Y μ := by
  refine (theoremHolland_one hμ Nat.one_pos rep hred hrep).mpr fun a ↦ ?_
  simpa [Matrix.rank] using Submodule.finrank_le (LinearMap.range (rep.transition a).mulVecLin)

end TheoremNew2

/-! ### 4. `k`-Step Measures of Rank `r` and Repaired Theorem 5.3 -/

section TheoremRankr

/-- A probability measure `μ` on a subshift `Y` is **`k`-step of rank `r`** if it admits a reduced
linear representation in which every word matrix `φ(w)` of length `k` has rank at most `r`. -/
@[expose] def IsKStepOfRank {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (Y : Subshift A ℤ) (μ : Measure Y) (k r : ℕ) : Prop :=
  ∃ (n : ℕ) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ),
    IsReducedRep rep ∧ (∀ w : List A, rep.eval w = wordMeasure μ w) ∧
      ∀ w : List A, w.length = k → (rep.matrixWord w).rank ≤ r

/-- Definitional unfolding lemma for `IsKStepOfRank`. -/
theorem isKStepOfRank_def {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (Y : Subshift A ℤ) (μ : Measure Y) (k r : ℕ) :
    IsKStepOfRank Y μ k r =
      ∃ (n : ℕ) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ),
        IsReducedRep rep ∧ (∀ w : List A, rep.eval w = wordMeasure μ w) ∧
          ∀ w : List A, w.length = k → (rep.matrixWord w).rank ≤ r := rfl

/-- Representation independence of `IsKStepOfRank`: for any fixed reduced linear representation
`rep` of `μ`, `μ` is `k`-step of rank `r` if and only if every length-`k` word matrix of `rep` has
rank at most `r`. -/
theorem isKStepOfRank_iff_of_reduced {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {Y : Subshift A ℤ} {μ : Measure Y}
    {n : ℕ} (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w)
    (k r : ℕ) :
    IsKStepOfRank Y μ k r ↔ ∀ w : List A, w.length = k → (rep.matrixWord w).rank ≤ r := by
  constructor
  · rintro ⟨n', rep', hred', hrep', hrank'⟩ w hw
    have hequiv : EquivalentRep rep' rep := by
      ext u
      rw [hrep' u, hrep u]
    obtain ⟨rfl, P, rfl⟩ := reduced_unique_iso hred' hred hequiv
    rw [conjGLRep_matrixWord_rank]
    exact hrank' w hw
  · intro hrank
    exact ⟨n, rep, hred, hrep, hrank⟩

/-- Any linear representation of an invariant sofic probability measure has positive dimension. -/
private lemma pos_dim_of_wordMeasure {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [Finite A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    {n : ℕ} (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w) : 0 < n := by
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  have hμ_inv : IsShiftInvariantMeasure Y μ := isShiftInvariantMeasure_of_isSoficMorphismMeasure hμ
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  have h1 := hrep []
  rw [wordMeasure_nil hμ_inv, TauCeti.LinearRepresentation.eval_nil] at h1
  simp [dotProduct] at h1

/-- Rank `1` recovers Markov order: for an invariant sofic measure `μ` and `k ≥ 1`, `μ` is
`k`-step of rank `1` if and only if `μ` is `k`-step Markov. -/
theorem isKStepOfRank_one_iff_isKStepMarkov {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    {k : ℕ} (hk : 1 ≤ k) :
    IsKStepOfRank Y μ k 1 ↔ IsKStepMarkovMeasureUnrestricted Y μ k := by
  have hk_pos : 0 < k := by omega
  obtain ⟨n₀, rep₀, _, _, hrep₀⟩ := theoremHP_forward hμ
  obtain ⟨n, _, rep, hred, hequiv⟩ := exists_reduced_equivalent rep₀
  have hrep : ∀ w : List A, rep.eval w = wordMeasure μ w := fun w ↦
    (congrFun hequiv w).trans (hrep₀ w)
  have hn_pos : 0 < n := pos_dim_of_wordMeasure hμ rep hrep
  rw [isKStepOfRank_iff_of_reduced rep hred hrep k 1,
    theoremHolland hμ hn_pos rep hred hrep hk_pos]

/-- **Repaired Theorem 5.3 (`\label{theoremRankr}`, all lengths `≥ n.choose (r + 1)`)**: if a
measure `μ` on `Y` with reduced representation of dimension `n` is `k`-step of rank `r` for some
`k`, then it is `m`-step of rank `r` for every `m ≥ n.choose (r + 1)`. -/
theorem theoremRankr_ge {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {Y : Subshift A ℤ} {μ : Measure Y}
    {n : ℕ} (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w)
    {k r : ℕ} (hk : IsKStepOfRank Y μ k r) :
    ∀ m : ℕ, n.choose (r + 1) ≤ m → IsKStepOfRank Y μ m r := by
  have hrank_k := (isKStepOfRank_iff_of_reduced rep hred hrep k r).mp hk
  have hrank_lt : ∃ k' : ℕ, ∀ w : List A, w.length = k' → (rep.matrixWord w).rank < r + 1 :=
    ⟨k, fun w hw ↦ Nat.lt_succ_of_le (hrank_k w hw)⟩
  intro m hm
  refine (isKStepOfRank_iff_of_reduced rep hred hrep m r).mpr fun w hw ↦ ?_
  exact Nat.lt_succ_iff.mp (matrixWord_rank_lt_choose_of_exists rep hrank_lt w (hw ▸ hm))

/-- **Repaired Theorem 5.3**: if a measure `μ` on `Y` with reduced
representation of dimension `n` is `k`-step of rank `r` for some `k`, then it is
`n.choose (r + 1)`-step of rank `r`. -/
theorem theoremRankr {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {Y : Subshift A ℤ} {μ : Measure Y}
    {n : ℕ} (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w)
    {k r : ℕ} (hk : IsKStepOfRank Y μ k r) :
    IsKStepOfRank Y μ (n.choose (r + 1)) r :=
  theoremRankr_ge rep hred hrep hk (n.choose (r + 1)) le_rfl

/-- **Theorem 5.3 (strict rank `< r` version)**: if a linear representation of dimension `n` has
all word matrices of some length `k` of rank strictly less than `r`, then every word matrix of
length at least `n.choose r` has rank strictly less than `r`. -/
theorem theoremRankr_strict {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    {r : ℕ} (hk : ∃ k : ℕ, ∀ w : List A, w.length = k → (rep.matrixWord w).rank < r) :
    ∀ w : List A, n.choose r ≤ w.length → (rep.matrixWord w).rank < r :=
  matrixWord_rank_lt_choose_of_exists rep hk

end TheoremRankr

/-! ### 5. Stochastic Presentations -/

section StochasticPresentations

/-- Any stochastic linear presentation `rep` over a finite alphabet `A` represents an unrestricted
invariant sofic probability measure `μ` on the full shift `(⊤ : Subshift A ℤ)`. -/
theorem exists_soficMeasureUnrestricted_of_isStochasticPresentation {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {n : ℕ} (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hst : IsStochasticPresentation rep) :
    ∃ μ : Measure (⊤ : Subshift A ℤ),
      IsSoficMeasureUnrestricted (⊤ : Subshift A ℤ) μ ∧
      ∀ w : List A, rep.eval w = wordMeasure μ w := by
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  let M : Matrix (Fin n) (Fin n) ℝ := ∑ a : A, rep.transition a
  have hcond : WordMeasureConditions rep.eval :=
    { nonneg := fun w ↦ hst.1.eval_nonneg w
      nil := by
        rw [TauCeti.LinearRepresentation.eval_nil]
        simpa [dotProduct, hst.2.2.2.1] using hst.2.2.1.sum_eq_one
      sum_append := fun w ↦ by
        have hrow : Matrix.mulVec M rep.final = rep.final := by
          ext i
          simp only [Matrix.mulVec, dotProduct, hst.2.2.2.1, mul_one]
          exact hst.2.1.row_sum i
        have hsum_mv :
            (∑ a : A, Matrix.mulVec (rep.transition a) rep.final) = Matrix.mulVec M rep.final := by
          ext i
          simp only [M, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
            Finset.sum_mul]
          exact Finset.sum_comm
        have hstep : ∀ a : A, rep.eval (w ++ [a]) =
            dotProduct (rep.evalVec w) (Matrix.mulVec (rep.transition a) rep.final) := fun a ↦ by
          rw [eval_append_colVec, colVec_cons, colVec_nil]
        rw [eq_comm]
        simp_rw [hstep, ← dotProduct_sum, hsum_mv, hrow]
        rfl
      sum_prepend := fun w ↦ by
        have hsum_vm :
            (∑ a : A, Matrix.vecMul rep.init (rep.transition a)) = Matrix.vecMul rep.init M := by
          ext j
          simp only [M, Finset.sum_apply, Matrix.vecMul, dotProduct, Matrix.sum_apply,
            Finset.mul_sum]
          exact Finset.sum_comm
        have hstep : ∀ a : A, rep.eval (a :: w) =
            dotProduct (Matrix.vecMul rep.init (rep.transition a)) (colVec rep w) := fun a ↦ by
          rw [show a :: w = [a] ++ w from rfl, eval_append_colVec,
            TauCeti.LinearRepresentation.evalVec_singleton,
            TauCeti.LinearRepresentation.stepVec_def]
        have hstat : Matrix.vecMul rep.init M = rep.init := hst.2.2.2.2
        rw [eq_comm]
        simp_rw [hstep, ← sum_dotProduct, hsum_vm, hstat, ← eval_eq_dotProduct_colVec] }
  obtain ⟨μ₀, ⟨hμ₀_inv, hμ₀_cyl⟩, _⟩ := exists_unique_shiftInvariantMeasure_full hcond
  let toTop : (ℤ → A) → (⊤ : Subshift A ℤ) := fun x ↦ ⟨x, trivial⟩
  have htoTop_cont : Continuous toTop := continuous_id.subtype_mk _
  let μ : Measure (⊤ : Subshift A ℤ) := μ₀.map toTop
  have hμ_inv : IsShiftInvariantMeasure (⊤ : Subshift A ℤ) μ := by
    have := hμ₀_inv.isProbability
    refine ⟨⟨?_⟩, fun U hU ↦ ?_⟩
    · rw [Measure.map_apply htoTop_cont.measurable MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    · rw [Measure.map_apply htoTop_cont.measurable
          (((⊤ : Subshift A ℤ).continuous_restrictShift 1).measurable hU),
        Measure.map_apply htoTop_cont.measurable hU]
      have hpre : toTop ⁻¹' ((⊤ : Subshift A ℤ).restrictShift 1 ⁻¹' U) =
          shift (1 : ℤ) ⁻¹' (toTop ⁻¹' U) := rfl
      rw [hpre, hμ₀_inv.shift_invariant _ (hU.preimage htoTop_cont.measurable)]
  have hμ_word : ∀ w : List A, rep.eval w = wordMeasure μ w := fun w ↦ by
    rw [wordMeasure_def, measureReal_def,
      Measure.map_apply htoTop_cont.measurable (measurableSet_subshiftCylinder ⊤ w),
      ← measureReal_def]
    exact (hμ₀_cyl w).symm
  have htop_sofic : (⊤ : Subshift A ℤ).IsSofic := Subshift.isSofic_top
  exact ⟨μ, theoremHP_converse_sofic htop_sofic hμ_inv rep hst.1 hμ_word, hμ_word⟩

end StochasticPresentations

end Papers.arxiv_2604_11212
