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

public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Papers.arxiv_2604_11212.MarkovMeasures

/-!
# Sofic Measures and Higher-Block `1`-Block Presentations

This module formalizes Section 3 (*Sofic measures*, lines 293–308 and the TikZ commutative
diagram on lines 298–303) of Marie-Pierre Béal, Vincent Jugé, Eugene Gilburg, Jean Mairesse,
and Dominique Perrin, *Sofic measures* (`arXiv:2604.11212v2`):
- Sofic measures (`IsSoficMeasure`), unrestricted sofic measures permitting reducible transition
  matrices (`IsSoficMeasureUnrestricted`), and sofic morphism measures (`IsSoficMorphismMeasure`),
  together with `IsSoficMeasure.toUnrestricted` and `IsSoficMeasureUnrestricted.toMorphism`.
- Proof that every two-sided Markov shift `markovSubshift M` over a finite discrete alphabet is
  of finite type (`isOfFiniteType_markovSubshift`), and closure of `IsOfFiniteType` under
  `Subshift.twoSidedHigherBlock` (`isOfFiniteType_twoSidedHigherBlock`).
- Higher-block Markov pairs (`higherBlockMarkovVec`, `higherBlockMarkovMat`,
  `isMarkovPairUnrestricted_higherBlock`), the Section 3 TikZ commutative-triangle theorem
  `X →^{γ_k} X^{(k)} →^{ϕ_k} Y` (`exists_higherBlock_oneBlock_triangle`), `1`-block Markov
  morphism presentation (`exists_oneBlock_sofic_presentation`), and `1`-block surjective factor
  presentation (`exists_oneBlock_sofic_factor_presentation`).

## Source correspondence
* `soficMeasures.tex`, Section 3:
  - Sofic measure definitions (lines 294–295, 305–308; SFTs in lines 222, 280–284):
    `IsSoficMeasure`, `IsSoficMeasureUnrestricted`, `IsSoficMorphismMeasure`,
    `isOfFiniteType_markovSubshift`.
  - Higher-block `1`-block reduction and TikZ diagram (lines 296–303; higher blocks in lines
    234–238): `isOfFiniteType_twoSidedHigherBlock`, `higherBlockMarkovVec`, `higherBlockMarkovMat`,
    `isMarkovPairUnrestricted_higherBlock`, `exists_higherBlock_oneBlock_triangle`,
    `exists_oneBlock_sofic_presentation`, `exists_oneBlock_sofic_factor_presentation`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set SymbolicDynamics.FullShift Topology

namespace Papers.arxiv_2604_11212

/-! ### 1. Sofic Measures and Higher-Block `1`-Block Reduction (Section 3) -/

section SoficDefinitions

universe u

/-- A Borel probability measure `ν` on a two-sided shift space `Y` is **sofic** (a *hidden
Markov measure*) if `ν = ϕ_* μ` for some subshift of finite type `X` over a finite discrete
alphabet `B`, a `1`-step Markov measure `μ` on `X`, and a factor map `ϕ : X → Y`. -/
def IsSoficMeasure {A : Type u} [TopologicalSpace A] [MeasurableSpace A]
    (Y : Subshift A ℤ) (ν : Measure Y) : Prop :=
  ∃ (B : Type u) (_ : TopologicalSpace B) (_ : DiscreteTopology B)
    (_ : MeasurableSpace B) (_ : BorelSpace B) (_ : Fintype B) (_ : Inhabited B)
    (X : Subshift B ℤ) (μ : Measure X) (ϕ : X → Y),
    X.IsOfFiniteType ∧ IsOneStepMarkovMeasure X μ ∧ X.IsFactorMap Y ϕ ∧ μ.map ϕ = ν

/-- Unrestricted sofic measure (allowing the underlying Markov matrix `M` to be reducible). -/
def IsSoficMeasureUnrestricted {A : Type u} [TopologicalSpace A] [MeasurableSpace A]
    (Y : Subshift A ℤ) (ν : Measure Y) : Prop :=
  ∃ (B : Type u) (_ : TopologicalSpace B) (_ : DiscreteTopology B)
    (_ : MeasurableSpace B) (_ : BorelSpace B) (_ : Fintype B) (_ : Inhabited B)
    (X : Subshift B ℤ) (μ : Measure X) (ϕ : X → Y),
    X.IsOfFiniteType ∧ IsOneStepMarkovMeasureUnrestricted X μ ∧ X.IsFactorMap Y ϕ ∧ μ.map ϕ = ν

/-- Sofic morphism measure: pushforward of a `1`-step Markov measure on an SFT `X` along a
continuous shift-equivariant map `ϕ : X → Y` (not necessarily surjective onto `Y`). -/
def IsSoficMorphismMeasure {A : Type u} [TopologicalSpace A] [MeasurableSpace A]
    (Y : Subshift A ℤ) (ν : Measure Y) : Prop :=
  ∃ (B : Type u) (_ : TopologicalSpace B) (_ : DiscreteTopology B)
    (_ : MeasurableSpace B) (_ : BorelSpace B) (_ : Fintype B) (_ : Inhabited B)
    (X : Subshift B ℤ) (μ : Measure X) (ϕ : X → Y),
    X.IsOfFiniteType ∧ IsOneStepMarkovMeasureUnrestricted X μ ∧ X.IsMorphism Y ϕ ∧ μ.map ϕ = ν

/-- Every irreducible sofic measure is an unrestricted sofic measure. -/
theorem IsSoficMeasure.toUnrestricted {A : Type u} [TopologicalSpace A] [MeasurableSpace A]
    {Y : Subshift A ℤ} {ν : Measure Y} (h : IsSoficMeasure Y ν) :
    IsSoficMeasureUnrestricted Y ν := by
  rcases h with ⟨B, tB, dB, mB, bB, ftB, iB, X, μ, ϕ, hX, ⟨hinv, v, M, hp, hXM, hword⟩, hϕ, rfl⟩
  exact ⟨B, tB, dB, mB, bB, ftB, iB, X, μ, ϕ, hX,
    ⟨hinv, v, M, hp.toIsMarkovPairUnrestricted, hXM, hword⟩, hϕ, rfl⟩

/-- Every unrestricted sofic measure is a sofic morphism measure. -/
theorem IsSoficMeasureUnrestricted.toMorphism {A : Type u} [TopologicalSpace A] [MeasurableSpace A]
    {Y : Subshift A ℤ} {ν : Measure Y} (h : IsSoficMeasureUnrestricted Y ν) :
    IsSoficMorphismMeasure Y ν := by
  rcases h with ⟨B, tB, dB, mB, bB, ftB, iB, X, μ, ϕ, hX, hμ, hϕ, rfl⟩
  exact ⟨B, tB, dB, mB, bB, ftB, iB, X, μ, ϕ, hX, hμ, hϕ.1, rfl⟩

/-- `markovSubshift M` is a two-sided subshift of finite type (defined by forbidding all
length-`2` patterns `(a, b)` with `M a b ≤ 0`). -/
theorem isOfFiniteType_markovSubshift {B : Type*} [TopologicalSpace B] [DiscreteTopology B]
    [Finite B] [Inhabited B] (M : Matrix B B ℝ) :
    (markovSubshift M).IsOfFiniteType := by
  classical
  have : Fintype B := Fintype.ofFinite B
  let mkPat : B × B → Pattern B ℤ := fun p ↦
    { config := fun z ↦ if z = 0 then p.1 else if z = 1 then p.2 else default
      support := {0, 1}
      condition := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [hz.1, hz.2] }
  let F : Finset (Pattern B ℤ) :=
    (Finset.univ.filter fun p : B × B ↦ ¬ 0 < M p.1 p.2).image mkPat
  refine ⟨F, ?_⟩
  ext x
  simp only [Subshift.mem_ofForbidden_iff,
    Finset.mem_coe, F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_markovSubshift_iff]
  constructor
  · intro hx p hp i hoc
    apply hp
    have h0 := Pattern.occursInAt_iff.mp hoc 0 (by simp [mkPat])
    have h1 := Pattern.occursInAt_iff.mp hoc 1 (by simp [mkPat])
    simp only [mkPat, ↓reduceIte, add_zero] at h0 h1
    have h1_eq : (if (1 : ℤ) = 0 then p.1 else p.2) = p.2 := by simp
    rw [h1_eq] at h1
    rw [← h0, ← h1]
    exact hx i
  · intro hall i
    by_contra hle
    apply hall (x i, x (i + 1)) hle i
    rw [Pattern.occursInAt_iff]
    intro h hh
    simp only [mkPat, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · simp [mkPat]
    · simp [mkPat]

/-- Every higher-block presentation `X.twoSidedHigherBlock hk` of a subshift of finite type `X`
over a finite discrete alphabet is again of finite type. -/
theorem isOfFiniteType_twoSidedHigherBlock {B : Type*} [TopologicalSpace B] [DiscreteTopology B]
    [Finite B] [Inhabited B] {X : Subshift B ℤ} (hX : X.IsOfFiniteType)
    {k : ℕ} (hk : 0 < k) :
    (X.twoSidedHigherBlock hk).IsOfFiniteType := by
  classical
  obtain ⟨F, rfl⟩ := hX
  let B' := Fin k → B
  let W : Finset ℤ := {0, 1} ∪ F.biUnion Pattern.support
  let F_W : Set (Pattern B' ℤ) :=
    {q | q.support = W ∧
      ((¬ ∀ (j : ℕ) (hj : j + 1 < k),
          (q.config 0) ⟨j + 1, hj⟩ = (q.config 1) ⟨j, Nat.lt_of_succ_lt hj⟩) ∨
        ∃ p ∈ F, ∀ h ∈ p.support, (q.config h) ⟨0, hk⟩ = p.config h)}
  have hEq : (Subshift.ofForbidden (↑F : Set (Pattern B ℤ))).twoSidedHigherBlock hk =
      Subshift.ofForbidden F_W := by
    ext z
    rw [Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj, Subshift.mem_ofForbidden_iff,
      Subshift.mem_ofForbidden_iff]
    constructor
    · rintro ⟨hz_ov, hz_F⟩ q hq g hoc
      rw [Pattern.occursInAt_iff] at hoc
      rcases hq with ⟨hqW, hnot_ov | ⟨p, hp, hp_match⟩⟩
      · apply hnot_ov
        intro j hj
        have h0 : z (g + 0) = q.config 0 := hoc 0 (by rw [hqW]; simp [W])
        have h1 : z (g + 1) = q.config 1 := hoc 1 (by rw [hqW]; simp [W])
        simp only [add_zero] at h0
        rw [← h0, ← h1]
        exact hz_ov g j hj
      · refine hz_F p (Finset.mem_coe.mpr hp) g ?_
        rw [Pattern.occursInAt_iff]
        intro h hh
        have hmemW : h ∈ q.support := by
          rw [hqW]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hh⟩)
        have hzh := hoc h hmemW
        simp only [twoSidedHigherBlockProj_apply]
        rw [hzh]
        exact hp_match h hh
    · intro hz
      refine ⟨fun g j hj ↦ ?_, fun p hp g hoc ↦ ?_⟩
      · let q : Pattern B' ℤ := Pattern.fromConfig (fun h ↦ z (g + h)) W
        have hq_occ : q.occursInAt z g := Pattern.occursInAt_iff.mpr fun h hh ↦ by
          have hh' : h ∈ W := by simpa [q] using hh
          exact (Pattern.fromConfig_config_of_mem (fun h ↦ z (g + h)) W hh').symm
        have hq_not : q ∉ F_W := fun hq ↦ hz q hq g hq_occ
        have hq_sup : q.support = W := Pattern.fromConfig_support _ _
        have hov : ∀ (j : ℕ) (hj : j + 1 < k),
            (q.config 0) ⟨j + 1, hj⟩ = (q.config 1) ⟨j, Nat.lt_of_succ_lt hj⟩ := by
          by_contra hno
          exact hq_not ⟨hq_sup, Or.inl hno⟩
        have h0W : (0 : ℤ) ∈ W := Finset.mem_union_left _ (by simp)
        have h1W : (1 : ℤ) ∈ W := Finset.mem_union_left _ (by simp)
        have h0 : q.config 0 = z g := by
          simpa using Pattern.fromConfig_config_of_mem (fun h ↦ z (g + h)) W h0W
        have h1 : q.config 1 = z (g + 1) :=
          Pattern.fromConfig_config_of_mem (fun h ↦ z (g + h)) W h1W
        have hres := hov j hj
        rwa [h0, h1] at hres
      · let q : Pattern B' ℤ := Pattern.fromConfig (fun h ↦ z (g + h)) W
        have hq_occ : q.occursInAt z g := Pattern.occursInAt_iff.mpr fun h hh ↦ by
          have hh' : h ∈ W := by simpa [q] using hh
          exact (Pattern.fromConfig_config_of_mem (fun h ↦ z (g + h)) W hh').symm
        have hq_not : q ∉ F_W := fun hq ↦ hz q hq g hq_occ
        have hq_sup : q.support = W := Pattern.fromConfig_support _ _
        have hpF : p ∈ F := Finset.mem_coe.mp hp
        have hnot_match : ¬ ∀ h ∈ p.support, (q.config h) ⟨0, hk⟩ = p.config h := fun hm ↦
          hq_not ⟨hq_sup, Or.inr ⟨p, hpF, hm⟩⟩
        rw [Pattern.occursInAt_iff] at hoc
        apply hnot_match
        intro h hh
        have hhW : h ∈ W := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpF, hh⟩)
        rw [Pattern.fromConfig_config_of_mem (fun h ↦ z (g + h)) W hhW]
        exact hoc h hh
  exact Subshift.HasWindow.isOfFiniteType ⟨F_W, fun q hq ↦ hq.1.subset, hEq⟩

/-- Higher-block Markov initial vector `v^{(k)}(u) = markovWordFun v M (List.ofFn u)`. -/
def higherBlockMarkovVec {B : Type*} (v : B → ℝ) (M : Matrix B B ℝ) (k : ℕ)
    (u : Fin k → B) : ℝ :=
  markovWordFun v M (List.ofFn u)

/-- Higher-block Markov transition matrix `M^{(k)}(u, u')` on `k`-blocks `Fin k → B`. -/
def higherBlockMarkovMat {B : Type*} (M : Matrix B B ℝ) {k : ℕ} (hk : 0 < k) :
    Matrix (Fin k → B) (Fin k → B) ℝ := by
  classical
  exact Matrix.of fun u u' ↦
    if ∀ (j : ℕ) (hj : j + 1 < k), u ⟨j + 1, hj⟩ = u' ⟨j, Nat.lt_of_succ_lt hj⟩
    then M (u ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) (u' ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
    else 0

private lemma list_getLastD_ofFn {α : Type*} :
    ∀ {m : ℕ} (_hm : 0 < m) (f : Fin m → α) (d : α),
      (List.ofFn f).getLastD d = f ⟨m - 1, Nat.sub_lt _hm Nat.one_pos⟩
  | 0, hm, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, f, _ => by simp [List.ofFn_succ]
  | m + 2, _, f, d => by
    rw [List.ofFn_succ]
    have hne : (List.ofFn fun i : Fin (m + 1) ↦ f i.succ) ≠ [] := by simp
    cases hEq : List.ofFn (fun i : Fin (m + 1) ↦ f i.succ) with
    | nil => exact absurd hEq hne
    | cons x xs =>
      have hih : (List.ofFn fun i : Fin (m + 1) ↦ f i.succ).getLastD (f 0) =
          (fun i : Fin (m + 1) ↦ f i.succ) ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ :=
        list_getLastD_ofFn (Nat.succ_pos m) (fun i ↦ f i.succ) (f 0)
      rw [hEq] at hih
      rw [List.getLastD_cons, hih]
      rfl

private lemma wordFun_sum_append_fin {B : Type*} [Fintype B] {π : List B → ℝ}
    (hsum1 : ∀ u : List B, π u = ∑ b : B, π (u ++ [b])) (u : List B) :
    ∀ k : ℕ, π u = ∑ v : Fin k → B, π (u ++ List.ofFn v)
  | 0 => by
    have : Unique (Fin 0 → B) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    simp
  | k + 1 => by
    rw [hsum1 u]
    have hstep : (∑ b : B, π (u ++ [b])) =
        ∑ b : B, ∑ v : Fin k → B, π ((u ++ [b]) ++ List.ofFn v) :=
      Finset.sum_congr rfl fun b _ ↦ wordFun_sum_append_fin hsum1 (u ++ [b]) k
    rw [hstep]
    let e : (B × (Fin k → B)) ≃ (Fin (k + 1) → B) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun v ↦ (v 0, Fin.tail v)
        left_inv := fun ⟨a, v⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ Fin.cons_self_tail v }
    calc (∑ b : B, ∑ v : Fin k → B, π ((u ++ [b]) ++ List.ofFn v))
      _ = ∑ p : B × (Fin k → B), π ((u ++ [p.1]) ++ List.ofFn p.2) :=
          (Fintype.sum_prod_type fun p : B × (Fin k → B) ↦ π ((u ++ [p.1]) ++ List.ofFn p.2)).symm
      _ = ∑ v : Fin (k + 1) → B, π (u ++ List.ofFn v) :=
          Fintype.sum_equiv e _ _ fun ⟨a, v⟩ ↦ by simp [e, List.ofFn_succ, List.append_assoc]

theorem isMarkovPairUnrestricted_higherBlock {B : Type*} [Fintype B]
    {v : B → ℝ} {M : Matrix B B ℝ} (hp : IsMarkovPairUnrestricted v M)
    {k : ℕ} (hk : 0 < k) :
    IsMarkovPairUnrestricted (higherBlockMarkovVec v M k) (higherBlockMarkovMat M hk) := by
  classical
  refine ⟨⟨fun u ↦ markovWordFun_nonneg hp _, ?_⟩,
    ⟨fun u u' ↦ ?_, fun u ↦ ?_⟩, ?_⟩
  · have hsum := wordFun_sum_append_fin (markovWordFun_conditions hp).sum_append [] k
    simp only [List.nil_append, markovWordFun_nil] at hsum
    exact hsum.symm
  · dsimp only [higherBlockMarkovMat, Matrix.of_apply]
    split_ifs
    · exact hp.stochasticMat.nonneg _ _
    · exact le_rfl
  · let extBlock : B → (Fin k → B) := fun b j ↦
      if hj : j.1 + 1 < k then u ⟨j.1 + 1, hj⟩ else b
    have hsum : (∑ u' : Fin k → B, higherBlockMarkovMat M hk u u') =
        ∑ b : B, M (u ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) b := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image extBlock))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hov : ∀ (j : ℕ) (hj : j + 1 < k),
              u ⟨j + 1, hj⟩ = extBlock b ⟨j, Nat.lt_of_succ_lt hj⟩ := by
            intro j hj
            simp [extBlock, hj]
          have hlast : extBlock b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = b := by
            have hnot : ¬ (k - 1 + 1 < k) := by omega
            simp [extBlock, hnot]
          simp [higherBlockMarkovMat, hov, hlast]
        · intro b₁ _ b₂ _ hb
          have h1 := congrFun hb ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
          have hnot : ¬ (k - 1 + 1 < k) := by omega
          simpa [extBlock, hnot] using h1
      · intro u' _ hnot
        simp only [higherBlockMarkovMat, Matrix.of_apply, ite_eq_right_iff]
        intro hov
        exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨u' ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩,
          Finset.mem_univ _, ?_⟩
        ext ⟨j, hj⟩
        by_cases hjlt : j + 1 < k
        · simp only [extBlock, hjlt, ↓reduceDIte]
          exact hov j hjlt
        · have heq : j = k - 1 := by omega
          subst heq
          simp [extBlock, hjlt]
    rw [hsum, hp.stochasticMat.row_sum]
  · ext u'
    simp only [Matrix.vecMul, dotProduct]
    let predBlock : B → (Fin k → B) := fun a j ↦
      match j with
      | ⟨0, _⟩ => a
      | ⟨j + 1, hj⟩ => u' ⟨j, Nat.lt_of_succ_lt hj⟩
    have hsum : (∑ u : Fin k → B, higherBlockMarkovVec v M k u * higherBlockMarkovMat M hk u u') =
        ∑ a : B, higherBlockMarkovVec v M k (predBlock a) *
          M (predBlock a ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
            (u' ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image predBlock))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hov : ∀ (j : ℕ) (hj : j + 1 < k),
              predBlock a ⟨j + 1, hj⟩ = u' ⟨j, Nat.lt_of_succ_lt hj⟩ := by
            intro j hj
            rfl
          simp [higherBlockMarkovMat, hov]
        · intro a₁ _ a₂ _ ha
          have h0 := congrFun ha ⟨0, hk⟩
          simpa [predBlock] using h0
      · intro u _ hnot
        simp only [higherBlockMarkovMat, Matrix.of_apply, mul_ite, mul_zero, ite_eq_right_iff]
        intro hov
        exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨u ⟨0, hk⟩, Finset.mem_univ _, ?_⟩
        ext ⟨j, hj⟩
        cases j with
        | zero => rfl
        | succ j => exact (hov j hj).symm
    rw [hsum]
    have hterm : ∀ a : B,
        higherBlockMarkovVec v M k (predBlock a) *
          M (predBlock a ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
            (u' ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) =
        markovWordFun v M (a :: List.ofFn u') := by
      intro a
      have hlist : List.ofFn (predBlock a) ++ [u' ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩] =
          a :: List.ofFn u' := by
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
        cases j with
        | zero =>
          rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]
          rfl
        | succ j =>
          by_cases hjlt : j + 1 < k
          · rw [List.getElem_append_left (by simp [hjlt]), List.getElem_ofFn]
            simp [predBlock]
          · have heq : j + 1 = k := by simp at hj₁; omega
            rw [List.getElem_append_right (by simp; omega)]
            simp [show j = k - 1 by omega]
      have hlast : (List.ofFn (predBlock a)).getLastD a =
          predBlock a ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
        list_getLastD_ofFn hk (predBlock a) a
      have happ := markovWordFun_append_singleton v M (List.ofFn (predBlock a))
        (u' ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
      rw [hlist] at happ
      cases hlen_eq : List.ofFn (predBlock a) with
      | nil =>
        have : (List.ofFn (predBlock a)).length = 0 := by rw [hlen_eq]; rfl
        simp at this
        omega
      | cons b bs =>
        rw [hlen_eq] at happ hlast
        simp only [higherBlockMarkovVec, hlen_eq, ← hlast]
        exact happ.symm
    simp_rw [hterm]
    exact ((markovWordFun_conditions hp).sum_prepend (List.ofFn u')).symm

/-- Collapse of the higher-block Markov word measure over `k`-blocks overlapping on `[0, n]`. -/
private lemma markovWordFun_higherBlock_list {B : Type*} [Fintype B]
    {v : B → ℝ} {M : Matrix B B ℝ} (_hp : IsMarkovPairUnrestricted v M)
    {k : ℕ} (hk : 0 < k) :
    ∀ {n : ℕ} (hn : 0 < n) (u : Fin n → Fin k → B),
      markovWordFun (higherBlockMarkovVec v M k) (higherBlockMarkovMat M hk) (List.ofFn u) =
        @ite ℝ
          (∀ (t : ℕ) (ht : t + 1 < n) (j : ℕ) (hj : j + 1 < k),
            u ⟨t, by omega⟩ ⟨j + 1, hj⟩ = u ⟨t + 1, ht⟩ ⟨j, Nat.lt_of_succ_lt hj⟩)
          (Classical.propDecidable _)
          (markovWordFun v M
            (List.ofFn (u ⟨0, hn⟩) ++
              List.ofFn fun t : Fin (n - 1) ↦
                u ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))
          0 := by
  classical
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro hm u
    cases m with
    | zero =>
      split_ifs with hov
      · have hu0 : List.ofFn u = [u 0] := by
          simp [List.ofFn_succ, Fin.eq_zero]
        have hlen0 : (List.ofFn fun t : Fin (1 - 1) ↦
            u ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) = [] := by
          apply List.length_eq_zero_iff.mp
          simp
        rw [hu0, hlen0, List.append_nil]
        simp [higherBlockMarkovVec]
      · exfalso
        apply hov
        intro t ht
        omega
    | succ m' =>
      let uInit : Fin (m' + 1) → Fin k → B := fun i ↦ u i.castSucc
      have hu_eq : List.ofFn u =
          List.ofFn uInit ++ [u ⟨m' + 1, Nat.lt_succ_self _⟩] := by
        refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
        by_cases hlt : idx < m' + 1
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, List.getElem_ofFn]
          rfl
        · obtain rfl : idx = m' + 1 := by simp at h₁; omega
          rw [List.getElem_append_right (by simp), List.getElem_ofFn]
          simp
      have hih := ih (Nat.succ_pos m') uInit
      have hlast_init :
          (List.ofFn uInit).getLastD (uInit 0) = u ⟨m', by omega⟩ := by
        rw [list_getLastD_ofFn (Nat.succ_pos m') uInit (uInit 0)]
        rfl
      have hrewrite :
          markovWordFun (higherBlockMarkovVec v M k) (higherBlockMarkovMat M hk)
            (List.ofFn uInit) *
            higherBlockMarkovMat M hk ((List.ofFn uInit).getLastD (uInit 0))
              (u ⟨m' + 1, Nat.lt_succ_self _⟩) =
          (if ∀ (t : ℕ) (ht : t + 1 < m' + 1) (j : ℕ) (hj : j + 1 < k),
              uInit ⟨t, by omega⟩ ⟨j + 1, hj⟩ = uInit ⟨t + 1, ht⟩ ⟨j, Nat.lt_of_succ_lt hj⟩
          then markovWordFun v M
            (List.ofFn (uInit 0) ++
              List.ofFn fun t : Fin m' ↦
                uInit ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
          else 0) *
            higherBlockMarkovMat M hk (u ⟨m', by omega⟩) (u ⟨m' + 1, Nat.lt_succ_self _⟩) := by
        rw [hih, hlast_init]
        rfl
      have hlhs :
          markovWordFun (higherBlockMarkovVec v M k) (higherBlockMarkovMat M hk)
            (List.ofFn uInit ++ [u ⟨m' + 1, Nat.lt_succ_self _⟩]) =
          (if ∀ (t : ℕ) (ht : t + 1 < m' + 1) (j : ℕ) (hj : j + 1 < k),
              uInit ⟨t, by omega⟩ ⟨j + 1, hj⟩ = uInit ⟨t + 1, ht⟩ ⟨j, Nat.lt_of_succ_lt hj⟩
          then markovWordFun v M
            (List.ofFn (uInit 0) ++
              List.ofFn fun t : Fin m' ↦
                uInit ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
          else 0) *
            higherBlockMarkovMat M hk (u ⟨m', by omega⟩) (u ⟨m' + 1, Nat.lt_succ_self _⟩) := by
        cases hL : List.ofFn uInit with
        | nil =>
          have h0 : (List.ofFn uInit).length = 0 := by rw [hL]; rfl
          simp at h0
        | cons a w' =>
          have ha0 : a = uInit 0 := by
            have := congrArg (fun l ↦ l[0]?) hL
            simpa using this.symm
          rw [markovWordFun_append_singleton]
          have hm1 :
              markovWordFun (higherBlockMarkovVec v M k) (higherBlockMarkovMat M hk) (a :: w') =
              markovWordFun (higherBlockMarkovVec v M k) (higherBlockMarkovMat M hk)
                (List.ofFn uInit) := by
            rw [← hL]
          have hm2 : (a :: w').getLastD a = (List.ofFn uInit).getLastD (uInit 0) := by
            rw [← hL, ha0]
          exact congrArg₂ (· * ·) (hm1.trans hih)
            (congrArg (fun x ↦ higherBlockMarkovMat M hk x (u ⟨m' + 1, Nat.lt_succ_self _⟩))
              (hm2.trans hlast_init))
      have hsplit_cond :
          (∀ (t : ℕ) (ht : t + 1 < m' + 1 + 1) (j : ℕ) (hj : j + 1 < k),
            u ⟨t, by omega⟩ ⟨j + 1, hj⟩ = u ⟨t + 1, ht⟩ ⟨j, Nat.lt_of_succ_lt hj⟩) ↔
          (∀ (t : ℕ) (ht : t + 1 < m' + 1) (j : ℕ) (hj : j + 1 < k),
            uInit ⟨t, by omega⟩ ⟨j + 1, hj⟩ = uInit ⟨t + 1, ht⟩ ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
          (∀ (j : ℕ) (hj : j + 1 < k),
            u ⟨m', by omega⟩ ⟨j + 1, hj⟩ =
              u ⟨m' + 1, Nat.lt_succ_self _⟩ ⟨j, Nat.lt_of_succ_lt hj⟩) := by
        constructor
        · intro hall
          exact ⟨fun t ht j hj ↦ hall t (by omega) j hj,
            fun j hj ↦ hall m' (Nat.lt_succ_self _) j hj⟩
        · rintro ⟨h1, h2⟩ t ht j hj
          by_cases htm : t < m'
          · exact h1 t (Nat.succ_lt_succ htm) j hj
          · obtain rfl : t = m' := by omega
            exact h2 j hj
      have huInit0 : uInit 0 = u ⟨0, hm⟩ := rfl
      rw [hu_eq]
      split_ifs with hall
      · obtain ⟨h1, h2⟩ := hsplit_cond.mp hall
        refine hlhs.trans ?_
        split_ifs
        have hmat :
            higherBlockMarkovMat M hk (u ⟨m', by omega⟩) (u ⟨m' + 1, Nat.lt_succ_self _⟩) =
              M (u ⟨m', by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
                (u ⟨m' + 1, Nat.lt_succ_self _⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) := by
          dsimp only [higherBlockMarkovMat, Matrix.of_apply]
          exact dite_eq_left h2
        rw [hmat]
        have happ :
            List.ofFn (u ⟨0, hm⟩) ++
              List.ofFn (fun t : Fin (m' + 1) ↦
                u ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) =
            (List.ofFn (u ⟨0, hm⟩) ++
              List.ofFn (fun t : Fin m' ↦
                uInit ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ++
              [u ⟨m' + 1, Nat.lt_succ_self _⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩] := by
          refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
          by_cases hlt : idx < k
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
          · by_cases hlt2 : idx - k < m'
            · have hlen0 : (List.ofFn (u ⟨0, hm⟩)).length = k := List.length_ofFn
              have hlen_l :
                  (List.ofFn (u ⟨0, hm⟩) ++
                    List.ofFn (fun t : Fin m' ↦
                      uInit ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)).length =
                    k + m' := by
                simp
              rw [List.getElem_append_right (by rw [hlen0]; omega), List.getElem_ofFn,
                List.getElem_append_left (by rw [hlen_l]; omega),
                List.getElem_append_right (by rw [hlen0]; omega), List.getElem_ofFn]
              simp [uInit]
            · obtain rfl : idx = k + m' := by
                simp only [List.length_append, List.length_ofFn] at h₁
                omega
              have hlen0 : (List.ofFn (u ⟨0, hm⟩)).length = k := List.length_ofFn
              have hlen_l :
                  (List.ofFn (u ⟨0, hm⟩) ++
                    List.ofFn (fun t : Fin m' ↦
                      uInit ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)).length =
                    k + m' := by
                simp
              rw [List.getElem_append_right (by rw [hlen0]; omega), List.getElem_ofFn,
                List.getElem_append_right (by rw [hlen_l])]
              simp
        rw [← huInit0] at happ ⊢
        have hmw := congrArg (markovWordFun v M) happ
        refine Eq.trans ?_ hmw.symm
        rw [markovWordFun_append_singleton]
        have hne_pref :
            List.ofFn (uInit 0) ++
              List.ofFn (fun t : Fin m' ↦
                uInit ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) ≠ [] := by
          intro h0
          have := congrArg List.length h0
          simp at this
          omega
        cases hEq : List.ofFn (uInit 0) ++
            List.ofFn (fun t : Fin m' ↦
              uInit ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) with
        | nil => exact absurd hEq hne_pref
        | cons b bs =>
          have hlast_eq :
              (b :: bs).getLastD b = u ⟨m', by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
            have hgetLast : ∀ (l : List B) (d : B) (hl : 0 < l.length),
                l.getLastD d = l[l.length - 1]'(by omega) := by
              intro l d hl
              induction l generalizing d with
              | nil => simp at hl
              | cons x xs ih =>
                cases xs with
                | nil => rfl
                | cons y ys => exact ih x (by simp)
            rw [hgetLast (b :: bs) b (by simp)]
            simp only [← hEq]
            cases m' with
            | zero =>
              simp only [List.ofFn_zero, List.append_nil, List.length_ofFn, List.getElem_ofFn]
              rfl
            | succ m'' =>
              simp only [List.length_append, List.length_ofFn]
              rw [List.getElem_append_right (by simp), List.getElem_ofFn]
              simp [uInit]
          dsimp only
          exact congrArg (fun x ↦ markovWordFun v M (b :: bs) *
            M x (u ⟨m' + 1, Nat.lt_succ_self _⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) hlast_eq.symm
      · refine hlhs.trans ?_
        split_ifs with h1'
        · have h2 : ¬ ∀ (j : ℕ) (hj : j + 1 < k),
              u ⟨m', by omega⟩ ⟨j + 1, hj⟩ =
                u ⟨m' + 1, Nat.lt_succ_self _⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
            intro h2
            exact hall (hsplit_cond.mpr ⟨h1', h2⟩)
          have hmat :
              higherBlockMarkovMat M hk (u ⟨m', by omega⟩)
                (u ⟨m' + 1, Nat.lt_succ_self _⟩) = 0 := by
            dsimp only [higherBlockMarkovMat, Matrix.of_apply]
            exact dite_eq_right h2
          rw [hmat, mul_zero]
        · exact zero_mul _

private lemma higherBlock_markov_presentation_core
    {B : Type*} [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    [Fintype B]
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : Subshift B ℤ} {Y : Subshift A ℤ} {μ : Measure X} {ϕ : X → Y}
    (v : B → ℝ) (M : Matrix B B ℝ) (hp : IsMarkovPairUnrestricted v M)
    (hXM : markovSubshift M ≤ X) (hμ_inv : IsShiftInvariantMeasure X μ)
    (hμ_word : ∀ w : List B, wordMeasure μ w = markovWordFun v M w)
    (hϕ_mor : X.IsMorphism Y ϕ) :
    ∃ (k : ℕ) (hk : 0 < k)
      (γ_k : X ≃ₜ X.twoSidedHigherBlock hk)
      (ϕ_k : X.twoSidedHigherBlock hk → Y)
      (f : (Fin k → B) → A)
      (μ' : Measure (markovSubshift (higherBlockMarkovMat M hk)))
      (hsub_Xk : markovSubshift (higherBlockMarkovMat M hk) ≤ X.twoSidedHigherBlock hk),
      (∀ (g : ℤ) (x : X),
        γ_k (X.restrictShift g x) = (X.twoSidedHigherBlock hk).restrictShift g (γ_k x)) ∧
      (∀ x : X, ϕ_k (γ_k x) = ϕ x) ∧
      (X.twoSidedHigherBlock hk).IsMorphism Y ϕ_k ∧
      (Function.Surjective ϕ → Function.Surjective ϕ_k) ∧
      (∀ (z : X.twoSidedHigherBlock hk) (i : ℤ), (ϕ_k z).1 i = f (z.1 i)) ∧
      IsShiftInvariantMeasure (markovSubshift (higherBlockMarkovMat M hk)) μ' ∧
      (∀ w : List (Fin k → B),
        wordMeasure μ' w =
          markovWordFun (higherBlockMarkovVec v M k) (higherBlockMarkovMat M hk) w) ∧
      μ'.map (γ_k.symm ∘ Set.inclusion hsub_Xk) = μ := by
  classical
  have : SecondCountableTopology B := Finite.toSecondCountableTopology
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  obtain ⟨U, f₀, hϕ_code⟩ :=
    (Subshift.isMorphism_iff_exists_restrictedSlidingBlockCode X Y ϕ).mp hϕ_mor
  let m : ℕ := U.sup Int.natAbs
  let k : ℕ := 2 * m + 1
  have hk : 0 < k := by omega
  let B' := Fin k → B
  let v' := higherBlockMarkovVec v M k
  let M' : Matrix B' B' ℝ := higherBlockMarkovMat M hk
  have hp' : IsMarkovPairUnrestricted v' M' := isMarkovPairUnrestricted_higherBlock hp hk
  have hsub_ov : ∀ z : markovSubshift M', z.1 ∈ twoSidedHigherBlockOverlapSet k := by
    intro z n j hj
    have hpos := z.2 n
    dsimp only [M', higherBlockMarkovMat, Matrix.of_apply] at hpos
    split_ifs at hpos with h
    · exact h j hj
    · exact absurd hpos (lt_irrefl (0 : ℝ))
  have hsub_X : ∀ z : markovSubshift M', twoSidedHigherBlockProj hk z.1 ∈ X := by
    intro z
    have hov := hsub_ov z
    have hproj_map : twoSidedHigherBlockMap k (twoSidedHigherBlockProj hk z.1) = z.1 :=
      twoSidedHigherBlockMap_twoSidedHigherBlockProj_of_mem hk hov
    have hmem_XM : twoSidedHigherBlockProj hk z.1 ∈ markovSubshift M := by
      intro i
      have hpos := z.2 i
      dsimp only [M', higherBlockMarkovMat, Matrix.of_apply] at hpos
      split_ifs at hpos with h
      · have h0 : twoSidedHigherBlockProj hk z.1 i = z.1 i ⟨0, hk⟩ :=
          twoSidedHigherBlockProj_apply hk z.1 i
        have h1 : twoSidedHigherBlockProj hk z.1 (i + 1) = z.1 (i + 1) ⟨0, hk⟩ :=
          twoSidedHigherBlockProj_apply hk z.1 (i + 1)
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hkgt
        · have hk_eq : k = 1 := hk1.symm
          have hfin0 : (⟨0, hk⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h0, h1, hfin0]
          exact hpos
        · have hprev := z.2 (i - ((k - 1 : ℕ) : ℤ))
          dsimp only [M', higherBlockMarkovMat, Matrix.of_apply] at hprev
          split_ifs at hprev with h'
          · have hstep0 : z.1 (i - ((k - 1 : ℕ) : ℤ)) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ =
                z.1 i ⟨0, hk⟩ := by
              have hcongr := congrFun (congrFun hproj_map (i - ((k - 1 : ℕ) : ℤ)))
                ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
              have hcongr0 := congrFun (congrFun hproj_map i) ⟨0, hk⟩
              simp only [twoSidedHigherBlockMap_apply] at hcongr hcongr0
              have hidx : i - ((k - 1 : ℕ) : ℤ) + ((k - 1 : ℕ) : ℤ) = i := by omega
              rw [hidx] at hcongr
              exact hcongr.symm.trans (by simp)
            have hstep1 : z.1 (i - ((k - 1 : ℕ) : ℤ) + 1) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ =
                z.1 (i + 1) ⟨0, hk⟩ := by
              have hcongr := congrFun (congrFun hproj_map (i - ((k - 1 : ℕ) : ℤ) + 1))
                ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
              have hcongr0 := congrFun (congrFun hproj_map (i + 1)) ⟨0, hk⟩
              simp only [twoSidedHigherBlockMap_apply] at hcongr hcongr0
              have hidx : i - ((k - 1 : ℕ) : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) = i + 1 := by omega
              rw [hidx] at hcongr
              exact hcongr.symm.trans (by simp)
            rw [h0, h1, ← hstep0, ← hstep1]
            exact hprev
          · exact absurd hprev (lt_irrefl (0 : ℝ))
      · exact absurd hpos (lt_irrefl (0 : ℝ))
    exact hXM hmem_XM
  have hsub_Xk : markovSubshift M' ≤ X.twoSidedHigherBlock hk := fun z hz ↦
    (Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj).mpr
      ⟨hsub_ov ⟨z, hz⟩, hsub_X ⟨z, hz⟩⟩
  let γ_k : X ≃ₜ X.twoSidedHigherBlock hk :=
    { toFun := fun x ↦ (X.twoSidedHigherBlockHomeomorph hk) (X.restrictShift (-m : ℤ) x)
      invFun := fun z ↦
        X.restrictShift (m : ℤ) ((X.twoSidedHigherBlockHomeomorph hk).symm z)
      left_inv := fun x ↦ by
        dsimp only
        rw [Homeomorph.symm_apply_apply, ← Subshift.restrictShift_add, neg_add_cancel]
        exact Subtype.ext (by ext i; simp)
      right_inv := fun z ↦ by
        dsimp only
        have h0 : X.restrictShift (-m : ℤ)
            (X.restrictShift (m : ℤ) ((X.twoSidedHigherBlockHomeomorph hk).symm z)) =
            (X.twoSidedHigherBlockHomeomorph hk).symm z := by
          rw [← Subshift.restrictShift_add, add_neg_cancel]
          exact Subtype.ext (by ext i; simp)
        rw [h0, Homeomorph.apply_symm_apply]
      continuous_toFun :=
        (X.twoSidedHigherBlockHomeomorph hk).continuous.comp
          (X.continuous_restrictShift (-m : ℤ))
      continuous_invFun :=
        (X.continuous_restrictShift (m : ℤ)).comp
          (X.twoSidedHigherBlockHomeomorph hk).continuous_invFun }
  have hγ_comm : ∀ (g : ℤ) (x : X),
      γ_k (X.restrictShift g x) = (X.twoSidedHigherBlock hk).restrictShift g (γ_k x) := by
    intro g x
    change (X.twoSidedHigherBlockHomeomorph hk)
        (X.restrictShift (-m : ℤ) (X.restrictShift g x)) =
      (X.twoSidedHigherBlock hk).restrictShift g
        ((X.twoSidedHigherBlockHomeomorph hk) (X.restrictShift (-m : ℤ) x))
    rw [← Subshift.restrictShift_add, add_comm g (-m : ℤ), Subshift.restrictShift_add,
      X.twoSidedHigherBlockHomeomorph_restrictShift hk g]
  let ϕ_k : X.twoSidedHigherBlock hk → Y := ϕ ∘ γ_k.symm
  have hϕ_tri : ∀ x : X, ϕ_k (γ_k x) = ϕ x := fun x ↦ congrArg ϕ (γ_k.symm_apply_apply x)
  have hϕk_surj : Function.Surjective ϕ → Function.Surjective ϕ_k := fun h ↦
    h.comp γ_k.symm.surjective
  have hγ_symm_comm : ∀ (g : ℤ) (z : X.twoSidedHigherBlock hk),
      γ_k.symm ((X.twoSidedHigherBlock hk).restrictShift g z) =
        X.restrictShift g (γ_k.symm z) := by
    intro g z
    apply γ_k.injective
    rw [γ_k.apply_symm_apply, hγ_comm, γ_k.apply_symm_apply]
  have hϕk_mor : (X.twoSidedHigherBlock hk).IsMorphism Y ϕ_k :=
    ⟨hϕ_mor.1.comp γ_k.symm.continuous, fun g z ↦ by
      dsimp only [ϕ_k, Function.comp_apply]
      rw [hγ_symm_comm, hϕ_mor.2 g]⟩
  have : Nonempty A := by
    have : IsProbabilityMeasure μ := hμ_inv.isProbability
    obtain ⟨x₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure μ
    exact ⟨(ϕ x₀).1 0⟩
  let f : B' → A := fun u ↦
    if hu : (fun w : U ↦ u ⟨(w.1 + (m : ℤ)).toNat, by
      have hle : w.1.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) w.2
      dsimp [k]; omega⟩) ∈ admissibleBlocks (X : Set (ℤ → B)) U
    then f₀ ⟨_, hu⟩
    else Classical.arbitrary A
  have hϕk_oneBlock : ∀ (z : X.twoSidedHigherBlock hk) (i : ℤ), (ϕ_k z).1 i = f (z.1 i) := by
    intro z i
    have h1 := congrFun (hϕ_code (γ_k.symm z)) i
    rw [show ϕ_k z = ϕ (γ_k.symm z) from rfl, h1, Subshift.restrictedSlidingBlockCode_apply]
    have hwin : (fun w : U ↦ (γ_k.symm z).1 (i + w.1)) =
        (fun w : U ↦ z.1 i ⟨(w.1 + (m : ℤ)).toNat, by
          have hle : w.1.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) w.2
          dsimp [k]; omega⟩) := by
      ext w
      have hov : z.1 ∈ twoSidedHigherBlockOverlapSet k :=
        (Subshift.mem_twoSidedHigherBlock_iff_overlap_and_proj.mp z.2).1
      have hproj_map :=
        congrFun (congrFun (twoSidedHigherBlockMap_twoSidedHigherBlockProj_of_mem hk hov) i)
          ⟨(w.1 + (m : ℤ)).toNat, by
            have hle : w.1.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) w.2
            dsimp [k]; omega⟩
      simp only [twoSidedHigherBlockMap_apply] at hproj_map
      have hcast : i + (((w.1 + (m : ℤ)).toNat : ℕ) : ℤ) = (m : ℤ) + (i + w.1) := by
        have hle : w.1.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) w.2
        omega
      change (shift (m : ℤ) (twoSidedHigherBlockProj hk z.1)) (i + w.1) = _
      rw [shift_apply, ← hcast, hproj_map]
    have hadm := Subshift.shiftedBlock_mem_admissibleBlocks X U (γ_k.symm z) i
    rw [hwin] at hadm
    simp only [f, hadm, ↓reduceDIte]
    congr 1
    exact Subtype.ext hwin
  have : SecondCountableTopology B' := Finite.toSecondCountableTopology
  obtain ⟨μ', hμ'_inv, hμ'_word⟩ := exists_markovMeasure hp' (markovSubshift M') le_rfl
  let toX : markovSubshift M' → X := γ_k.symm ∘ Set.inclusion hsub_Xk
  have htoX_cont : Continuous toX := γ_k.symm.continuous.comp (continuous_inclusion hsub_Xk)
  have hmap_eq : μ'.map toX = μ := by
    have : IsProbabilityMeasure μ := hμ_inv.isProbability
    have : IsProbabilityMeasure μ' := hμ'_inv.isProbability
    have htoX_comm : ∀ z : markovSubshift M',
        toX ((markovSubshift M').restrictShift 1 z) = X.restrictShift 1 (toX z) := by
      intro z
      ext j
      simp [toX, γ_k, Subshift.coe_restrictShift, twoSidedHigherBlockProj_apply, shift_apply,
        add_left_comm]
    have hmap_inv := isShiftInvariantMeasure_map hμ'_inv htoX_cont htoX_comm
    have hpush_full : (μ'.map toX).map Subtype.val = μ.map Subtype.val := by
      have hfull_inv1 : IsShiftInvariantFullMeasure ((μ'.map toX).map Subtype.val) :=
        ⟨by
            refine ⟨?_⟩
            rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
              Set.preimage_univ]
            exact measure_univ,
          fun U hU ↦ by
            have hinv := hmap_inv.shift_invariant (Subtype.val ⁻¹' U)
              (hU.preimage continuous_subtype_val.measurable)
            rw [Measure.map_apply continuous_subtype_val.measurable
                ((continuous_shift 1).measurable hU),
              Measure.map_apply continuous_subtype_val.measurable hU]
            exact hinv⟩
      have hfull_inv2 : IsShiftInvariantFullMeasure (μ.map Subtype.val) :=
        ⟨by
            refine ⟨?_⟩
            rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
              Set.preimage_univ]
            exact measure_univ,
          fun U hU ↦ by
            have hinv := hμ_inv.shift_invariant (Subtype.val ⁻¹' U)
              (hU.preimage continuous_subtype_val.measurable)
            rw [Measure.map_apply continuous_subtype_val.measurable
                ((continuous_shift 1).measurable hU),
              Measure.map_apply continuous_subtype_val.measurable hU]
            exact hinv⟩
      obtain ⟨_, _, huniq⟩ := exists_unique_shiftInvariantMeasure_full (markovWordFun_conditions hp)
      have hmeas_cyl : ∀ w : List B, MeasurableSet (fullCylinder w) := measurableSet_fullCylinder
      have heq1 : ((μ'.map toX).map Subtype.val) = _ :=
        huniq _ ⟨hfull_inv1, fun w ↦ ?_⟩
      · have heq2 : (μ.map Subtype.val) = _ :=
          huniq _ ⟨hfull_inv2, fun w ↦ ?_⟩
        · exact heq1.trans heq2.symm
        · rw [measureReal_def,
            Measure.map_apply continuous_subtype_val.measurable (hmeas_cyl w), ← measureReal_def]
          exact hμ_word w
      · have hcyl_word :
            ((μ'.map toX).map Subtype.val).real (fullCylinder w) =
              wordMeasure (μ'.map toX) w := by
          rw [wordMeasure_def, measureReal_def,
            Measure.map_apply continuous_subtype_val.measurable (hmeas_cyl w), ← measureReal_def]
          rfl
        have hword_map : wordMeasure (μ'.map toX) w =
            μ'.real (toX ⁻¹' subshiftCylinder X w) := by
          rw [wordMeasure_def, measureReal_def,
            Measure.map_apply htoX_cont.measurable (measurableSet_subshiftCylinder X w),
            ← measureReal_def]
        rw [hcyl_word, hword_map]
        have hpre_shift :
            (toX ⁻¹' subshiftCylinder X w : Set (markovSubshift M')) =
              (markovSubshift M').restrictShift (m : ℤ) ⁻¹'
                {z : markovSubshift M' | ∀ (i : ℕ) (hi : i < w.length),
                  z.1 (i : ℤ) ⟨0, hk⟩ = w[i]} := by
          ext z
          have htoX_apply : ∀ i : ℤ, (toX z).1 i = z.1 ((m : ℤ) + i) ⟨0, hk⟩ := fun i ↦ by
            change (X.restrictShift (m : ℤ) ((X.twoSidedHigherBlockHomeomorph hk).symm
              ⟨z.1, hsub_Xk z.2⟩)).1 i = _
            simp [Subshift.coe_restrictShift, shift_apply, twoSidedHigherBlockProj_apply]
          simp only [Set.mem_preimage, mem_subshiftCylinder_iff, mem_fullCylinder_iff,
            Set.mem_ofPred_eq, Subshift.coe_restrictShift, shift_apply]
          refine forall₂_congr fun i hi ↦ ?_
          rw [htoX_apply (i : ℤ)]
        have hinv_m := congrArg ENNReal.toReal
          (hμ'_inv.shift_invariant_int (m : ℤ)
            {z : markovSubshift M' |
              ∀ (i : ℕ) (hi : i < w.length), z.1 (i : ℤ) ⟨0, hk⟩ = w[i]}
            (by
              have hcl : IsClosed ({z : markovSubshift M' |
                  ∀ (i : ℕ) (hi : i < w.length), z.1 (i : ℤ) ⟨0, hk⟩ = w[i]}) := by
                have heq : ({z : markovSubshift M' |
                    ∀ (i : ℕ) (hi : i < w.length), z.1 (i : ℤ) ⟨0, hk⟩ = w[i]} :
                    Set (markovSubshift M')) =
                    ⋂ i : Fin w.length,
                      {z : markovSubshift M' | z.1 (i.1 : ℤ) ⟨0, hk⟩ = w[i.1]} := by
                  ext z
                  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
                  exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
                rw [heq]
                exact isClosed_iInter fun i : Fin w.length ↦
                  isClosed_eq ((continuous_apply (⟨0, hk⟩ : Fin k)).comp
                    ((continuous_apply (i.1 : ℤ)).comp continuous_subtype_val)) continuous_const
              exact hcl.measurableSet))
        let S : Finset (Fin w.length → B') :=
          Finset.univ.filter fun u ↦ List.ofFn (fun i : Fin w.length ↦ u i ⟨0, hk⟩) = w
        have hS_eq :
            ({z : markovSubshift M' | ∀ (i : ℕ) (hi : i < w.length),
                z.1 (i : ℤ) ⟨0, hk⟩ = w[i]} : Set (markovSubshift M')) =
              ⋃ u ∈ S, subshiftCylinder (markovSubshift M') (List.ofFn u) := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, mem_subshiftCylinder_iff,
            mem_fullCylinder_iff, List.length_ofFn, List.getElem_ofFn, S, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hz
            refine ⟨fun i : Fin w.length ↦ z.1 (i.1 : ℤ), ?_, fun i _ ↦ rfl⟩
            refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
            simp only [List.getElem_ofFn]
            exact hz i hi₂
          · rintro ⟨u, hu_eq, hzu⟩ i hi
            have hget : u ⟨i, hi⟩ ⟨0, hk⟩ = w[i]'hi := by
              have hcon := congrArg (fun l : List B ↦ l[i]?) hu_eq
              simp only [List.getElem?_ofFn, hi, ↓reduceDIte, List.getElem?_eq_getElem] at hcon
              exact Option.some.inj hcon
            rw [hzu i hi, hget]
        have hS_disj : (S : Set (Fin w.length → B')).PairwiseDisjoint
            (fun u ↦ subshiftCylinder (markovSubshift M') (List.ofFn u)) := by
          intro u₁ _ u₂ _ h12
          change Disjoint (subshiftCylinder (markovSubshift M') (List.ofFn u₁))
            (subshiftCylinder (markovSubshift M') (List.ofFn u₂))
          rw [Set.disjoint_left]
          intro z hz₁ hz₂
          apply h12
          funext i
          have h1 := hz₁ i.1 (by simp)
          have h2 := hz₂ i.1 (by simp)
          simp only [List.getElem_ofFn] at h1 h2
          exact h1.symm.trans h2
        have hproj_sum :
            μ'.real (toX ⁻¹' subshiftCylinder X w) =
              ∑ u ∈ S, markovWordFun v' M' (List.ofFn u) := by
          rw [hpre_shift, measureReal_def, hinv_m, ← measureReal_def, hS_eq,
            measureReal_biUnion_finset hS_disj
              (fun u _ ↦ measurableSet_subshiftCylinder (markovSubshift M') (List.ofFn u))]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact hμ'_word (List.ofFn u)
        rw [hproj_sum]
        cases w with
        | nil =>
          have hS_univ : S = Finset.univ := by
            ext u
            simp [S]
          rw [hS_univ]
          have : Unique (Fin 0 → B') := Pi.uniqueOfIsEmpty _
          rw [Fintype.sum_unique]
          simp only [List.ofFn_zero, markovWordFun_nil]
        | cons a w' =>
          let wList := a :: w'
          have hwpos : 0 < wList.length := by simp [wList]
          let pOv : (Fin wList.length → B') → Prop := fun u ↦
            ∀ (t : ℕ) (ht : t + 1 < wList.length) (j : ℕ) (hj : j + 1 < k),
              u ⟨t, Nat.lt_of_succ_lt ht⟩ ⟨j + 1, hj⟩ = u ⟨t + 1, ht⟩ ⟨j, Nat.lt_of_succ_lt hj⟩
          let S_ov : Finset (Fin wList.length → B') := S.filter pOv
          have hsum_ov :
              ∑ u ∈ S, markovWordFun v' M' (List.ofFn u) =
                ∑ u ∈ S_ov, markovWordFun v M
                  (List.ofFn (u ⟨0, hwpos⟩) ++
                    List.ofFn fun t : Fin (wList.length - 1) ↦
                      u ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) := by
            rw [← Finset.sum_subset (Finset.filter_subset pOv S)]
            · refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hov := (Finset.mem_filter.mp hu).2
              rw [markovWordFun_higherBlock_list hp hk hwpos u]
              split_ifs with h
              · rfl
              · exact absurd hov h
            · intro u hu hnot
              have hno : ¬ ∀ (t : ℕ) (ht : t + 1 < wList.length) (j : ℕ) (hj : j + 1 < k),
                  u ⟨t, Nat.lt_of_succ_lt ht⟩ ⟨j + 1, hj⟩ =
                    u ⟨t + 1, ht⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
                intro hov
                apply hnot
                exact Finset.mem_filter.mpr ⟨hu, hov⟩
              rw [markovWordFun_higherBlock_list hp hk hwpos u]
              split_ifs with h
              · exact absurd h hno
              · rfl
          rw [hsum_ov]
          let tailBlock : (Fin (k - 1) → B) → (Fin wList.length → B') := fun s t j ↦
            if hsum : t.1 + j.1 < wList.length then
              wList[t.1 + j.1]'hsum
            else
              s ⟨t.1 + j.1 - wList.length, by
                have := j.2
                have := t.2
                omega⟩
          have htail_mem : ∀ s : Fin (k - 1) → B, tailBlock s ∈ S_ov := by
            intro s
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
              simp only [List.getElem_ofFn, tailBlock, add_zero]
              have ht_lt : t < wList.length := ht₂
              rw [dite_eq_left ht_lt]
            · intro t ht j hj
              dsimp only [tailBlock]
              have hidx : t + (j + 1) = (t + 1) + j := by omega
              simp only [hidx]
          have htail_bij : ∀ u ∈ S_ov, ∃! s : Fin (k - 1) → B, tailBlock s = u := by
            intro u hu
            have huS : List.ofFn (fun i : Fin wList.length ↦ u i ⟨0, hk⟩) = wList :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            have hov := (Finset.mem_filter.mp hu).2
            have hstep : ∀ (t : ℕ) (ht : t < wList.length) (j : ℕ) (hj : j < k),
                u ⟨t, ht⟩ ⟨j, hj⟩ =
                  if hsum : t + j < wList.length then
                    wList[t + j]'hsum
                  else
                    u ⟨wList.length - 1, by omega⟩ ⟨t + j - (wList.length - 1), by omega⟩ := by
              intro t ht j hj
              induction j generalizing t with
              | zero =>
                have hlt : t + 0 < wList.length := by omega
                rw [dite_eq_left hlt]
                have hget : u ⟨t, ht⟩ ⟨0, hk⟩ = wList[t]'ht := by
                  have hcon := congrArg (fun l : List B ↦ l[t]?) huS
                  simp only [List.getElem?_ofFn, ht, ↓reduceDIte, List.getElem?_eq_getElem] at hcon
                  exact Option.some.inj hcon
                simpa using hget
              | succ j ihj =>
                by_cases htm : t + 1 < wList.length
                · have hrec := hov t htm j (by omega)
                  have ih := ihj (t + 1) htm (by omega)
                  rw [hrec, ih]
                  have hidx1 : t + (j + 1) = (t + 1) + j := by omega
                  simp only [hidx1]
                · obtain rfl : t = wList.length - 1 := by omega
                  have hge : ¬ (wList.length - 1 + (j + 1) < wList.length) := by omega
                  rw [dite_eq_right hge]
                  congr 2
                  omega
            refine ⟨fun r ↦ u ⟨wList.length - 1, by omega⟩ ⟨r.1 + 1, by omega⟩, ?_, ?_⟩
            · ext t j
              rw [hstep t.1 t.2 j.1 j.2]
              dsimp only [tailBlock]
              split_ifs with hlt
              · rfl
              · congr 2
                have ht2 := t.2
                have hj2 := j.2
                omega
            · intro s hs
              ext r
              have hcol := congrFun (congrFun hs ⟨wList.length - 1, by omega⟩) ⟨r.1 + 1, by omega⟩
              dsimp only [tailBlock] at hcol
              have hge : ¬ (wList.length - 1 + (r.1 + 1) < wList.length) := by omega
              rw [dite_eq_right hge] at hcol
              have hidx : wList.length - 1 + (r.1 + 1) - wList.length = r.1 := by omega
              simpa [hidx] using hcol
          rw [← Finset.sum_bij (fun (s : Fin (k - 1) → B) _ ↦ tailBlock s)
            (fun s _ ↦ htail_mem s)
            (fun s₁ _ s₂ _ h12 ↦ by
              ext r
              have hcol := congrFun (congrFun h12 ⟨wList.length - 1, by omega⟩) ⟨r.1 + 1, by omega⟩
              dsimp only [tailBlock] at hcol
              have hge : ¬ (wList.length - 1 + (r.1 + 1) < wList.length) := by omega
              rw [dite_eq_right hge, dite_eq_right hge] at hcol
              have hidx : wList.length - 1 + (r.1 + 1) - wList.length = r.1 := by omega
              simpa [hidx] using hcol)
            (fun u hu ↦ by
              obtain ⟨s, hs, _⟩ := htail_bij u hu
              exact ⟨s, Finset.mem_univ _, hs⟩)
            (fun _ _ ↦ rfl)]
          have hword_tail : ∀ s : Fin (k - 1) → B,
              List.ofFn (tailBlock s ⟨0, hwpos⟩) ++
                (List.ofFn fun t : Fin (wList.length - 1) ↦
                  tailBlock s ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) =
              wList ++ List.ofFn s := by
            intro s
            have hlen0 : (List.ofFn (tailBlock s ⟨0, hwpos⟩)).length = k := List.length_ofFn
            have hlen_eq :
                (List.ofFn (tailBlock s ⟨0, hwpos⟩) ++
                  (List.ofFn fun t : Fin (wList.length - 1) ↦
                    tailBlock s ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)).length =
                  (wList ++ List.ofFn s).length := by
              simp; omega
            refine List.ext_getElem hlen_eq fun idx h₁ h₂ ↦ ?_
            by_cases hlt_w : idx < wList.length
            · by_cases hlt_k : idx < k
              · rw [List.getElem_append_left (by rw [hlen0]; exact hlt_k), List.getElem_ofFn,
                  List.getElem_append_left hlt_w]
                simp only [tailBlock, zero_add, hlt_w, ↓reduceDIte]
              · have hge_k : k ≤ idx := by omega
                rw [List.getElem_append_right (by rw [hlen0]; exact hge_k), List.getElem_ofFn,
                  List.getElem_append_left hlt_w]
                dsimp only [tailBlock]
                have hidx_sum : idx - k + 1 + (k - 1) = idx := by omega
                rw [dite_eq_left (by rw [hlen0]; dsimp [k]; omega)]
                congr 1
                rw [hlen0]
                dsimp [k]
                omega
            · have hge_w : wList.length ≤ idx := by omega
              rw [List.getElem_append_right hge_w, List.getElem_ofFn]
              by_cases hlt_k : idx < k
              · rw [List.getElem_append_left (by rw [hlen0]; exact hlt_k), List.getElem_ofFn]
                dsimp only [tailBlock]
                rw [dite_eq_right (by omega)]
                congr 2
                omega
              · have hge_k : k ≤ idx := by omega
                rw [List.getElem_append_right (by rw [hlen0]; exact hge_k), List.getElem_ofFn]
                dsimp only [tailBlock]
                rw [dite_eq_right (by rw [hlen0]; dsimp [k]; omega)]
                congr 2
                rw [hlen0]
                dsimp [k]
                omega
          have hcollapse :
              (∑ s : Fin (k - 1) → B,
                markovWordFun v M
                  (List.ofFn (tailBlock s ⟨0, hwpos⟩) ++
                    List.ofFn fun t : Fin (wList.length - 1) ↦
                      tailBlock s ⟨t.1 + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) =
              ∑ s : Fin (k - 1) → B, markovWordFun v M (wList ++ List.ofFn s) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hword_tail s]
          rw [hcollapse]
          exact (wordFun_sum_append_fin (markovWordFun_conditions hp).sum_append wList (k - 1)).symm
    exact (MeasurableEmbedding.subtype_coe X.isClosed.measurableSet).map_injective hpush_full
  exact ⟨k, hk, γ_k, ϕ_k, f, μ', hsub_Xk, hγ_comm, hϕ_tri, hϕk_mor, hϕk_surj, hϕk_oneBlock,
    hμ'_inv, hμ'_word, hmap_eq⟩

/-- **Section 3 higher-block `1`-block reduction triangle (`soficMeasures.tex:283–290`)**:
given an SFT `X` carrying an unrestricted `1`-step Markov measure `μ` and a shift-equivariant
continuous map `ϕ : X → Y`, there exist `0 < k`, a topological conjugacy
`γ_k : X ≃ₜ X.twoSidedHigherBlock hk`, a `1`-block morphism `ϕ_k : X.twoSidedHigherBlock hk → Y`
with `ϕ_k ∘ γ_k = ϕ`, and `f : (Fin k → B) → A` preserving `IsOfFiniteType`,
`IsOneStepMarkovMeasureUnrestricted`, surjectivity (`IsFactorMap`), and the pushforward measure. -/
theorem exists_higherBlock_oneBlock_triangle
    {B : Type*} [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    [Fintype B] [Inhabited B]
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [Finite A]
    {X : Subshift B ℤ} {Y : Subshift A ℤ} {μ : Measure X} {ϕ : X → Y}
    (hX : X.IsOfFiniteType) (hμ : IsOneStepMarkovMeasureUnrestricted X μ)
    (hϕ : X.IsMorphism Y ϕ) :
    ∃ (k : ℕ) (hk : 0 < k) (γ_k : X ≃ₜ X.twoSidedHigherBlock hk)
      (ϕ_k : X.twoSidedHigherBlock hk → Y) (f : (Fin k → B) → A),
      (X.twoSidedHigherBlock hk).IsOfFiniteType ∧
      (∀ (g : ℤ) (x : X),
        γ_k (X.restrictShift g x) = (X.twoSidedHigherBlock hk).restrictShift g (γ_k x)) ∧
      (∀ x : X, ϕ_k (γ_k x) = ϕ x) ∧
      (X.twoSidedHigherBlock hk).IsMorphism Y ϕ_k ∧
      (Function.Surjective ϕ → (X.twoSidedHigherBlock hk).IsFactorMap Y ϕ_k) ∧
      (∀ (z : X.twoSidedHigherBlock hk) (i : ℤ), (ϕ_k z).1 i = f (z.1 i)) ∧
      IsOneStepMarkovMeasureUnrestricted (X.twoSidedHigherBlock hk) (μ.map γ_k) ∧
      (μ.map γ_k).map ϕ_k = μ.map ϕ := by
  classical
  have : SecondCountableTopology B := Finite.toSecondCountableTopology
  rcases hμ with ⟨hμ_inv, v, M, hp, hXM, hμ_word⟩
  obtain ⟨k, hk, γ_k, ϕ_k, f, μ', hsub_Xk, hγ_comm, hϕ_tri, hϕk_mor, hϕk_surj, hϕk_oneBlock,
    hμ'_inv, hμ'_word, hmap_toX⟩ :=
    higherBlock_markov_presentation_core v M hp hXM hμ_inv hμ_word hϕ
  have hXk_sft : (X.twoSidedHigherBlock hk).IsOfFiniteType :=
    isOfFiniteType_twoSidedHigherBlock hX hk
  have hincl_cont : Continuous (Set.inclusion hsub_Xk) := continuous_inclusion hsub_Xk
  have hmap_γ : μ.map γ_k = μ'.map (Set.inclusion hsub_Xk) := by
    rw [← hmap_toX, Measure.map_map γ_k.continuous.measurable
      (γ_k.symm.continuous.comp hincl_cont).measurable]
    have hcomp : γ_k ∘ (γ_k.symm ∘ Set.inclusion hsub_Xk) = Set.inclusion hsub_Xk :=
      funext fun z ↦ γ_k.apply_symm_apply (Set.inclusion hsub_Xk z)
    rw [hcomp]
  have hmap_inv : IsShiftInvariantMeasure (X.twoSidedHigherBlock hk) (μ.map γ_k) :=
    isShiftInvariantMeasure_map hμ_inv γ_k.continuous (hγ_comm 1)
  have hmap_word : ∀ w : List (Fin k → B),
      wordMeasure (μ.map γ_k) w =
        markovWordFun (higherBlockMarkovVec v M k) (higherBlockMarkovMat M hk) w := by
    intro w
    rw [hmap_γ, wordMeasure_def, measureReal_def,
      Measure.map_apply hincl_cont.measurable
        (measurableSet_subshiftCylinder (X.twoSidedHigherBlock hk) w),
      ← measureReal_def]
    exact hμ'_word w
  have hmap_markov : IsOneStepMarkovMeasureUnrestricted (X.twoSidedHigherBlock hk) (μ.map γ_k) :=
    ⟨hmap_inv, higherBlockMarkovVec v M k, higherBlockMarkovMat M hk,
      isMarkovPairUnrestricted_higherBlock hp hk, hsub_Xk, hmap_word⟩
  have hmap_tri : (μ.map γ_k).map ϕ_k = μ.map ϕ := by
    rw [Measure.map_map hϕk_mor.1.measurable γ_k.continuous.measurable]
    congr 1
    exact funext hϕ_tri
  exact ⟨k, hk, γ_k, ϕ_k, f, hXk_sft, hγ_comm, hϕ_tri, hϕk_mor,
    fun hsurj ↦ ⟨hϕk_mor, hϕk_surj hsurj⟩,
    hϕk_oneBlock, hmap_markov, hmap_tri⟩

/-- **Higher-block `1`-block reduction (Section 3, TikZ diagram)**: any invariant sofic morphism
measure `ν` on `Y` arises from a Markov pair `(v', M')` on a finite alphabet `B'` via a `1`-block
morphism `ϕ' : markovSubshift M' → Y`. -/
theorem exists_oneBlock_sofic_presentation {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Finite A] {Y : Subshift A ℤ} {ν : Measure Y}
    (hν : IsSoficMorphismMeasure Y ν) :
    ∃ (B' : Type u) (_ : TopologicalSpace B') (_ : DiscreteTopology B')
      (_ : MeasurableSpace B') (_ : BorelSpace B') (_ : Fintype B')
      (v' : B' → ℝ) (M' : Matrix B' B' ℝ) (f : B' → A)
      (μ' : Measure (markovSubshift M')) (ϕ' : markovSubshift M' → Y),
      IsMarkovPairUnrestricted v' M' ∧
      IsShiftInvariantMeasure (markovSubshift M') μ' ∧
      (∀ w : List B', wordMeasure μ' w = markovWordFun v' M' w) ∧
      (markovSubshift M').IsMorphism Y ϕ' ∧
      (∀ (x : markovSubshift M') (i : ℤ), (ϕ' x).1 i = f (x.1 i)) ∧
      μ'.map ϕ' = ν := by
  classical
  rcases hν with
    ⟨B, tB, dB, mB, bB, ftB, iB, X, μ, ϕ, _, ⟨hμ_inv, v, M, hp, hXM, hμ_word⟩, hϕ_mor, rfl⟩
  have : SecondCountableTopology B := Finite.toSecondCountableTopology
  obtain ⟨k, hk, γ_k, ϕ_k, f, μ', hsub_Xk, _, hϕ_tri, hϕk_mor, _, hϕk_oneBlock,
    hμ'_inv, hμ'_word, hmap_toX⟩ :=
    higherBlock_markov_presentation_core v M hp hXM hμ_inv hμ_word hϕ_mor
  let ϕ' : markovSubshift (higherBlockMarkovMat M hk) → Y := ϕ_k ∘ Set.inclusion hsub_Xk
  have hϕ'_oneBlock :
      ∀ (x : markovSubshift (higherBlockMarkovMat M hk)) (i : ℤ), (ϕ' x).1 i = f (x.1 i) :=
    fun x i ↦ hϕk_oneBlock (Set.inclusion hsub_Xk x) i
  have hϕ'_mor : (markovSubshift (higherBlockMarkovMat M hk)).IsMorphism Y ϕ' :=
    ⟨hϕk_mor.1.comp (continuous_inclusion hsub_Xk), fun g x ↦ by
      have hincl_comm :
          Set.inclusion hsub_Xk ((markovSubshift (higherBlockMarkovMat M hk)).restrictShift g x) =
            (X.twoSidedHigherBlock hk).restrictShift g (Set.inclusion hsub_Xk x) := rfl
      dsimp only [ϕ', Function.comp_apply]
      rw [hincl_comm, hϕk_mor.2 g]⟩
  have hmap_ν : μ'.map ϕ' = μ.map ϕ := by
    have hcomp : ϕ' = ϕ ∘ (γ_k.symm ∘ Set.inclusion hsub_Xk) := by
      funext x
      dsimp only [ϕ', Function.comp_apply]
      rw [← hϕ_tri (γ_k.symm (Set.inclusion hsub_Xk x)), γ_k.apply_symm_apply]
    rw [hcomp, ← Measure.map_map hϕ_mor.1.measurable
      (γ_k.symm.continuous.comp (continuous_inclusion hsub_Xk)).measurable, hmap_toX]
  exact ⟨Fin k → B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    higherBlockMarkovVec v M k, higherBlockMarkovMat M hk, f, μ', ϕ',
    isMarkovPairUnrestricted_higherBlock hp hk, hμ'_inv, hμ'_word, hϕ'_mor, hϕ'_oneBlock, hmap_ν⟩

/-- **Higher-block `1`-block surjective factor presentation (Section 3, TikZ diagram)**: any
unrestricted sofic measure `ν` on `Y` arises from an SFT `X' = X^{(k)}` carrying an unrestricted
`1`-step Markov measure `μ'` via a surjective `1`-block factor map `ϕ' : X' → Y`. -/
theorem exists_oneBlock_sofic_factor_presentation {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Finite A]
    {Y : Subshift A ℤ} {ν : Measure Y} (hν : IsSoficMeasureUnrestricted Y ν) :
    ∃ (B' : Type u) (_ : TopologicalSpace B') (_ : DiscreteTopology B')
      (_ : MeasurableSpace B') (_ : BorelSpace B') (_ : Fintype B') (_ : Inhabited B')
      (X' : Subshift B' ℤ) (μ' : Measure X') (ϕ' : X' → Y) (f : B' → A),
      X'.IsOfFiniteType ∧
      IsOneStepMarkovMeasureUnrestricted X' μ' ∧
      X'.IsFactorMap Y ϕ' ∧
      (∀ (x : X') (i : ℤ), (ϕ' x).1 i = f (x.1 i)) ∧
      μ'.map ϕ' = ν := by
  classical
  rcases hν with ⟨B, tB, dB, mB, bB, ftB, iB, X, μ, ϕ, hX, hμ, hϕ, rfl⟩
  obtain ⟨k, hk, γ_k, ϕ_k, f, hXk_sft, _, _, _, hϕk_fac, hϕk_oneBlock, hmap_markov, hmap_tri⟩ :=
    exists_higherBlock_oneBlock_triangle hX hμ hϕ.1
  exact ⟨Fin k → B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, X.twoSidedHigherBlock hk, μ.map γ_k, ϕ_k, f, hXk_sft, hmap_markov,
    hϕk_fac hϕ.2, hϕk_oneBlock, hmap_tri⟩

end SoficDefinitions

end Papers.arxiv_2604_11212
