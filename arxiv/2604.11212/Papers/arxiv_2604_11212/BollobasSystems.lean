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

public import Papers.arxiv_2604_11212.ThreeLetterSharpness
public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Defs

import Mathlib.Tactic.FinCases

/-!
# Bollobás `t`-Systems, Repaired Theorem 6.2, and Exponential Markov Bound

Formalizes Section 6 (`\label{sectionBollobas}`, `soficMeasures.tex:1020–1080`) of *Sofic measures*
(`arXiv:2604.11212` v2) under standard Lean axioms: `IsBollobasTSystem`,
`theoremHF_of_isBollobasTSystem`, repaired `theoremBollobasSyst` / `_leftAction`,
`theoremBollobasSyst_counterexample`, and Section 6 recalls.
-/

public section
noncomputable section
open MeasureTheory SymbolicDynamics.FullShift TauCeti.LinearRepresentation
namespace Papers.arxiv_2604_11212

/-! ### 1. Bollobás `t`-Systems and Hegedűs–Frankl Bound -/

/-- `(U, V)` is a **Bollobás `t`-system** if `finrank (U i ⊓ V i) ≤ t` and
`t < finrank (U i ⊓ V j)` for all `i < j`. -/
@[expose] def IsBollobasTSystem {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (t : ℕ) {m : ℕ} (U V : Fin m → Submodule K W) : Prop :=
  (∀ i : Fin m, Module.finrank K ↥(U i ⊓ V i) ≤ t) ∧
    ∀ {i j : Fin m}, i < j → t < Module.finrank K ↥(U i ⊓ V j)

/-- Definitional unfolding of `IsBollobasTSystem`. -/
theorem isBollobasTSystem_def {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (t : ℕ) {m : ℕ} (U V : Fin m → Submodule K W) :
    IsBollobasTSystem t U V = ((∀ i : Fin m, Module.finrank K ↥(U i ⊓ V i) ≤ t) ∧
      ∀ {i j : Fin m}, i < j → t < Module.finrank K ↥(U i ⊓ V j)) := rfl

/-- Characterization of `IsBollobasTSystem` by diagonal and off-diagonal `finrank` bounds. -/
@[simp, grind =]
theorem isBollobasTSystem_iff {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {t m : ℕ} {U V : Fin m → Submodule K W} :
    IsBollobasTSystem t U V ↔ (∀ i : Fin m, Module.finrank K ↥(U i ⊓ V i) ≤ t) ∧
      ∀ {i j : Fin m}, i < j → t < Module.finrank K ↥(U i ⊓ V j) := Iff.rfl

/-- At `t = 0`, `IsBollobasTSystem 0 U V` coincides with `Submodule.IsSkewBollobasSystem U V`. -/
theorem isBollobasTSystem_zero_iff {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {m : ℕ} {U V : Fin m → Submodule K W} :
    IsBollobasTSystem 0 U V ↔ Submodule.IsSkewBollobasSystem U V := by
  have : ∀ i : Fin m, FiniteDimensional K (U i) := fun _ ↦ inferInstance
  rw [isBollobasTSystem_iff, Submodule.isSkewBollobasSystem_iff_finrank]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ Nat.le_zero.mp (h1 i), fun _ _ hij ↦ h2 hij⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).le, fun hij ↦ h2 hij⟩⟩

/-- **Theorem 6.1**: any Bollobás `t`-system `(U, V)` of length `m` in `W`
satisfies `m ≤ 2 ^ (finrank K W - t)`. -/
theorem theoremHF_of_isBollobasTSystem {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {t m : ℕ} {U V : Fin m → Submodule K W}
    (h : IsBollobasTSystem t U V) : m ≤ 2 ^ (Module.finrank K W - t) := theoremHF U V h.1 h.2

/-! ### 2. Repaired Theorem 6.2 -/

private lemma vecMulLinear_mul {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    (A * B).vecMulLinear = B.vecMulLinear.comp A.vecMulLinear := by
  rw [← Matrix.mulVecLin_transpose, Matrix.transpose_mul, Matrix.mulVecLin_mul,
    Matrix.mulVecLin_transpose, Matrix.mulVecLin_transpose]

private lemma finrank_range_vecMulLinear {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    Module.finrank K (LinearMap.range M.vecMulLinear) = M.rank := by
  rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]

private lemma ker_vecMulLinear_mul_eq {K : Type*} [Field K] {n r : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (hAB : (A * B).rank = r) (hA : A.rank = r) :
    LinearMap.ker (A * B).vecMulLinear = LinearMap.ker A.vecMulLinear := by
  refine (Submodule.eq_of_le_of_finrank_eq
    (by rw [vecMulLinear_mul]; exact LinearMap.ker_le_ker_comp _ _) ?_).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker (A * B).vecMulLinear
  have h2 := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
  rw [finrank_range_vecMulLinear, hAB] at h1; rw [finrank_range_vecMulLinear, hA] at h2; omega

private lemma comp_rank_range {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (f g : W →ₗ[K] W) (r : ℕ) (hf : Module.finrank K (LinearMap.range f) = r)
    (hg : Module.finrank K (LinearMap.range g) = r)
    (hdisj : LinearMap.ker g ⊓ LinearMap.range f = ⊥) :
    Module.finrank K (LinearMap.range (g.comp f)) = r ∧
      LinearMap.range (g.comp f) = LinearMap.range g := by
  have hker : LinearMap.ker (g.comp f) = LinearMap.ker f := le_antisymm (fun x hx ↦ by
    have hm : f x ∈ LinearMap.ker g ⊓ LinearMap.range f := ⟨hx, LinearMap.mem_range_self f x⟩
    rwa [hdisj, Submodule.mem_bot] at hm) (LinearMap.ker_le_ker_comp f g)
  have h1 := LinearMap.finrank_range_add_finrank_ker (g.comp f)
  have h2 := LinearMap.finrank_range_add_finrank_ker f; rw [hker] at h1
  have hrk : Module.finrank K (LinearMap.range (g.comp f)) = r := by omega
  exact ⟨hrk, Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range f g)
    (hrk.trans hg.symm)⟩

private lemma list_ofFn_eq_map_finRange {α : Type*} {m : ℕ} (f : Fin m → α) :
    List.ofFn f = (List.finRange m).map f := List.ext_getElem (by simp) fun i _ _ ↦ by simp

private lemma length_flatten_ofFn {α : Type*} :
    ∀ {m : ℕ} (f : Fin m → List α), (List.ofFn f).flatten.length = ∑ i : Fin m, (f i).length
  | 0, _ => by simp
  | _ + 1, f => by rw [List.ofFn_succ, List.flatten_cons, List.length_append,
      Fin.sum_univ_succ, length_flatten_ofFn]

private def finSlice (m a b : ℕ) : List (Fin m) := ((List.finRange m).drop a).take (b - a)

private lemma finSlice_append {m a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    finSlice m a b ++ finSlice m b c = finSlice m a c := by
  have hd : ((List.finRange m).drop a).drop (b - a) = (List.finRange m).drop b := by
    rw [List.drop_drop, show a + (b - a) = b by omega]
  rw [finSlice, finSlice, finSlice, ← hd, ← List.take_add, show b - a + (c - b) = c - a by omega]

private lemma finSlice_singleton {m a : ℕ} (ha : a < m) : finSlice m a (a + 1) = [⟨a, ha⟩] :=
  List.ext_getElem (by simp [finSlice]; omega) fun i h₁ _ ↦ by
    obtain rfl : i = 0 := (by simp [finSlice] at h₁; omega)
    simp [finSlice]

private lemma finSlice_cons {m a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    finSlice m a b = ⟨a, by omega⟩ :: finSlice m (a + 1) b := by
  rw [← finSlice_append (Nat.le_succ a) hab, finSlice_singleton (by omega), List.singleton_append]

private lemma finSlice_snoc {m a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    finSlice m a b = finSlice m a (b - 1) ++ [⟨b - 1, by omega⟩] := by
  have hs : finSlice m (b - 1) b = [⟨b - 1, by omega⟩] := by
    simpa [show b - 1 + 1 = b by omega] using finSlice_singleton (m := m) (a := b - 1) (by omega)
  rw [← finSlice_append (by omega : a ≤ b - 1) (Nat.sub_le b 1), hs]

private lemma matrixWord_flatten_append {A : Type*} {n m : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (ws : Fin m → List A)
    (L₁ L₂ : List (Fin m)) : rep.matrixWord ((L₁ ++ L₂).map ws).flatten =
      rep.matrixWord (L₁.map ws).flatten * rep.matrixWord (L₂.map ws).flatten := by
  rw [List.map_append, List.flatten_append, TauCeti.LinearRepresentation.matrixWord_append]

private lemma finSlice_rank_eq {A : Type*} {n m r : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (ws : Fin m → List A)
    (hrank_each : ∀ i : Fin m, (rep.matrixWord (ws i)).rank = r)
    (hrank_prod : (rep.matrixWord (List.ofFn ws).flatten).rank = r)
    {a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    (rep.matrixWord ((finSlice m a b).map ws).flatten).rank = r :=
  le_antisymm
    (by rw [finSlice_cons hab hbm, show (⟨a, by omega⟩ :: finSlice m (a + 1) b) =
          [⟨a, by omega⟩] ++ finSlice m (a + 1) b from rfl, matrixWord_flatten_append]
        simpa [hrank_each ⟨a, by omega⟩] using
          Matrix.rank_mul_le_left (rep.matrixWord (ws ⟨a, by omega⟩)) _)
    (by rw [← hrank_prod, list_ofFn_eq_map_finRange, show List.finRange m = finSlice m 0 a ++
          (finSlice m a b ++ finSlice m b m) from by
            rw [finSlice_append hab.le hbm, finSlice_append (Nat.zero_le a) (hab.le.trans hbm)]
            simp [finSlice], matrixWord_flatten_append, matrixWord_flatten_append]
        exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _))

private lemma bollo_right_action {A : Type*} {n m r : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (ws : Fin m → List A)
    (hne : ∀ i : Fin m, ws i ≠ []) (hrank_each : ∀ i : Fin m, (rep.matrixWord (ws i)).rank = r)
    (hrank_prod : (rep.matrixWord (List.ofFn ws).flatten).rank = r)
    (hmax : ∀ (m' : ℕ) (ws' : Fin m' → List A), (∀ i, ws' i ≠ []) →
      (∀ i, (rep.matrixWord (ws' i)).rank = r) →
      (rep.matrixWord (List.ofFn ws').flatten).rank = r → m' ≤ m) :
    let U : Fin (m - 1) → Submodule ℝ (Fin n → ℝ) := fun i ↦
      LinearMap.ker (rep.matrixWord (ws ⟨i.1 + 1, by omega⟩)).vecMulLinear
    let V : Fin (m - 1) → Submodule ℝ (Fin n → ℝ) := fun i ↦
      LinearMap.range (rep.matrixWord (ws ⟨i.1, by omega⟩)).vecMulLinear
    IsBollobasTSystem 0 U V := by
  intro U V; let M (i : Fin m) := rep.matrixWord (ws i)
  let mat (a b : ℕ) := rep.matrixWord ((finSlice m a b).map ws).flatten
  let lin (a b : ℕ) := (mat a b).vecMulLinear
  have hdiag : ∀ i : Fin (m - 1), Module.finrank ℝ ↥(U i ⊓ V i) ≤ 0 := fun i ↦ by
    have h2 : finSlice m i.1 (i.1 + 2) = [⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩] := by
      rw [finSlice_cons (by omega : i.1 < i.1 + 2) (by omega), finSlice_cons (by omega)
        (by omega), show finSlice m (i.1 + 2) (i.1 + 2) = [] from by simp [finSlice]]
    have hker := ker_vecMulLinear_mul_eq (by
      simpa [M, h2, matrixWord_append] using finSlice_rank_eq rep ws hrank_each hrank_prod
        (by omega : i.1 < i.1 + 2) (by omega) :
      (M ⟨i.1, by omega⟩ * M ⟨i.1 + 1, by omega⟩).rank = r) (hrank_each ⟨i.1, by omega⟩)
    rw [vecMulLinear_mul] at hker
    have hbot : U i ⊓ V i = ⊥ := by rw [eq_bot_iff]; rintro _ ⟨hxU, y, rfl⟩; exact hker.le hxU
    rw [hbot, finrank_bot]
  refine ⟨hdiag, fun {i j} hij ↦ ?_⟩
  by_contra h0; rw [Nat.not_lt, Nat.le_zero, Submodule.finrank_eq_zero] at h0
  have hdj : U j ⊓ V j = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hdiag j))
  have hsr : ∀ {a b}, a < b → b ≤ m → (mat a b).rank = r :=
    fun hab hbm ↦ finSlice_rank_eq rep ws hrank_each hrank_prod hab hbm
  have hrkL {a b} (hab : a < b) (hbm : b ≤ m) :
      Module.finrank ℝ (LinearMap.range (lin a b)) = r := by
    simp only [lin, finrank_range_vecMulLinear]; exact hsr hab hbm
  have hrng : ∀ {a b} (hab : a < b) (hbm : b ≤ m), LinearMap.range (lin a b) =
      LinearMap.range (M ⟨b - 1, by omega⟩).vecMulLinear := fun {a b} hab hbm ↦ by
    have hEq : mat a b = mat a (b - 1) * M ⟨b - 1, by omega⟩ := by
      simp only [mat]; rw [finSlice_snoc hab hbm, matrixWord_flatten_append]; simp [M]
    exact Submodule.eq_of_le_of_finrank_eq
      (by simp only [lin]; rw [hEq, vecMulLinear_mul]; exact LinearMap.range_comp_le_range _ _)
      (by rw [hrkL hab hbm, finrank_range_vecMulLinear, hrank_each _])
  have hker : ∀ {a b} (hab : a < b) (hbm : b ≤ m), LinearMap.ker (lin a b) =
      LinearMap.ker (M ⟨a, by omega⟩).vecMulLinear := fun {a b} hab hbm ↦ by
    have hEq : mat a b = M ⟨a, by omega⟩ * mat (a + 1) b := by
      simp only [mat]; rw [finSlice_cons hab hbm, show (⟨a, by omega⟩ :: finSlice m (a + 1) b) =
        [⟨a, by omega⟩] ++ finSlice m (a + 1) b from rfl, matrixWord_flatten_append]; simp [M]
    simp only [lin]; rw [hEq]; exact ker_vecMulLinear_mul_eq (hEq ▸ hsr hab hbm) (hrank_each _)
  have hpm := comp_rank_range (lin 0 (j.1 + 1)) (lin (i.1 + 1) (j.1 + 1)) r
    (hrkL (Nat.zero_lt_succ _) (by omega)) (hrkL (by omega : i.1 + 1 < j.1 + 1) (by omega))
    (by rw [hker (by omega : i.1 + 1 < j.1 + 1) (by omega),
      hrng (Nat.zero_lt_succ _) (by omega)]; exact h0)
  have hpms := comp_rank_range ((lin (i.1 + 1) (j.1 + 1)).comp (lin 0 (j.1 + 1)))
    (lin (j.1 + 1) m) r hpm.1 (hrkL (by omega : j.1 + 1 < m) le_rfl)
    (by rw [hker (by omega : j.1 + 1 < m) le_rfl, hpm.2,
      hrng (by omega : i.1 + 1 < j.1 + 1) (by omega)]; exact hdj)
  let P := finSlice m 0 (j.1 + 1) ++ finSlice m (i.1 + 1) (j.1 + 1) ++ finSlice m (j.1 + 1) m
  have hP_len : m < P.length := by simp only [P, List.length_append, finSlice, List.length_take,
    List.length_drop, List.length_finRange]; have : i.1 < j.1 := hij; omega
  have hle := hmax P.length (fun t ↦ ws P[t.1]) (fun t ↦ hne _) (fun t ↦ hrank_each _) (by
    rw [list_ofFn_eq_map_finRange, show (List.finRange P.length).map (fun t ↦ ws P[t.1]) =
      P.map ws from List.ext_getElem (by simp) fun _ _ _ ↦ by simp]
    dsimp only [P]; rw [matrixWord_flatten_append, matrixWord_flatten_append,
      ← finrank_range_vecMulLinear, vecMulLinear_mul, vecMulLinear_mul]; exact hpms.1)
  omega

/-- **Repaired Theorem 6.2 (`\label{theoremBollobasSyst}`, right-acting convention)**: maximal
nonempty rank-`r` tuples yield a Bollobás `0`-system `(ker(φ(w_{i+1}).vecMulLinear),
  range(...))`. -/
theorem theoremBollobasSyst {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (_hμ : IsSoficMorphismMeasure Y μ)
    {k : ℕ} (_hk : IsKStepMarkovMeasureUnrestricted Y μ k)
    {n m r : ℕ} (_hm : 2 ≤ m) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (ws : Fin m → List A) (hne : ∀ i : Fin m, ws i ≠ [])
    (hrank_each : ∀ i : Fin m, (rep.matrixWord (ws i)).rank = r)
    (hrank_prod : (rep.matrixWord (List.ofFn ws).flatten).rank = r)
    (hmax : ∀ (m' : ℕ) (ws' : Fin m' → List A), (∀ i, ws' i ≠ []) →
      (∀ i, (rep.matrixWord (ws' i)).rank = r) →
      (rep.matrixWord (List.ofFn ws').flatten).rank = r → m' ≤ m) :
    let U : Fin (m - 1) → Submodule ℝ (Fin n → ℝ) := fun i ↦
      LinearMap.ker (rep.matrixWord (ws ⟨i.1 + 1, by omega⟩)).vecMulLinear
    let V : Fin (m - 1) → Submodule ℝ (Fin n → ℝ) := fun i ↦
      LinearMap.range (rep.matrixWord (ws ⟨i.1, by omega⟩)).vecMulLinear
    IsBollobasTSystem 0 U V ∧ Submodule.IsSkewBollobasSystem U V :=
  have h := bollo_right_action rep ws hne hrank_each hrank_prod hmax
  ⟨h, isBollobasTSystem_zero_iff.mp h⟩

private lemma flatten_ofFn_rev {α : Type*} {m : ℕ} (ws : Fin m → List α) :
    (List.ofFn fun i : Fin m ↦ (ws i.rev).reverse).flatten = (List.ofFn ws).flatten.reverse := by
  rw [list_ofFn_eq_map_finRange, list_ofFn_eq_map_finRange, show (List.finRange m).map
    (fun i ↦ (ws i.rev).reverse) = (((List.finRange m).map ws).map List.reverse).reverse from
      List.ext_getElem (by simp) fun _ _ _ ↦ by
        simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange, List.length_map,
          List.length_finRange]; exact congrArg (fun k : Fin m ↦ (ws k).reverse)
            (Fin.ext (by rw [Fin.val_rev]; simp; omega)), List.flatten_reverse, List.map_map]; simp

/-- **Repaired Theorem 6.2 (`\label{theoremBollobasSyst}`, left-acting `mulVecLin` convention)**. -/
theorem theoremBollobasSyst_leftAction {A : Type*} {n m r : ℕ} (_hm : 2 ≤ m)
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (ws : Fin m → List A) (hne : ∀ i : Fin m, ws i ≠ [])
    (hrank_each : ∀ i : Fin m, (rep.matrixWord (ws i)).rank = r)
    (hrank_prod : (rep.matrixWord (List.ofFn ws).flatten).rank = r)
    (hmax : ∀ (m' : ℕ) (ws' : Fin m' → List A), (∀ i, ws' i ≠ []) →
      (∀ i, (rep.matrixWord (ws' i)).rank = r) →
      (rep.matrixWord (List.ofFn ws').flatten).rank = r → m' ≤ m) :
    let U : Fin (m - 1) → Submodule ℝ (Fin n → ℝ) := fun i ↦
      LinearMap.range (rep.matrixWord (ws ⟨i.1 + 1, by omega⟩)).mulVecLin
    let V : Fin (m - 1) → Submodule ℝ (Fin n → ℝ) := fun i ↦
      LinearMap.ker (rep.matrixWord (ws ⟨i.1, by omega⟩)).mulVecLin
    IsBollobasTSystem 0 U V ∧ Submodule.IsSkewBollobasSystem U V := by
  intro U V
  let repT : TauCeti.LinearRepresentation A (Fin n) ℝ :=
    { init := rep.init, transition := fun a ↦ (rep.transition a).transpose, final := rep.final }
  have hmatT : ∀ w : List A, repT.matrixWord w = (rep.matrixWord w.reverse).transpose := fun w ↦ by
    induction w with | nil => simp [repT] | cons a w ih => simp only [matrixWord_cons, ih,
      List.reverse_cons, matrixWord_append, Matrix.transpose_mul]; simp [repT]
  let wsR : Fin m → List A := fun i ↦ (ws i.rev).reverse
  have hrev := (isBollobasTSystem_zero_iff.mp (bollo_right_action (r := r) repT wsR
    (fun i h ↦ hne i.rev (by simpa [wsR] using congrArg List.reverse h))
    (fun i ↦ by simp only [wsR, hmatT, Matrix.rank_transpose, List.reverse_reverse, hrank_each])
    (by dsimp only [wsR]; rw [flatten_ofFn_rev, hmatT, Matrix.rank_transpose, List.reverse_reverse,
      hrank_prod]) (fun m' ws' hne' hrk' _ ↦ hmax m' (fun i ↦ (ws' i.rev).reverse)
      (fun i h ↦ hne' i.rev (by simpa using congrArg List.reverse h))
      (fun i ↦ by have := hrk' i.rev; rwa [hmatT, Matrix.rank_transpose] at this)
      (by rwa [flatten_ofFn_rev, ← Matrix.rank_transpose, ← hmatT])))).reverse
  have hVU : (fun j : Fin (m - 1) ↦ LinearMap.range
      (repT.matrixWord (wsR ⟨j.1, by omega⟩)).vecMulLinear) ∘ Fin.rev = U ∧
    (fun j : Fin (m - 1) ↦ LinearMap.ker
      (repT.matrixWord (wsR ⟨j.1 + 1, by omega⟩)).vecMulLinear) ∘ Fin.rev = V := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    · dsimp only [Function.comp_apply, wsR, U, V]
      rw [hmatT, List.reverse_reverse, Matrix.vecMulLinear_transpose]
      first | exact congrArg (fun j : Fin m ↦ LinearMap.range (rep.matrixWord (ws j)).mulVecLin)
                (Fin.ext (by simp only [Fin.val_rev]; omega))
            | exact congrArg (fun j : Fin m ↦ LinearMap.ker (rep.matrixWord (ws j)).mulVecLin)
                (Fin.ext (by simp only [Fin.val_rev]; omega))
  rw [hVU.1, hVU.2] at hrev; exact ⟨isBollobasTSystem_zero_iff.mpr hrev, hrev⟩

/-- When `μ` is `k`-step Markov (`k ≥ 1`) with reduced representation `rep` and `2 ≤ r`, any
nonempty rank-`r` tuple of length `≥ 2` extends to a maximal length `m < k`. -/
theorem exists_max_nonempty_rank_seq_of_isKStepMarkov {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [Fintype A] {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    {n k r : ℕ} (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (hred : IsReducedRep rep)
    (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w)
    (hk : IsKStepMarkovMeasureUnrestricted Y μ k) (hr : 2 ≤ r) {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    (ws₀ : Fin m₀ → List A) (hne₀ : ∀ i, ws₀ i ≠ [])
    (hrk₀ : ∀ i, (rep.matrixWord (ws₀ i)).rank = r)
    (hprod₀ : (rep.matrixWord (List.ofFn ws₀).flatten).rank = r) :
    ∃ (m : ℕ) (ws : Fin m → List A), m₀ ≤ m ∧ m < k ∧ (∀ i, ws i ≠ []) ∧
      (∀ i, (rep.matrixWord (ws i)).rank = r) ∧ (rep.matrixWord (List.ofFn ws).flatten).rank = r ∧
      (∀ (m' : ℕ) (ws' : Fin m' → List A), (∀ i, ws' i ≠ []) →
        (∀ i, (rep.matrixWord (ws' i)).rank = r) →
        (rep.matrixWord (List.ofFn ws').flatten).rank = r → m' ≤ m) := by
  classical
  have hk_rank := (theoremHolland hμ (by
    have := (Matrix.rank_le_card_height (rep.matrixWord (ws₀ ⟨0, by omega⟩))).trans_eq
      (Fintype.card_fin n); rw [hrk₀] at this; omega) rep hred hrep hk.1).mp hk
  have hlt_k : ∀ {m' : ℕ} (ws' : Fin m' → List A), (∀ i, ws' i ≠ []) →
      (rep.matrixWord (List.ofFn ws').flatten).rank = r → m' < k := fun {m'} ws' hne' _ ↦ by
    by_contra hge
    have hsum : m' ≤ ∑ i : Fin m', (ws' i).length := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        Nat.succ_le_of_lt (List.length_pos_of_ne_nil (hne' i))
    have hlen : k ≤ (List.ofFn ws').flatten.length := by rw [length_flatten_ofFn]; omega
    have := (Matrix.rank_mul_le_left (rep.matrixWord ((List.ofFn ws').flatten.take k))
      (rep.matrixWord ((List.ofFn ws').flatten.drop k))).trans
      (hk_rank ((List.ofFn ws').flatten.take k) (List.length_take_of_le hlen))
    rw [← matrixWord_append, List.take_append_drop] at this; omega
  let S := (Finset.range k).filter fun m' ↦ ∃ ws' : Fin m' → List A, (∀ i, ws' i ≠ []) ∧
    (∀ i, (rep.matrixWord (ws' i)).rank = r) ∧ (rep.matrixWord (List.ofFn ws').flatten).rank = r
  have hm₀ : m₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt_k ws₀ hne₀ hprod₀), ws₀, hne₀, hrk₀, hprod₀⟩
  obtain ⟨hm_k, ws, hne, hrk, hprod⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨m₀, hm₀⟩)
  exact ⟨S.max' ⟨m₀, hm₀⟩, ws, Finset.le_max' S m₀ hm₀, Finset.mem_range.mp hm_k, hne, hrk,
    hprod, fun m' ws' h1 h2 h3 ↦ Finset.le_max' S m'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt_k ws' h1 h3), ws', h1, h2, h3⟩)⟩

/-! ### 3. Counterexample to Literal `\label{theoremBollobasSyst}` (`sharpThreeRep 4`) -/

private lemma sharpThree_rank_eq_card_image (n : ℕ) (w : List (Fin 3)) :
    ((sharpThreeRep n).matrixWord w).rank =
      (Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin n, sharpThreeRun n w i = some j).card := by
  classical
  let M := (sharpThreeRep n).matrixWord w
  let img := Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin n, sharpThreeRun n w i = some j
  rw [← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose]
  have hrange : LinearMap.range M.vecMulLinear =
      Submodule.span ℝ (Set.range fun j : img ↦ (Pi.single j.1 (1 : ℝ) : Fin n → ℝ)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v, rfl⟩
      rw [show M.vecMulLinear v = ∑ j ∈ img, (M.vecMulLinear v j) • Pi.single j (1 : ℝ) by
        ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
          mul_one, mul_zero]
        by_cases hk : k ∈ img
        · rw [Finset.sum_eq_single k (fun _ _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj.symm)
            (fun h ↦ absurd hk h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [Finset.sum_eq_zero fun _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd hj (h ▸ hk)]
          simp only [img, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hk
          simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
          exact Finset.sum_eq_zero fun i _ ↦ by
            dsimp only [M]; rw [(sharpThreeMatrixWord_pos_and_zero n w i k).2 (hk i), mul_zero]]
      exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · rintro _ ⟨⟨j, hj⟩, rfl⟩; obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
      have hcol : M.vecMulLinear (Pi.single i (1 : ℝ)) = M i j • Pi.single j (1 : ℝ) := by
        ext k; simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply,
          ite_mul, one_mul, zero_mul, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i (fun _ _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
          (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        by_cases hk : k = j
        · subst hk; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
          exact (sharpThreeMatrixWord_pos_and_zero n w i k).2 fun h ↦
            hk (Option.some.inj (h.symm.trans hi))
      exact ⟨(M i j)⁻¹ • Pi.single i (1 : ℝ), by rw [map_smul, hcol, smul_smul,
        inv_mul_cancel₀ ((sharpThreeMatrixWord_pos_and_zero n w i j).1 hi).ne', one_smul]⟩
  have hli : LinearIndependent ℝ (fun j : img ↦ (Pi.single j.1 (1 : ℝ) : Fin n → ℝ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc j; have hj := congrFun hc j.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Pi.zero_apply] at hj; rwa [Finset.sum_eq_single j (fun _ _ hx ↦ ite_eq_right_iff.mpr
      fun h ↦ absurd (Subtype.ext h.symm) hx) (fun h ↦ absurd (Finset.mem_univ j) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hj
  rw [hrange, finrank_span_eq_card hli, Fintype.card_coe]

private def runRank4 (w : List (Fin 3)) : ℕ :=
  (List.finRange 4).countP fun j ↦ (List.finRange 4).any fun i ↦ sharpThreeRun 4 w i == some j

private lemma rank4_eq_runRank4 (w : List (Fin 3)) :
    ((sharpThreeRep 4).matrixWord w).rank = runRank4 w := by
  rw [sharpThree_rank_eq_card_image 4 w, runRank4, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, List.mem_finRange, List.any_eq_true, beq_iff_eq]

/-- `5`-word tuple `![[0], [0], [1], [2], [0]]` witnessing failure of `theoremBollobasSyst`. -/
@[expose] def ws₅ : Fin 5 → List (Fin 3) := ![[0], [0], [1], [2], [0]]

/-- `3`-word rank-`2` tuple `![[0, 0], [1], [2, 0]]` witnessing sharpness of `t = 0` vs `t = r`. -/
@[expose] def ws₃ : Fin 3 → List (Fin 3) := ![[0, 0], [1], [2, 0]]

private lemma not_bollo2_of_inf_le {m : ℕ} (hm : 2 ≤ m) {U V : Fin m → Submodule ℝ (Fin 4 → ℝ)}
    (hle : Module.finrank ℝ ↥(U ⟨0, by omega⟩ ⊓ V ⟨1, by omega⟩) ≤ 2) : ¬ IsBollobasTSystem 2 U V :=
  fun h ↦ by have := h.2 (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ by simp); omega

private lemma finrank_comp_self_eq_of_bot {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (f : W →ₗ[K] W) (hbot : LinearMap.ker f ⊓ LinearMap.range f = ⊥) :
    Module.finrank K (LinearMap.range (f.comp f)) = Module.finrank K (LinearMap.range f) := by
  let g := f.comp (LinearMap.range f).subtype
  have hker : LinearMap.ker g = ⊥ := eq_bot_iff.mpr fun ⟨x, hx⟩ hgx ↦ by
    have hm : x ∈ LinearMap.ker f ⊓ LinearMap.range f := ⟨hgx, hx⟩
    rw [hbot, Submodule.mem_bot] at hm; exact Subtype.ext hm
  have hrng : LinearMap.range g = LinearMap.range (f.comp f) := by
    ext y; exact ⟨fun ⟨⟨_, z, rfl⟩, h⟩ ↦ ⟨z, h⟩, fun ⟨z, h⟩ ↦ ⟨⟨f z, z, rfl⟩, h⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker g; rwa [hrng, hker, finrank_bot,
    add_zero] at hrn

private lemma ws3_max_rank_two :
    ∀ (m' : ℕ) (ws' : Fin m' → List (Fin 3)),
      (∀ i, ws' i ≠ []) → (∀ i, ((sharpThreeRep 4).matrixWord (ws' i)).rank = 2) →
      ((sharpThreeRep 4).matrixWord (List.ofFn ws').flatten).rank = 2 → m' ≤ 3 := by
  intro m' ws' hne hrk hflat; by_contra hgt; have hm4 : 4 ≤ m' := by omega
  have hlen_le : (List.ofFn ws').flatten.length ≤ 5 := by
    by_contra h6; have := sharpThreeRep_rank_le_one_of_length_ge (n := 4) (by omega)
      (List.ofFn ws').flatten (by rw [show Nat.choose 4 2 = 6 by decide]; omega); omega
  let i0 : Fin m' := ⟨0, by omega⟩; let i1 : Fin m' := ⟨1, by omega⟩
  let i2 : Fin m' := ⟨2, by omega⟩; let i3 : Fin m' := ⟨3, by omega⟩
  have htake : (List.finRange m').take 4 = [i0, i1, i2, i3] := List.ext_getElem (by simp [hm4])
    fun k hk _ ↦ by simp only [List.length_take, List.length_finRange] at hk; rcases k with
      _ | _ | _ | _ | k <;> simp [i0, i1, i2, i3]; omega
  have hflat4 : (List.ofFn ws').flatten = (ws' i0 ++ ws' i1 ++ ws' i2 ++ ws' i3) ++
      (((List.finRange m').drop 4).map ws').flatten := by rw [list_ofFn_eq_map_finRange,
    ← List.take_append_drop 4 (List.finRange m'), htake]; simp [List.append_assoc]
  have hsum4 : (ws' i0).length + (ws' i1).length + (ws' i2).length + (ws' i3).length ≤ 5 := by
    have := congrArg List.length hflat4; simp only [List.length_append] at this; omega
  have hge : 2 ≤ runRank4 (ws' i0 ++ ws' i1 ++ ws' i2 ++ ws' i3) := by
    rw [← rank4_eq_runRank4, ← hflat, hflat4, matrixWord_append]; exact Matrix.rank_mul_le_left _ _
  have h1_ne0 : ∀ a : Fin 3, runRank4 [a] = 2 → a = 1 ∨ a = 2 := by decide
  have h111 : ∀ a b c : Fin 3, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) → (c = 1 ∨ c = 2) →
      runRank4 [a, b, c] < 2 := by decide
  have h5a : ∀ a b c d e : Fin 3, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) → runRank4 [c, d] = 2 →
      (e = 1 ∨ e = 2) → runRank4 [a, b, c, d, e] < 2 := by decide
  have h5b : ∀ a b c d e : Fin 3, (a = 1 ∨ a = 2) → runRank4 [b, c] = 2 → (d = 1 ∨ d = 2) →
      (e = 1 ∨ e = 2) → runRank4 [a, b, c, d, e] < 2 := by decide
  have hle : ∀ x y : List (Fin 3), runRank4 (x ++ y) ≤ runRank4 x ∧
    runRank4 (x ++ y) ≤ runRank4 y :=
    fun x y ↦ by rw [← rank4_eq_runRank4, ← rank4_eq_runRank4, ← rank4_eq_runRank4,
      matrixWord_append]; exact ⟨Matrix.rank_mul_le_left _ _, Matrix.rank_mul_le_right _ _⟩
  have h1w (i : Fin m') (hl : (ws' i).length = 1) : ∃ a, ws' i = [a] ∧ (a = 1 ∨ a = 2) := by
    obtain ⟨a, ha⟩ : ∃ a, ws' i = [a] := match ws' i, hl with | [a], _ => ⟨a, rfl⟩
    exact ⟨a, ha, h1_ne0 a (ha ▸ (rank4_eq_runRank4 _).symm.trans (hrk i))⟩
  have h2w (i : Fin m') (hl : (ws' i).length = 2) : ∃ a b, ws' i = [a, b] ∧ runRank4 [a, b] = 2 :=
    by obtain ⟨a, b, hab⟩ : ∃ a b, ws' i = [a, b] := match ws' i, hl with | [a, b], _ => ⟨a, b, rfl⟩
       exact ⟨a, b, hab, hab ▸ (rank4_eq_runRank4 _).symm.trans (hrk i)⟩
  have h0p := List.length_pos_of_ne_nil (hne i0); have h1p := List.length_pos_of_ne_nil (hne i1)
  have h2p := List.length_pos_of_ne_nil (hne i2); have h3p := List.length_pos_of_ne_nil (hne i3)
  rcases Nat.eq_or_lt_of_le h0p with h0 | h0
  · obtain ⟨a, ha, ha'⟩ := h1w i0 h0.symm; rcases Nat.eq_or_lt_of_le h1p with h1 | h1
    · obtain ⟨b, hb, hb'⟩ := h1w i1 h1.symm; rcases Nat.eq_or_lt_of_le h2p with h2 | h2
      · obtain ⟨c, hc, hc'⟩ := h1w i2 h2.symm
        have := (hle ([a] ++ [b] ++ [c]) (ws' i3)).1.trans_lt (h111 a b c ha' hb' hc')
        rw [ha, hb, hc] at hge; omega
      · obtain ⟨c, d, hcd, hcd'⟩ := h2w i2 (by omega); obtain ⟨e, he, he'⟩ := h1w i3 (by omega)
        have := h5a a b c d e ha' hb' hcd' he'
        simp only [ha, hb, hcd, he, List.cons_append, List.nil_append] at hge; omega
    · obtain ⟨b, c, hbc, hbc'⟩ := h2w i1 (by omega); obtain ⟨d, hd, hd'⟩ := h1w i2 (by omega)
      obtain ⟨e, he, he'⟩ := h1w i3 (by omega); have := h5b a b c d e ha' hbc' hd' he'
      simp only [ha, hbc, hd, he, List.cons_append, List.nil_append] at hge; omega
  · obtain ⟨b, hb, hb'⟩ := h1w i1 (by omega); obtain ⟨c, hc, hc'⟩ := h1w i2 (by omega)
    obtain ⟨d, hd, hd'⟩ := h1w i3 (by omega)
    have := (hle (ws' i0) ([b] ++ [c] ++ [d])).2.trans_lt (h111 b c d hb' hc' hd')
    rw [hb, hc, hd, show ws' i0 ++ [b] ++ [c] ++ [d] = ws' i0 ++ ([b] ++ [c] ++ [d]) by
      simp [List.append_assoc]] at hge; omega

private lemma sharpThree4_ker_le {w : List (Fin 3)} {r : ℕ} (hr : 2 ≤ r)
    (hw : ((sharpThreeRep 4).matrixWord w).rank = r) :
    Module.finrank ℝ (LinearMap.ker ((sharpThreeRep 4).matrixWord w).vecMulLinear) ≤ 2 := by
  have := LinearMap.finrank_range_add_finrank_ker ((sharpThreeRep 4).matrixWord w).vecMulLinear
  rw [finrank_range_vecMulLinear, hw, Module.finrank_fin_fun] at this; omega

private lemma ws5_fail_bollo :
    let M4 := (sharpThreeRep 4).matrixWord
    (let U₅ (i : Fin 4) := LinearMap.ker (M4 (ws₅ ⟨i.1 + 1, by omega⟩)).vecMulLinear
     let V₅ (i : Fin 4) := LinearMap.range (M4 (ws₅ ⟨i.1, by omega⟩)).vecMulLinear
     ¬ IsBollobasTSystem 2 U₅ V₅ ∧ ¬ IsBollobasTSystem 0 U₅ V₅) ∧
    (let U₅L (i : Fin 4) := LinearMap.range (M4 (ws₅ ⟨i.1 + 1, by omega⟩)).mulVecLin
     let V₅L (i : Fin 4) := LinearMap.ker (M4 (ws₅ ⟨i.1, by omega⟩)).mulVecLin
     ¬ IsBollobasTSystem 2 U₅L V₅L ∧ ¬ IsBollobasTSystem 0 U₅L V₅L) := by
  have hrk0 : ((sharpThreeRep 4).matrixWord [0]).rank = 3 := by rw [rank4_eq_runRank4]; decide
  have hrk00 : ((sharpThreeRep 4).matrixWord [0] * (sharpThreeRep 4).matrixWord [0]).rank = 2 :=
    by rw [← matrixWord_append, rank4_eq_runRank4]; decide
  have h00 : ws₅ ⟨0, by omega⟩ = [0] := rfl; have h01 : ws₅ ⟨0 + 1, by omega⟩ = [0] := rfl
  refine ⟨⟨not_bollo2_of_inf_le (by omega) ?_, fun h0 ↦ ?_⟩,
    ⟨not_bollo2_of_inf_le (by omega) ?_, fun h0 ↦ ?_⟩⟩
  · dsimp only; rw [h01]
    exact (Submodule.finrank_mono inf_le_left).trans (sharpThree4_ker_le (by omega) hrk0)
  · have hf := h0.1 ⟨0, by omega⟩; rw [Nat.le_zero, Submodule.finrank_eq_zero] at hf
    dsimp only at hf; rw [h00, h01] at hf
    have heq := finrank_comp_self_eq_of_bot ((sharpThreeRep 4).matrixWord [0]).vecMulLinear hf
    rw [← vecMulLinear_mul, finrank_range_vecMulLinear, finrank_range_vecMulLinear,
      hrk00, hrk0] at heq; omega
  · dsimp only; rw [show ws₅ ⟨1, by omega⟩ = [0] from rfl]
    refine (Submodule.finrank_mono inf_le_right).trans ?_
    have := LinearMap.finrank_range_add_finrank_ker ((sharpThreeRep 4).matrixWord [0]).mulVecLin
    rw [← Matrix.rank, hrk0, Module.finrank_fin_fun] at this; omega
  · have hf := h0.1 ⟨0, by omega⟩; rw [Nat.le_zero, Submodule.finrank_eq_zero] at hf
    dsimp only at hf; rw [h00, h01] at hf
    have heq := finrank_comp_self_eq_of_bot ((sharpThreeRep 4).matrixWord [0]).mulVecLin
      (by rw [inf_comm]; exact hf)
    rw [← Matrix.mulVecLin_mul, ← Matrix.rank, ← Matrix.rank, hrk00, hrk0] at heq; omega

/-- **Counterexample to `\label{theoremBollobasSyst}`** via `sharpThreeRep 4` (`ws₅` and `ws₃`). -/
theorem theoremBollobasSyst_counterexample :
    ∃ (Y : Subshift (Fin 3) ℤ) (μ : Measure Y),
      let M4 := (sharpThreeRep 4).matrixWord
      IsSoficMeasure Y μ ∧ IsReducedRep (sharpThreeRep 4) ∧
      (∀ w : List (Fin 3), (sharpThreeRep 4).eval w = wordMeasure μ w) ∧
      IsKStepMarkovMeasureUnrestricted Y μ 6 ∧ (∀ i : Fin 5, ws₅ i ≠ []) ∧
      (M4 (List.ofFn ws₅).flatten).rank = 2 ∧
      (∀ (m' : ℕ) (ws' : Fin m' → List (Fin 3)), (∀ i, ws' i ≠ []) →
        (M4 (List.ofFn ws').flatten).rank = 2 → m' ≤ 5) ∧
      (let U₅ (i : Fin 4) := LinearMap.ker (M4 (ws₅ ⟨i.1 + 1, by omega⟩)).vecMulLinear
       let V₅ (i : Fin 4) := LinearMap.range (M4 (ws₅ ⟨i.1, by omega⟩)).vecMulLinear
       ¬ IsBollobasTSystem 2 U₅ V₅ ∧ ¬ IsBollobasTSystem 0 U₅ V₅) ∧
      (let U₅L (i : Fin 4) := LinearMap.range (M4 (ws₅ ⟨i.1 + 1, by omega⟩)).mulVecLin
       let V₅L (i : Fin 4) := LinearMap.ker (M4 (ws₅ ⟨i.1, by omega⟩)).mulVecLin
       ¬ IsBollobasTSystem 2 U₅L V₅L ∧ ¬ IsBollobasTSystem 0 U₅L V₅L) ∧
      (∀ i : Fin 3, ws₃ i ≠ []) ∧ (∀ i : Fin 3, (M4 (ws₃ i)).rank = 2) ∧
      (M4 (List.ofFn ws₃).flatten).rank = 2 ∧
      (∀ (m' : ℕ) (ws' : Fin m' → List (Fin 3)), (∀ i, ws' i ≠ []) →
        (∀ i, (M4 (ws' i)).rank = 2) → (M4 (List.ofFn ws').flatten).rank = 2 → m' ≤ 3) ∧
      (let U₃ (i : Fin 2) := LinearMap.ker (M4 (ws₃ ⟨i.1 + 1, by omega⟩)).vecMulLinear
       let V₃ (i : Fin 2) := LinearMap.range (M4 (ws₃ ⟨i.1, by omega⟩)).vecMulLinear
       IsBollobasTSystem 0 U₃ V₃ ∧ ¬ IsBollobasTSystem 2 U₃ V₃) ∧
      (let U₃L (i : Fin 2) := LinearMap.range (M4 (ws₃ ⟨i.1 + 1, by omega⟩)).mulVecLin
       let V₃L (i : Fin 2) := LinearMap.ker (M4 (ws₃ ⟨i.1, by omega⟩)).mulVecLin
       IsBollobasTSystem 0 U₃L V₃L ∧ ¬ IsBollobasTSystem 2 U₃L V₃L) := by
  obtain ⟨_, Y, μ, hμ_sof, hred, hμ_word, h6_irr, _⟩ := sharpThreeRep_tight (n := 4) (by omega)
  have h6 := h6_irr.toUnrestricted; rw [show Nat.choose 4 2 = 6 by decide] at h6
  have hws5_ne : ∀ i : Fin 5, ws₅ i ≠ [] := by decide
  have hws5_flat : ((sharpThreeRep 4).matrixWord (List.ofFn ws₅).flatten).rank = 2 := by
    rw [rank4_eq_runRank4]; decide
  have hws5_max : ∀ (m' : ℕ) (ws' : Fin m' → List (Fin 3)), (∀ i, ws' i ≠ []) →
      ((sharpThreeRep 4).matrixWord (List.ofFn ws').flatten).rank = 2 → m' ≤ 5 := by
    intro m' ws' hne' _; by_contra hgt
    have hsum : m' ≤ ∑ i : Fin m', (ws' i).length := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        Nat.succ_le_of_lt (List.length_pos_of_ne_nil (hne' i))
    have := sharpThreeRep_rank_le_one_of_length_ge (n := 4) (by omega) (List.ofFn ws').flatten
      (by rw [length_flatten_ofFn, show Nat.choose 4 2 = 6 by decide]; omega); omega
  have hws3_ne : ∀ i : Fin 3, ws₃ i ≠ [] := by decide
  have hws3_each : ∀ i : Fin 3, ((sharpThreeRep 4).matrixWord (ws₃ i)).rank = 2 := fun i ↦ by
    fin_cases i <;> rw [rank4_eq_runRank4] <;> decide
  have hws3_flat : ((sharpThreeRep 4).matrixWord (List.ofFn ws₃).flatten).rank = 2 := by
    rw [rank4_eq_runRank4]; decide
  refine ⟨Y, μ, hμ_sof, hred, hμ_word, h6, hws5_ne, hws5_flat, hws5_max, ws5_fail_bollo.1,
    ws5_fail_bollo.2, hws3_ne, hws3_each, hws3_flat, ws3_max_rank_two,
    ⟨(theoremBollobasSyst hμ_sof.toUnrestricted.toMorphism h6 (by omega)
        (sharpThreeRep 4) ws₃ hws3_ne hws3_each hws3_flat ws3_max_rank_two).1,
      not_bollo2_of_inf_le (by omega) ?_⟩,
    ⟨(theoremBollobasSyst_leftAction (by omega)
        (sharpThreeRep 4) ws₃ hws3_ne hws3_each hws3_flat ws3_max_rank_two).1,
      not_bollo2_of_inf_le (by omega) ?_⟩⟩
  · dsimp only; rw [show ws₃ ⟨0 + 1, by omega⟩ = ws₃ 1 from rfl]
    exact (Submodule.finrank_mono inf_le_left).trans (sharpThree4_ker_le (by omega) (hws3_each 1))
  · dsimp only; rw [show ws₃ ⟨0 + 1, by omega⟩ = ws₃ 1 from rfl]
    exact (Submodule.finrank_mono inf_le_left).trans (le_of_eq (by rw [← Matrix.rank, hws3_each 1]))

/-- Empty words `[] ∈ A*` allow arbitrary-length tuples with rank `2` in `sharpThreeRep 4`. -/
theorem unbounded_empty_words_of_rank_two {m : ℕ} (hm : 1 ≤ m) :
    ∃ ws : Fin m → List (Fin 3),
      ((sharpThreeRep 4).matrixWord (List.ofFn ws).flatten).rank = 2 := by
  let ws : Fin m → List (Fin 3) := fun i ↦ if i.1 = 0 then [1] else []
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hrest : (List.ofFn fun i : Fin m' ↦ ws i.succ).flatten = [] :=
    List.flatten_eq_nil_iff.mpr fun _ hl ↦ by rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩; simp [ws]
  exact ⟨ws, by rw [show (List.ofFn ws).flatten = [1] by
    rw [List.ofFn_succ, List.flatten_cons, hrest]; simp [ws], rank4_eq_runRank4]; decide⟩

/-! ### 4. Section 6 Recalls (`\label{corollaryNew1}` and `2 ^ (n ^ 2 - 1)` Bound) -/

/-- **Corollary 6.3**: recall of `corollaryNew`. -/
theorem corollaryNew1_matrix {K : Type*} [Field K] {n r : ℕ} (hr : 1 ≤ r)
    (S : Set (Matrix (Fin n) (Fin n) K))
    (hdrop : ∃ L : ℕ, ∀ w : List (Matrix (Fin n) (Fin n) K),
      w.length = L → (∀ M ∈ w, M ∈ S) → w.prod.rank ≤ r - 1)
    (w : List (Matrix (Fin n) (Fin n) K)) (hw_len : w.length = 2 ^ (n + 1))
    (hw_mem : ∀ M ∈ w, M ∈ S) (hw_rank_each : ∀ M ∈ w, M.rank = r) :
    w.prod.rank ≤ r - 1 := corollaryNew hr S hdrop w hw_len hw_mem hw_rank_each

/-- **Section 6 exponential Markov order bound (`2 ^ (n ^ 2 - 1)`)**: recall of `theoremNew`. -/
theorem sectionBollobas_exp_bound {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Fintype A]
    {Y : Subshift A ℤ} {μ : Measure Y} (hμ : IsSoficMorphismMeasure Y μ)
    {n : ℕ} (hn : 1 ≤ n) (rep : TauCeti.LinearRepresentation A (Fin n) ℝ)
    (hred : IsReducedRep rep) (hrep : ∀ w : List A, rep.eval w = wordMeasure μ w)
    (hnotK : ¬ IsKStepMarkovMeasureUnrestricted Y μ (2 ^ (n ^ 2 - 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsKStepMarkovMeasureUnrestricted Y μ k := theoremNew hμ hn rep hred hrep hnotK hk

end Papers.arxiv_2604_11212
