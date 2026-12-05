module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.GaussJordan
public import Papers.arxiv_2608_13972.LinearAlgebra
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable `O(n³)` Adapted Basis Algorithm (Lemma 2.3)

Formalizes Lemma 2.3 (`lem:n^3`, `main.tex:355-379`) of Hiroshi Hirai, *Horospherically convex
optimization for fractional subspace packing and its applications* (`arXiv:2608.13972`):
an executable `AlgRAM K` algorithm combining Gauss–Jordan elimination with bottom-up column echelon
reduction to compute an adapted basis `(u₁, …, uₙ)` and pivot indices `j₁ < … < jₖ` in `O(n³)`
field operations and `0` rational operations.

## Main definitions

* `Papers.arxiv_2608_13972.adaptedBasisProg`: executable `O(n³)` `AlgRAM K` program for Lemma 2.3.

## Main results

* `Papers.arxiv_2608_13972.adaptedBasisProg_spec`: correctness of `adaptedBasisProg`.
* `Papers.arxiv_2608_13972.fieldOps_adaptedBasisProg_le`: `≤ 14 * n ^ 3` field operations.
* `Papers.arxiv_2608_13972.ratOps_adaptedBasisProg`: `0` rational operations.
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Matrix Finset

/-! ### Lemma 2.3: Executable `O(n³)` adapted basis algorithm in `AlgRAM K` -/

section AdaptedBasis

variable {K : Type} [Field K] [DecidableEq K]

/-- Subtract `factor` times column `h₀` from column `h` of an `n × k` matrix (`2 n` field ops). -/
private def elimColProg {n k : ℕ} (L : Matrix (Fin n) (Fin k) K) (h₀ h : Fin k) (factor : K) :
    AlgRAM K (Matrix (Fin n) (Fin k) K) :=
  foldlRAM (fun acc i => do
    let prod ← doMulK factor (L i h₀)
    let diff ← doSubK (L i h) prod
    pure (Matrix.of fun r c => if r = i ∧ c = h then diff else acc r c)) L (List.finRange n)

/-- Search for the first unused column `h` with `L r h ≠ 0` (`≤ k` field ops). -/
private def findPivotColProg {n k : ℕ} (L : Matrix (Fin n) (Fin k) K)
    (piv : Fin k → Option (Fin n)) (r : Fin n) : AlgRAM K (Option (Fin k)) :=
  foldlRAM (fun acc h =>
    match acc with
    | some h₀ => pure (some h₀)
    | none =>
      match piv h with
      | some _ => pure none
      | none => do
        let z ← doEqK (L r h) 0
        pure (if z then none else some h)) none (List.finRange k)

/-- One bottom-up column-echelon stage at row `r`. -/
private def colEchelonStageProg {n k : ℕ}
    (state : Matrix (Fin n) (Fin k) K × (Fin k → Option (Fin n))) (r : Fin n) :
    AlgRAM K (Matrix (Fin n) (Fin k) K × (Fin k → Option (Fin n))) := do
  let optH ← findPivotColProg state.1 state.2 r
  match optH with
  | none => pure state
  | some h₀ => do
    let piv' : Fin k → Option (Fin n) := fun h => if h = h₀ then some r else state.2 h
    let L' ← foldlRAM (fun acc h =>
      match piv' h with
      | some _ => pure acc
      | none => do
        let f ← doDivK (acc r h) (acc r h₀)
        elimColProg acc h₀ h f) state.1 (List.finRange k)
    pure (L', piv')

/-- Bottom-up column echelon reduction on `M : Matrix (Fin n) (Fin k) K`. -/
private def colEchelonProg {n k : ℕ} (M : Matrix (Fin n) (Fin k) K) :
    AlgRAM K (Matrix (Fin n) (Fin k) K × (Fin k → Option (Fin n))) :=
  foldlRAM colEchelonStageProg (M, fun _ => none) (List.finRange n).reverse

/-- Matrix-vector product `V *ᵥ w` in `AlgRAM K` (`2 n²` field ops). -/
private def matVecMulProg {n : ℕ} (V : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    AlgRAM K (Fin n → K) :=
  foldlRAM (fun acc i => do
    let entry ← foldlRAM (fun s j => do
      let p ← doMulK (V i j) (w j)
      doAddK s p) (0 : K) (List.finRange n)
    pure (fun i' => if i' = i then entry else acc i')) (fun _ => 0) (List.finRange n)

/-- Build the adapted basis matrix `U` and sorted pivot column list from `(V, L, piv)`. -/
private def assembleBasisProg {n k : ℕ} (V : Matrix (Fin n) (Fin n) K)
    (L : Matrix (Fin n) (Fin k) K) (piv : Fin k → Option (Fin n)) :
    AlgRAM K (Matrix (Fin n) (Fin n) K × List (Fin n)) :=
  foldlRAM (fun acc j =>
    match (List.finRange k).find? (fun h => piv h == some j) with
    | none => pure acc
    | some h => do
      let col ← matVecMulProg V (fun i => L i h)
      let U' : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun i c => if c = j then col i else acc.1 i c
      pure (U', acc.2 ++ [j])) (V, []) (List.finRange n)

/-- **Executable `O(n³)` algorithm for Lemma 2.3 (`lem:n^3`, `main.tex:353-379`)**:
given an invertible `n × n` matrix `V` (whose columns are a basis `v₁, …, vₙ`) and an `n × k`
matrix `S` (whose columns `s₁, …, sₖ` are linearly independent), computes an `n × n` basis matrix
`U` and strictly increasing pivot indices `j₁ < ⋯ < jₖ` such that
`span {u₁, …, uᵢ} = span {v₁, …, vᵢ}` for all `i` and
`span {u_{j₁}, …, u_{jₖ}} = span {s₁, …, sₖ}`. -/
def adaptedBasisProg {n k : ℕ} (V : Matrix (Fin n) (Fin n) K)
    (S : Matrix (Fin n) (Fin k) K) : AlgRAM K (Matrix (Fin n) (Fin n) K × List (Fin n)) := do
  let M ← solveMatrixProg V S
  let Lpiv ← colEchelonProg M
  assembleBasisProg V Lpiv.1 Lpiv.2

section Verification

private theorem evalRAM_elimColProg {n k : ℕ} (L : Matrix (Fin n) (Fin k) K) (h₀ h : Fin k)
    (factor : K) :
    evalRAM (elimColProg L h₀ h factor) =
      Matrix.of fun i c => if c = h then L i h - factor * L i h₀ else L i c := by
  unfold elimColProg
  rw [evalRAM_foldlRAM]
  suffices ∀ (xs : List (Fin n)) (acc : Matrix (Fin n) (Fin k) K),
      xs.Nodup →
      (xs.foldl (fun a i => Matrix.of fun r c =>
        if r = i ∧ c = h then L i h - factor * L i h₀ else a r c) acc) =
      Matrix.of fun r c => if r ∈ xs ∧ c = h then L r h - factor * L r h₀ else acc r c by
    have h1 := this (List.finRange n) L (List.nodup_finRange n)
    convert h1 using 1
    · congr 1; funext a i; simp
    · ext r c; simp [List.mem_finRange]
  intro xs
  induction xs with
  | nil => intro acc _; ext r c; simp
  | cons i xs ih =>
    intro acc hnd
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [ih _ hnd.2]
    ext r c
    simp only [Matrix.of_apply, List.mem_cons]
    by_cases hr : r ∈ xs
    · have hri : r ≠ i := fun heq => hnd.1 (heq ▸ hr)
      by_cases hc : c = h <;> simp [hr, hri, hc]
    · by_cases hc : c = h <;> by_cases hri : r = i <;> simp [hr, hri, hc]

private theorem evalRAM_matVecMulProg {n : ℕ} (V : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    evalRAM (matVecMulProg V w) = V *ᵥ w := by
  unfold matVecMulProg
  rw [evalRAM_foldlRAM]
  have hinner : ∀ i : Fin n,
      (List.finRange n).foldl (fun s j => s + V i j * w j) (0 : K) = (V *ᵥ w) i := by
    intro i
    have hfold : ∀ (xs : List (Fin n)) (init : K),
        xs.foldl (fun s j => s + V i j * w j) init =
          init + (xs.map fun j => V i j * w j).sum := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons j xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, add_assoc]
    rw [hfold, zero_add]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Fin.sum_univ_def]
  suffices ∀ (xs : List (Fin n)) (acc : Fin n → K),
      xs.Nodup →
      xs.foldl (fun a i => fun i' => if i' = i then (V *ᵥ w) i else a i') acc =
      fun i' => if i' ∈ xs then (V *ᵥ w) i' else acc i' by
    have h := this (List.finRange n) (fun _ => 0) (List.nodup_finRange n)
    funext i'
    have heq : (List.finRange n).foldl (fun acc i =>
        evalRAM (K := K) (do
          let entry ← foldlRAM (fun s j => do
            let p ← doMulK (V i j) (w j)
            doAddK s p) (0 : K) (List.finRange n)
          pure (fun i' => if i' = i then entry else acc i'))) (fun _ => 0) =
        (List.finRange n).foldl (fun a i => fun i' => if i' = i then (V *ᵥ w) i else a i')
          (fun _ => 0) := by
      congr 1; funext a i
      simp only [evalRAM_bind, evalRAM_pure, evalRAM_foldlRAM, evalRAM_doMulK, evalRAM_doAddK,
        hinner i]
    rw [heq, h]
    simp [List.mem_finRange]
  intro xs
  induction xs with
  | nil => intro acc _; funext i'; simp
  | cons i xs ih =>
    intro acc hnd
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [ih _ hnd.2]
    funext i'
    simp only [List.mem_cons]
    by_cases hmem : i' ∈ xs
    · simp [hmem]
    · by_cases hi : i' = i <;> simp [hmem, hi]

/-! #### Bottom-up column echelon correctness -/

/-- Column-echelon invariant after processing rows `r` with `r.val ≥ t`. -/
private structure ColEchInv {n k : ℕ} (M : Matrix (Fin n) (Fin k) K) (t : ℕ)
    (L : Matrix (Fin n) (Fin k) K) (piv : Fin k → Option (Fin n)) : Prop where
  exists_Q : ∃ Q : Matrix (Fin k) (Fin k) K, IsUnit Q.det ∧ L = M * Q
  used_spec : ∀ h r, piv h = some r → t ≤ r.val ∧ L r h ≠ 0 ∧ ∀ i : Fin n, r < i → L i h = 0
  used_inj : ∀ h₁ h₂ r, piv h₁ = some r → piv h₂ = some r → h₁ = h₂
  unused_zero : ∀ h, piv h = none → ∀ i : Fin n, t ≤ i.val → L i h = 0

private theorem evalRAM_findPivotColProg {n k : ℕ} (L : Matrix (Fin n) (Fin k) K)
    (piv : Fin k → Option (Fin n)) (r : Fin n) :
    (∀ h₀, evalRAM (findPivotColProg L piv r) = some h₀ → piv h₀ = none ∧ L r h₀ ≠ 0) ∧
    (evalRAM (findPivotColProg L piv r) = none → ∀ h, piv h = none → L r h = 0) := by
  unfold findPivotColProg
  rw [evalRAM_foldlRAM]
  suffices ∀ (xs : List (Fin k)) (acc : Option (Fin k)),
      (∀ h₀, acc = some h₀ → piv h₀ = none ∧ L r h₀ ≠ 0) →
      let out := xs.foldl (fun a h => evalRAM (K := K) (match a with
        | some h₀ => pure (some h₀)
        | none => match piv h with
          | some _ => pure none
          | none => do
            let z ← doEqK (L r h) 0
            pure (if z then none else some h))) acc
      (∀ h₀, out = some h₀ → piv h₀ = none ∧ L r h₀ ≠ 0) ∧
      (out = none → acc = none ∧ ∀ h ∈ xs, piv h = none → L r h = 0) by
    have hres := this (List.finRange k) none (fun _ h0 => by cases h0)
    exact ⟨hres.1, fun hn h hpiv => (hres.2 hn).2 h (List.mem_finRange h) hpiv⟩
  intro xs
  induction xs with
  | nil =>
    intro acc hacc
    exact ⟨hacc, fun h => ⟨h, fun _ hmem => by simp at hmem⟩⟩
  | cons h₁ xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    cases acc with
    | some h₀ =>
      simp only [evalRAM_pure]
      have hres := ih (some h₀) (fun _ heq => by cases heq; exact hacc h₀ rfl)
      exact ⟨hres.1, fun hn => by exfalso; exact Option.some_ne_none _ (hres.2 hn).1⟩
    | none =>
      dsimp only
      cases hp : piv h₁ with
      | some _ =>
        simp only [evalRAM_pure]
        have hres := ih none (fun _ heq => by cases heq)
        refine ⟨hres.1, fun hn => ⟨trivial, fun h hmem hpiv => ?_⟩⟩
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · rw [hp] at hpiv; cases hpiv
        · exact (hres.2 hn).2 h hmem hpiv
      | none =>
        by_cases h0 : L r h₁ = 0
        · simp only [evalRAM_bind, evalRAM_doEqK, evalRAM_pure, h0, decide_true, ↓reduceIte]
          have hres := ih none (fun _ heq => by cases heq)
          refine ⟨hres.1, fun hn => ⟨trivial, fun h hmem hpiv => ?_⟩⟩
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact h0
          · exact (hres.2 hn).2 h hmem hpiv
        · simp only [evalRAM_bind, evalRAM_doEqK, evalRAM_pure, h0, decide_false,
            Bool.false_eq_true, ↓reduceIte]
          have hres := ih (some h₁) (fun _ heq => by cases heq; exact ⟨hp, h0⟩)
          exact ⟨hres.1, fun hn => by exfalso; exact Option.some_ne_none _ (hres.2 hn).1⟩

omit [DecidableEq K] in
private theorem isUnit_det_sub_single_col {k : ℕ} {r p : Fin k} (hpr : r ≠ p) (f : K) :
    IsUnit (1 - Matrix.single r p f : Matrix (Fin k) (Fin k) K).det := by
  have hsq : (Matrix.single r p f : Matrix (Fin k) (Fin k) K) * Matrix.single r p f = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : l = p
    · subst h1; simp [Matrix.single_apply, hpr]
    · simp [Matrix.single_apply, Ne.symm h1]
  have hinv : (1 + Matrix.single r p f : Matrix (Fin k) (Fin k) K) *
      (1 - Matrix.single r p f) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hsq, sub_zero, sub_add_cancel]
  exact isUnit_det_of_left_inverse hinv

omit [DecidableEq K] in
private theorem elimCol_eq_mul {n k : ℕ} (L : Matrix (Fin n) (Fin k) K) {h₀ h : Fin k}
    (f : K) :
    (Matrix.of fun i c => if c = h then L i h - f * L i h₀ else L i c) =
      L * (1 - Matrix.single h₀ h f) := by
  ext i c
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∑ l : Fin k, L i l * Matrix.single h₀ h f l c =
      if c = h then f * L i h₀ else 0 := by
    rw [Finset.sum_eq_single h₀]
    · by_cases hc : c = h
      · subst hc; simp [mul_comm]
      · simp [hc, Ne.symm hc]
    · intro l _ hl; simp [hl.symm]
    · intro hh; exact (hh (Finset.mem_univ h₀)).elim
  rw [hsum]
  by_cases hc : c = h <;> simp [hc]

private theorem colEchelonStage_preserves {n k : ℕ} {M : Matrix (Fin n) (Fin k) K}
    {r : Fin n} {L : Matrix (Fin n) (Fin k) K} {piv : Fin k → Option (Fin n)}
    (hinv : ColEchInv M (r.val + 1) L piv) :
    let res := evalRAM (colEchelonStageProg (L, piv) r)
    ColEchInv M r.val res.1 res.2 := by
  dsimp only
  unfold colEchelonStageProg
  rw [evalRAM_bind]
  have hfind := evalRAM_findPivotColProg L piv r
  cases hopt : evalRAM (findPivotColProg L piv r) with
  | none =>
    simp only [evalRAM_pure]
    refine ⟨hinv.exists_Q, fun h r' hr' => ?_, hinv.used_inj, fun h hpiv i hi => ?_⟩
    · obtain ⟨hge, hne, hzero⟩ := hinv.used_spec h r' hr'
      exact ⟨Nat.le_of_succ_le hge, hne, hzero⟩
    · rcases eq_or_lt_of_le hi with heq | hlt
      · have hir : i = r := Fin.ext heq.symm
        rw [hir]
        exact hfind.2 hopt h hpiv
      · exact hinv.unused_zero h hpiv i hlt
  | some h₀ =>
    obtain ⟨hh₀_none, hL_ne⟩ := hfind.1 h₀ hopt
    simp only [evalRAM_bind, evalRAM_pure, evalRAM_foldlRAM]
    set piv' : Fin k → Option (Fin n) := fun h => if h = h₀ then some r else piv h
    have hinj' : ∀ h₁ h₂ r', piv' h₁ = some r' → piv' h₂ = some r' → h₁ = h₂ := by
      intro h₁ h₂ r' h1 h2
      by_cases e1 : h₁ = h₀ <;> by_cases e2 : h₂ = h₀
      · rw [e1, e2]
      · simp only [piv', e1, e2, ↓reduceIte] at h1 h2
        cases h1
        have hge := (hinv.used_spec h₂ r h2).1
        omega
      · simp only [piv', e1, e2, ↓reduceIte] at h1 h2
        cases h2
        have hge := (hinv.used_spec h₁ r h1).1
        omega
      · simp only [piv', e1, e2, ↓reduceIte] at h1 h2
        exact hinv.used_inj h₁ h₂ r' h1 h2
    -- Trace the inner fold over `xs : List (Fin k)`.
    suffices ∀ (xs : List (Fin k)) (A : Matrix (Fin n) (Fin k) K),
        (∃ Q : Matrix (Fin k) (Fin k) K, IsUnit Q.det ∧ A = M * Q) →
        (∀ h r', piv' h = some r' → r.val ≤ r'.val ∧ A r' h ≠ 0 ∧ ∀ i, r' < i → A i h = 0) →
        (∀ h, piv' h = none → ∀ i : Fin n, r.val + 1 ≤ i.val → A i h = 0) →
        (∀ h, h ∉ xs → piv' h = none → A r h = 0) →
        let L' := xs.foldl (fun acc h => evalRAM (K := K) (match piv' h with
          | some _ => pure acc
          | none => do
            let f ← doDivK (acc r h) (acc r h₀)
            elimColProg acc h₀ h f)) A
        ColEchInv M r.val L' piv' by
      refine this (List.finRange k) L hinv.exists_Q ?_ ?_
        (fun h hh => (hh (List.mem_finRange h)).elim)
      · intro h r' hr'
        by_cases eh : h = h₀
        · subst eh
          simp only [piv', ↓reduceIte, Option.some.injEq] at hr'
          subst hr'
          exact ⟨le_rfl, hL_ne, fun i hi => hinv.unused_zero h hh₀_none i hi⟩
        · simp only [piv', eh, ↓reduceIte] at hr'
          obtain ⟨hge, hne, hzero⟩ := hinv.used_spec h r' hr'
          exact ⟨Nat.le_of_succ_le hge, hne, hzero⟩
      · intro h hpiv i hi
        have eh : h ≠ h₀ := fun heq => by simp [piv', heq] at hpiv
        simp only [piv', eh, ↓reduceIte] at hpiv
        exact hinv.unused_zero h hpiv i hi
    intro xs
    induction xs with
    | nil =>
      intro A hQ hused hunused hrest
      refine ⟨hQ, hused, hinj', fun h hpiv i hi => ?_⟩
      rcases eq_or_lt_of_le hi with heq | hlt
      · rw [Fin.ext heq.symm]; exact hrest h (by simp) hpiv
      · exact hunused h hpiv i hlt
    | cons h₁ xs ih =>
      intro A hQ hused hunused hrest
      simp only [List.foldl_cons]
      cases hp1 : piv' h₁ with
      | some _ =>
        simp only [evalRAM_pure]
        refine ih A hQ hused hunused fun h hh hpiv => ?_
        have hne : h ≠ h₁ := fun heq => by rw [heq, hp1] at hpiv; cases hpiv
        exact hrest h (by simp [List.mem_cons, hh, hne]) hpiv
      | none =>
        have hh₁_ne : h₀ ≠ h₁ := fun heq => by subst heq; simp [piv'] at hp1
        have hArh₀ : A r h₀ ≠ 0 := (hused h₀ r (by simp [piv'])).2.1
        have hA_zero_above : ∀ i : Fin n, r < i → A i h₀ = 0 := (hused h₀ r (by simp [piv'])).2.2
        simp only [evalRAM_bind, evalRAM_doDivK]
        set f := A r h₁ / A r h₀
        set A' := evalRAM (elimColProg A h₀ h₁ f)
        have hA'_eq : A' =
            Matrix.of fun i c => if c = h₁ then A i h₁ - f * A i h₀ else A i c :=
          evalRAM_elimColProg A h₀ h₁ f
        have hQ' : ∃ Q' : Matrix (Fin k) (Fin k) K, IsUnit Q'.det ∧ A' = M * Q' := by
          obtain ⟨Q, hQd, hAMQ⟩ := hQ
          refine ⟨Q * (1 - Matrix.single h₀ h₁ f), ?_, ?_⟩
          · rw [Matrix.det_mul]; exact hQd.mul (isUnit_det_sub_single_col hh₁_ne f)
          · rw [← Matrix.mul_assoc, ← hAMQ, hA'_eq]; exact elimCol_eq_mul A f
        have hused' : ∀ h r', piv' h = some r' →
            r.val ≤ r'.val ∧ A' r' h ≠ 0 ∧ ∀ i, r' < i → A' i h = 0 := by
          intro h r' hr'
          have hne : h ≠ h₁ := fun heq => by rw [heq, hp1] at hr'; cases hr'
          have hcol : ∀ i, A' i h = A i h := fun i => by rw [hA'_eq, Matrix.of_apply]; simp [hne]
          simpa only [hcol] using hused h r' hr'
        have hunused' : ∀ h, piv' h = none → ∀ i : Fin n, r.val + 1 ≤ i.val → A' i h = 0 := by
          intro h hpiv i hi
          rw [hA'_eq, Matrix.of_apply]
          by_cases hc : h = h₁
          · subst hc
            simp [hunused h hpiv i hi, hA_zero_above i hi]
          · simp [hc, hunused h hpiv i hi]
        have hrest' : ∀ h, h ∉ xs → piv' h = none → A' r h = 0 := by
          intro h hh hpiv
          rw [hA'_eq, Matrix.of_apply]
          by_cases hc : h = h₁
          · subst hc
            simp [f, div_mul_cancel₀ _ hArh₀]
          · simp [hc, hrest h (by simp [List.mem_cons, hh, hc]) hpiv]
        exact ih A' hQ' hused' hunused' hrest'

/-- Complete specification of `colEchelonProg M` when `M` has linearly independent columns. -/
private theorem evalRAM_colEchelonProg {n k : ℕ} {M : Matrix (Fin n) (Fin k) K}
    (hM : LinearIndependent K (fun h : Fin k => fun i : Fin n => M i h)) :
    let res := evalRAM (colEchelonProg M)
    (∃ Q : Matrix (Fin k) (Fin k) K, IsUnit Q.det ∧ res.1 = M * Q) ∧
    (∃ pivFn : Fin k → Fin n,
      Function.Injective pivFn ∧
      (∀ h, res.2 h = some (pivFn h)) ∧
      (∀ h, res.1 (pivFn h) h ≠ 0) ∧
      (∀ h (i : Fin n), pivFn h < i → res.1 i h = 0)) := by
  unfold colEchelonProg
  rw [evalRAM_foldlRAM]
  have hstep : ∀ (t : ℕ) (ht : t ≤ n),
      let res := ((List.finRange n).reverse.take t).foldl
        (fun acc r => evalRAM (colEchelonStageProg acc r)) (M, fun _ => none)
      ColEchInv M (n - t) res.1 res.2 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨⟨1, by simp, by simp⟩,
        (fun _ _ h => by cases h),
        (fun _ _ _ h _ => by cases h),
        (fun _ _ i hi => by omega)⟩
    | succ t ih =>
      intro ht
      have hlen : t < (List.finRange n).reverse.length := by simp; omega
      have htake : (List.finRange n).reverse.take (t + 1) =
          (List.finRange n).reverse.take t ++ [(List.finRange n).reverse[t]] :=
        List.take_succ_eq_append_getElem hlen
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hidx : ((List.finRange n).reverse[t]).val = n - 1 - t := by
        rw [List.getElem_reverse]
        simp
      have heq : ((List.finRange n).reverse[t]).val + 1 = n - t := by omega
      have heq' : ((List.finRange n).reverse[t]).val = n - (t + 1) := by omega
      rw [← heq']
      apply colEchelonStage_preserves
      rw [heq]
      exact ih (Nat.le_of_succ_le ht)
  have hfull := hstep n le_rfl
  rw [show (List.finRange n).reverse.take n = (List.finRange n).reverse by simp,
    Nat.sub_self] at hfull
  obtain ⟨Q, hQd, hLMQ⟩ := hfull.exists_Q
  -- No column can remain unused (an unused column is 0, contradicting `LinearIndependent`).
  have hall_used : ∀ h : Fin k, ∃ r : Fin n,
      (((List.finRange n).reverse.foldl
        (fun acc r => evalRAM (colEchelonStageProg acc r)) (M, fun _ => none)).2) h = some r := by
    intro h
    cases hp : (((List.finRange n).reverse.foldl
        (fun acc r => evalRAM (colEchelonStageProg acc r)) (M, fun _ => none)).2) h with
    | some r => exact ⟨r, rfl⟩
    | none =>
      exfalso
      have hcol0 : ∀ i : Fin n, (M * Q) i h = 0 := fun i => by
        rw [← hLMQ]; exact hfull.unused_zero h hp i (Nat.zero_le _)
      have hQ_col_ne : (fun l => Q l h) ≠ 0 := by
        intro h0
        have hdet0 : Q.det = 0 := Matrix.det_eq_zero_of_column_eq_zero h (fun l => congrFun h0 l)
        exact hQd.ne_zero hdet0
      have hcomb : ∑ l : Fin k, Q l h • (fun i => M i l) = 0 := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have := hcol0 i
        rw [Matrix.mul_apply] at this
        simpa [mul_comm] using this
      have hlin := Fintype.linearIndependent_iff.mp hM (fun l => Q l h) hcomb
      exact hQ_col_ne (funext hlin)
  choose pivFn hpivFn using hall_used
  refine ⟨⟨Q, hQd, hLMQ⟩, pivFn, ?_, hpivFn, ?_, ?_⟩
  · intro h₁ h₂ heq
    exact hfull.used_inj h₁ h₂ (pivFn h₁) (hpivFn h₁) (heq ▸ hpivFn h₂)
  · intro h; exact (hfull.used_spec h (pivFn h) (hpivFn h)).2.1
  · intro h i hi; exact (hfull.used_spec h (pivFn h) (hpivFn h)).2.2 i hi

/-! #### Main specification and `O(n³)` field-operation bound for Lemma 2.3 -/

/-- **Lemma 2.3 (Correctness)** (`lem:n^3`, `main.tex:353-379`):
given an invertible basis matrix `V` and a matrix `S` with linearly independent columns,
`adaptedBasisProg V S` outputs an invertible basis matrix `U` and a strictly increasing list `js`
of `k` indices in `Fin n` such that:
1. `span {u₀, …, u_{i-1}} = span {v₀, …, v_{i-1}}` for every `i : Fin (n + 1)`;
2. `span {u_j | j ∈ js} = span {s₀, …, s_{k-1}}`. -/
theorem adaptedBasisProg_spec {n k : ℕ} {V : Matrix (Fin n) (Fin n) K}
    {S : Matrix (Fin n) (Fin k) K}
    (hV : IsUnit V.det)
    (hS : LinearIndependent K (fun h : Fin k => fun i : Fin n => S i h)) :
    let out := evalRAM (adaptedBasisProg V S)
    IsUnit out.1.det ∧
    out.2.length = k ∧
    out.2.Pairwise (· < ·) ∧
    (∀ i : Fin (n + 1),
      Submodule.span K ((fun j => fun r => out.1 r j) '' {j : Fin n | j.castSucc < i}) =
      Submodule.span K ((fun j => fun r => V r j) '' {j : Fin n | j.castSucc < i})) ∧
    Submodule.span K ((fun j => fun r => out.1 r j) '' {j : Fin n | j ∈ out.2}) =
      Submodule.span K (Set.range fun h : Fin k => fun r : Fin n => S r h) := by
  dsimp only
  unfold adaptedBasisProg
  rw [evalRAM_bind, evalRAM_solveMatrixProg hV, evalRAM_bind]
  set M := V⁻¹ * S
  have hM_li : LinearIndependent K (fun h : Fin k => fun i : Fin n => M i h) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hVmul : ∑ h : Fin k, g h • (fun i => S i h) = 0 := by
      funext r
      have h1 : (V *ᵥ (∑ h : Fin k, g h • (fun i => M i h))) r = 0 := by
        rw [hg, Matrix.mulVec_zero, Pi.zero_apply]
      rw [Matrix.mulVec_sum] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
      convert h1 using 2 with h
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hVM : V * M = S := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.one_mul]
      have := congrFun (congrFun hVM r) h
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this.symm
    exact Fintype.linearIndependent_iff.mp hS g hVmul
  obtain ⟨⟨Q, hQd, hLMQ⟩, pivFn, hpiv_inj, hpiv_eq, hL_diag, hL_upper⟩ :=
    evalRAM_colEchelonProg hM_li
  set L := (evalRAM (colEchelonProg M)).1
  set piv := (evalRAM (colEchelonProg M)).2
  -- Characterize the upper triangular matrix `E'` assembled by `assembleBasisProg`.
  let findCol : Fin n → Option (Fin k) := fun j =>
    (List.finRange k).find? (fun h => piv h == some j)
  have hfind_some : ∀ j h, findCol j = some h ↔ pivFn h = j := by
    intro j h
    simp only [findCol, List.find?_eq_some_iff_append, beq_iff_eq, hpiv_eq,
      Option.some.injEq]
    constructor
    · rintro ⟨heq, _⟩; exact heq
    · intro heq
      refine ⟨heq, ?_⟩
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange h)
      refine ⟨l₁, l₂, hl, fun h' hh' => ?_⟩
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
      intro heq'
      have hh'eq : h' = h := hpiv_inj (heq'.trans heq.symm)
      have hnd := List.nodup_finRange k
      rw [hl, List.nodup_append] at hnd
      exact hnd.2.2 h' hh' h List.mem_cons_self hh'eq
  have hfind_none : ∀ j, findCol j = none ↔ ∀ h, pivFn h ≠ j := by
    intro j
    constructor
    · intro hn h heq
      rw [(hfind_some j h).mpr heq] at hn; cases hn
    · intro hall
      cases hf : findCol j with
      | none => simp
      | some h => exact (hall h ((hfind_some j h).mp hf)).elim
  let E' : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
    match findCol j with
    | some h => L i h
    | none => if i = j then 1 else 0
  -- Trace `assembleBasisProg` to show `out.1 = V * E'` and `out.2` filters by `findCol`.
  have hassem : evalRAM (assembleBasisProg V L piv) =
      (V * E', (List.finRange n).filter fun j => (findCol j).isSome) := by
    unfold assembleBasisProg
    rw [evalRAM_foldlRAM]
    suffices ∀ (xs : List (Fin n)) (Uacc : Matrix (Fin n) (Fin n) K) (Jacc : List (Fin n)),
        xs.Nodup →
        xs.foldl (fun acc j => evalRAM (K := K) (match findCol j with
          | none => pure acc
          | some h => do
            let col ← matVecMulProg V (fun i => L i h)
            let U' : Matrix (Fin n) (Fin n) K :=
              Matrix.of fun i c => if c = j then col i else acc.1 i c
            pure (U', acc.2 ++ [j]))) (Uacc, Jacc) =
        (Matrix.of fun i c =>
          if c ∈ xs then
            match findCol c with
            | none => Uacc i c
            | some h => (V *ᵥ fun r => L r h) i
          else Uacc i c,
         Jacc ++ xs.filter fun j => (findCol j).isSome) by
      have h := this (List.finRange n) V [] (List.nodup_finRange n)
      rw [List.nil_append] at h
      convert h using 2
      ext i c
      simp only [List.mem_finRange, ↓reduceIte, Matrix.of_apply, Matrix.mul_apply, E']
      cases hf : findCol c with
      | none =>
        rw [Finset.sum_eq_single c]
        · simp
        · intro l _ hlc; simp [hlc]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      | some h =>
        simp [Matrix.mulVec, dotProduct]
    intro xs
    induction xs with
    | nil =>
      intro Uacc Jacc _
      ext i c <;> simp
    | cons j xs ih =>
      intro Uacc Jacc hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.filter_cons]
      cases hf : findCol j with
      | none =>
        simp only [evalRAM_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [ih Uacc Jacc hnd.2]
        refine Prod.ext (Matrix.ext fun i c => ?_) rfl
        simp only [Matrix.of_apply, List.mem_cons]
        by_cases hc : c ∈ xs
        · simp [hc]
        · by_cases hcj : c = j
          · subst hcj; simp [hc, hf]
          · simp [hc, hcj]
      | some h =>
        simp only [evalRAM_bind, evalRAM_matVecMulProg, evalRAM_pure, Option.isSome_some,
          ↓reduceIte]
        rw [ih _ (Jacc ++ [j]) hnd.2]
        refine Prod.ext (Matrix.ext fun i c => ?_) (by simp [List.append_assoc])
        simp only [Matrix.of_apply, List.mem_cons]
        by_cases hc : c ∈ xs
        · have hcj : c ≠ j := fun e => hnd.1 (e ▸ hc)
          simp [hc, hcj]
        · by_cases hcj : c = j
          · subst hcj; simp [hc, hf]
          · simp [hc, hcj]
  rw [hassem]
  dsimp only
  -- Properties of the upper triangular matrix `E'`.
  have hE'_upper : ∀ i j : Fin n, j < i → E' i j = 0 := by
    intro i j hji
    simp only [E', Matrix.of_apply]
    cases hf : findCol j with
    | none => simp [ne_of_gt hji]
    | some h =>
      have hpj : pivFn h = j := (hfind_some j h).mp hf
      exact hL_upper h i (hpj.symm ▸ hji)
  have hE'_diag : ∀ j : Fin n, E' j j ≠ 0 := by
    intro j
    simp only [E', Matrix.of_apply]
    cases hf : findCol j with
    | none => simp
    | some h =>
      have hpj : pivFn h = j := (hfind_some j h).mp hf
      rw [← hpj]; exact hL_diag h
  have hE'_det : IsUnit E'.det := by
    have htri : E'.BlockTriangular id := fun i j hji => hE'_upper i j hji
    rw [Matrix.det_of_isUpperTriangular htri]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => hE'_diag j)
  have hU_det : IsUnit (V * E').det := by rw [Matrix.det_mul]; exact hV.mul hE'_det
  -- Properties of `js`.
  set js := (List.finRange n).filter fun j => (findCol j).isSome
  have hjs_mem : ∀ j : Fin n, j ∈ js ↔ ∃ h : Fin k, pivFn h = j := by
    intro j
    simp only [js, List.mem_filter, List.mem_finRange, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨h, hh⟩; exact ⟨h, (hfind_some j h).mp hh⟩
    · rintro ⟨h, hh⟩; exact ⟨h, (hfind_some j h).mpr hh⟩
  have hjs_len : js.length = k := by
    have hnd : js.Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hbij : js.toFinset = Finset.univ.image pivFn := by
      ext j; simp [hjs_mem]
    rw [hbij, Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_fin]
  have hjs_sorted : js.Pairwise (· < ·) := by
    have hfin : (List.finRange n).Pairwise (· < ·) := List.pairwise_lt_finRange n
    exact hfin.filter _
  -- Flag preservation: `span {E'.col j | j < i} = span {e_j | j < i}`, then multiply by `V`.
  have hE'_span : ∀ i : Fin (n + 1),
      Submodule.span K ((fun j => fun r => E' r j) '' {j : Fin n | j.castSucc < i}) =
      Submodule.span K
        ((fun j : Fin n => Pi.single j (1 : K)) '' {j : Fin n | j.castSucc < i}) := by
    intro i
    have hle : Submodule.span K ((fun j => fun r => E' r j) '' {j : Fin n | j.castSucc < i}) ≤
        Submodule.span K
          ((fun j : Fin n => Pi.single j (1 : K)) '' {j : Fin n | j.castSucc < i}) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hdecomp : (fun r => E' r j) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.castSucc < i),
            E' r j • (Pi.single r (1 : K)) := by
        funext r₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hr₀ : r₀.castSucc < i
        · rw [Finset.sum_eq_single r₀]
          · simp
          · intro r _ hne; simp [Ne.symm hne]
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩)).elim
        · have hji : j < r₀ := by
            have h1 : j.val < i.val := hj
            have h2 : ¬ r₀.val < i.val := hr₀
            exact Fin.lt_def.mpr (by omega)
          rw [hE'_upper r₀ j hji]
          symm
          refine Finset.sum_eq_zero fun r hr => ?_
          have hne : r₀ ≠ r := fun heq => hr₀ (heq ▸ (Finset.mem_filter.mp hr).2)
          simp [hne]
      dsimp only
      rw [hdecomp]
      exact Submodule.sum_mem _ fun r hr =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, (Finset.mem_filter.mp hr).2, rfl⟩)
    -- Dimensions are equal since columns of `E'` are linearly independent.
    have hliE : LinearIndependent K (fun j : Fin n => fun r => E' r j) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul : E' *ᵥ g = 0 := by
        funext r
        have := congrFun hg r
        simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      have := congrArg (E'⁻¹ *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E' hE'_det, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact congrFun this
    have hliStd : LinearIndependent K (fun j : Fin n => Pi.single j (1 : K)) := by
      convert (Pi.basisFun K (Fin n)).linearIndependent using 1
      funext j
      exact (Pi.basisFun_apply K (Fin n) j).symm
    have hdim1 : Module.finrank K (Submodule.span K
        ((fun j => fun r => E' r j) '' {j : Fin n | j.castSucc < i})) =
        Fintype.card {j : Fin n // j.castSucc < i} := by
      have hr : Set.range (fun j : {j : Fin n // j.castSucc < i} => fun r => E' r j.1) =
          (fun j => fun r => E' r j) '' {j : Fin n | j.castSucc < i} := by ext x; simp
      rw [← hr]
      exact finrank_span_eq_card (hliE.comp Subtype.val Subtype.val_injective)
    have hdim2 : Module.finrank K (Submodule.span K
        ((fun j : Fin n => Pi.single j (1 : K)) '' {j : Fin n | j.castSucc < i})) =
        Fintype.card {j : Fin n // j.castSucc < i} := by
      have hr : Set.range (fun j : {j : Fin n // j.castSucc < i} => Pi.single j.1 (1 : K)) =
          (fun j : Fin n => Pi.single j (1 : K)) '' {j : Fin n | j.castSucc < i} := by ext x; simp
      rw [← hr]
      exact finrank_span_eq_card (hliStd.comp Subtype.val Subtype.val_injective)
    exact Submodule.eq_of_le_of_finrank_eq hle (hdim1.trans hdim2.symm)
  have hflag : ∀ i : Fin (n + 1),
      Submodule.span K ((fun j => fun r => (V * E') r j) '' {j : Fin n | j.castSucc < i}) =
      Submodule.span K ((fun j => fun r => V r j) '' {j : Fin n | j.castSucc < i}) := by
    intro i
    have hmap1 : Submodule.map (Matrix.mulVecLin V)
        (Submodule.span K ((fun j => fun r => E' r j) '' {j : Fin n | j.castSucc < i})) =
        Submodule.span K ((fun j => fun r => (V * E') r j) '' {j : Fin n | j.castSucc < i}) := by
      rw [Submodule.map_span, ← Set.image_comp]
      apply congrArg (Submodule.span K)
      refine congrFun (congrArg Set.image ?_) _
      funext j r
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hmap2 : Submodule.map (Matrix.mulVecLin V)
        (Submodule.span K
          ((fun j : Fin n => Pi.single j (1 : K)) '' {j : Fin n | j.castSucc < i})) =
        Submodule.span K ((fun j => fun r => V r j) '' {j : Fin n | j.castSucc < i}) := by
      rw [Submodule.map_span, ← Set.image_comp]
      apply congrArg (Submodule.span K)
      refine congrFun (congrArg Set.image ?_) _
      funext j r
      simp [Matrix.mulVec_single]
    rw [← hmap1, hE'_span i, hmap2]
  -- Subspace `S` preservation: `span {(V * E').col j | j ∈ js} = span {S.col h}`.
  have hS_span : Submodule.span K ((fun j => fun r => (V * E') r j) '' {j : Fin n | j ∈ js}) =
      Submodule.span K (Set.range fun h : Fin k => fun r : Fin n => S r h) := by
    have hset : (fun j => fun r => (V * E') r j) '' {j : Fin n | j ∈ js} =
        Set.range fun h : Fin k => fun r : Fin n => (V * L) r h := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, hjs_mem, Set.mem_range]
      constructor
      · rintro ⟨j, ⟨h, rfl⟩, rfl⟩
        refine ⟨h, funext fun r => ?_⟩
        simp only [Matrix.mul_apply, E', Matrix.of_apply, (hfind_some (pivFn h) h).mpr rfl]
      · rintro ⟨h, rfl⟩
        refine ⟨pivFn h, ⟨h, rfl⟩, funext fun r => ?_⟩
        simp only [Matrix.mul_apply, E', Matrix.of_apply, (hfind_some (pivFn h) h).mpr rfl]
    rw [hset]
    have hVL : V * L = S * Q := by
      rw [hLMQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV,
        Matrix.one_mul]
    rw [hVL]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      have hdecomp : (fun r => (S * Q) r h) = ∑ l : Fin k, Q l h • (fun r => S r l) := by
        funext r
        simp [Matrix.mul_apply, mul_comm]
      dsimp only
      rw [hdecomp]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      have hS_eq : S = (S * Q) * Q⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQd, Matrix.mul_one]
      have hdecomp : (fun r => S r h) = ∑ l : Fin k, Q⁻¹ l h • (fun r => (S * Q) r l) := by
        funext r
        conv_lhs => rw [hS_eq]
        simp [Matrix.mul_apply, mul_comm]
      dsimp only
      rw [hdecomp]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  exact ⟨hU_det, hjs_len, hjs_sorted, hflag, hS_span⟩

private theorem fieldOps_elimColProg_le {n k : ℕ} (L : Matrix (Fin n) (Fin k) K) (h₀ h : Fin k)
    (f : K) : fieldOps (elimColProg L h₀ h f) ≤ 2 * n := by
  unfold elimColProg
  have h1 := fieldOps_foldlRAM_le (K := K) (B := 2)
    (fun acc i => do
      let prod ← doMulK f (L i h₀)
      let diff ← doSubK (L i h) prod
      pure (Matrix.of fun r c => if r = i ∧ c = h then diff else acc r c))
    (fun _ _ => by simp) L (List.finRange n)
  simpa [mul_comm] using h1

private theorem fieldOps_findPivotColProg_le {n k : ℕ} (L : Matrix (Fin n) (Fin k) K)
    (piv : Fin k → Option (Fin n)) (r : Fin n) :
    fieldOps (findPivotColProg L piv r) ≤ k := by
  unfold findPivotColProg
  have h1 := fieldOps_foldlRAM_le (K := K) (B := 1)
    (fun acc h =>
      match acc with
      | some h₀ => pure (some h₀)
      | none =>
        match piv h with
        | some _ => pure none
        | none => do
          let z ← doEqK (L r h) 0
          pure (if z then none else some h))
    (fun acc h => by
      cases acc with
      | some _ => simp
      | none => cases piv h <;> simp) none (List.finRange k)
  simpa using h1

private theorem fieldOps_colEchelonStageProg_le {n k : ℕ}
    (st : Matrix (Fin n) (Fin k) K × (Fin k → Option (Fin n))) (r : Fin n) :
    fieldOps (colEchelonStageProg st r) ≤ 2 * n * k + 2 * k := by
  unfold colEchelonStageProg
  rw [fieldOps_bind]
  have h1 := fieldOps_findPivotColProg_le st.1 st.2 r
  cases evalRAM (findPivotColProg st.1 st.2 r) with
  | none => simp only [fieldOps_pure, add_zero]; omega
  | some h₀ =>
    simp only [fieldOps_bind, fieldOps_pure, add_zero]
    have h2 := fieldOps_foldlRAM_le (K := K) (B := 2 * n + 1)
      (fun acc h =>
        match (if h = h₀ then some r else st.2 h) with
        | some _ => pure acc
        | none => do
          let f ← doDivK (acc r h) (acc r h₀)
          elimColProg acc h₀ h f)
      (fun acc h => by
        cases (if h = h₀ then some r else st.2 h) with
        | some _ => simp
        | none =>
          simp only [fieldOps_bind, fieldOps_doDivK, evalRAM_doDivK]
          have := fieldOps_elimColProg_le acc h₀ h (acc r h / acc r h₀)
          omega) st.1 (List.finRange k)
    simp only [List.length_finRange] at h2
    have hmul : k * (2 * n + 1) = 2 * n * k + k := by ring
    omega

private theorem fieldOps_matVecMulProg_le {n : ℕ} (V : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    fieldOps (matVecMulProg V w) ≤ 2 * n ^ 2 := by
  unfold matVecMulProg
  have h1 := fieldOps_foldlRAM_le (K := K) (B := 2 * n)
    (fun acc i => do
      let entry ← foldlRAM (fun s j => do
        let p ← doMulK (V i j) (w j)
        doAddK s p) (0 : K) (List.finRange n)
      pure (fun i' => if i' = i then entry else acc i'))
    (fun acc i => by
      simp only [fieldOps_bind, fieldOps_pure, add_zero]
      have h2 := fieldOps_foldlRAM_le (K := K) (B := 2)
        (fun s j => do
          let p ← doMulK (V i j) (w j)
          doAddK s p)
        (fun _ _ => by simp) (0 : K) (List.finRange n)
      simpa [mul_comm] using h2) (fun _ => 0) (List.finRange n)
  simp only [List.length_finRange] at h1
  have : n * (2 * n) = 2 * n ^ 2 := by ring
  omega

private theorem fieldOps_assembleBasisProg_le {n k : ℕ} (V : Matrix (Fin n) (Fin n) K)
    (L : Matrix (Fin n) (Fin k) K) (piv : Fin k → Option (Fin n)) :
    fieldOps (assembleBasisProg V L piv) ≤ 2 * n ^ 3 := by
  unfold assembleBasisProg
  refine (fieldOps_foldlRAM_le (K := K) (B := 2 * n ^ 2) _
    (fun acc j => by
      cases (List.finRange k).find? (fun h => piv h == some j) with
      | none => simp
      | some h =>
        simp only [fieldOps_bind, fieldOps_pure, add_zero]
        exact fieldOps_matVecMulProg_le V _) (V, []) (List.finRange n)).trans ?_
  simp only [List.length_finRange]
  have : n * (2 * n ^ 2) = 2 * n ^ 3 := by ring
  omega

/-- **Lemma 2.3 (Complexity)** (`lem:n^3`, `main.tex:356`):
`adaptedBasisProg V S` executes at most `14 * n³` field operations in `K` (when `k ≤ n`)
and zero rational operations. -/
theorem fieldOps_adaptedBasisProg_le {n k : ℕ} (hk : k ≤ n) (V : Matrix (Fin n) (Fin n) K)
    (S : Matrix (Fin n) (Fin k) K) :
    fieldOps (adaptedBasisProg V S) ≤ 14 * n ^ 3 := by
  unfold adaptedBasisProg colEchelonProg
  simp only [fieldOps_bind]
  have h1 := fieldOps_solveMatrixProg_le V S
  have h2 := fieldOps_foldlRAM_le (K := K) colEchelonStageProg (2 * n * k + 2 * k)
    fieldOps_colEchelonStageProg_le (evalRAM (solveMatrixProg V S), fun _ => none)
    (List.finRange n).reverse
  have h3 := fieldOps_assembleBasisProg_le V
    (evalRAM (foldlRAM colEchelonStageProg (evalRAM (solveMatrixProg V S), fun _ => none)
      (List.finRange n).reverse)).1
    (evalRAM (foldlRAM colEchelonStageProg (evalRAM (solveMatrixProg V S), fun _ => none)
      (List.finRange n).reverse)).2
  simp only [List.length_finRange, List.length_reverse] at h2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h1 h2 h3 ⊢; omega
  · have hnk1 : n * k ≤ n ^ 2 := by nlinarith
    have hnk2 : n ^ 2 * k ≤ n ^ 3 := by nlinarith
    have hn1 : n ≤ n ^ 3 := by nlinarith
    have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
    have hmul1 : n * (2 * n ^ 2 + 2 * n * k + 2 * n + k + 1) ≤ 8 * n ^ 3 := by nlinarith
    have hmul2 : n * (2 * n * k + 2 * k) ≤ 4 * n ^ 3 := by nlinarith
    omega

/-- `adaptedBasisProg` executes zero rational operations. -/
theorem ratOps_adaptedBasisProg {n k : ℕ} (V : Matrix (Fin n) (Fin n) K)
    (S : Matrix (Fin n) (Fin k) K) :
    ratOps (adaptedBasisProg V S) = 0 := by
  have helimC : ∀ (L : Matrix (Fin n) (Fin k) K) h₀ h f, ratOps (elimColProg L h₀ h f) = 0 := by
    intro L h₀ h f
    unfold elimColProg
    exact Nat.eq_zero_of_le_zero <| by
      simpa using ratOps_foldlRAM_le (K := K) (B := 0)
        (fun acc i => do
          let prod ← doMulK f (L i h₀)
          let diff ← doSubK (L i h) prod
          pure (Matrix.of fun r c => if r = i ∧ c = h then diff else acc r c))
        (fun _ _ => by simp) L (List.finRange n)
  have hfindC : ∀ (L : Matrix (Fin n) (Fin k) K) piv r,
      ratOps (findPivotColProg L piv r) = 0 := by
    intro L piv r
    unfold findPivotColProg
    exact Nat.eq_zero_of_le_zero <| by
      simpa using ratOps_foldlRAM_le (K := K) (B := 0)
        (fun acc h => match acc with
          | some h₀ => pure (some h₀)
          | none => match piv h with
            | some _ => pure none
            | none => do
              let z ← doEqK (L r h) 0
              pure (if z then none else some h))
        (fun acc h => by cases acc <;> [cases piv h <;> simp; simp]) none (List.finRange k)
  have hce : ∀ st r, ratOps (colEchelonStageProg (K := K) (n := n) (k := k) st r) = 0 := by
    intro st r
    unfold colEchelonStageProg
    rw [ratOps_bind, hfindC, zero_add]
    cases evalRAM (findPivotColProg st.1 st.2 r) with
    | none => simp
    | some h₀ =>
      simp only [ratOps_bind, ratOps_pure, add_zero]
      exact Nat.eq_zero_of_le_zero <| by
        simpa using ratOps_foldlRAM_le (K := K) (B := 0)
          (fun acc h => match (if h = h₀ then some r else st.2 h) with
            | some _ => pure acc
            | none => do
              let f ← doDivK (acc r h) (acc r h₀)
              elimColProg acc h₀ h f)
          (fun acc h => by cases (if h = h₀ then some r else st.2 h) <;> simp [helimC])
          st.1 (List.finRange k)
  have hmv : ∀ (w : Fin n → K), ratOps (matVecMulProg V w) = 0 := by
    intro w
    unfold matVecMulProg
    exact Nat.eq_zero_of_le_zero <| by
      simpa using ratOps_foldlRAM_le (K := K) (B := 0)
        (fun acc i => do
          let entry ← foldlRAM (fun s j => do
            let p ← doMulK (V i j) (w j)
            doAddK s p) (0 : K) (List.finRange n)
          pure (fun i' => if i' = i then entry else acc i'))
        (fun acc i => by
          simp only [ratOps_bind, ratOps_pure, add_zero]
          exact Nat.le_of_eq <| Nat.eq_zero_of_le_zero <| by
            simpa using ratOps_foldlRAM_le (K := K) (B := 0)
              (fun s j => do
                let p ← doMulK (V i j) (w j)
                doAddK s p)
              (fun _ _ => by simp) (0 : K) (List.finRange n)) (fun _ => 0) (List.finRange n)
  have hassemR : ∀ (L : Matrix (Fin n) (Fin k) K) (piv : Fin k → Option (Fin n)),
      ratOps (assembleBasisProg V L piv) = 0 := by
    intro L piv
    unfold assembleBasisProg
    exact Nat.eq_zero_of_le_zero <| by
      refine (ratOps_foldlRAM_le (K := K) (B := 0) _
        (fun acc j => by
          cases (List.finRange k).find? (fun h => piv h == some j) <;> simp [hmv])
        (V, []) (List.finRange n)).trans (by simp)
  unfold adaptedBasisProg colEchelonProg
  simp only [ratOps_bind]
  have r1 := ratOps_solveMatrixProg V S
  have r2 : ∀ M, ratOps (foldlRAM colEchelonStageProg (M, fun _ => none)
      (List.finRange n).reverse) = 0 := fun M =>
    Nat.eq_zero_of_le_zero <|
      (ratOps_foldlRAM_le (K := K) colEchelonStageProg 0
        (fun a r => Nat.le_of_eq (hce a r)) (M, fun _ => none) (List.finRange n).reverse).trans
        (by simp)
  rw [r1, r2, hassemR]

end Verification

end AdaptedBasis

end Papers.arxiv_2608_13972
