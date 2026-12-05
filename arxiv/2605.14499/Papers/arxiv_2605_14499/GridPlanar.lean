module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Combinatorial Planarity of Finite Rectangular Grid Graphs

Defines the `a × b` rectangular grid graph `gridGraph a b` on `Fin a × Fin b` and proves under
standard Lean axioms that `gridGraph a b` is Wagner-planar (`gridGraph_isWagnerPlanar`), via an
explicit combinatorial genus-zero `PlanarRotation` for `2 ≤ a, 2 ≤ b` and acyclicity when
`a ≤ 1` or `b ≤ 1`.
-/

public section

namespace Papers.arxiv_2605_14499

open SimpleGraph Equiv Equiv.Perm TauCeti

/-- The `a × b` rectangular grid graph on `Fin a × Fin b`. -/
@[expose] def gridGraph (a b : ℕ) : SimpleGraph (Fin a × Fin b) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp [h1, h2]⟩
  loopless := ⟨fun u h => by rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

/-- The `a × b` grid graph is connected when `a ≥ 1` and `b ≥ 1`. -/
private theorem gridGraph_connected {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (gridGraph a b).Connected := by
  have hwalk_x : ∀ (i : ℕ) (hi : i < a) (j : Fin b),
      (gridGraph a b).Reachable (⟨0, ha⟩, j) (⟨i, hi⟩, j) := by
    intro i
    induction i with
    | zero => intro hi j; exact Reachable.refl _
    | succ i ih =>
      intro hi j
      have hadj : (gridGraph a b).Adj (⟨i, Nat.lt_of_succ_lt hi⟩, j) (⟨i + 1, hi⟩, j) :=
        Or.inr ⟨rfl, Or.inl rfl⟩
      exact (ih (Nat.lt_of_succ_lt hi) j).trans hadj.reachable
  have hwalk_y : ∀ (j : ℕ) (hj : j < b),
      (gridGraph a b).Reachable (⟨0, ha⟩, ⟨0, hb⟩) (⟨0, ha⟩, ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero => intro hj; exact Reachable.refl _
    | succ j ih =>
      intro hj
      have hadj : (gridGraph a b).Adj (⟨0, ha⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) (⟨0, ha⟩, ⟨j + 1, hj⟩) :=
        Or.inl ⟨rfl, Or.inl rfl⟩
      exact (ih (Nat.lt_of_succ_lt hj)).trans hadj.reachable
  have : Nonempty (Fin a × Fin b) := ⟨(⟨0, ha⟩, ⟨0, hb⟩)⟩
  refine ⟨fun u v => ?_⟩
  have h1 := (hwalk_y u.2.val u.2.isLt).trans (hwalk_x u.1.val u.1.isLt u.2)
  have h2 := (hwalk_y v.2.val v.2.isLt).trans (hwalk_x v.1.val v.1.isLt v.2)
  exact h1.symm.trans h2

/-- A dart of `gridGraph a b` in direction `dir : Fin 4` (`0=E, 1=S, 2=W, 3=N`). -/
private def gridDartDir {a b : ℕ} (d : (gridGraph a b).Dart) : Fin 4 :=
  if d.fst.1.val + 1 = d.snd.1.val then 0
  else if d.snd.2.val + 1 = d.fst.2.val then 1
  else if d.snd.1.val + 1 = d.fst.1.val then 2
  else 3

private def canStep {a b : ℕ} (v : Fin a × Fin b) : Fin 4 → Bool
  | 0 => decide (v.1.val + 1 < a)
  | 1 => decide (0 < v.2.val)
  | 2 => decide (0 < v.1.val)
  | 3 => decide (v.2.val + 1 < b)

private def stepVertex {a b : ℕ} (v : Fin a × Fin b) (k : Fin 4) (h : canStep v k = true) :
    Fin a × Fin b :=
  match k, h with
  | 0, h => (⟨v.1.val + 1, of_decide_eq_true h⟩, v.2)
  | 1, h => (v.1, ⟨v.2.val - 1, by have := of_decide_eq_true h; omega⟩)
  | 2, h => (⟨v.1.val - 1, by have := of_decide_eq_true h; omega⟩, v.2)
  | 3, h => (v.1, ⟨v.2.val + 1, of_decide_eq_true h⟩)

private theorem gridGraph_adj_stepVertex {a b : ℕ} (v : Fin a × Fin b) (k : Fin 4)
    (h : canStep v k = true) : (gridGraph a b).Adj v (stepVertex v k h) := by
  fin_cases k
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · have hv : 0 < v.2.val := of_decide_eq_true h
    exact Or.inl ⟨rfl, Or.inr (by dsimp [stepVertex]; omega)⟩
  · have hv : 0 < v.1.val := of_decide_eq_true h
    exact Or.inr ⟨rfl, Or.inr (by dsimp [stepVertex]; omega)⟩
  · exact Or.inl ⟨rfl, Or.inl rfl⟩

private def mkGridDart {a b : ℕ} (v : Fin a × Fin b) (k : Fin 4) (h : canStep v k = true) :
    (gridGraph a b).Dart :=
  ⟨(v, stepVertex v k h), gridGraph_adj_stepVertex v k h⟩

private theorem mkGridDart_congr {a b : ℕ} {v₁ v₂ : Fin a × Fin b} {k₁ k₂ : Fin 4}
    {h₁ : canStep v₁ k₁ = true} {h₂ : canStep v₂ k₂ = true}
    (hv : v₁ = v₂) (hk : k₁ = k₂) : mkGridDart v₁ k₁ h₁ = mkGridDart v₂ k₂ h₂ := by
  subst hv hk; rfl

private theorem gridDartDir_mkGridDart {a b : ℕ} (v : Fin a × Fin b) (k : Fin 4)
    (h : canStep v k = true) : gridDartDir (mkGridDart v k h) = k := by
  match k, h with
  | 0, _ => simp [gridDartDir, mkGridDart, stepVertex]
  | 1, h =>
    have hv : 0 < v.2.val := of_decide_eq_true h
    simp [gridDartDir, mkGridDart, stepVertex, Nat.sub_add_cancel hv]
  | 2, h =>
    have hv : 0 < v.1.val := of_decide_eq_true h
    simp [gridDartDir, mkGridDart, stepVertex, Nat.sub_add_cancel hv]; omega
  | 3, _ => simp [gridDartDir, mkGridDart, stepVertex]; omega

private theorem canStep_gridDartDir {a b : ℕ} (d : (gridGraph a b).Dart) :
    canStep d.fst (gridDartDir d) = true := by
  have hadj := d.adj
  unfold gridDartDir
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have hn0 : ¬ d.fst.1.val + 1 = d.snd.1.val := by rw [h1]; omega
    have hn1 : ¬ d.snd.2.val + 1 = d.fst.2.val := by omega
    have hn2 : ¬ d.snd.1.val + 1 = d.fst.1.val := by rw [h1]; omega
    simp [hn0, hn1, hn2, canStep]; omega
  · have hn0 : ¬ d.fst.1.val + 1 = d.snd.1.val := by rw [h1]; omega
    simp [hn0, h2, canStep]; omega
  · simp [h2, canStep]
  · have hn0 : ¬ d.fst.1.val + 1 = d.snd.1.val := by omega
    have hn1 : ¬ d.snd.2.val + 1 = d.fst.2.val := by rw [h1]; omega
    simp [hn0, hn1, h2, canStep]; omega

private theorem mkGridDart_gridDartDir {a b : ℕ} (d : (gridGraph a b).Dart) :
    mkGridDart d.fst (gridDartDir d) (canStep_gridDartDir d) = d := by
  have hadj := d.adj
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have hn0 : ¬ d.fst.1.val + 1 = d.snd.1.val := by rw [h1]; omega
    have hn1 : ¬ d.snd.2.val + 1 = d.fst.2.val := by omega
    have hn2 : ¬ d.snd.1.val + 1 = d.fst.1.val := by rw [h1]; omega
    have hdir : gridDartDir d = 3 := by simp [gridDartDir, hn0, hn1, hn2]
    refine (mkGridDart_congr (h₂ := by simp [canStep]; omega) rfl hdir).trans ?_
    apply Dart.ext; exact Prod.ext rfl (Prod.ext h1 (Fin.ext h2))
  · have hn0 : ¬ d.fst.1.val + 1 = d.snd.1.val := by rw [h1]; omega
    have hdir : gridDartDir d = 1 := by simp [gridDartDir, hn0, h2]
    refine (mkGridDart_congr (h₂ := by simp [canStep]; omega) rfl hdir).trans ?_
    apply Dart.ext
    exact Prod.ext rfl (Prod.ext h1 (Fin.ext (by dsimp [mkGridDart, stepVertex]; omega)))
  · have hdir : gridDartDir d = 0 := by simp [gridDartDir, h2]
    refine (mkGridDart_congr (h₂ := by simp [canStep]; omega) rfl hdir).trans ?_
    apply Dart.ext; exact Prod.ext rfl (Prod.ext (Fin.ext h2) h1)
  · have hn0 : ¬ d.fst.1.val + 1 = d.snd.1.val := by omega
    have hn1 : ¬ d.snd.2.val + 1 = d.fst.2.val := by rw [h1]; omega
    have hdir : gridDartDir d = 2 := by simp [gridDartDir, hn0, hn1, h2]
    refine (mkGridDart_congr (h₂ := by simp [canStep]; omega) rfl hdir).trans ?_
    apply Dart.ext
    exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp [mkGridDart, stepVertex]; omega)) h1)

private def gridDartEquiv {a b : ℕ} :
    (gridGraph a b).Dart ≃ { p : (Fin a × Fin b) × Fin 4 // canStep p.1 p.2 = true } where
  toFun d := ⟨(d.fst, gridDartDir d), canStep_gridDartDir d⟩
  invFun x := mkGridDart x.1.1 x.1.2 x.2
  left_inv d := mkGridDart_gridDartDir d
  right_inv x := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · exact gridDartDir_mkGridDart x.1.1 x.1.2 x.2

/-- Next clockwise valid direction at `v` after `k` (`0=E → 1=S → 2=W → 3=N`). -/
private def nextDir {a b : ℕ} (v : Fin a × Fin b) (k : Fin 4) : Fin 4 :=
  if canStep v (k + 1) then k + 1
  else if canStep v (k + 2) then k + 2
  else if canStep v (k + 3) then k + 3
  else k

/-- Previous (counter-clockwise) valid direction at `v` before `k`. -/
private def prevDir {a b : ℕ} (v : Fin a × Fin b) (k : Fin 4) : Fin 4 :=
  if canStep v (k + 3) then k + 3
  else if canStep v (k + 2) then k + 2
  else if canStep v (k + 1) then k + 1
  else k

private theorem canStep_nextDir {a b : ℕ} {v : Fin a × Fin b} {k : Fin 4}
    (hk : canStep v k = true) : canStep v (nextDir v k) = true := by
  unfold nextDir
  split_ifs with h1 h2 h3 <;> assumption

private theorem canStep_prevDir {a b : ℕ} {v : Fin a × Fin b} {k : Fin 4}
    (hk : canStep v k = true) : canStep v (prevDir v k) = true := by
  unfold prevDir
  split_ifs with h1 h2 h3 <;> assumption

private theorem prevDir_nextDir {a b : ℕ} {v : Fin a × Fin b} {k : Fin 4}
    (hk : canStep v k = true) : prevDir v (nextDir v k) = k := by
  unfold nextDir prevDir
  fin_cases k <;>
    cases h0 : canStep v 0 <;> cases h1 : canStep v 1 <;>
    cases h2 : canStep v 2 <;> cases h3 : canStep v 3 <;>
    simp_all

private theorem nextDir_prevDir {a b : ℕ} {v : Fin a × Fin b} {k : Fin 4}
    (hk : canStep v k = true) : nextDir v (prevDir v k) = k := by
  unfold nextDir prevDir
  fin_cases k <;>
    cases h0 : canStep v 0 <;> cases h1 : canStep v 1 <;>
    cases h2 : canStep v 2 <;> cases h3 : canStep v 3 <;>
    simp_all

/-- Clockwise rotation permutation on darts of `gridGraph a b`. -/
private def gridRot {a b : ℕ} : Perm (gridGraph a b).Dart where
  toFun d := mkGridDart d.fst (nextDir d.fst (gridDartDir d))
    (canStep_nextDir (canStep_gridDartDir d))
  invFun d := mkGridDart d.fst (prevDir d.fst (gridDartDir d))
    (canStep_prevDir (canStep_gridDartDir d))
  left_inv d := by
    dsimp only
    refine (mkGridDart_congr (h₂ := canStep_gridDartDir d) rfl ?_).trans (mkGridDart_gridDartDir d)
    change prevDir d.fst (gridDartDir (mkGridDart d.fst (nextDir d.fst (gridDartDir d)) _)) =
      gridDartDir d
    rw [gridDartDir_mkGridDart]
    exact prevDir_nextDir (canStep_gridDartDir d)
  right_inv d := by
    dsimp only
    refine (mkGridDart_congr (h₂ := canStep_gridDartDir d) rfl ?_).trans (mkGridDart_gridDartDir d)
    change nextDir d.fst (gridDartDir (mkGridDart d.fst (prevDir d.fst (gridDartDir d)) _)) =
      gridDartDir d
    rw [gridDartDir_mkGridDart]
    exact nextDir_prevDir (canStep_gridDartDir d)

private theorem gridRot_fst {a b : ℕ} (d : (gridGraph a b).Dart) : (gridRot d).fst = d.fst := rfl

private def dirBool (c0 c1 c2 c3 : Bool) : Fin 4 → Bool
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3

private def dirNext (c0 c1 c2 c3 : Bool) (k : Fin 4) : Fin 4 :=
  if dirBool c0 c1 c2 c3 (k + 1) then k + 1
  else if dirBool c0 c1 c2 c3 (k + 2) then k + 2
  else if dirBool c0 c1 c2 c3 (k + 3) then k + 3
  else k

private theorem dirNext_reach : ∀ (c0 c1 c2 c3 : Bool) (k₁ k₂ : Fin 4),
    dirBool c0 c1 c2 c3 k₁ = true → dirBool c0 c1 c2 c3 k₂ = true →
    k₁ = k₂ ∨ dirNext c0 c1 c2 c3 k₁ = k₂ ∨
      dirNext c0 c1 c2 c3 (dirNext c0 c1 c2 c3 k₁) = k₂ ∨
      dirNext c0 c1 c2 c3 (dirNext c0 c1 c2 c3 (dirNext c0 c1 c2 c3 k₁)) = k₂ := by
  decide

private theorem gridRot_sameCycle {a b : ℕ} (d₁ d₂ : (gridGraph a b).Dart)
    (hfst : d₁.fst = d₂.fst) : gridRot.SameCycle d₁ d₂ := by
  have hstep : ∀ (v : Fin a × Fin b) (k₁ k₂ : Fin 4)
      (h1 : canStep v k₁ = true) (h2 : canStep v k₂ = true),
      ∃ n : ℕ, (gridRot ^ n) (mkGridDart v k₁ h1) = mkGridDart v k₂ h2 := by
    intro v k₁ k₂ h1 h2
    have hpow : ∀ (n : ℕ) (k : Fin 4) (h : canStep v k = true),
        (gridRot ^ n) (mkGridDart v k h) =
          mkGridDart v ((nextDir v)^[n] k) (by
            induction n generalizing k with
            | zero => exact h
            | succ m ih => exact ih _ (canStep_nextDir h)) := by
      intro n
      induction n with
      | zero => intro k h; rfl
      | succ n ih =>
        intro k h
        rw [pow_succ, Perm.mul_apply]
        have h1step : gridRot (mkGridDart v k h) =
            mkGridDart v (nextDir v k) (canStep_nextDir h) := by
          dsimp only [gridRot]
          exact mkGridDart_congr rfl (by rw [gridDartDir_mkGridDart]; rfl)
        rw [h1step]
        exact (ih _ _).trans (mkGridDart_congr rfl (Function.iterate_succ_apply _ _ _).symm)
    have hreach : ∃ n : ℕ, (nextDir v)^[n] k₁ = k₂ := by
      have h' := dirNext_reach (canStep v 0) (canStep v 1) (canStep v 2) (canStep v 3) k₁ k₂
        (by fin_cases k₁ <;> exact h1) (by fin_cases k₂ <;> exact h2)
      have hfeq : ∀ k : Fin 4, nextDir v k =
          dirNext (canStep v 0) (canStep v 1) (canStep v 2) (canStep v 3) k := by
        intro k; unfold nextDir dirNext dirBool; fin_cases k <;> rfl
      rcases h' with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, by simpa [hfeq] using h⟩
      · exact ⟨2, by simpa [hfeq] using h⟩
      · exact ⟨3, by simpa [hfeq] using h⟩
    obtain ⟨n, hn⟩ := hreach
    exact ⟨n, (hpow n k₁ h1).trans (mkGridDart_congr rfl hn)⟩
  rw [← mkGridDart_gridDartDir d₁, ← mkGridDart_gridDartDir d₂]
  have h1' : d₁.fst = d₂.fst := hfst
  obtain ⟨n, hn⟩ := hstep d₁.fst (gridDartDir d₁) (gridDartDir d₂)
    (canStep_gridDartDir d₁) (h1' ▸ canStep_gridDartDir d₂)
  refine ⟨n, ?_⟩
  rw [zpow_natCast]
  simpa [h1'] using hn

/-- Note: we use `φ := gridRot * dartRev` so `φ d = gridRot d.symm` walks CCW around each unit
square and CW around the outer boundary, and `orbitCount (dartRev * gridRot) = orbitCount φ`. -/
private def gridFacePerm {a b : ℕ} : Perm (gridGraph a b).Dart :=
  gridRot * dartRev (gridGraph a b)

private theorem gridDartDir_symm {a b : ℕ} (d : (gridGraph a b).Dart) :
    gridDartDir d.symm = gridDartDir d + 2 := by
  have hadj := d.adj
  unfold gridDartDir
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have hn0 : ¬ d.fst.1.val + 1 = d.snd.1.val := by rw [h1]; omega
    have hn1 : ¬ d.snd.2.val + 1 = d.fst.2.val := by omega
    have hn2 : ¬ d.snd.1.val + 1 = d.fst.1.val := by rw [h1]; omega
    simp [hn0, hn1, hn2, h2]
  · have hn0 : ¬ d.fst.1.val + 1 = d.snd.1.val := by rw [h1]; omega
    have hs0 : ¬ d.snd.1.val + 1 = d.fst.1.val := by rw [h1]; omega
    have hs1 : ¬ d.fst.2.val + 1 = d.snd.2.val := by omega
    simp [hn0, h2, hs0, hs1]
  · have hs0 : ¬ d.snd.1.val + 1 = d.fst.1.val := by omega
    have hs1 : ¬ d.fst.2.val + 1 = d.snd.2.val := by rw [h1]; omega
    simp [h2, hs0, hs1]
  · have hn0 : ¬ d.fst.1.val + 1 = d.snd.1.val := by omega
    have hn1 : ¬ d.snd.2.val + 1 = d.fst.2.val := by rw [h1]; omega
    simp [hn0, hn1, h2]

/-- Direct step formula for `gridFacePerm d = gridRot d.symm`. -/
private theorem gridFacePerm_mk {a b : ℕ} (v : Fin a × Fin b) (k : Fin 4)
    (h : canStep v k = true) :
    gridFacePerm (mkGridDart v k h) =
      mkGridDart (stepVertex v k h) (nextDir (stepVertex v k h) (k + 2))
        (canStep_nextDir (by
          have := canStep_gridDartDir (mkGridDart v k h).symm
          rwa [gridDartDir_symm, gridDartDir_mkGridDart] at this)) := by
  change gridRot (mkGridDart v k h).symm = _
  dsimp only [gridRot]
  refine mkGridDart_congr rfl ?_
  change nextDir (stepVertex v k h) (gridDartDir (mkGridDart v k h).symm) =
    nextDir (stepVertex v k h) (k + 2)
  rw [gridDartDir_symm, gridDartDir_mkGridDart]

/-- Auxiliary face label assigned to `(v, k)` with `canStep v k = true`. -/
private def gridFaceOfAux {a b : ℕ} (v : Fin a × Fin b) (k : Fin 4) (h : canStep v k = true) :
    Option (Fin (a - 1) × Fin (b - 1)) :=
  match k, h with
  | 0, h =>
    if hj : v.2.val + 1 < b then
      some (⟨v.1.val, by have := of_decide_eq_true h; omega⟩, ⟨v.2.val, by omega⟩)
    else none
  | 3, h =>
    if hi : 0 < v.1.val then
      some (⟨v.1.val - 1, by omega⟩, ⟨v.2.val, by have := of_decide_eq_true h; omega⟩)
    else none
  | 2, h =>
    if hj : 0 < v.2.val then
      some (⟨v.1.val - 1, by have := of_decide_eq_true h; omega⟩, ⟨v.2.val - 1, by omega⟩)
    else none
  | 1, h =>
    if hi : v.1.val + 1 < a then
      some (⟨v.1.val, by omega⟩, ⟨v.2.val - 1, by have := of_decide_eq_true h; omega⟩)
    else none

private theorem gridFaceOfAux_congr {a b : ℕ} {v₁ v₂ : Fin a × Fin b} {k₁ k₂ : Fin 4}
    {h₁ : canStep v₁ k₁ = true} {h₂ : canStep v₂ k₂ = true}
    (hv : v₁ = v₂) (hk : k₁ = k₂) :
    gridFaceOfAux v₁ k₁ h₁ = gridFaceOfAux v₂ k₂ h₂ := by
  subst hv hk; rfl

/-- Face label assigned to each dart under `gridFacePerm`: `some (i, j)` for the 4 CCW darts around
unit square `[i, i+1] × [j, j+1]`, and `none` for the outer perimeter cycle. -/
private def gridFaceOf {a b : ℕ} (d : (gridGraph a b).Dart) :
    Option (Fin (a - 1) × Fin (b - 1)) :=
  gridFaceOfAux d.fst (gridDartDir d) (canStep_gridDartDir d)

private theorem gridFaceOf_mkGridDart {a b : ℕ} (v : Fin a × Fin b) (k : Fin 4)
    (h : canStep v k = true) : gridFaceOf (mkGridDart v k h) = gridFaceOfAux v k h :=
  gridFaceOfAux_congr rfl (gridDartDir_mkGridDart v k h)

private theorem gridFaceOf_step {a b : ℕ} (d : (gridGraph a b).Dart) :
    gridFaceOf (gridFacePerm d) = gridFaceOf d := by
  suffices ∀ (v : Fin a × Fin b) (k : Fin 4) (hk : canStep v k = true),
      gridFaceOf (gridFacePerm (mkGridDart v k hk)) = gridFaceOf (mkGridDart v k hk) by
    rw [← mkGridDart_gridDartDir d]
    exact this _ _ _
  intro v k hk
  rw [gridFacePerm_mk v k hk, gridFaceOf_mkGridDart, gridFaceOf_mkGridDart]
  match k, hk with
  | 0, hk =>
    have hlt : v.1.val + 1 < a := of_decide_eq_true hk
    by_cases hj : v.2.val + 1 < b
    · have hnext : nextDir (stepVertex v 0 hk) (0 + 2) = 3 := by
        simp [nextDir, canStep, stepVertex, hj]
      rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hj]) rfl hnext]
      simp [gridFaceOfAux, stepVertex, hj]
    · by_cases hi2 : v.1.val + 2 < a
      · have hnext : nextDir (stepVertex v 0 hk) (0 + 2) = 0 := by
          simp [nextDir, canStep, stepVertex, hj, hi2]
        rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hi2]) rfl hnext]
        simp [gridFaceOfAux, stepVertex, hj]
      · by_cases hj0 : 0 < v.2.val
        · have hnext : nextDir (stepVertex v 0 hk) (0 + 2) = 1 := by
            simp [nextDir, canStep, stepVertex, hj, hi2, hj0]
          rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hj0]) rfl hnext]
          have hnot : ¬ v.1.val + 1 + 1 < a := by omega
          simp [gridFaceOfAux, stepVertex, hj, hnot]
        · have hnext : nextDir (stepVertex v 0 hk) (0 + 2) = 2 := by
            simp [nextDir, canStep, stepVertex, hj, hi2, hj0]
          rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex]) rfl hnext]
          simp [gridFaceOfAux, stepVertex, hj, hj0]
  | 1, hk =>
    have hj0 : 0 < v.2.val := of_decide_eq_true hk
    by_cases hi : v.1.val + 1 < a
    · have hnext : nextDir (stepVertex v 1 hk) (1 + 2) = 0 := by
        simp [nextDir, canStep, stepVertex, hi]
      rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hi]) rfl hnext]
      have hjb : v.2.val - 1 + 1 < b := by omega
      simp [gridFaceOfAux, stepVertex, hi, hjb]
    · by_cases hj1 : 0 < v.2.val - 1
      · have hnext : nextDir (stepVertex v 1 hk) (1 + 2) = 1 := by
          simp [nextDir, canStep, stepVertex, hi, hj1]
        rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hj1]) rfl hnext]
        simp [gridFaceOfAux, stepVertex, hi]
      · by_cases hi0 : 0 < v.1.val
        · have hnext : nextDir (stepVertex v 1 hk) (1 + 2) = 2 := by
            simp [nextDir, canStep, stepVertex, hi, hj1, hi0]
          rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hi0]) rfl hnext]
          simp [gridFaceOfAux, stepVertex, hi, hj1]
        · have hnext : nextDir (stepVertex v 1 hk) (1 + 2) = 3 := by
            simp [nextDir, canStep, stepVertex, hi, hj1, hi0]
          have hcan3 : canStep (stepVertex v 1 hk) 3 = true := by
            have := canStep_gridDartDir (mkGridDart v 1 hk).symm
            rwa [gridDartDir_symm, gridDartDir_mkGridDart] at this
          rw [gridFaceOfAux_congr (h₂ := hcan3) rfl hnext]
          simp [gridFaceOfAux, stepVertex, hi, hi0]
  | 2, hk =>
    have hi0 : 0 < v.1.val := of_decide_eq_true hk
    by_cases hj0 : 0 < v.2.val
    · have hnext : nextDir (stepVertex v 2 hk) (2 + 2) = 1 := by
        simp [nextDir, canStep, stepVertex, hj0]
      rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hj0]) rfl hnext]
      have hia : v.1.val - 1 + 1 < a := by omega
      simp [gridFaceOfAux, stepVertex, hj0, hia]
    · by_cases hi1 : 0 < v.1.val - 1
      · have hnext : nextDir (stepVertex v 2 hk) (2 + 2) = 2 := by
          simp [nextDir, canStep, stepVertex, hj0, hi1]
        rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hi1]) rfl hnext]
        simp [gridFaceOfAux, stepVertex, hj0]
      · by_cases hjb : v.2.val + 1 < b
        · have hnext : nextDir (stepVertex v 2 hk) (2 + 2) = 3 := by
            simp [nextDir, canStep, stepVertex, hj0, hi1, hjb]
          rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hjb]) rfl hnext]
          simp [gridFaceOfAux, stepVertex, hj0, hi1]
        · have hnext : nextDir (stepVertex v 2 hk) (2 + 2) = 0 := by
            simp [nextDir, canStep, stepVertex, hj0, hi1, hjb]
          have hcan0 : canStep (stepVertex v 2 hk) 0 = true := by
            have := canStep_gridDartDir (mkGridDart v 2 hk).symm
            rwa [gridDartDir_symm, gridDartDir_mkGridDart] at this
          rw [gridFaceOfAux_congr (h₂ := hcan0) rfl hnext]
          simp [gridFaceOfAux, stepVertex, hj0, hjb]
  | 3, hk =>
    have hjb : v.2.val + 1 < b := of_decide_eq_true hk
    by_cases hi0 : 0 < v.1.val
    · have hnext : nextDir (stepVertex v 3 hk) (3 + 2) = 2 := by
        simp [nextDir, canStep, stepVertex, hi0]
      rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hi0]) rfl hnext]
      have hjpos : 0 < v.2.val + 1 := by omega
      simp [gridFaceOfAux, stepVertex, hi0, hjpos]
    · by_cases hj2 : v.2.val + 2 < b
      · have hnext : nextDir (stepVertex v 3 hk) (3 + 2) = 3 := by
          simp [nextDir, canStep, stepVertex, hi0, hj2]
        rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hj2]) rfl hnext]
        simp [gridFaceOfAux, stepVertex, hi0]
      · by_cases hia : v.1.val + 1 < a
        · have hnext : nextDir (stepVertex v 3 hk) (3 + 2) = 0 := by
            simp [nextDir, canStep, stepVertex, hi0, hj2, hia]
          rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex, hia]) rfl hnext]
          have hnot : ¬ v.2.val + 1 + 1 < b := by omega
          simp [gridFaceOfAux, stepVertex, hi0, hnot]
        · have hnext : nextDir (stepVertex v 3 hk) (3 + 2) = 1 := by
            simp [nextDir, canStep, stepVertex, hi0, hj2, hia]
          rw [gridFaceOfAux_congr (h₂ := by simp [canStep, stepVertex]) rfl hnext]
          simp [gridFaceOfAux, stepVertex, hi0, hia]

/-- Canonical representative dart of each face (`none` = outer face, `some (i, j)` = square). -/
private def gridFaceRep {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Option (Fin (a - 1) × Fin (b - 1)) → (gridGraph a b).Dart
  | none => mkGridDart (⟨0, by omega⟩, ⟨0, by omega⟩) 3 (by simp [canStep]; omega)
  | some (i, j) => mkGridDart (⟨i.val, by omega⟩, ⟨j.val, by omega⟩) 0 (by simp [canStep]; omega)

private theorem gridFaceOf_rep {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (f : Option (Fin (a - 1) × Fin (b - 1))) :
    gridFaceOf (gridFaceRep ha hb f) = f := by
  cases f with
  | none =>
    simp [gridFaceRep, gridFaceOf_mkGridDart, gridFaceOfAux]
  | some p =>
    rcases p with ⟨i, j⟩
    have hj : j.val + 1 < b := by omega
    simp [gridFaceRep, gridFaceOf_mkGridDart, gridFaceOfAux, hj]

/-- Every dart of `gridGraph a b` (`a, b ≥ 2`) lies in the same `gridFacePerm`-cycle as the
canonical representative of `gridFaceOf d`. -/
private theorem gridFacePerm_sameCycle_rep {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (d : (gridGraph a b).Dart) :
    gridFacePerm.SameCycle (gridFaceRep ha hb (gridFaceOf d)) d := by
  have hstep_sc : ∀ x : (gridGraph a b).Dart, gridFacePerm.SameCycle x (gridFacePerm x) :=
    fun x => ⟨1, by simp⟩
  -- Helper for outer-perimeter walks along the 4 boundary sides.
  let d0 : (gridGraph a b).Dart := gridFaceRep ha hb none
  have hleft : ∀ (j : ℕ) (hj : j + 1 < b),
      gridFacePerm.SameCycle d0
        (mkGridDart (⟨0, by omega⟩, ⟨j, by omega⟩) 3 (by simp [canStep]; omega)) := by
    intro j
    induction j with
    | zero => intro _; exact SameCycle.refl _ _
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      refine hprev.trans ?_
      have heq : gridFacePerm (a := a) (b := b)
          (mkGridDart (⟨0, by omega⟩, ⟨j, by omega⟩) 3 (by simp [canStep]; omega)) =
          mkGridDart (⟨0, by omega⟩, ⟨j + 1, by omega⟩) 3 (by simp [canStep]; omega) := by
        rw [gridFacePerm_mk]
        refine mkGridDart_congr rfl ?_
        simp [nextDir, canStep, stepVertex, hj]
      rw [← heq]; exact hstep_sc _
  have htop : ∀ (i : ℕ) (hi : i + 1 < a),
      gridFacePerm.SameCycle d0
        (mkGridDart (⟨i, by omega⟩, ⟨b - 1, by omega⟩) 0 (by simp [canStep]; omega)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hlast := hleft (b - 2) (by omega)
      refine hlast.trans ?_
      have heq : gridFacePerm (a := a) (b := b)
          (mkGridDart (⟨0, by omega⟩, ⟨b - 2, by omega⟩) 3 (by simp [canStep]; omega)) =
          mkGridDart (⟨0, by omega⟩, ⟨b - 1, by omega⟩) 0 (by simp [canStep]; omega) := by
        rw [gridFacePerm_mk]
        refine mkGridDart_congr (Prod.ext rfl (Fin.ext (by dsimp [stepVertex]; omega))) ?_
        simp only [nextDir, canStep, stepVertex, show (3 : Fin 4) + 2 = 1 from rfl,
          show (1 : Fin 4) + 1 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl,
          show (1 : Fin 4) + 3 = 0 from rfl]
        have h1 : ¬ (b - 2 + 1 + 1 < b) := by omega
        have h2 : (0 : ℕ) + 1 < a := by omega
        simp [h1, h2]
      rw [← heq]; exact hstep_sc _
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ?_
      have heq : gridFacePerm (a := a) (b := b)
          (mkGridDart (⟨i, by omega⟩, ⟨b - 1, by omega⟩) 0 (by simp [canStep]; omega)) =
          mkGridDart (⟨i + 1, by omega⟩, ⟨b - 1, by omega⟩) 0 (by simp [canStep]; omega) := by
        rw [gridFacePerm_mk]
        refine mkGridDart_congr rfl ?_
        have h1 : ¬ (b - 1 + 1 < b) := by omega
        have h2 : i + 1 + 1 < a := by omega
        simp [nextDir, canStep, stepVertex, h1, h2]
      rw [← heq]; exact hstep_sc _
  have hright : ∀ (t : ℕ) (ht : t + 1 < b),
      gridFacePerm.SameCycle d0
        (mkGridDart (⟨a - 1, by omega⟩, ⟨b - 1 - t, by omega⟩) 1 (by simp [canStep]; omega)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine (htop (a - 2) (by omega)).trans ?_
      have heq : gridFacePerm (a := a) (b := b)
          (mkGridDart (⟨a - 2, by omega⟩, ⟨b - 1, by omega⟩) 0 (by simp [canStep]; omega)) =
          mkGridDart (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩) 1 (by simp [canStep]; omega) := by
        rw [gridFacePerm_mk]
        refine mkGridDart_congr (Prod.ext (Fin.ext (by dsimp [stepVertex]; omega)) rfl) ?_
        have h1 : ¬ (b - 1 + 1 < b) := by omega
        have h2 : ¬ (a - 2 + 1 + 1 < a) := by omega
        have h3 : 0 < b - 1 := by omega
        simp [nextDir, canStep, stepVertex, h1, h2, h3]
      simp only [Nat.sub_zero]
      rw [← heq]; exact hstep_sc _
    | succ t ih =>
      intro ht
      refine (ih (by omega)).trans ?_
      have heq : gridFacePerm (a := a) (b := b)
          (mkGridDart (⟨a - 1, by omega⟩, ⟨b - 1 - t, by omega⟩) 1 (by simp [canStep]; omega)) =
          mkGridDart (⟨a - 1, by omega⟩, ⟨b - 1 - (t + 1), by omega⟩) 1
            (by simp [canStep]; omega) := by
        rw [gridFacePerm_mk]
        refine mkGridDart_congr (Prod.ext rfl (Fin.ext (by dsimp [stepVertex]; omega))) ?_
        have h1 : ¬ (a - 1 + 1 < a) := by omega
        have h2 : 0 < b - 1 - t - 1 := by omega
        simp [nextDir, canStep, stepVertex, h1, h2]
      rw [← heq]; exact hstep_sc _
  have hbot : ∀ (t : ℕ) (ht : t + 1 < a),
      gridFacePerm.SameCycle d0
        (mkGridDart (⟨a - 1 - t, by omega⟩, ⟨0, by omega⟩) 2 (by simp [canStep]; omega)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine (hright (b - 2) (by omega)).trans ?_
      have heq : gridFacePerm (a := a) (b := b)
          (mkGridDart (⟨a - 1, by omega⟩, ⟨b - 1 - (b - 2), by omega⟩) 1
            (by simp [canStep]; omega)) =
          mkGridDart (⟨a - 1, by omega⟩, ⟨0, by omega⟩) 2 (by simp [canStep]; omega) := by
        rw [gridFacePerm_mk]
        refine mkGridDart_congr (Prod.ext rfl (Fin.ext (by dsimp [stepVertex]; omega))) ?_
        have h1 : ¬ (a - 1 + 1 < a) := by omega
        have h2 : ¬ (0 < b - 1 - (b - 2) - 1) := by omega
        have h3 : 0 < a - 1 := by omega
        simp [nextDir, canStep, stepVertex, h1, h2, h3]
      simp only [Nat.sub_zero]
      rw [← heq]; exact hstep_sc _
    | succ t ih =>
      intro ht
      refine (ih (by omega)).trans ?_
      have heq : gridFacePerm (a := a) (b := b)
          (mkGridDart (⟨a - 1 - t, by omega⟩, ⟨0, by omega⟩) 2 (by simp [canStep]; omega)) =
          mkGridDart (⟨a - 1 - (t + 1), by omega⟩, ⟨0, by omega⟩) 2
            (by simp [canStep]; omega) := by
        rw [gridFacePerm_mk]
        refine mkGridDart_congr (Prod.ext (Fin.ext (by dsimp [stepVertex]; omega)) rfl) ?_
        have h2 : 0 < a - 1 - t - 1 := by omega
        simp [nextDir, canStep, stepVertex, h2]
      rw [← heq]; exact hstep_sc _
  -- Now handle arbitrary `d` by case-splitting on `gridDartDir d`.
  have hsq : ∀ (i j : ℕ) (hi : i + 1 < a) (hj : j + 1 < b),
      let r := gridFaceRep ha hb (some (⟨i, by omega⟩, ⟨j, by omega⟩))
      gridFacePerm.SameCycle r
        (mkGridDart (⟨i + 1, hi⟩, ⟨j, by omega⟩) 3 (by simp [canStep, hj])) ∧
      gridFacePerm.SameCycle r
        (mkGridDart (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) 2 (by simp [canStep])) ∧
      gridFacePerm.SameCycle r
        (mkGridDart (⟨i, by omega⟩, ⟨j + 1, hj⟩) 1 (by simp [canStep])) := by
    intro i j hi hj r
    have h1 : gridFacePerm r =
        mkGridDart (⟨i + 1, hi⟩, ⟨j, by omega⟩) 3 (by simp [canStep, hj]) := by
      dsimp only [r, gridFaceRep]; rw [gridFacePerm_mk]
      refine mkGridDart_congr rfl ?_
      simp [nextDir, canStep, stepVertex, hj]
    have hs1 : gridFacePerm.SameCycle r
        (mkGridDart (⟨i + 1, hi⟩, ⟨j, by omega⟩) 3 (by simp [canStep, hj])) := by
      rw [← h1]; exact hstep_sc _
    have h2 : gridFacePerm (a := a) (b := b)
        (mkGridDart (⟨i + 1, hi⟩, ⟨j, by omega⟩) 3 (by simp [canStep, hj])) =
        mkGridDart (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) 2 (by simp [canStep]) := by
      rw [gridFacePerm_mk]
      refine mkGridDart_congr rfl ?_
      simp [nextDir, canStep, stepVertex]
    have hs2 : gridFacePerm.SameCycle r
        (mkGridDart (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) 2 (by simp [canStep])) :=
      hs1.trans (h2 ▸ hstep_sc _)
    have h3 : gridFacePerm (a := a) (b := b)
        (mkGridDart (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) 2 (by simp [canStep])) =
        mkGridDart (⟨i, by omega⟩, ⟨j + 1, hj⟩) 1 (by simp [canStep]) := by
      rw [gridFacePerm_mk]
      refine mkGridDart_congr (Prod.ext (Fin.ext (by dsimp [stepVertex])) rfl) ?_
      simp [nextDir, canStep, stepVertex]
    exact ⟨hs1, hs2, hs2.trans (h3 ▸ hstep_sc _)⟩
  suffices ∀ (v : Fin a × Fin b) (k : Fin 4) (hk : canStep v k = true),
      gridFacePerm.SameCycle (gridFaceRep ha hb (gridFaceOf (mkGridDart v k hk)))
        (mkGridDart v k hk) by
    rw [← mkGridDart_gridDartDir d]
    exact this _ _ _
  intro v k hk
  have hv1 : v.1.val < a := v.1.isLt
  have hv2 : v.2.val < b := v.2.isLt
  rw [gridFaceOf_mkGridDart]
  match k, hk with
  | 0, hk =>
    have hi : v.1.val + 1 < a := of_decide_eq_true hk
    by_cases hj : v.2.val + 1 < b
    · simp only [gridFaceOfAux, hj, ↓reduceDIte, gridFaceRep]
      exact SameCycle.refl _ _
    · simp only [gridFaceOfAux, hj, ↓reduceDIte]
      have hjb : v.2.val = b - 1 := by omega
      have h := htop v.1.val hi
      convert h using 1
      exact mkGridDart_congr (Prod.ext rfl (Fin.ext hjb)) rfl
  | 1, hk =>
    have hj0 : 0 < v.2.val := of_decide_eq_true hk
    by_cases hi : v.1.val + 1 < a
    · simp only [gridFaceOfAux, hi, ↓reduceDIte]
      have h := (hsq v.1.val (v.2.val - 1) hi (by omega)).2.2
      convert h using 1
      exact mkGridDart_congr (Prod.ext rfl (Fin.ext (by dsimp only; omega))) rfl
    · simp only [gridFaceOfAux, hi, ↓reduceDIte]
      have hia : v.1.val = a - 1 := by omega
      have h := hright (b - 1 - v.2.val) (by omega)
      convert h using 1
      exact mkGridDart_congr (Prod.ext (Fin.ext hia) (Fin.ext (by dsimp only; omega))) rfl
  | 2, hk =>
    have hi0 : 0 < v.1.val := of_decide_eq_true hk
    by_cases hj0 : 0 < v.2.val
    · simp only [gridFaceOfAux, hj0, ↓reduceDIte]
      have h := (hsq (v.1.val - 1) (v.2.val - 1) (by omega) (by omega)).2.1
      convert h using 1
      exact mkGridDart_congr
        (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))) rfl
    · simp only [gridFaceOfAux, hj0, ↓reduceDIte]
      have hjz : v.2.val = 0 := by omega
      have h := hbot (a - 1 - v.1.val) (by omega)
      convert h using 1
      exact mkGridDart_congr (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext hjz)) rfl
  | 3, hk =>
    have hj : v.2.val + 1 < b := of_decide_eq_true hk
    by_cases hi0 : 0 < v.1.val
    · simp only [gridFaceOfAux, hi0, ↓reduceDIte]
      have h := (hsq (v.1.val - 1) v.2.val (by omega) hj).1
      convert h using 1
      exact mkGridDart_congr (Prod.ext (Fin.ext (by dsimp only; omega)) rfl) rfl
    · simp only [gridFaceOfAux, hi0, ↓reduceDIte]
      have hiz : v.1.val = 0 := by omega
      have h := hleft v.2.val hj
      convert h using 1
      exact mkGridDart_congr (Prod.ext (Fin.ext hiz) rfl) rfl

/-- Every finite rectangular grid graph `gridGraph a b` with `2 ≤ a` and `2 ≤ b` is
Wagner-planar. -/
private theorem gridGraph_isWagnerPlanar_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (gridGraph a b).IsWagnerPlanar := by
  have hconn : (gridGraph a b).Connected := gridGraph_connected (by omega) (by omega)
  have hneDart : Nonempty (gridGraph a b).Dart :=
    ⟨mkGridDart (⟨0, by omega⟩, ⟨0, by omega⟩) 0 (by simp [canStep]; omega)⟩
  have hdart_card : Nat.card (gridGraph a b).Dart = 2 * ((a - 1) * b + a * (b - 1)) := by
    rw [Nat.card_congr gridDartEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsplit : (Finset.univ.filter fun p : (Fin a × Fin b) × Fin 4 =>
          canStep p.1 p.2 = true).card =
        ∑ k : Fin 4, (Finset.univ.filter fun v : Fin a × Fin b =>
          canStep v k = true).card := by
      have h1 := Finset.card_sigma (s := (Finset.univ : Finset (Fin 4)))
        (t := fun k => Finset.univ.filter fun v : Fin a × Fin b => canStep v k = true)
      rw [← h1]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp; simp_all
      · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp_all
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩; simp_all
    rw [hsplit, Fin.sum_univ_four]
    have hc0 : (Finset.univ.filter fun v : Fin a × Fin b => canStep v 0 = true).card =
        (a - 1) * b := by
      have : (Finset.univ.filter fun v : Fin a × Fin b => canStep v 0 = true) =
          (Finset.univ.filter fun i : Fin a => i.val + 1 < a) ×ˢ Finset.univ := by
        ext ⟨i, j⟩; simp [canStep]
      rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hfa : (Finset.univ.filter fun i : Fin a => i.val + 1 < a).card = a - 1 := by
        have : Finset.univ.filter (fun i : Fin a => i.val + 1 < a) =
            Finset.univ.erase ⟨a - 1, by omega⟩ := by
          ext i; simp [Fin.ext_iff]; omega
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
      rw [hfa]
    have hc1 : (Finset.univ.filter fun v : Fin a × Fin b => canStep v 1 = true).card =
        a * (b - 1) := by
      have : (Finset.univ.filter fun v : Fin a × Fin b => canStep v 1 = true) =
          Finset.univ ×ˢ (Finset.univ.filter fun j : Fin b => 0 < j.val) := by
        ext ⟨i, j⟩; simp [canStep]
      rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hfb : (Finset.univ.filter fun j : Fin b => 0 < j.val).card = b - 1 := by
        have : Finset.univ.filter (fun j : Fin b => 0 < j.val) =
            Finset.univ.erase ⟨0, by omega⟩ := by
          ext j; simp [Fin.ext_iff]; omega
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
      rw [hfb]
    have hc2 : (Finset.univ.filter fun v : Fin a × Fin b => canStep v 2 = true).card =
        (a - 1) * b := by
      have : (Finset.univ.filter fun v : Fin a × Fin b => canStep v 2 = true) =
          (Finset.univ.filter fun i : Fin a => 0 < i.val) ×ˢ Finset.univ := by
        ext ⟨i, j⟩; simp [canStep]
      rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hfa : (Finset.univ.filter fun i : Fin a => 0 < i.val).card = a - 1 := by
        have : Finset.univ.filter (fun i : Fin a => 0 < i.val) =
            Finset.univ.erase ⟨0, by omega⟩ := by
          ext i; simp [Fin.ext_iff]; omega
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
      rw [hfa]
    have hc3 : (Finset.univ.filter fun v : Fin a × Fin b => canStep v 3 = true).card =
        a * (b - 1) := by
      have : (Finset.univ.filter fun v : Fin a × Fin b => canStep v 3 = true) =
          Finset.univ ×ˢ (Finset.univ.filter fun j : Fin b => j.val + 1 < b) := by
        ext ⟨i, j⟩; simp [canStep]
      rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hfb : (Finset.univ.filter fun j : Fin b => j.val + 1 < b).card = b - 1 := by
        have : Finset.univ.filter (fun j : Fin b => j.val + 1 < b) =
            Finset.univ.erase ⟨b - 1, by omega⟩ := by
          ext j; simp [Fin.ext_iff]; omega
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
      rw [hfb]
    rw [hc0, hc1, hc2, hc3]; ring
  have hV_orbits : TauCeti.orbitCount (gridRot (a := a) (b := b)) = a * b := by
    have hfst_zpow : ∀ (k : ℤ) (d : (gridGraph a b).Dart), ((gridRot ^ k) d).fst = d.fst := by
      intro k
      refine Int.induction_on k (fun _ => rfl) ?_ ?_
      · intro n ih d; rw [zpow_add_one, Perm.mul_apply, ih, gridRot_fst]
      · intro n ih d
        rw [zpow_sub_one, Perm.mul_apply, ih]
        simpa using (gridRot_fst (gridRot⁻¹ d)).symm
    let φ : Quotient (SameCycle.setoid (gridRot (a := a) (b := b))) → Fin a × Fin b :=
      Quotient.lift (fun d => d.fst) fun d₁ d₂ ⟨k, hk⟩ => by rw [← hk, hfst_zpow]
    have hinj : Function.Injective φ := fun q₁ q₂ h => by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (gridRot_sameCycle d₁ d₂ h)
    have hsurj : Function.Surjective φ := fun v => by
      have hex : ∃ k : Fin 4, canStep v k = true := by
        by_cases h0 : v.1.val + 1 < a
        · exact ⟨0, by simp [canStep, h0]⟩
        · exact ⟨2, by simp [canStep]; omega⟩
      obtain ⟨k, hk⟩ := hex
      exact ⟨⟦mkGridDart v k hk⟧, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hE_orbits : TauCeti.orbitCount (dartRev (gridGraph a b)) =
      (a - 1) * b + a * (b - 1) := by
    have h2 := (dartRev_isPerfectMatching (gridGraph a b)).two_mul_orbitCount
    rw [hdart_card] at h2; omega
  have hF_orbits : TauCeti.orbitCount (dartRev (gridGraph a b) * gridRot) =
      (a - 1) * (b - 1) + 1 := by
    have hconj : dartRev (gridGraph a b) * gridRot =
        (dartRev (gridGraph a b)).permCongr gridFacePerm := by
      apply Equiv.ext; intro d
      simp [gridFacePerm, dartRev_apply]
    rw [hconj, Equiv.orbitCount_permCongr]
    have hinv_zpow : ∀ (k : ℤ) (d : (gridGraph a b).Dart),
        gridFaceOf ((gridFacePerm ^ k) d) = gridFaceOf d := by
      intro k
      refine Int.induction_on k (fun _ => rfl) ?_ ?_
      · intro n ih d; rw [zpow_add_one, Perm.mul_apply, ih, gridFaceOf_step]
      · intro n ih d
        rw [zpow_sub_one, Perm.mul_apply, ih]
        simpa using (gridFaceOf_step (gridFacePerm⁻¹ d)).symm
    let ψ : Quotient (SameCycle.setoid (gridFacePerm (a := a) (b := b))) →
        Option (Fin (a - 1) × Fin (b - 1)) :=
      Quotient.lift gridFaceOf fun d₁ d₂ ⟨k, hk⟩ => by rw [← hk, hinv_zpow]
    have hinj : Function.Injective ψ := fun q₁ q₂ h => by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      have h1 := gridFacePerm_sameCycle_rep ha hb d₁
      have h2 := gridFacePerm_sameCycle_rep ha hb d₂
      change gridFaceOf d₁ = gridFaceOf d₂ at h
      rw [h] at h1
      exact Quotient.sound (h1.symm.trans h2)
    have hsurj : Function.Surjective ψ := fun f =>
      ⟨⟦gridFaceRep ha hb f⟧, gridFaceOf_rep ha hb f⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  let P : PlanarRotation (gridGraph a b) :=
    { rot := gridRot
      fst_rot := gridRot_fst
      sameCycle_of_fst_eq := gridRot_sameCycle
      euler_eq_two := by
        rw [hV_orbits, hE_orbits, hF_orbits, hdart_card]
        zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
        ring }
  exact P.isWagnerPlanar hconn hneDart

/-- Every finite rectangular grid graph `gridGraph a b` is Wagner-planar. -/
theorem gridGraph_isWagnerPlanar (a b : ℕ) : (gridGraph a b).IsWagnerPlanar := by
  have hbig : (gridGraph (max a 2) (max b 2)).IsWagnerPlanar :=
    gridGraph_isWagnerPlanar_of_two_le (le_max_right a 2) (le_max_right b 2)
  let emb : Fin a × Fin b → Fin (max a 2) × Fin (max b 2) :=
    fun p => (⟨p.1.val, lt_of_lt_of_le p.1.isLt (le_max_left a 2)⟩,
              ⟨p.2.val, lt_of_lt_of_le p.2.isLt (le_max_left b 2)⟩)
  have hinj : Function.Injective emb := fun p₁ p₂ h => by
    simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hminor : IsMinor (gridGraph a b) (gridGraph (max a 2) (max b 2)) :=
    IsMinor.of_injective_of_adj hinj fun u v hadj => by
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by dsimp [emb]; exact Fin.ext (by rw [h1]), h2⟩
      · exact Or.inr ⟨by dsimp [emb]; exact Fin.ext (by rw [h1]), h2⟩
  exact ⟨fun h5 => hbig.1 (h5.trans hminor), fun h33 => hbig.2 (h33.trans hminor)⟩

end Papers.arxiv_2605_14499
