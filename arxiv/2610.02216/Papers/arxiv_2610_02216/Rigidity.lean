module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enkai Zhang, "Exact diameter compression
   for four-point sumset cardinalities", arXiv:2610.02216, https://arxiv.org/abs/2610.02216.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02216.SmallDefects
public import Papers.arxiv_2610_02216.Construction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Diameter Rigidity at Defect Seventeen

Formalizes Section 4 (`rigidity.tex`) and Theorem `\label{thm:rigidity}` (`main.tex`): at defect
seventeen (`h ≥ 9`), every four-element integer set has three unsigned active relation directions
of degrees `h - 2, h - 1, h - 1`, eighteen collision edges, and a unique triple representation
fiber whose two edges form a `ℤ`-basis of the relation lattice; classifying the twenty exponent
assignments into the nine normal forms A--I restricts the normalized diameter to
`{d_h, d_h + 1, d_h + 2}` where `d_h = (h - 3) * (h - 1)`, establishing `minDefectDiam h 17 = d_h`
and `d_h ≤ universalDiameter h 4` under standard Lean axioms.

## Main declarations

* `lemma_seventeen`: exact direction degree counts `(1, 2, 0)`, eighteen collision edges, and a
  unique triple fiber at defect seventeen.
* `exists_labeled_tripleFiber_of_defect_seventeen`: canonical labeling `(P, Q, R)` of the unique
  triple fiber with edge degrees `h - 2, h - 1, h - 1` and exact six-element active relation list.
* `lemma_basis`: the triple-fiber edge vectors `Q - P` and `R - P` form a `ℤ`-basis of
  `relLattice (fourVec a b D)`.
* `theorem_rigidity_normalized`: normalized three-value diameter restriction
  `D ∈ {rigidityDiam h, rigidityDiam h + 1, rigidityDiam h + 2}` via base matrices `B_I, B_II` and
  Table 1 normal forms A--I.
* `theorem_rigidity`: full defect-seventeen rigidity theorem: three-value
  restriction on `normDiam A`, exact minimum `minDefectDiam h 17 = rigidityDiam h`, and attainment
  by `uniformFamily h`.
* `rigidityDiam_le_universalDiameter`: lower bound `rigidityDiam h ≤ universalDiameter h 4` for
  all `h ≥ 9`.

## Source correspondence

* `rigidity.tex`: `\label{sec:rigidity}`, Table 1, `\label{eq:normaldiam}`.
* `main.tex`: `\label{thm:rigidity}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

/-! ### Direction Counts and Triple-Fiber Labeling at Defect Seventeen -/

section DefectSeventeenStructure

private lemma unsignedDir_eq_iff' {u w : Fin 4 → ℤ} :
    unsignedDir u = unsignedDir w ↔ u = w ∨ u = -w := by
  rw [unsignedDir_def, unsignedDir_def]
  exact ⟨fun heq ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (heq ▸ Finset.mem_insert_self u {-u} : u ∈ ({w, -w} : Finset (Fin 4 → ℤ))),
    fun h ↦ h.elim (fun h1 ↦ h1 ▸ rfl) (fun h2 ↦ by rw [h2, neg_neg, Finset.pair_comm])⟩

private lemma unsignedDir_neg' (z : Fin 4 → ℤ) : unsignedDir (-z) = unsignedDir z := by
  rw [unsignedDir_def, unsignedDir_def, neg_neg, Finset.pair_comm]

/-- Direction-degree and fiber structure at defect seventeen: for
`0 < a < b`, `Nat.gcd (Nat.gcd a b) D = 1`, `9 ≤ h`, and `defect h (fourSet a b D) = 17`
(generalizing the paper's `b < D` assumption), there are exactly three unsigned active directions
of degrees `h - 2, h - 1, h - 1`, eighteen collision edges, and one triple fiber. -/
theorem lemma_seventeen {a b D h : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 9 ≤ h)
    (hdef : defect h (fourSet a b D) = 17) :
    let v := fourVec a b D
    let dirs := unsignedActiveDirs h v
    dirs.card = 3 ∧
    (dirs.filter (fun d ↦ dirDeg d = h - 2)).card = 1 ∧
    (dirs.filter (fun d ↦ dirDeg d = h - 1)).card = 2 ∧
    (dirs.filter (fun d ↦ dirDeg d = h)).card = 0 ∧
    (collisionEdges h v).card = 18 ∧
    (tripleFibers h v).card = 1 := by
  dsimp only
  obtain ⟨_, hcard, ⟨hε, hsum⟩, _, hcount, hTcases, _, _⟩ :=
    prop_small_defect_counting ha hab hgcd (by omega : 7 ≤ h) (by omega)
  obtain ⟨hmin_deg, _, hdirs_le4⟩ :=
    lemma_short ha hab hgcd (by omega : 7 ≤ h) (by omega)
  have hfib := fibers_with_few_active_directions
    (fun z hzL hz0 ↦ by have := hmin_deg z hzL hz0; omega) hdirs_le4
  have h1 := hfib.2.2.1
  rcases hTcases with hT | hT | hT <;> omega

private lemma diff_mem_activeRelFinset_of_triple {h : ℕ} {v : Fin 4 → ℤ}
    {T : Finset (Fin 4 → ℕ)} (hT : T ∈ tripleFibers h v)
    {x y : Fin 4 → ℕ} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    (fun i ↦ (y i : ℤ) - (x i : ℤ)) ∈ activeRelFinset h v := by
  obtain ⟨hTsub, _, hTconst⟩ := mem_tripleFibers.mp hT
  refine mem_activeRelFinset.mpr ⟨mem_relLattice_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, mem_repSimplex.mp (hTsub hx),
      mem_repSimplex.mp (hTsub hy), sub_self]
  · have hc := hTconst y hy x hx; rw [repEval_def, repEval_def] at hc
    simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc
  · intro h0; exact hne (funext fun i ↦ by
      have hi : (y i : ℤ) - (x i : ℤ) = 0 := congrFun h0 i; omega)
  · exact (relDeg_def _).trans_le ((Finset.sum_le_sum fun i _ ↦ by
      rw [posPart_def]; omega).trans_eq (mem_repSimplex.mp (hTsub hy)))

private lemma activeRelFinset_eq_six_of_triple_dirs {h : ℕ} {v u w : Fin 4 → ℤ}
    (hcard_dirs : (unsignedActiveDirs h v).card = 3)
    (hu : u ∈ activeRelFinset h v) (hw : w ∈ activeRelFinset h v)
    (hwu : w - u ∈ activeRelFinset h v)
    (hd1 : unsignedDir u ≠ unsignedDir w) (hd2 : unsignedDir u ≠ unsignedDir (w - u))
    (hd3 : unsignedDir w ≠ unsignedDir (w - u)) :
    activeRelFinset h v = {u, -u, w, -w, w - u, -(w - u)} := by
  have hneg : ∀ {z : Fin 4 → ℤ}, z ∈ activeRelFinset h v → -z ∈ activeRelFinset h v :=
    fun {z} hz ↦ by
      obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
      exact mem_activeRelFinset.mpr ⟨(relLattice v).neg_mem hzL, neg_ne_zero.mpr hz0,
        by rwa [relDeg_neg (mem_relLattice_iff.mp hzL).1]⟩
  let S : Finset (Fin 4 → ℤ) := {u, -u, w, -w, w - u, -(w - u)}
  have hsub : S ⊆ activeRelFinset h v := fun z hz ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hu
    · exact hneg hu
    · exact hw
    · exact hneg hw
    · exact hwu
    · exact hneg hwu
  have hne_neg : ∀ {z : Fin 4 → ℤ}, z ∈ activeRelFinset h v → z ≠ -z := fun {z} hz heq ↦
    (mem_activeRelFinset.mp hz).2.1 (funext fun i ↦ by
      have hi : z i = -z i := congrFun heq i; simp only [Pi.zero_apply]; omega)
  have hne_of_dir : ∀ {x y : Fin 4 → ℤ}, unsignedDir x ≠ unsignedDir y →
      x ≠ y ∧ x ≠ -y ∧ -x ≠ y ∧ -x ≠ -y := fun {x y} hne ↦
    ⟨fun h ↦ hne (unsignedDir_eq_iff'.mpr (Or.inl h)),
      fun h ↦ hne (unsignedDir_eq_iff'.mpr (Or.inr h)),
      fun h ↦ hne (unsignedDir_eq_iff'.mpr (Or.inr (neg_eq_iff_eq_neg.mp h))),
      fun h ↦ hne (unsignedDir_eq_iff'.mpr (Or.inl (neg_inj.mp h)))⟩
  have h1 := hne_of_dir hd1; have h2 := hne_of_dir hd2; have h3 := hne_of_dir hd3
  have hScard : S.card = 6 := by
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_neg hu, h1.1, h1.2.1, h2.1, h2.2.1⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_neg hw, h3.1, h3.2.1⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h3.2.2.1, h3.2.2.2⟩),
      Finset.card_pair (hne_neg hwu)]
  have hact_card : (activeRelFinset h v).card = 6 := by
    rw [card_activeRelFinset_eq_two_mul, hcard_dirs]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Canonical labeling of the unique triple fiber at defect seventeen: there exist `P, Q, R` in
`repSimplex h` forming the unique triple fiber such that `u = Q - P` has degree `h - 2`,
`w = R - P` and `w - u = R - Q` have degree `h - 1`, and the active relation set is
`{u, -u, w, -w, w - u, -(w - u)}`. -/
theorem exists_labeled_tripleFiber_of_defect_seventeen {a b D h : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 9 ≤ h)
    (hdef : defect h (fourSet a b D) = 17) :
    ∃ P Q R : Fin 4 → ℕ,
      ({P, Q, R} : Finset (Fin 4 → ℕ)) ∈ tripleFibers h (fourVec a b D) ∧
      relDeg (fun i ↦ (Q i : ℤ) - (P i : ℤ)) = h - 2 ∧
      relDeg (fun i ↦ (R i : ℤ) - (P i : ℤ)) = h - 1 ∧
      relDeg (fun i ↦ (R i : ℤ) - (Q i : ℤ)) = h - 1 ∧
      activeRelFinset h (fourVec a b D) =
        let u : Fin 4 → ℤ := fun i ↦ (Q i : ℤ) - (P i : ℤ)
        let w : Fin 4 → ℤ := fun i ↦ (R i : ℤ) - (P i : ℤ)
        {u, -u, w, -w, w - u, -(w - u)} := by
  set v := fourVec a b D
  obtain ⟨hcard3, hdeg2_card, _, hdeg0_card, _, hT1⟩ :=
    lemma_seventeen ha hab hgcd hh hdef
  change (unsignedActiveDirs h v).card = 3 at hcard3
  change ((unsignedActiveDirs h v).filter (fun d ↦ dirDeg d = h - 2)).card = 1 at hdeg2_card
  change ((unsignedActiveDirs h v).filter (fun d ↦ dirDeg d = h)).card = 0 at hdeg0_card
  change (tripleFibers h v).card = 1 at hT1
  obtain ⟨hmin_deg, _, _⟩ := lemma_short ha hab hgcd (by omega : 7 ≤ h) (by omega)
  obtain ⟨hdeg_cases, _, _, _, _, _, _, _⟩ :=
    prop_small_defect_counting ha hab hgcd (by omega : 7 ≤ h) (by omega)
  obtain ⟨T, hT_eq⟩ := Finset.card_eq_one.mp hT1
  have hT : T ∈ tripleFibers h v := by rw [hT_eq]; simp
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ :=
    Finset.card_eq_three.mp (mem_tripleFibers.mp hT).2.1
  let e₁₂ : Fin 4 → ℤ := fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)
  let e₁₃ : Fin 4 → ℤ := fun i ↦ (t₃ i : ℤ) - (t₁ i : ℤ)
  let e₂₃ : Fin 4 → ℤ := fun i ↦ (t₃ i : ℤ) - (t₂ i : ℤ)
  have he12 := diff_mem_activeRelFinset_of_triple hT (by simp) (by simp) h12
  have he13 := diff_mem_activeRelFinset_of_triple hT (by simp) (by simp) h13
  have he23 := diff_mem_activeRelFinset_of_triple hT (by simp) (by simp) h23
  have hdir_ne : ∀ {x y z' : Fin 4 → ℕ}, x ∈ ({t₁, t₂, t₃} : Finset _) →
      y ∈ ({t₁, t₂, t₃} : Finset _) → z' ∈ ({t₁, t₂, t₃} : Finset _) →
      x ≠ y → x ≠ z' → y ≠ z' →
      unsignedDir (fun i ↦ (y i : ℤ) - (x i : ℤ)) ≠
        unsignedDir (fun i ↦ (z' i : ℤ) - (x i : ℤ)) := by
    intro x y z' hx hy hz' hxy hxz hyz heq
    rcases unsignedDir_eq_iff'.mp heq with h1 | h2
    · exact hyz (funext fun i ↦ by have := congrFun h1 i; omega)
    · let u : Fin 4 → ℤ := fun i ↦ (y i : ℤ) - (x i : ℤ)
      obtain ⟨huL, hu0, _⟩ := mem_activeRelFinset.mp
        (diff_mem_activeRelFinset_of_triple hT hx hy hxy)
      have h2u : (fun i ↦ (y i : ℤ) - (z' i : ℤ)) = (2 : ℤ) • u := funext fun i ↦ by
        have hi := congrFun h2 i
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, u] at hi ⊢; omega
      have h2deg := (mem_activeRelFinset.mp
        (h2u ▸ diff_mem_activeRelFinset_of_triple hT hz' hy hyz.symm)).2.2
      rw [relDeg_smul (2 : ℤ) (mem_relLattice_iff.mp huL).1] at h2deg
      have := hmin_deg u huL hu0; change 2 * relDeg u ≤ h at h2deg; omega
  have hd12 : unsignedDir e₁₂ ≠ unsignedDir e₁₃ :=
    hdir_ne (by simp) (by simp) (by simp) h12 h13 h23
  have hd13 : unsignedDir e₁₂ ≠ unsignedDir e₂₃ := by
    have hcomm : unsignedDir e₁₂ = unsignedDir (fun i ↦ (t₁ i : ℤ) - (t₂ i : ℤ)) := by
      rw [show e₁₂ = -(fun i ↦ (t₁ i : ℤ) - (t₂ i : ℤ)) by ext i; simp [e₁₂], unsignedDir_neg']
    rw [hcomm]; exact hdir_ne (by simp) (by simp) (by simp) h12.symm h23 h13
  have hd23 : unsignedDir e₁₃ ≠ unsignedDir e₂₃ := by
    have h1 : unsignedDir e₁₃ = unsignedDir (fun i ↦ (t₁ i : ℤ) - (t₃ i : ℤ)) := by
      rw [show e₁₃ = -(fun i ↦ (t₁ i : ℤ) - (t₃ i : ℤ)) by ext i; simp [e₁₃], unsignedDir_neg']
    have h2 : unsignedDir e₂₃ = unsignedDir (fun i ↦ (t₂ i : ℤ) - (t₃ i : ℤ)) := by
      rw [show e₂₃ = -(fun i ↦ (t₂ i : ℤ) - (t₃ i : ℤ)) by ext i; simp [e₂₃], unsignedDir_neg']
    rw [h1, h2]; exact hdir_ne (by simp) (by simp) (by simp) h13.symm h23.symm h12
  let Dtri : Finset (Finset (Fin 4 → ℤ)) := {unsignedDir e₁₂, unsignedDir e₁₃, unsignedDir e₂₃}
  have hDtri_sub : Dtri ⊆ unsignedActiveDirs h v := fun d hd ↦ by
    simp only [Dtri, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> exact mem_unsignedActiveDirs.mpr ⟨_, by assumption, rfl⟩
  have hDtri_card : Dtri.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd12, hd13]),
      Finset.card_insert_of_notMem (by simp [hd23]), Finset.card_singleton]
  have hDtri_eq : Dtri = unsignedActiveDirs h v :=
    Finset.eq_of_subset_of_card_le hDtri_sub (by omega)
  have hdeg_le1 : ∀ d ∈ unsignedActiveDirs h v, dirDeg d = h - 2 ∨ dirDeg d = h - 1 := by
    intro d hd
    rcases hdeg_cases d hd with h2 | h1 | h0
    · exact Or.inl h2
    · exact Or.inr h1
    · exfalso
      have hmem : d ∈ (unsignedActiveDirs h v).filter (fun d ↦ dirDeg d = h) :=
        Finset.mem_filter.mpr ⟨hd, h0⟩
      have hpos : 0 < ((unsignedActiveDirs h v).filter (fun d ↦ dirDeg d = h)).card :=
        Finset.card_pos.mpr ⟨d, hmem⟩
      omega
  obtain ⟨d₀, hd₀_mem⟩ := Finset.card_pos.mp (by omega :
    0 < ((unsignedActiveDirs h v).filter (fun d ↦ dirDeg d = h - 2)).card)
  have hd₀_uniq : ∀ d ∈ unsignedActiveDirs h v, dirDeg d = h - 2 → d = d₀ := fun d hd hdd ↦ by
    obtain ⟨d', hd'⟩ := Finset.card_eq_one.mp hdeg2_card
    have h1 := Finset.mem_singleton.mp (hd' ▸ hd₀_mem)
    have h2 := Finset.mem_singleton.mp (hd' ▸ Finset.mem_filter.mpr ⟨hd, hdd⟩)
    exact h2.trans h1.symm
  have hd₀_in : d₀ ∈ Dtri := hDtri_eq.symm ▸ (Finset.mem_filter.mp hd₀_mem).1
  have hdeg_of_ne : ∀ {z : Fin 4 → ℤ}, z ∈ activeRelFinset h v →
      unsignedDir z ≠ d₀ → relDeg z = h - 1 := fun {z} hz hne ↦ by
    have hdu : unsignedDir z ∈ unsignedActiveDirs h v := mem_unsignedActiveDirs.mpr ⟨z, hz, rfl⟩
    rw [← dirDeg_unsignedDir (mem_activeRelFinset.mp hz).1]
    exact (hdeg_le1 _ hdu).resolve_left fun h2 ↦ hne (hd₀_uniq _ hdu h2)
  have hdeg_of_eq : ∀ {z : Fin 4 → ℤ}, z ∈ activeRelFinset h v →
      unsignedDir z = d₀ → relDeg z = h - 2 := fun {z} hz heq ↦ by
    rw [← dirDeg_unsignedDir (mem_activeRelFinset.mp hz).1, heq]
    exact (Finset.mem_filter.mp hd₀_mem).2
  have hfinish : ∀ P Q R : Fin 4 → ℕ,
      ({P, Q, R} : Finset (Fin 4 → ℕ)) = {t₁, t₂, t₃} →
      (fun i ↦ (Q i : ℤ) - (P i : ℤ)) ∈ activeRelFinset h v →
      (fun i ↦ (R i : ℤ) - (P i : ℤ)) ∈ activeRelFinset h v →
      (fun i ↦ (R i : ℤ) - (Q i : ℤ)) ∈ activeRelFinset h v →
      unsignedDir (fun i ↦ (Q i : ℤ) - (P i : ℤ)) = d₀ →
      unsignedDir (fun i ↦ (R i : ℤ) - (P i : ℤ)) ≠ d₀ →
      unsignedDir (fun i ↦ (R i : ℤ) - (Q i : ℤ)) ≠ d₀ →
      unsignedDir (fun i ↦ (R i : ℤ) - (P i : ℤ)) ≠
        unsignedDir (fun i ↦ (R i : ℤ) - (Q i : ℤ)) →
      ∃ P Q R : Fin 4 → ℕ,
        ({P, Q, R} : Finset (Fin 4 → ℕ)) ∈ tripleFibers h v ∧
        relDeg (fun i ↦ (Q i : ℤ) - (P i : ℤ)) = h - 2 ∧
        relDeg (fun i ↦ (R i : ℤ) - (P i : ℤ)) = h - 1 ∧
        relDeg (fun i ↦ (R i : ℤ) - (Q i : ℤ)) = h - 1 ∧
        activeRelFinset h v =
          let u : Fin 4 → ℤ := fun i ↦ (Q i : ℤ) - (P i : ℤ)
          let w : Fin 4 → ℤ := fun i ↦ (R i : ℤ) - (P i : ℤ)
          {u, -u, w, -w, w - u, -(w - u)} := by
    intro P Q R hset hu hw hwu hdu hdw hdwu hne
    have hwu_eq : (fun i ↦ (R i : ℤ) - (P i : ℤ)) - (fun i ↦ (Q i : ℤ) - (P i : ℤ)) =
        fun i ↦ (R i : ℤ) - (Q i : ℤ) := by ext i; simp
    refine ⟨P, Q, R, hset ▸ hT, hdeg_of_eq hu hdu, hdeg_of_ne hw hdw, hdeg_of_ne hwu hdwu, ?_⟩
    exact activeRelFinset_eq_six_of_triple_dirs hcard3 hu hw (hwu_eq ▸ hwu)
      (hdu.symm ▸ hdw.symm) (by rw [hwu_eq, hdu]; exact hdwu.symm) (by rw [hwu_eq]; exact hne)
  simp only [Dtri, Finset.mem_insert, Finset.mem_singleton] at hd₀_in
  rcases hd₀_in with hd₀_eq | hd₀_eq | hd₀_eq
  · exact hfinish t₁ t₂ t₃ rfl he12 he13 he23 hd₀_eq.symm (hd₀_eq ▸ hd12.symm)
      (hd₀_eq ▸ hd13.symm) hd23
  · have hneg23 : (fun i ↦ (t₂ i : ℤ) - (t₃ i : ℤ)) = -e₂₃ := by ext i; simp [e₂₃]
    refine hfinish t₁ t₃ t₂ (by rw [Finset.pair_comm]) he13 he12
      (diff_mem_activeRelFinset_of_triple hT (by simp) (by simp) h23.symm)
      hd₀_eq.symm (hd₀_eq ▸ hd12) ?_ ?_
    · rw [hneg23, unsignedDir_neg']; exact hd₀_eq ▸ hd23.symm
    · rw [hneg23, unsignedDir_neg']; exact hd13
  · have hneg12 : (fun i ↦ (t₁ i : ℤ) - (t₂ i : ℤ)) = -e₁₂ := by ext i; simp [e₁₂]
    have hneg13 : (fun i ↦ (t₁ i : ℤ) - (t₃ i : ℤ)) = -e₁₃ := by ext i; simp [e₁₃]
    refine hfinish t₂ t₃ t₁ (by rw [Finset.insert_comm t₂ t₃, Finset.pair_comm t₂ t₁,
        Finset.insert_comm t₃ t₁, Finset.pair_comm t₃ t₂]) he23
      (diff_mem_activeRelFinset_of_triple hT (by simp) (by simp) h12.symm)
      (diff_mem_activeRelFinset_of_triple hT (by simp) (by simp) h13.symm)
      hd₀_eq.symm ?_ ?_ ?_
    · rw [hneg12, unsignedDir_neg']; exact hd₀_eq ▸ hd13
    · rw [hneg13, unsignedDir_neg']; exact hd₀_eq ▸ hd23
    · rw [hneg12, hneg13, unsignedDir_neg', unsignedDir_neg']; exact hd12

end DefectSeventeenStructure

/-! ### Relation-Lattice Basis Lemma -/

section BasisLemma

private lemma linIndep_of_primitive_diff_deg {a b D h : ℕ} (hh : 9 ≤ h)
    {u v : Fin 4 → ℤ} (huL : u ∈ relLattice (fourVec a b D)) (hvL : v ∈ relLattice (fourVec a b D))
    (hdu : relDeg u = h - 2) (hdv : relDeg v = h - 1)
    (hprim_v : ∀ k : ℤ, ∀ w ∈ relLattice (fourVec a b D), v = k • w → k.natAbs = 1) :
    LinearIndependent ℤ ![u, v] := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0] at hdu; simp [relDeg_def, posPart_def] at hdu; omega
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0] at hdv; simp [relDeg_def, posPart_def] at hdv; omega
  rw [Fintype.linearIndependent_iff]; intro f hf; rw [Fin.sum_univ_two] at hf
  by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
  have hf0_ne : f 0 ≠ 0 := by
    fin_cases i₀
    · exact hi₀
    · intro h0; rw [h0, zero_smul, zero_add] at hf
      exact hv0 (funext fun k ↦ (mul_eq_zero.mp (congrFun hf k)).resolve_left hi₀)
  have hf1_ne : f 1 ≠ 0 := by
    fin_cases i₀
    · intro h1; rw [h1, zero_smul, add_zero] at hf
      exact hu0 (funext fun k ↦ (mul_eq_zero.mp (congrFun hf k)).resolve_left hi₀)
    · exact hi₀
  let g : ℕ := Nat.gcd (f 0).natAbs (f 1).natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hf0_ne)
  let a₀ : ℤ := f 0 / (g : ℤ); let b₀ : ℤ := f 1 / (g : ℤ)
  have ha₀_mul : (g : ℤ) * a₀ = f 0 :=
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
  have hb₀_mul : (g : ℤ) * b₀ = f 1 :=
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hf0_ne (by rw [← ha₀_mul, h0, mul_zero])
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ hf1_ne (by rw [← hb₀_mul, h0, mul_zero])
  have hcop : Nat.Coprime a₀.natAbs b₀.natAbs := by
    have ha_abs : (f 0).natAbs = g * a₀.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs ha₀_mul.symm
    have hb_abs : (f 1).natAbs = g * b₀.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hb₀_mul.symm
    have := Nat.gcd_mul_left g a₀.natAbs b₀.natAbs; rw [← ha_abs, ← hb_abs] at this
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa [g] using this.symm)
  have hrel : a₀ • u + b₀ • v = 0 := funext fun k ↦ by
    have hk : f 0 * u k + f 1 * v k = 0 := congrFun hf k
    rw [← ha₀_mul, ← hb₀_mul] at hk
    exact (mul_eq_zero.mp (by linarith : (g : ℤ) * (a₀ * u k + b₀ * v k) = 0)).resolve_left
      (by omega : (g : ℤ) ≠ 0)
  have hdvd : ∀ k : Fin 4, a₀ ∣ v k := fun k ↦ by
    have hk : a₀ * u k + b₀ * v k = 0 := congrFun hrel k
    have h1 : a₀.natAbs ∣ b₀.natAbs * (v k).natAbs := by
      refine ⟨(u k).natAbs, ?_⟩
      have h2 : b₀ * v k = -(a₀ * u k) := by linarith
      have h3 := congrArg Int.natAbs h2
      simpa [Int.natAbs_mul, Int.natAbs_neg] using h3
    exact Int.natAbs_dvd_natAbs.mp (hcop.dvd_of_dvd_mul_left h1)
  let w : Fin 4 → ℤ := fun k ↦ v k / a₀
  have hv_eq : v = a₀ • w := funext fun k ↦ (Int.mul_ediv_cancel' (hdvd k)).symm
  have hwL : w ∈ relLattice (fourVec a b D) := by
    obtain ⟨hvsum, hvdot⟩ := mem_relLattice_iff.mp hvL
    rw [hv_eq] at hvsum hvdot
    refine mem_relLattice_iff.mpr ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hvsum
      exact (mul_eq_zero.mp hvsum).resolve_left ha₀_ne
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hvdot
      exact (mul_eq_zero.mp hvdot).resolve_left ha₀_ne
  have ha₀_one : a₀.natAbs = 1 := hprim_v a₀ w hwL hv_eq
  have hdeg_eq : a₀.natAbs * relDeg u = b₀.natAbs * relDeg v := by
    have heq : a₀ • u = (-b₀) • v := eq_neg_of_add_eq_zero_left hrel ▸ (neg_smul b₀ v).symm
    have h1 := congrArg relDeg heq
    rw [relDeg_smul a₀ (mem_relLattice_iff.mp huL).1,
      relDeg_smul (-b₀) (mem_relLattice_iff.mp hvL).1, Int.natAbs_neg] at h1
    exact h1
  have hb₀_pos : 1 ≤ b₀.natAbs := Int.natAbs_pos.mpr hb₀_ne
  have hle : relDeg v ≤ b₀.natAbs * relDeg v := Nat.le_mul_of_pos_left _ hb₀_pos
  rw [ha₀_one, one_mul, hdu, hdv] at hdeg_eq
  rw [hdv] at hle; omega

/-- Basis lemma: at defect seventeen (`h ≥ 9`), the edge vectors
`u = Q - P` and `v = R - P` of the unique triple fiber `{P, Q, R}` (labeled with
`relDeg u = h - 2`, `relDeg v = h - 1`, `relDeg (v - u) = h - 1`) form a `ℤ`-basis of
`relLattice (fourVec a b D)`. -/
theorem lemma_basis {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 9 ≤ h)
    (hdef : defect h (fourSet a b D) = 17)
    {P Q R : Fin 4 → ℕ} (hT : ({P, Q, R} : Finset (Fin 4 → ℕ)) ∈ tripleFibers h (fourVec a b D))
    (hdu : relDeg (fun i ↦ (Q i : ℤ) - (P i : ℤ)) = h - 2)
    (hdv : relDeg (fun i ↦ (R i : ℤ) - (P i : ℤ)) = h - 1)
    (hdvu : relDeg (fun i ↦ (R i : ℤ) - (Q i : ℤ)) = h - 1) :
    ∀ z ∈ relLattice (fourVec a b D),
      ∃! p : ℤ × ℤ, z = p.1 • (fun i ↦ (Q i : ℤ) - (P i : ℤ)) +
        p.2 • (fun i ↦ (R i : ℤ) - (P i : ℤ)) := by
  set w := fourVec a b D
  set u : Fin 4 → ℤ := fun i ↦ (Q i : ℤ) - (P i : ℤ)
  set v : Fin 4 → ℤ := fun i ↦ (R i : ℤ) - (P i : ℤ)
  have hvu_eq : v - u = fun i ↦ (R i : ℤ) - (Q i : ℤ) := by ext i; simp [u, v]
  obtain ⟨hTsub, _, hTconst⟩ := mem_tripleFibers.mp hT
  have hmemL : ∀ {x y : Fin 4 → ℕ}, x ∈ ({P, Q, R} : Finset _) → y ∈ ({P, Q, R} : Finset _) →
      (fun i ↦ (y i : ℤ) - (x i : ℤ)) ∈ relLattice w := fun {x y} hx hy ↦
    mem_relLattice_iff.mpr ⟨by
      simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, mem_repSimplex.mp (hTsub hx),
        mem_repSimplex.mp (hTsub hy), sub_self],
      by have hc := hTconst y hy x hx; rw [repEval_def, repEval_def] at hc
         simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc⟩
  have huL : u ∈ relLattice w := hmemL (by simp) (by simp)
  have hvL : v ∈ relLattice w := hmemL (by simp) (by simp)
  have hvuL : v - u ∈ relLattice w := hvu_eq ▸ hmemL (by simp) (by simp)
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0] at hdu; simp [relDeg_def, posPart_def] at hdu; omega
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0] at hdv; simp [relDeg_def, posPart_def] at hdv; omega
  have hvu0 : v - u ≠ 0 := fun h0 ↦ by
    rw [hvu_eq] at h0; rw [h0] at hdvu; simp [relDeg_def, posPart_def] at hdvu; omega
  have hu_act : u ∈ activeRelFinset h w := mem_activeRelFinset.mpr ⟨huL, hu0, by omega⟩
  have hv_act : v ∈ activeRelFinset h w := mem_activeRelFinset.mpr ⟨hvL, hv0, by omega⟩
  have hvu_act : v - u ∈ activeRelFinset h w :=
    mem_activeRelFinset.mpr ⟨hvuL, hvu0, by rw [hvu_eq]; omega⟩
  obtain ⟨hcard3, _, _, _, _, _⟩ := lemma_seventeen ha hab hgcd hh hdef
  obtain ⟨_, hprim, _⟩ := lemma_short ha hab hgcd (by omega : 7 ≤ h) (by omega)
  have hli : LinearIndependent ℤ ![u, v] :=
    linIndep_of_primitive_diff_deg hh huL hvL hdu hdv (hprim v hv_act)
  have hact_eq : activeRelFinset h w = {u, -u, v, -v, v - u, -(v - u)} := by
    refine activeRelFinset_eq_six_of_triple_dirs hcard3 hu_act hv_act hvu_act ?_ ?_ ?_
    · intro hEq; rcases unsignedDir_eq_iff'.mp hEq with h1 | h1
      · have := congrArg relDeg h1; omega
      · have := congrArg relDeg h1; rw [relDeg_neg (mem_relLattice_iff.mp hvL).1] at this; omega
    · intro hEq; rcases unsignedDir_eq_iff'.mp hEq with h1 | h1
      · have := congrArg relDeg h1; rw [hvu_eq] at this; omega
      · have := congrArg relDeg h1
        rw [relDeg_neg (mem_relLattice_iff.mp hvuL).1, hvu_eq] at this; omega
    · intro hEq; rcases unsignedDir_eq_iff'.mp hEq with h1 | h1
      · exact hu0 (by ext i; have hi := congrFun h1 i; simp at hi ⊢; omega)
      · have h2v : u = (2 : ℤ) • v := funext fun i ↦ by
          have hi := congrFun h1 i; simp at hi ⊢; omega
        have := congrArg relDeg h2v
        rw [relDeg_smul (2 : ℤ) (mem_relLattice_iff.mp hvL).1] at this
        change relDeg u = 2 * relDeg v at this; omega
  obtain ⟨e₁, e₂, he₁, he₂, hdet_e, huniq⟩ := exists_relLattice_basis ha hab hgcd
  obtain ⟨⟨c₀₀, c₁₀⟩, hu_eq, _⟩ := huniq u huL
  obtain ⟨⟨c₀₁, c₁₁⟩, hv_eq, _⟩ := huniq v hvL
  let δ : ℤ := c₀₀ * c₁₁ - c₁₀ * c₀₁
  have hminor_eq : u 1 * v 2 - u 2 * v 1 = δ * (D : ℤ) := by
    rw [hu_eq, hv_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = δ * (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) := by dsimp only [δ]; ring
      _ = δ * (D : ℤ) := by rw [hdet_e]
  have hδ0 : δ ≠ 0 := fun h0 ↦ by
    rw [Fintype.linearIndependent_iff] at hli
    have hc1 : c₁₁ • u + (-c₁₀) • v = 0 := by
      rw [hu_eq, hv_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc _ = δ * e₁ i := by dsimp only [δ]; ring
        _ = 0 := by rw [h0, zero_mul]
    have hc2 : (-c₀₁) • u + c₀₀ • v = 0 := by
      rw [hu_eq, hv_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc _ = δ * e₂ i := by dsimp only [δ]; ring
        _ = 0 := by rw [h0, zero_mul]
    have h1 := hli ![c₁₁, -c₁₀] (by simpa [Fin.sum_univ_two] using hc1)
    have h2 := hli ![-c₀₁, c₀₀] (by simpa [Fin.sum_univ_two] using hc2)
    have hu_zero : u = 0 := by
      rw [hu_eq, show c₀₀ = 0 from h2 1, neg_eq_zero.mp (h1 1)]; simp
    exact hu0 hu_zero
  by_cases hδ1 : δ.natAbs = 1
  · have hminor : (u 1 * v 2 - u 2 * v 1).natAbs = D := by
      rw [hminor_eq, Int.natAbs_mul, hδ1, one_mul, Int.natAbs_natCast]
    exact span_eq_relLattice_of_minor_eq ha hab hbD hgcd huL hvL hminor
  · exfalso
    let M : ℤ := (δ.natAbs : ℤ)
    have hM_gt : 1 < M := by have := Int.natAbs_pos.mpr hδ0; omega
    have hε : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * δ = M := by
      rcases le_or_gt 0 δ with hnn | hneg
      · exact ⟨1, Or.inl rfl, by simp [M, Int.natAbs_of_nonneg hnn]⟩
      · exact ⟨-1, Or.inr rfl, by
          have : (δ.natAbs : ℤ) = -δ := by omega
          simp [M, this]⟩
    obtain ⟨s, hs, hsδ⟩ := hε
    have hex_z : ∃ z₀ ∈ relLattice w, ∃ a₁ a₂ : ℤ,
        M • z₀ = a₁ • u + a₂ • v ∧ ¬ (M ∣ a₁ ∧ M ∣ a₂) := by
      have he₁_adj : M • e₁ = (s * c₁₁) • u + (-(s * c₁₀)) • v := by
        rw [hu_eq, hv_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc M * e₁ i = (s * δ) * e₁ i := by rw [hsδ]
          _ = (s * c₁₁) * (c₀₀ * e₁ i + c₁₀ * e₂ i) +
                -(s * c₁₀) * (c₀₁ * e₁ i + c₁₁ * e₂ i) := by dsimp only [δ]; ring
      have he₂_adj : M • e₂ = (-(s * c₀₁)) • u + (s * c₀₀) • v := by
        rw [hu_eq, hv_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc M * e₂ i = (s * δ) * e₂ i := by rw [hsδ]
          _ = -(s * c₀₁) * (c₀₀ * e₁ i + c₁₀ * e₂ i) +
                (s * c₀₀) * (c₀₁ * e₁ i + c₁₁ * e₂ i) := by dsimp only [δ]; ring
      by_cases h1 : M ∣ s * c₁₁ ∧ M ∣ -(s * c₁₀)
      · by_cases h2 : M ∣ -(s * c₀₁) ∧ M ∣ s * c₀₀
        · exfalso
          obtain ⟨k₁₁, hk₁₁⟩ := h1.1; obtain ⟨k₁₀, hk₁₀⟩ := h1.2
          obtain ⟨k₀₁, hk₀₁⟩ := h2.1; obtain ⟨k₀₀, hk₀₀⟩ := h2.2
          have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
          have hM2_dvd : M * M ∣ M := by
            refine ⟨s * (k₀₀ * k₁₁ - k₁₀ * k₀₁), ?_⟩
            calc M = s * δ := hsδ.symm
              _ = s * ((s * s) * δ) := by rw [hs2, one_mul]
              _ = s * ((s * c₀₀) * (s * c₁₁) - (-(s * c₁₀)) * (-(s * c₀₁))) := by
                    dsimp only [δ]; ring
              _ = M * M * (s * (k₀₀ * k₁₁ - k₁₀ * k₀₁)) := by
                    rw [hk₀₀, hk₁₁, hk₁₀, hk₀₁]; ring
          have hM2_le : M * M ≤ M := Int.le_of_dvd (by omega) hM2_dvd
          nlinarith only [hM_gt, hM2_le]
        · exact ⟨e₂, he₂, -(s * c₀₁), s * c₀₀, he₂_adj, h2⟩
      · exact ⟨e₁, he₁, s * c₁₁, -(s * c₁₀), he₁_adj, h1⟩
    obtain ⟨z₀, hz₀L, a₁, a₂, hMz₀, hndvd⟩ := hex_z
    let q₁ := a₁ / M; let r₁ := a₁ % M; let q₂ := a₂ / M; let r₂ := a₂ % M
    let y : Fin 4 → ℤ := z₀ - q₁ • u - q₂ • v
    have hyL : y ∈ relLattice w :=
      (relLattice w).sub_mem ((relLattice w).sub_mem hz₀L ((relLattice w).smul_mem q₁ huL))
        ((relLattice w).smul_mem q₂ hvL)
    have hMy : M • y = r₁ • u + r₂ • v := by
      have hr₁ : M * q₁ + r₁ = a₁ := Int.mul_ediv_add_emod a₁ M
      have hr₂ : M * q₂ + r₂ = a₂ := Int.mul_ediv_add_emod a₂ M
      ext i
      have hi := congrFun hMz₀ i
      simp only [y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      calc M * (z₀ i - q₁ * u i - q₂ * v i)
          = M * z₀ i - (M * q₁) * u i - (M * q₂) * v i := by ring
        _ = (a₁ * u i + a₂ * v i) - (a₁ - r₁) * u i - (a₂ - r₂) * v i := by
              rw [hi, show M * q₁ = a₁ - r₁ by omega, show M * q₂ = a₂ - r₂ by omega]
        _ = r₁ * u i + r₂ * v i := by ring
    have hr₁_nn : 0 ≤ r₁ := Int.emod_nonneg a₁ (by omega)
    have hr₂_nn : 0 ≤ r₂ := Int.emod_nonneg a₂ (by omega)
    have hr₁_lt : r₁ < M := Int.emod_lt_of_pos a₁ (by omega)
    have hr₂_lt : r₂ < M := Int.emod_lt_of_pos a₂ (by omega)
    have hr_ne : ¬ (r₁ = 0 ∧ r₂ = 0) := fun ⟨h1, h2⟩ ↦
      hndvd ⟨Int.dvd_iff_emod_eq_zero.mpr h1, Int.dvd_iff_emod_eq_zero.mpr h2⟩
    have hex_tri : ∃ y' ∈ relLattice w, ∃ t₁ t₂ : ℤ,
        M • y' = t₁ • u + t₂ • v ∧ 0 ≤ t₁ ∧ t₁ < M ∧ 0 ≤ t₂ ∧ t₂ < M ∧
          t₁ + t₂ ≤ M ∧ ¬ (t₁ = 0 ∧ t₂ = 0) := by
      by_cases hsum : r₁ + r₂ ≤ M
      · exact ⟨y, hyL, r₁, r₂, hMy, hr₁_nn, hr₁_lt, hr₂_nn, hr₂_lt, hsum, hr_ne⟩
      · refine ⟨u + v - y, (relLattice w).sub_mem ((relLattice w).add_mem huL hvL) hyL,
          M - r₁, M - r₂, ?_, by omega, by omega, by omega, by omega, by omega, by omega⟩
        ext i; have hi := congrFun hMy i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
    obtain ⟨y', hy'L, t₁, t₂, hMy', ht₁_nn, ht₁_lt, ht₂_nn, ht₂_lt, htsum, htne⟩ := hex_tri
    have hy'0 : y' ≠ 0 := fun h0 ↦ by
      rw [h0, smul_zero] at hMy'
      rw [Fintype.linearIndependent_iff] at hli
      have hf := hli ![t₁, t₂] (by simpa [Fin.sum_univ_two] using hMy'.symm)
      exact htne ⟨hf 0, hf 1⟩
    have hy'_deg : relDeg y' ≤ h - 1 := by
      have h1 : M.natAbs * relDeg y' ≤ t₁.natAbs * relDeg u + t₂.natAbs * relDeg v := by
        calc M.natAbs * relDeg y'
            = relDeg (M • y') := (relDeg_smul M (mem_relLattice_iff.mp hy'L).1).symm
          _ = relDeg (t₁ • u + t₂ • v) := by rw [hMy']
          _ ≤ relDeg (t₁ • u) + relDeg (t₂ • v) := relDeg_add_le _ _
          _ = t₁.natAbs * relDeg u + t₂.natAbs * relDeg v := by
                rw [relDeg_smul t₁ (mem_relLattice_iff.mp huL).1,
                  relDeg_smul t₂ (mem_relLattice_iff.mp hvL).1]
      have ht_sum_nat : t₁.natAbs + t₂.natAbs ≤ M.natAbs := by omega
      have h2 : t₁.natAbs * (h - 2) + t₂.natAbs * (h - 1) ≤ M.natAbs * (h - 1) := by
        calc t₁.natAbs * (h - 2) + t₂.natAbs * (h - 1)
            ≤ t₁.natAbs * (h - 1) + t₂.natAbs * (h - 1) := by
              gcongr; omega
          _ = (t₁.natAbs + t₂.natAbs) * (h - 1) := (add_mul _ _ _).symm
          _ ≤ M.natAbs * (h - 1) := Nat.mul_le_mul_right _ ht_sum_nat
      rw [hdu, hdv] at h1
      have hM_pos : 0 < M.natAbs := by omega
      exact Nat.le_of_mul_le_mul_left (h1.trans h2) hM_pos
    have hy'_act : y' ∈ activeRelFinset h w :=
      mem_activeRelFinset.mpr ⟨hy'L, hy'0, by omega⟩
    rw [hact_eq] at hy'_act
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'_act
    have hcoords : ∀ c₁ c₂ : ℤ, M • (c₁ • u + c₂ • v) = t₁ • u + t₂ • v →
        t₁ = M * c₁ ∧ t₂ = M * c₂ := fun c₁ c₂ hcomb ↦ by
      rw [Fintype.linearIndependent_iff] at hli
      have hzero : (t₁ - M * c₁) • u + (t₂ - M * c₂) • v = 0 := by
        ext i; have hi := congrFun hcomb i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
      have hf := hli ![t₁ - M * c₁, t₂ - M * c₂] (by simpa [Fin.sum_univ_two] using hzero)
      exact ⟨sub_eq_zero.mp (hf 0), sub_eq_zero.mp (hf 1)⟩
    rcases hy'_act with rfl | rfl | rfl | rfl | rfl | rfl
    · have := hcoords 1 0 (by simpa using hMy'); omega
    · have := hcoords (-1) 0 (by simpa using hMy'); omega
    · have := hcoords 0 1 (by simpa using hMy'); omega
    · have := hcoords 0 (-1) (by simpa using hMy'); omega
    · have := hcoords (-1) 1 (by
        convert hMy' using 2; ext i; simp; ring); omega
    · have := hcoords 1 (-1) (by
        convert hMy' using 2; ext i; simp; ring); omega

end BasisLemma

/-! ### Pairwise Coordinate Minima, Base Matrices, and Normal Forms A--I -/

section ExponentClassification

private lemma sum_min_eq_sub_relDeg {h : ℕ} {P Q : Fin 4 → ℕ}
    (hQ : ∑ i, Q i = h) :
    ∑ i, min (P i) (Q i) = h - relDeg (fun i ↦ (Q i : ℤ) - (P i : ℤ)) := by
  have hsum : ∑ i, min (P i) (Q i) + relDeg (fun i ↦ (Q i : ℤ) - (P i : ℤ)) = h := by
    rw [relDeg_def, ← Finset.sum_add_distrib, ← hQ]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [posPart_def]; omega
  omega

private lemma common_min_eq_zero_of_unique_triple {h : ℕ} {w : Fin 4 → ℤ}
    {P Q R : Fin 4 → ℕ} (hT : ({P, Q, R} : Finset (Fin 4 → ℕ)) ∈ tripleFibers h w)
    (hcard1 : (tripleFibers h w).card = 1) (hdu : relDeg (fun i ↦ (Q i : ℤ) - (P i : ℤ)) = h - 2)
    (hdv : relDeg (fun i ↦ (R i : ℤ) - (P i : ℤ)) = h - 1) (hh : 9 ≤ h) :
    ∀ i : Fin 4, min (P i) (min (Q i) (R i)) = 0 := by
  obtain ⟨hTsub, _, hTconst⟩ := mem_tripleFibers.mp hT
  have hP : ∑ i, P i = h := mem_repSimplex.mp (hTsub (by simp))
  have hQ : ∑ i, Q i = h := mem_repSimplex.mp (hTsub (by simp))
  have hR : ∑ i, R i = h := mem_repSimplex.mp (hTsub (by simp))
  set u : Fin 4 → ℤ := fun i ↦ (Q i : ℤ) - (P i : ℤ)
  set v : Fin 4 → ℤ := fun i ↦ (R i : ℤ) - (P i : ℤ)
  have huL : u ∈ relLattice w := mem_relLattice_iff.mpr ⟨by
    simp only [u, Finset.sum_sub_distrib, ← Nat.cast_sum, hP, hQ, sub_self],
    by have hc := hTconst Q (by simp) P (by simp); rw [repEval_def, repEval_def] at hc
       simpa only [u, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc⟩
  have hvL : v ∈ relLattice w := mem_relLattice_iff.mpr ⟨by
    simp only [v, Finset.sum_sub_distrib, ← Nat.cast_sum, hP, hR, sub_self],
    by have hc := hTconst R (by simp) P (by simp); rw [repEval_def, repEval_def] at hc
       simpa only [v, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc⟩
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0] at hdu; simp [relDeg_def, posPart_def] at hdu; omega
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0] at hdv; simp [relDeg_def, posPart_def] at hdv; omega
  have huv : u ≠ v := fun h0 ↦ by have := congrArg relDeg h0; omega
  have hht : transHeight {0, u, v} =
      (h : ℤ) - ∑ i : Fin 4, ((min (P i) (min (Q i) (R i)) : ℕ) : ℤ) := by
    rw [transHeight_of_nonempty ⟨0, by simp⟩]
    have hinf : ∀ i : Fin 4, ({0, u, v} : Finset (Fin 4 → ℤ)).inf' ⟨0, by simp⟩ (fun s ↦ s i) =
        ((min (P i) (min (Q i) (R i)) : ℕ) : ℤ) - (P i : ℤ) := fun i ↦ by
      refine le_antisymm ?_ (Finset.le_inf' ⟨0, by simp⟩ _ fun s hs ↦ ?_)
      · have h0 := Finset.inf'_le (s := ({0, u, v} : Finset _)) (fun s ↦ s i) (b := 0) (by simp)
        have h1 := Finset.inf'_le (s := ({0, u, v} : Finset _)) (fun s ↦ s i) (b := u) (by simp)
        have h2 := Finset.inf'_le (s := ({0, u, v} : Finset _)) (fun s ↦ s i) (b := v) (by simp)
        change _ ≤ (0 : ℤ) at h0
        change _ ≤ (Q i : ℤ) - (P i : ℤ) at h1
        change _ ≤ (R i : ℤ) - (P i : ℤ) at h2
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> simp only [u, v, Pi.zero_apply] <;> omega
    simp_rw [hinf, Finset.sum_sub_distrib, ← Nat.cast_sum, hP]; ring
  have hsum_le : ∑ i : Fin 4, min (P i) (min (Q i) (R i)) ≤ h :=
    (Finset.sum_le_sum fun i _ ↦ min_le_left _ _).trans_eq hP
  have htoNat : (transHeight {0, u, v}).toNat = h - ∑ i, min (P i) (min (Q i) (R i)) := by
    rw [hht, ← Nat.cast_sum]; omega
  classical
  have hcnt := card_tripleFibers_translate_eq (h := h) huL hvL hu0 hv0 huv (by omega)
  have hle1 : multisetCount (h - (transHeight {0, u, v}).toNat) ≤ 1 := by
    rw [← hcnt, ← hcard1]; exact Finset.card_filter_le _ _
  have hsum0 : ∑ i, min (P i) (min (Q i) (R i)) = 0 := by
    by_contra hne
    have h4 : 4 ≤ multisetCount (h - (transHeight {0, u, v}).toNat) := by
      simpa [multisetCount_one] using multisetCount_mono (by omega :
        1 ≤ h - (transHeight {0, u, v}).toNat)
    omega
  intro i
  exact (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)

private def IsPermBasis (a b D : ℕ) (P Q R : Fin 4 → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4),
    (fun i ↦ (Q i : ℤ) - (P i : ℤ)) ∈ relLattice (fourVec a b D ∘ σ) ∧
    (fun i ↦ (R i : ℤ) - (P i : ℤ)) ∈ relLattice (fourVec a b D ∘ σ) ∧
    ∀ z ∈ relLattice (fourVec a b D ∘ σ),
      ∃! p : ℤ × ℤ, z = p.1 • (fun i ↦ (Q i : ℤ) - (P i : ℤ)) +
        p.2 • (fun i ↦ (R i : ℤ) - (P i : ℤ))

private lemma relLattice_comp_iff (w : Fin 4 → ℤ) (τ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℤ) :
    z ∈ relLattice (w ∘ τ) ↔ (z ∘ τ.symm) ∈ relLattice w := by
  simp only [mem_relLattice_iff, Function.comp_apply]
  have h1 : ∑ i : Fin 4, z (τ.symm i) = ∑ i : Fin 4, z i := Equiv.sum_comp τ.symm z
  have h2 : ∑ i : Fin 4, z (τ.symm i) * w i = ∑ i : Fin 4, z i * w (τ i) := by
    simpa [Equiv.apply_symm_apply] using Equiv.sum_comp τ.symm (fun i ↦ z i * w (τ i))
  rw [h1, h2]

private lemma isPermBasis_comp {a b D : ℕ} {P Q R : Fin 4 → ℕ}
    (hb : IsPermBasis a b D P Q R) (τ : Equiv.Perm (Fin 4)) :
    IsPermBasis a b D (P ∘ τ) (Q ∘ τ) (R ∘ τ) := by
  obtain ⟨σ, hu, hv, hbasis⟩ := hb
  refine ⟨τ.trans σ, ?_, ?_, ?_⟩
  · change (fun i ↦ (Q (τ i) : ℤ) - (P (τ i) : ℤ)) ∈ relLattice ((fourVec a b D ∘ σ) ∘ τ)
    rw [relLattice_comp_iff]; simpa [Function.comp_def] using hu
  · change (fun i ↦ (R (τ i) : ℤ) - (P (τ i) : ℤ)) ∈ relLattice ((fourVec a b D ∘ σ) ∘ τ)
    rw [relLattice_comp_iff]; simpa [Function.comp_def] using hv
  · intro z hz
    have hz' : z ∘ τ.symm ∈ relLattice (fourVec a b D ∘ σ) :=
      (relLattice_comp_iff (fourVec a b D ∘ σ) τ z).mp hz
    obtain ⟨p, hp, huniq⟩ := hbasis (z ∘ τ.symm) hz'
    refine ⟨p, funext fun i ↦ by simpa using congrFun hp (τ i), fun q hq ↦ ?_⟩
    exact huniq q (funext fun i ↦ by simpa using congrFun hq (τ.symm i))

private lemma isPermBasis_swap_PQ {a b D : ℕ} {P Q R : Fin 4 → ℕ}
    (hb : IsPermBasis a b D P Q R) : IsPermBasis a b D Q P R := by
  obtain ⟨σ, hu, hv, hbasis⟩ := hb
  refine ⟨σ, ?_, ?_, ?_⟩
  · have : (fun i ↦ (P i : ℤ) - (Q i : ℤ)) = -(fun i ↦ (Q i : ℤ) - (P i : ℤ)) := by ext i; simp
    rw [this]; exact (relLattice _).neg_mem hu
  · have : (fun i ↦ (R i : ℤ) - (Q i : ℤ)) =
        (fun i ↦ (R i : ℤ) - (P i : ℤ)) - (fun i ↦ (Q i : ℤ) - (P i : ℤ)) := by ext i; simp
    rw [this]; exact (relLattice _).sub_mem hv hu
  · intro z hz
    obtain ⟨⟨p₁, p₂⟩, hp, huniq⟩ := hbasis z hz
    refine ⟨(-p₁ - p₂, p₂), ?_, ?_⟩
    · rw [hp]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rintro ⟨q₁, q₂⟩ hq
      have hq' : z = (-q₁ - q₂, q₂).1 • (fun i ↦ (Q i : ℤ) - (P i : ℤ)) +
          (-q₁ - q₂, q₂).2 • (fun i ↦ (R i : ℤ) - (P i : ℤ)) := by
        rw [hq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have heq := huniq (-q₁ - q₂, q₂) hq'
      have h1 : -q₁ - q₂ = p₁ := congrArg Prod.fst heq
      have h2 : q₂ = p₂ := congrArg Prod.snd heq
      exact Prod.ext (by omega) h2

private lemma not_all_zero_col3 {a b D : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) {P Q R : Fin 4 → ℕ}
    (hb : IsPermBasis a b D P Q R) (hP3 : P 3 = 0) (hQ3 : Q 3 = 0) (hR3 : R 3 = 0) : False := by
  obtain ⟨σ, hu, hv, hbasis⟩ := hb
  obtain ⟨ε, hε, hq⟩ := crossVec_eq_smul_of_basis_perm ha hab hbD hgcd σ hu hv hbasis
  have hq1 : crossVec (fun i ↦ (Q i : ℤ) - (P i : ℤ)) (fun i ↦ (R i : ℤ) - (P i : ℤ)) 1 = 0 := by
    rw [crossVec_one, hP3, hQ3, hR3]; simp
  have h1 := hq 1; rw [hq1] at h1
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> omega
  have hval_eq : fourVec a b D (σ 1) = fourVec a b D (σ 0) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hε0)
  have hinj : Function.Injective (fourVec a b D) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  exact (σ.injective.ne (by decide : (1 : Fin 4) ≠ 0)) (hinj hval_eq)

private lemma exists_unique_of_sum_eq_one {f : Fin 4 → ℕ} (hf : ∑ i, f i = 1) :
    ∃ i₀ : Fin 4, f i₀ = 1 ∧ ∀ j, j ≠ i₀ → f j = 0 := by
  have hle : ∀ i, f i ≤ 1 := fun i ↦
    (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hf
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, f i₀ = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i, f i = 0 := Finset.sum_eq_zero fun i _ ↦ by have := hle i; have := hall i; omega
    omega
  exact ⟨i₀, hi₀, fun j hj ↦ by
    have := Finset.add_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i₀) (Finset.mem_univ j) hj.symm
    omega⟩

private lemma perm_of_four_distinct {a₀ a₁ a₂ a₃ : Fin 4}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = a₀ ∧ σ 1 = a₁ ∧ σ 2 = a₂ ∧ σ 3 = a₃ := by
  let f : Fin 4 → Fin 4 := ![a₀, a₁, a₂, a₃]
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

private def IsTypeI (h : ℕ) (P Q R : Fin 4 → ℕ) : Prop :=
  ∑ i, P i = h ∧ ∑ i, Q i = h ∧ ∑ i, R i = h ∧
  min (P 0) (Q 0) = 2 ∧ R 0 = 0 ∧
  min (P 1) (R 1) = 1 ∧ Q 1 = 0 ∧
  min (Q 2) (R 2) = 1 ∧ P 2 = 0 ∧
  ((0 < P 3 ∧ Q 3 = 0 ∧ R 3 = 0) ∨ (0 < Q 3 ∧ P 3 = 0 ∧ R 3 = 0) ∨
    (0 < R 3 ∧ P 3 = 0 ∧ Q 3 = 0))

private def IsTypeII (h : ℕ) (P Q R : Fin 4 → ℕ) : Prop :=
  ∑ i, P i = h ∧ ∑ i, Q i = h ∧ ∑ i, R i = h ∧
  min (P 0) (Q 0) = 1 ∧ R 0 = 0 ∧
  min (P 1) (Q 1) = 1 ∧ R 1 = 0 ∧
  min (P 2) (R 2) = 1 ∧ Q 2 = 0 ∧
  min (Q 3) (R 3) = 1 ∧ P 3 = 0

private lemma classify_base_matrix {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) {P Q R : Fin 4 → ℕ}
    (hb : IsPermBasis a b D P Q R)
    (hP : ∑ i, P i = h) (hQ : ∑ i, Q i = h) (hR : ∑ i, R i = h)
    (hPQ : ∑ i, min (P i) (Q i) = 2) (hPR : ∑ i, min (P i) (R i) = 1)
    (hQR : ∑ i, min (Q i) (R i) = 1) (h0 : ∀ i, min (P i) (min (Q i) (R i)) = 0) :
    ∃ σ : Equiv.Perm (Fin 4),
      IsPermBasis a b D (P ∘ σ) (Q ∘ σ) (R ∘ σ) ∧
      (IsTypeI h (P ∘ σ) (Q ∘ σ) (R ∘ σ) ∨ IsTypeII h (P ∘ σ) (Q ∘ σ) (R ∘ σ)) := by
  obtain ⟨i₁, hi₁, hPR0⟩ := exists_unique_of_sum_eq_one hPR
  obtain ⟨i₂, hi₂, hQR0⟩ := exists_unique_of_sum_eq_one hQR
  have hQi₁ : Q i₁ = 0 := by have := h0 i₁; omega
  have hPi₂ : P i₂ = 0 := by have := h0 i₂; omega
  have hi12 : i₁ ≠ i₂ := fun heq ↦ by rw [heq] at hQi₁; omega
  have hcomp_card : (Finset.univ \ ({i₁, i₂} : Finset (Fin 4))).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hi12]
  obtain ⟨j₀, j₁, hj01, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp_card
  have hj_ne : ∀ x ∈ ({j₀, j₁} : Finset (Fin 4)), x ≠ i₁ ∧ x ≠ i₂ := fun x hx ↦ by
    have hm : x ∈ Finset.univ \ ({i₁, i₂} : Finset (Fin 4)) := by rwa [hcomp_eq]
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] using hm
  have ⟨hj0_ne1, hj0_ne2⟩ := hj_ne j₀ (by simp)
  have ⟨hj1_ne1, hj1_ne2⟩ := hj_ne j₁ (by simp)
  have hsum_j : min (P j₀) (Q j₀) + min (P j₁) (Q j₁) = 2 := by
    obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ :=
      perm_of_four_distinct hj01 hj0_ne1 hj0_ne2 hj1_ne1 hj1_ne2 hi12
    have hs : ∑ i : Fin 4, min (P (τ i)) (Q (τ i)) = 2 :=
      (Equiv.sum_comp τ (fun i ↦ min (P i) (Q i))).trans hPQ
    rw [Fin.sum_univ_four, hτ0, hτ1, hτ2, hτ3, hQi₁, hPi₂] at hs; omega
  have htypeI_build : ∀ a₀ a₃ : Fin 4,
      a₀ ≠ i₁ → a₀ ≠ i₂ → a₃ ≠ i₁ → a₃ ≠ i₂ → a₀ ≠ a₃ →
      min (P a₀) (Q a₀) = 2 → min (P a₃) (Q a₃) = 0 →
      ∃ σ : Equiv.Perm (Fin 4),
        IsPermBasis a b D (P ∘ σ) (Q ∘ σ) (R ∘ σ) ∧
        (IsTypeI h (P ∘ σ) (Q ∘ σ) (R ∘ σ) ∨ IsTypeII h (P ∘ σ) (Q ∘ σ) (R ∘ σ)) := by
    intro a₀ a₃ ha01 ha02 ha31 ha32 ha03 hm0 hm3
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ :=
      perm_of_four_distinct ha01 ha02 ha03 hi12 ha31.symm ha32.symm
    have hbσ := isPermBasis_comp hb σ
    have hRa0 : R a₀ = 0 := by have := hPR0 a₀ ha01; omega
    have hPR3 : min (P a₃) (R a₃) = 0 := hPR0 a₃ ha31
    have hQR3 : min (Q a₃) (R a₃) = 0 := hQR0 a₃ ha32
    have hcol3 : (0 < P a₃ ∧ Q a₃ = 0 ∧ R a₃ = 0) ∨ (0 < Q a₃ ∧ P a₃ = 0 ∧ R a₃ = 0) ∨
        (0 < R a₃ ∧ P a₃ = 0 ∧ Q a₃ = 0) := by
      by_cases hall0 : P a₃ = 0 ∧ Q a₃ = 0 ∧ R a₃ = 0
      · exfalso
        exact not_all_zero_col3 ha hab hbD hgcd hbσ (by simp [hσ3, hall0.1])
          (by simp [hσ3, hall0.2.1]) (by simp [hσ3, hall0.2.2])
      · omega
    exact ⟨σ, hbσ, Or.inl ⟨(Equiv.sum_comp σ P).trans hP, (Equiv.sum_comp σ Q).trans hQ,
      (Equiv.sum_comp σ R).trans hR, by simp [hσ0, hm0], by simp [hσ0, hRa0],
      by simp [hσ1, hi₁], by simp [hσ1, hQi₁], by simp [hσ2, hi₂], by simp [hσ2, hPi₂],
      by simpa [hσ3] using hcol3⟩⟩
  rcases (by omega : (min (P j₀) (Q j₀) = 2 ∧ min (P j₁) (Q j₁) = 0) ∨
      (min (P j₀) (Q j₀) = 0 ∧ min (P j₁) (Q j₁) = 2) ∨
      (min (P j₀) (Q j₀) = 1 ∧ min (P j₁) (Q j₁) = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact htypeI_build j₀ j₁ hj0_ne1 hj0_ne2 hj1_ne1 hj1_ne2 hj01 h1 h2
  · exact htypeI_build j₁ j₀ hj1_ne1 hj1_ne2 hj0_ne1 hj0_ne2 hj01.symm h2 h1
  · obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ :=
      perm_of_four_distinct hj01 hj0_ne1 hj0_ne2 hj1_ne1 hj1_ne2 hi12
    have hRj0 : R j₀ = 0 := by have := hPR0 j₀ hj0_ne1; omega
    have hRj1 : R j₁ = 0 := by have := hPR0 j₁ hj1_ne1; omega
    exact ⟨σ, isPermBasis_comp hb σ, Or.inr ⟨(Equiv.sum_comp σ P).trans hP,
      (Equiv.sum_comp σ Q).trans hQ, (Equiv.sum_comp σ R).trans hR,
      by simp [hσ0, h1], by simp [hσ0, hRj0], by simp [hσ1, h2], by simp [hσ1, hRj1],
      by simp [hσ2, hi₁], by simp [hσ2, hQi₁], by simp [hσ3, hi₂], by simp [hσ3, hPi₂]⟩⟩

private lemma diam_bounds_of_form {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 9 ≤ h) {P Q R : Fin 4 → ℕ}
    (hb : IsPermBasis a b D P Q R) {q₁ q₂ q₃ : ℤ}
    (h1 : ((Q 2 : ℤ) - P 2) * ((R 3 : ℤ) - P 3) - ((Q 3 : ℤ) - P 3) * ((R 2 : ℤ) - P 2) = q₁)
    (h2 : ((Q 3 : ℤ) - P 3) * ((R 1 : ℤ) - P 1) - ((Q 1 : ℤ) - P 1) * ((R 3 : ℤ) - P 3) = q₂)
    (h3 : ((Q 1 : ℤ) - P 1) * ((R 2 : ℤ) - P 2) - ((Q 2 : ℤ) - P 2) * ((R 1 : ℤ) - P 1) = q₃)
    (i₀ j₀ : Fin 4)
    (hlo : ((h : ℤ) - 3) * ((h : ℤ) - 1) ≤
      (![0, q₁, q₂, q₃] : Fin 4 → ℤ) i₀ - (![0, q₁, q₂, q₃] : Fin 4 → ℤ) j₀)
    (hhi : ∀ i j : Fin 4, (![0, q₁, q₂, q₃] : Fin 4 → ℤ) i - (![0, q₁, q₂, q₃] : Fin 4 → ℤ) j ≤
      ((h : ℤ) - 3) * ((h : ℤ) - 1) + 2) :
    D = rigidityDiam h ∨ D = rigidityDiam h + 1 ∨ D = rigidityDiam h + 2 := by
  obtain ⟨σ, hu, hv, hbasis⟩ := hb
  have hrange := range_crossVec_eq_diam_of_basis_perm ha hab hbD hgcd σ hu hv hbasis
  have hvec : crossVec (fun i ↦ (Q i : ℤ) - (P i : ℤ)) (fun i ↦ (R i : ℤ) - (P i : ℤ)) =
      ![0, q₁, q₂, q₃] := by
    ext i; fin_cases i
    · exact crossVec_zero _ _
    · exact (crossVec_one _ _).trans h1
    · exact (crossVec_two _ _).trans h2
    · exact (crossVec_three _ _).trans h3
  rw [hvec] at hrange
  have hD_ge : ((h : ℤ) - 3) * ((h : ℤ) - 1) ≤ (D : ℤ) := by
    have hs := Finset.le_sup' (![0, q₁, q₂, q₃] : Fin 4 → ℤ) (Finset.mem_univ i₀)
    have hi := Finset.inf'_le (![0, q₁, q₂, q₃] : Fin 4 → ℤ) (Finset.mem_univ j₀)
    linarith
  have hD_le : (D : ℤ) ≤ ((h : ℤ) - 3) * ((h : ℤ) - 1) + 2 := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (![0, q₁, q₂, q₃] : Fin 4 → ℤ)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (![0, q₁, q₂, q₃] : Fin 4 → ℤ)
    rw [← hrange, hi, hj]; exact hhi i j
  have hcast : ((rigidityDiam h : ℕ) : ℤ) = ((h : ℤ) - 3) * ((h : ℤ) - 1) := by
    rw [rigidityDiam_def, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_cast
  omega

private lemma isTypeI_swap_symm {h : ℕ} {P Q R : Fin 4 → ℕ} (ht : IsTypeI h P Q R) :
    IsTypeI h (Q ∘ Equiv.swap 1 2) (P ∘ Equiv.swap 1 2) (R ∘ Equiv.swap 1 2) := by
  obtain ⟨hP, hQ, hR, hm0, hR0, hm1, hQ1, hm2, hP2, hcol3⟩ := ht
  have hs0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
  have hs3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  refine ⟨(Equiv.sum_comp _ Q).trans hQ, (Equiv.sum_comp _ P).trans hP,
    (Equiv.sum_comp _ R).trans hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hs0, min_comm, hm0]
  · simp [hs0, hR0]
  · simp [hm2]
  · simp [hP2]
  · simp [hm1]
  · simp [hQ1]
  · simp only [Function.comp_apply, hs3]
    rcases hcol3 with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨h3.1, h3.2.2, h3.2.1⟩)

private lemma diam_bounds_of_typeI {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 9 ≤ h) {P Q R : Fin 4 → ℕ}
    (hb : IsPermBasis a b D P Q R) (ht : IsTypeI h P Q R) :
    D = rigidityDiam h ∨ D = rigidityDiam h + 1 ∨ D = rigidityDiam h + 2 := by
  -- Reduce exclusive row `Q` to `P`, and exclusive row `R` with `P 0 = 2` to `Q 0 = 2`.
  have hred : ∃ P' Q' R' : Fin 4 → ℕ, IsPermBasis a b D P' Q' R' ∧ IsTypeI h P' Q' R' ∧
      ((0 < P' 3 ∧ Q' 3 = 0 ∧ R' 3 = 0) ∨ (0 < R' 3 ∧ P' 3 = 0 ∧ Q' 3 = 0 ∧ Q' 0 = 2)) := by
    have hsw_b := isPermBasis_comp (isPermBasis_swap_PQ hb) (Equiv.swap 1 2)
    have hsw_t := isTypeI_swap_symm ht
    have hs0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
    have hs3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
    rcases ht.2.2.2.2.2.2.2.2.2 with hP3 | hQ3 | hR3
    · exact ⟨P, Q, R, hb, ht, Or.inl hP3⟩
    · exact ⟨Q ∘ Equiv.swap 1 2, P ∘ Equiv.swap 1 2, R ∘ Equiv.swap 1 2, hsw_b, hsw_t,
        Or.inl ⟨by simpa [hs3] using hQ3.1, by simpa [hs3] using hQ3.2.1,
          by simpa [hs3] using hQ3.2.2⟩⟩
    · rcases (by have := ht.2.2.2.1; omega : Q 0 = 2 ∨ P 0 = 2) with hQ0 | hP0
      · exact ⟨P, Q, R, hb, ht, Or.inr ⟨hR3.1, hR3.2.1, hR3.2.2, hQ0⟩⟩
      · exact ⟨Q ∘ Equiv.swap 1 2, P ∘ Equiv.swap 1 2, R ∘ Equiv.swap 1 2, hsw_b, hsw_t,
          Or.inr ⟨by simpa [hs3] using hR3.1, by simpa [hs3] using hR3.2.2,
            by simpa [hs3] using hR3.2.1, by simpa [hs0] using hP0⟩⟩
  obtain ⟨P, Q, R, hb, ⟨hP, hQ, hR, hm0, hR0, hm1, hQ1, hm2, hP2, _⟩, hcase⟩ := hred
  rw [Fin.sum_univ_four] at hP hQ hR
  set n : ℤ := (h : ℤ) - 3
  have hn : 6 ≤ n := by omega
  have hdn : ((h : ℤ) - 3) * ((h : ℤ) - 1) = n * (n + 2) := by dsimp [n]; ring
  rcases hcase with ⟨hP3, hQ3, hR3⟩ | ⟨hR3, hP3, hQ3, hQ0⟩
  · rcases (by omega : Q 0 = 2 ∨ P 0 = 2) with hQ0 | hP0 <;>
      rcases (by omega : R 1 = 1 ∨ P 1 = 1) with hR1 | hP1 <;>
      rcases (by omega : R 2 = 1 ∨ Q 2 = 1) with hR2 | hQ2
    · omega
    · omega
    · -- Form A (`P`, `010`, `0 ≤ t ≤ n - 1`).
      let t : ℤ := (P 0 : ℤ) - 2
      have ht0 : 0 ≤ t := by omega
      have ht1 : t ≤ n - 1 := by omega
      refine diam_bounds_of_form ha hab hbD hgcd hh hb
        (q₁ := n * (t - n)) (q₂ := (n + 2) * (t - n)) (q₃ := -n * (n + 2) - 2)
        (by rw [show (P 2 : ℤ) = 0 by omega, show (P 3 : ℤ) = n - t by omega,
            show (Q 2 : ℤ) = n + 1 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 2 : ℤ) = 1 by omega, show (R 3 : ℤ) = 0 by omega]; ring)
        (by rw [show (P 1 : ℤ) = 1 by omega, show (P 3 : ℤ) = n - t by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 1 : ℤ) = n + 2 by omega, show (R 3 : ℤ) = 0 by omega]; ring)
        (by rw [show (P 1 : ℤ) = 1 by omega, show (P 2 : ℤ) = 0 by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 2 : ℤ) = n + 1 by omega,
            show (R 1 : ℤ) = n + 2 by omega, show (R 2 : ℤ) = 1 by omega]; ring)
        0 3 (by rw [hdn]; dsimp; linarith) (fun i j ↦ by
          rw [hdn]; fin_cases i <;> fin_cases j <;> dsimp <;> nlinarith only [hn, ht0, ht1])
    · omega
    · omega
    · -- Form B (`P`, `101`, `0 ≤ t ≤ n - 1`).
      let t : ℤ := (P 1 : ℤ) - 1
      have ht0 : 0 ≤ t := by omega
      have ht1 : t ≤ n - 1 := by omega
      refine diam_bounds_of_form ha hab hbD hgcd hh hb
        (q₁ := (n + 1) * (n - t)) (q₂ := t - n) (q₃ := -n - 2 - (n + 1) * t)
        (by rw [show (P 2 : ℤ) = 0 by omega, show (P 3 : ℤ) = n - t by omega,
            show (Q 2 : ℤ) = 1 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 2 : ℤ) = n + 2 by omega, show (R 3 : ℤ) = 0 by omega]; ring)
        (by rw [show (P 1 : ℤ) = t + 1 by omega, show (P 3 : ℤ) = n - t by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 1 : ℤ) = 1 by omega, show (R 3 : ℤ) = 0 by omega]; ring)
        (by rw [show (P 1 : ℤ) = t + 1 by omega, show (P 2 : ℤ) = 0 by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 2 : ℤ) = 1 by omega,
            show (R 1 : ℤ) = 1 by omega, show (R 2 : ℤ) = n + 2 by omega]; ring)
        1 3 (by rw [hdn]; dsimp; nlinarith only []) (fun i j ↦ by
          rw [hdn]; fin_cases i <;> fin_cases j <;> dsimp <;> nlinarith only [hn, ht0, ht1])
    · -- Form C (`P`, `110`, `0 ≤ t ≤ n`).
      let t : ℤ := (Q 0 : ℤ) - 2
      have ht0 : 0 ≤ t := by omega
      have ht1 : t ≤ n := by omega
      refine diam_bounds_of_form ha hab hbD hgcd hh hb
        (q₁ := n * (t - n)) (q₂ := -n * (n + 2)) (q₃ := (n + 1) * t - n * (n + 2) - 2)
        (by rw [show (P 2 : ℤ) = 0 by omega, show (P 3 : ℤ) = n by omega,
            show (Q 2 : ℤ) = n + 1 - t by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 2 : ℤ) = 1 by omega, show (R 3 : ℤ) = 0 by omega]; ring)
        (by rw [show (P 1 : ℤ) = 1 by omega, show (P 3 : ℤ) = n by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 1 : ℤ) = n + 2 by omega, show (R 3 : ℤ) = 0 by omega]; ring)
        (by rw [show (P 1 : ℤ) = 1 by omega, show (P 2 : ℤ) = 0 by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 2 : ℤ) = n + 1 - t by omega,
            show (R 1 : ℤ) = n + 2 by omega, show (R 2 : ℤ) = 1 by omega]; ring)
        0 2 (by rw [hdn]; dsimp; linarith) (fun i j ↦ by
          rw [hdn]; fin_cases i <;> fin_cases j <;> dsimp <;> nlinarith only [hn, ht0, ht1])
    · -- Form D (`P`, `111`, `0 ≤ t ≤ n + 1`).
      let t : ℤ := (R 1 : ℤ) - 1
      have ht0 : 0 ≤ t := by omega
      have ht1 : t ≤ n + 1 := by omega
      refine diam_bounds_of_form ha hab hbD hgcd hh hb
        (q₁ := n * (n + 1 - t)) (q₂ := -n * (t + 1)) (q₃ := -n - 2)
        (by rw [show (P 2 : ℤ) = 0 by omega, show (P 3 : ℤ) = n by omega,
            show (Q 2 : ℤ) = 1 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 2 : ℤ) = n + 2 - t by omega, show (R 3 : ℤ) = 0 by omega]; ring)
        (by rw [show (P 1 : ℤ) = 1 by omega, show (P 3 : ℤ) = n by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 1 : ℤ) = t + 1 by omega, show (R 3 : ℤ) = 0 by omega]; ring)
        (by rw [show (P 1 : ℤ) = 1 by omega, show (P 2 : ℤ) = 0 by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 2 : ℤ) = 1 by omega,
            show (R 1 : ℤ) = t + 1 by omega, show (R 2 : ℤ) = n + 2 - t by omega]; ring)
        1 2 (by rw [hdn]; dsimp; nlinarith only []) (fun i j ↦ by
          rw [hdn]; fin_cases i <;> fin_cases j <;> dsimp <;> nlinarith only [hn, ht0, ht1])
  · rcases (by omega : R 1 = 1 ∨ P 1 = 1) with hR1 | hP1 <;>
      rcases (by omega : R 2 = 1 ∨ Q 2 = 1) with hR2 | hQ2
    · -- Form E (`R`, `000`, `0 ≤ t ≤ n`).
      let t : ℤ := (P 0 : ℤ) - 2
      have ht0 : 0 ≤ t := by omega
      have ht1 : t ≤ n := by omega
      refine diam_bounds_of_form ha hab hbD hgcd hh hb
        (q₁ := n * (n + 2) + 1) (q₂ := (n + 1) * (n + 1 - t)) (q₃ := n * (n - t) - 1)
        (by rw [show (P 2 : ℤ) = 0 by omega, show (P 3 : ℤ) = 0 by omega,
            show (Q 2 : ℤ) = n + 1 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 2 : ℤ) = 1 by omega, show (R 3 : ℤ) = n + 1 by omega]; ring)
        (by rw [show (P 1 : ℤ) = n + 1 - t by omega, show (P 3 : ℤ) = 0 by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 1 : ℤ) = 1 by omega, show (R 3 : ℤ) = n + 1 by omega]; ring)
        (by rw [show (P 1 : ℤ) = n + 1 - t by omega, show (P 2 : ℤ) = 0 by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 2 : ℤ) = n + 1 by omega,
            show (R 1 : ℤ) = 1 by omega, show (R 2 : ℤ) = 1 by omega]; ring)
        1 0 (by rw [hdn]; dsimp; linarith) (fun i j ↦ by
          rw [hdn]; fin_cases i <;> fin_cases j <;> dsimp <;> nlinarith only [hn, ht0, ht1])
    · omega
    · -- Form F (`R`, `010`, `0 ≤ t ≤ n`).
      let t : ℤ := (R 1 : ℤ) - 1
      have ht0 : 0 ≤ t := by omega
      have ht1 : t ≤ n := by omega
      refine diam_bounds_of_form ha hab hbD hgcd hh hb
        (q₁ := (n + 1) * (n + 1 - t)) (q₂ := n + 1 - t) (q₃ := -1 - (n + 1) * t)
        (by rw [show (P 2 : ℤ) = 0 by omega, show (P 3 : ℤ) = 0 by omega,
            show (Q 2 : ℤ) = n + 1 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 2 : ℤ) = 1 by omega, show (R 3 : ℤ) = n + 1 - t by omega]; ring)
        (by rw [show (P 1 : ℤ) = 1 by omega, show (P 3 : ℤ) = 0 by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 3 : ℤ) = 0 by omega,
            show (R 1 : ℤ) = t + 1 by omega, show (R 3 : ℤ) = n + 1 - t by omega]; ring)
        (by rw [show (P 1 : ℤ) = 1 by omega, show (P 2 : ℤ) = 0 by omega,
            show (Q 1 : ℤ) = 0 by omega, show (Q 2 : ℤ) = n + 1 by omega,
            show (R 1 : ℤ) = t + 1 by omega, show (R 2 : ℤ) = 1 by omega]; ring)
        1 3 (by rw [hdn]; dsimp; nlinarith only []) (fun i j ↦ by
          rw [hdn]; fin_cases i <;> fin_cases j <;> dsimp <;> nlinarith only [hn, ht0, ht1])
    · omega

private lemma isTypeII_swap01 {h : ℕ} {P Q R : Fin 4 → ℕ} (ht : IsTypeII h P Q R) :
    IsTypeII h (P ∘ Equiv.swap 0 1) (Q ∘ Equiv.swap 0 1) (R ∘ Equiv.swap 0 1) := by
  obtain ⟨hP, hQ, hR, hm0, hR0, hm1, hR1, hm2, hQ2, hm3, hP3⟩ := ht
  have hs2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have hs3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  refine ⟨(Equiv.sum_comp _ P).trans hP, (Equiv.sum_comp _ Q).trans hQ,
    (Equiv.sum_comp _ R).trans hR, by simp [hm1], by simp [hR1], by simp [hm0], by simp [hR0],
    by simp [hs2, hm2], by simp [hs2, hQ2], by simp [hs3, hm3], by simp [hs3, hP3]⟩

private lemma isTypeII_swapPQ {h : ℕ} {P Q R : Fin 4 → ℕ} (ht : IsTypeII h P Q R) :
    IsTypeII h (Q ∘ Equiv.swap 2 3) (P ∘ Equiv.swap 2 3) (R ∘ Equiv.swap 2 3) := by
  obtain ⟨hP, hQ, hR, hm0, hR0, hm1, hR1, hm2, hQ2, hm3, hP3⟩ := ht
  have hs0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have hs1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  refine ⟨(Equiv.sum_comp _ Q).trans hQ, (Equiv.sum_comp _ P).trans hP,
    (Equiv.sum_comp _ R).trans hR, by simp [hs0, min_comm, hm0], by simp [hs0, hR0],
    by simp [hs1, min_comm, hm1], by simp [hs1, hR1], by simp [hm3], by simp [hP3],
    by simp [hm2], by simp [hQ2]⟩

private lemma diam_bounds_of_typeII {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 9 ≤ h) {P Q R : Fin 4 → ℕ}
    (hb : IsPermBasis a b D P Q R) (ht : IsTypeII h P Q R) :
    D = rigidityDiam h ∨ D = rigidityDiam h + 1 ∨ D = rigidityDiam h + 2 := by
  have hs0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have hs1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have hs2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have hs3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hred0 : ∃ P' Q' R' : Fin 4 → ℕ, IsPermBasis a b D P' Q' R' ∧ IsTypeII h P' Q' R' ∧
      Q' 0 = 1 := by
    rcases (by have := ht.2.2.2.1; omega : Q 0 = 1 ∨ P 0 = 1) with hQ0 | hP0
    · exact ⟨P, Q, R, hb, ht, hQ0⟩
    · rcases (by have := ht.2.2.2.2.2.1; omega : Q 1 = 1 ∨ P 1 = 1) with hQ1 | hP1
      · exact ⟨P ∘ Equiv.swap 0 1, Q ∘ Equiv.swap 0 1, R ∘ Equiv.swap 0 1,
          isPermBasis_comp hb (Equiv.swap 0 1), isTypeII_swap01 ht, by simp [hQ1]⟩
      · exact ⟨Q ∘ Equiv.swap 2 3, P ∘ Equiv.swap 2 3, R ∘ Equiv.swap 2 3,
          isPermBasis_comp (isPermBasis_swap_PQ hb) (Equiv.swap 2 3), isTypeII_swapPQ ht,
          by simp [hs0, hP0]⟩
  obtain ⟨P, Q, R, hb, ht', hQ0⟩ := hred0
  have hred : ∃ P' Q' R' : Fin 4 → ℕ, IsPermBasis a b D P' Q' R' ∧ IsTypeII h P' Q' R' ∧
      ((Q' 0 = 1 ∧ Q' 1 = 1 ∧ P' 2 = 1 ∧ R' 3 = 1) ∨
       (Q' 0 = 1 ∧ P' 1 = 1 ∧ R' 2 = 1 ∧ Q' 3 = 1) ∨
       (Q' 0 = 1 ∧ P' 1 = 1 ∧ P' 2 = 1 ∧ Q' 3 = 1)) := by
    have ⟨hP, hQ, hR, hm0, hR0, hm1, hR1, hm2, hQ2, hm3, hP3⟩ := ht'
    rw [Fin.sum_univ_four] at hP hQ hR
    rcases (by omega : Q 1 = 1 ∨ P 1 = 1) with hQ1 | hP1 <;>
      rcases (by omega : R 2 = 1 ∨ P 2 = 1) with hR2 | hP2 <;>
      rcases (by omega : R 3 = 1 ∨ Q 3 = 1) with hR3 | hQ3
    · omega
    · omega
    · exact ⟨P, Q, R, hb, ht', Or.inl ⟨hQ0, hQ1, hP2, hR3⟩⟩
    · omega
    · omega
    · exact ⟨P, Q, R, hb, ht', Or.inr (Or.inl ⟨hQ0, hP1, hR2, hQ3⟩)⟩
    · refine ⟨(Q ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 1, (P ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 1,
        (R ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 1,
        isPermBasis_comp (isPermBasis_comp (isPermBasis_swap_PQ hb) (Equiv.swap 2 3))
          (Equiv.swap 0 1),
        isTypeII_swap01 (isTypeII_swapPQ ht'),
        Or.inr (Or.inl ⟨by simp [hs1, hP1], by simp [hs0, hQ0], by simp [hs2, hR3],
          by simp [hs3, hP2]⟩)⟩
    · exact ⟨P, Q, R, hb, ht', Or.inr (Or.inr ⟨hQ0, hP1, hP2, hQ3⟩)⟩
  obtain ⟨P, Q, R, hb, ⟨hP, hQ, hR, hm0, hR0, hm1, hR1, hm2, hQ2, hm3, hP3⟩, hcase⟩ := hred
  rw [Fin.sum_univ_four] at hP hQ hR
  set n : ℤ := (h : ℤ) - 3
  have hn : 6 ≤ n := by omega
  have hdn : ((h : ℤ) - 3) * ((h : ℤ) - 1) = n * (n + 2) := by dsimp [n]; ring
  rcases hcase with ⟨hQ0, hQ1, hP2, hR3⟩ | ⟨hQ0, hP1, hR2, hQ3⟩ | ⟨hQ0, hP1, hP2, hQ3⟩
  · -- Form G (`0010`, `0 ≤ t ≤ n`).
    let t : ℤ := (P 0 : ℤ) - 1
    have ht0 : 0 ≤ t := by omega
    have ht1 : t ≤ n := by omega
    refine diam_bounds_of_form ha hab hbD hgcd hh hb
      (q₁ := -n * (n + 2) - 2) (q₂ := n * t - n * (n + 1) - 1) (q₃ := (n + 2) * (t - n) - 1)
      (by rw [show (P 2 : ℤ) = 1 by omega, show (P 3 : ℤ) = 0 by omega,
          show (Q 2 : ℤ) = 0 by omega, show (Q 3 : ℤ) = n + 1 by omega,
          show (R 2 : ℤ) = n + 2 by omega, show (R 3 : ℤ) = 1 by omega]; ring)
      (by rw [show (P 1 : ℤ) = n + 1 - t by omega, show (P 3 : ℤ) = 0 by omega,
          show (Q 1 : ℤ) = 1 by omega, show (Q 3 : ℤ) = n + 1 by omega,
          show (R 1 : ℤ) = 0 by omega, show (R 3 : ℤ) = 1 by omega]; ring)
      (by rw [show (P 1 : ℤ) = n + 1 - t by omega, show (P 2 : ℤ) = 1 by omega,
          show (Q 1 : ℤ) = 1 by omega, show (Q 2 : ℤ) = 0 by omega,
          show (R 1 : ℤ) = 0 by omega, show (R 2 : ℤ) = n + 2 by omega]; ring)
      0 1 (by rw [hdn]; dsimp; linarith) (fun i j ↦ by
        rw [hdn]; fin_cases i <;> fin_cases j <;> dsimp <;> nlinarith only [hn, ht0, ht1])
  · -- Form H (`0101`, `0 ≤ t ≤ n`).
    let t : ℤ := (P 0 : ℤ) - 1
    have ht0 : 0 ≤ t := by omega
    have ht1 : t ≤ n := by omega
    refine diam_bounds_of_form ha hab hbD hgcd hh hb
      (q₁ := (n + 1) * t - n * (n + 2) - 2) (q₂ := -n * (n + 2) - 1)
      (q₃ := (n + 1) * (t - n) - 1)
      (by rw [show (P 2 : ℤ) = n + 1 - t by omega, show (P 3 : ℤ) = 0 by omega,
          show (Q 2 : ℤ) = 0 by omega, show (Q 3 : ℤ) = 1 by omega,
          show (R 2 : ℤ) = 1 by omega, show (R 3 : ℤ) = n + 2 by omega]; ring)
      (by rw [show (P 1 : ℤ) = 1 by omega, show (P 3 : ℤ) = 0 by omega,
          show (Q 1 : ℤ) = n + 1 by omega, show (Q 3 : ℤ) = 1 by omega,
          show (R 1 : ℤ) = 0 by omega, show (R 3 : ℤ) = n + 2 by omega]; ring)
      (by rw [show (P 1 : ℤ) = 1 by omega, show (P 2 : ℤ) = n + 1 - t by omega,
          show (Q 1 : ℤ) = n + 1 by omega, show (Q 2 : ℤ) = 0 by omega,
          show (R 1 : ℤ) = 0 by omega, show (R 2 : ℤ) = 1 by omega]; ring)
      0 2 (by rw [hdn]; dsimp; linarith) (fun i j ↦ by
        rw [hdn]; fin_cases i <;> fin_cases j <;> dsimp <;> nlinarith only [hn, ht0, ht1])
  · -- Form I (`0111`, `0 ≤ t ≤ n + 1`).
    let t : ℤ := (R 2 : ℤ) - 1
    have ht0 : 0 ≤ t := by omega
    have ht1 : t ≤ n + 1 := by omega
    refine diam_bounds_of_form ha hab hbD hgcd hh hb
      (q₁ := -n - 2) (q₂ := n * t - n * (n + 2) - 1) (q₃ := n * t - 1)
      (by rw [show (P 2 : ℤ) = 1 by omega, show (P 3 : ℤ) = 0 by omega,
          show (Q 2 : ℤ) = 0 by omega, show (Q 3 : ℤ) = 1 by omega,
          show (R 2 : ℤ) = t + 1 by omega, show (R 3 : ℤ) = n + 2 - t by omega]; ring)
      (by rw [show (P 1 : ℤ) = 1 by omega, show (P 3 : ℤ) = 0 by omega,
          show (Q 1 : ℤ) = n + 1 by omega, show (Q 3 : ℤ) = 1 by omega,
          show (R 1 : ℤ) = 0 by omega, show (R 3 : ℤ) = n + 2 - t by omega]; ring)
      (by rw [show (P 1 : ℤ) = 1 by omega, show (P 2 : ℤ) = 1 by omega,
          show (Q 1 : ℤ) = n + 1 by omega, show (Q 2 : ℤ) = 0 by omega,
          show (R 1 : ℤ) = 0 by omega, show (R 2 : ℤ) = t + 1 by omega]; ring)
      3 2 (by rw [hdn]; dsimp; linarith) (fun i j ↦ by
        rw [hdn]; fin_cases i <;> fin_cases j <;> dsimp <;> nlinarith only [hn, ht0, ht1])

end ExponentClassification

/-! ### Defect-Seventeen Rigidity Theorems and Universal Diameter Lower Bound -/

section MainRigidity

/-- Normalized defect-seventeen diameter rigidity:
every normalized four-element set `{0, a, b, D}` (`0 < a < b < D`, `gcd(a, b, D) = 1`) with
`defect h (fourSet a b D) = 17` (`9 ≤ h`) satisfies
`D ∈ {rigidityDiam h, rigidityDiam h + 1, rigidityDiam h + 2}`. -/
theorem theorem_rigidity_normalized {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 9 ≤ h)
    (hdef : defect h (fourSet a b D) = 17) :
    D = rigidityDiam h ∨ D = rigidityDiam h + 1 ∨ D = rigidityDiam h + 2 := by
  obtain ⟨_, _, _, _, _, hT1⟩ := lemma_seventeen ha hab hgcd hh hdef
  obtain ⟨P, Q, R, hT, hdu, hdv, hdvu, _⟩ :=
    exists_labeled_tripleFiber_of_defect_seventeen ha hab hgcd hh hdef
  have hbasis := lemma_basis ha hab hbD hgcd hh hdef hT hdu hdv hdvu
  obtain ⟨hTsub, _, hTconst⟩ := mem_tripleFibers.mp hT
  have hP : ∑ i, P i = h := mem_repSimplex.mp (hTsub (by simp))
  have hQ : ∑ i, Q i = h := mem_repSimplex.mp (hTsub (by simp))
  have hR : ∑ i, R i = h := mem_repSimplex.mp (hTsub (by simp))
  have hPQ : ∑ i, min (P i) (Q i) = 2 := by rw [sum_min_eq_sub_relDeg hQ, hdu]; omega
  have hPR : ∑ i, min (P i) (R i) = 1 := by rw [sum_min_eq_sub_relDeg hR, hdv]; omega
  have hQR : ∑ i, min (Q i) (R i) = 1 := by rw [sum_min_eq_sub_relDeg hR, hdvu]; omega
  have h0 := common_min_eq_zero_of_unique_triple hT hT1 hdu hdv hh
  have hb0 : IsPermBasis a b D P Q R := by
    refine ⟨Equiv.refl (Fin 4), ?_, ?_, hbasis⟩
    · refine mem_relLattice_iff.mpr ⟨by
        simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, hP, hQ, sub_self], ?_⟩
      have hc := hTconst Q (by simp) P (by simp); rw [repEval_def, repEval_def] at hc
      simpa only [Function.comp_apply, Equiv.refl_apply, sub_mul, Finset.sum_sub_distrib] using
        sub_eq_zero.mpr hc
    · refine mem_relLattice_iff.mpr ⟨by
        simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, hP, hR, sub_self], ?_⟩
      have hc := hTconst R (by simp) P (by simp); rw [repEval_def, repEval_def] at hc
      simpa only [Function.comp_apply, Equiv.refl_apply, sub_mul, Finset.sum_sub_distrib] using
        sub_eq_zero.mpr hc
  obtain ⟨σ, hbσ, htype⟩ := classify_base_matrix ha hab hbD hgcd hb0 hP hQ hR hPQ hPR hQR h0
  rcases htype with ht1 | ht2
  · exact diam_bounds_of_typeI ha hab hbD hgcd hh hbσ ht1
  · exact diam_bounds_of_typeII ha hab hbD hgcd hh hbσ ht2

/-- Defect-seventeen rigidity: for every `h ≥ 9` with
`rigidityDiam h = (h - 3) * (h - 1)`:
1. every four-element integer set `A` with `(h • A).card = multisetCount h - 17` has
   `normDiam A ∈ {rigidityDiam h, rigidityDiam h + 1, rigidityDiam h + 2}`;
2. `minDefectDiam h 17 = rigidityDiam h`;
3. the minimum is attained by `uniformFamily h`. -/
theorem theorem_rigidity {h : ℕ} (hh : 9 ≤ h) :
    (∀ A : Finset ℤ, A.card = 4 → (h • A).card = multisetCount h - 17 →
      normDiam A = rigidityDiam h ∨ normDiam A = rigidityDiam h + 1 ∨
        normDiam A = rigidityDiam h + 2) ∧
    minDefectDiam h 17 = rigidityDiam h ∧
    ((uniformFamily h).card = 4 ∧ normDiam (uniformFamily h) = rigidityDiam h ∧
      (h • uniformFamily h).card = multisetCount h - 17) := by
  have hm17 : 17 ≤ multisetCount h := by
    have := multisetCount_mono (by omega : 3 ≤ h); rw [multisetCount_three] at this; omega
  have hpart1 : ∀ A : Finset ℤ, A.card = 4 → (h • A).card = multisetCount h - 17 →
      normDiam A = rigidityDiam h ∨ normDiam A = rigidityDiam h + 1 ∨
        normDiam A = rigidityDiam h + 2 := by
    intro A hA hcard
    obtain ⟨a, b, D, ha, hab, hbD, hgcd, _, hDnd, hnsmul⟩ :=
      exists_normalized_fourSet_eq_card_nsmul A hA h
    have hdef : defect h (fourSet a b D) = 17 :=
      (defect_eq_iff (fourSet_card ha hab hbD) hm17).mpr (hnsmul.trans hcard)
    rw [← hDnd]
    exact theorem_rigidity_normalized ha hab hbD hgcd hh hdef
  obtain ⟨hucard, _, _, _, hund, hudef, hunsmul⟩ := prop_family hh
  refine ⟨hpart1, le_antisymm (minDefectDiam_seventeen_le hh) ?_, hucard, hund, hunsmul⟩
  refine le_minDefectDiam ⟨uniformFamily h, hucard, hudef⟩ fun A hA hdef ↦ ?_
  rcases hpart1 A hA ((defect_eq_iff hA hm17).mp hdef) with h0 | h1 | h2 <;> omega

/-- Universal diameter lower bound for `h ≥ 9`: `rigidityDiam h ≤ universalDiameter h 4`. -/
theorem rigidityDiam_le_universalDiameter {h : ℕ} (hh : 9 ≤ h) :
    rigidityDiam h ≤ universalDiameter h 4 := by
  obtain ⟨hpart1, _, hucard, _, hunsmul⟩ := theorem_rigidity hh
  have hmem : multisetCount h - 17 ∈ intervalSumsetCardSpectrum h 4 (universalDiameter h 4) := by
    rw [← universalDiameter_spec h 4]
    exact mem_sumsetCardSpectrum_iff.mpr ⟨uniformFamily h, hucard, hunsmul⟩
  obtain ⟨A, hAsub, hAcard, hAnsmul⟩ := mem_intervalSumsetCardSpectrum_iff.mp hmem
  have hge : rigidityDiam h ≤ normDiam A := by
    rcases hpart1 A hAcard hAnsmul with h0 | h1 | h2 <;> omega
  have hnd_le : normDiam A ≤ diam A := by
    rw [normDiam_def]; exact Nat.div_le_self _ _
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hdiam_le : diam A ≤ universalDiameter h 4 := by
    rw [diam_of_nonempty hAne]
    have hmin := Finset.mem_Icc.mp (hAsub (Finset.min'_mem A hAne))
    have hmax := Finset.mem_Icc.mp (hAsub (Finset.max'_mem A hAne))
    omega
  omega

end MainRigidity

end Papers.arxiv_2610_02216

end
