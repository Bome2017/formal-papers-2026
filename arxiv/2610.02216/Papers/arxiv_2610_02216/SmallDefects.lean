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

public import Papers.arxiv_2610_02216.LatticeTools

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The Structure of Small Defects

Formalizes Section 3 (`small_defects.tex`) on the structure of four-point sumsets with small
defect `defect h (fourSet a b D) ≤ 19` for `h ≥ 7`, under standard Lean axioms.

## Main declarations

* `transHeight_ge_edge_relDeg`: lower bound on `transHeight {0, u, v}` by the relation degrees of
  its three edges `u`, `v`, and `u - v`.
* `min_relDeg_ge_of_defect_le_19`: every nonzero relation has degree at least `h - 2` whenever
  `defect h (fourSet a b D) ≤ 19`.
* `lemma_short`: minimum relation degree `h - 2`, primitivity of all active relations, and at most
  `4` unsigned active directions.
* `lemma_fibers`: every representation fiber has at most `3` points and at most `1` unsigned active
  direction has degree `h - 2`.
* `lemma_triangle`: at most one triangle type and one orientation occur in degree `h`, i.e. any two
  triple fibers are integer translates of one another.
* `prop_small_defect_counting`: exact degree classification, fiber bound, counting equation
  `defect h A + T = 10 * ε + 4 * b₀ + c`, triple-fiber restriction `T ∈ {0, 1, 4}`, and direction
  support bounds.

## Source correspondence

* `small_defects.tex`: `\label{sec:small}`, `\label{eq:small}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

/-! ### Triangle Height Bounds and Parallelogram Saving Inequalities -/

section TriangleHeightBounds

private lemma inf'_triple (x y z : Fin 4 → ℤ) (i : Fin 4) :
    ({x, y, z} : Finset (Fin 4 → ℤ)).inf' ⟨x, by simp⟩ (fun s ↦ s i) =
      min (x i) (min (y i) (z i)) :=
  le_antisymm (le_min (Finset.inf'_le _ (by simp))
      (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp))))
    (Finset.le_inf' ⟨x, by simp⟩ _ fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;>
        first | exact min_le_left _ _ | exact min_le_of_right_le (min_le_left _ _) |
          exact min_le_of_right_le (min_le_right _ _))

/-- The translation height of `{0, u, v}` is at least the relation degree of each of its three
edges `u`, `v`, and `u - v`. -/
theorem transHeight_ge_edge_relDeg {u v : Fin 4 → ℤ} (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    (relDeg u : ℤ) ≤ transHeight {0, u, v} ∧
    (relDeg v : ℤ) ≤ transHeight {0, u, v} ∧
    (relDeg (u - v) : ℤ) ≤ transHeight {0, u, v} := by
  rw [transHeight_of_nonempty ⟨0, by simp⟩]; simp_rw [inf'_triple, Pi.zero_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_negPart_eq_relDeg hu, Nat.cast_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by rw [negPart_def]; omega
  · rw [← sum_negPart_eq_relDeg hv, Nat.cast_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by rw [negPart_def]; omega
  · rw [relDeg_def, Nat.cast_sum]
    calc ∑ i : Fin 4, (posPart (u - v) i : ℤ)
        ≤ ∑ i : Fin 4, (u i - min 0 (min (u i) (v i))) :=
          Finset.sum_le_sum fun i _ ↦ by rw [posPart_def, Pi.sub_apply]; omega
      _ = -∑ i : Fin 4, min 0 (min (u i) (v i)) := by rw [Finset.sum_sub_distrib, hu, zero_sub]

/-- Adjacent-corner parallelogram saving inequality: for zero-sum vectors `u, v : Fin 4 → ℤ`, the
heights of `{0, u, v}` and `{0, u, -v}` sum to at least `relDeg u + 2 * relDeg v`. -/
private lemma transHeight_add_transHeight_neg_snd {u v : Fin 4 → ℤ}
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) :
    (relDeg u : ℤ) + 2 * (relDeg v : ℤ) ≤
      transHeight {0, u, v} + transHeight {0, u, -v} := by
  rw [transHeight_of_nonempty ⟨0, by simp⟩, transHeight_of_nonempty ⟨0, by simp⟩]
  simp_rw [inf'_triple, Pi.zero_apply, Pi.neg_apply]
  have hu_neg : (relDeg u : ℤ) = ∑ i : Fin 4, (negPart u i : ℤ) := by
    exact_mod_cast (sum_negPart_eq_relDeg hu).symm
  have hv_abs : (2 : ℤ) * (relDeg v : ℤ) = ∑ i : Fin 4, ((v i).natAbs : ℤ) := by
    exact_mod_cast two_mul_relDeg_eq_sum_natAbs hv
  rw [hu_neg, hv_abs, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by rw [negPart_def]; omega

end TriangleHeightBounds

/-! ### Short Relations and Representation Fibers -/

section ShortRelationsAndFibers

/-- If `defect h (fourSet a b D) ≤ 19`, then every nonzero relation in `relLattice (fourVec a b D)`
has degree at least `h - 2`. -/
theorem min_relDeg_ge_of_defect_le_19 {a b D h : ℕ}
    (hsmall : defect h (fourSet a b D) ≤ 19) :
    ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h - 2 ≤ relDeg z := by
  intro z hzL hz0; by_contra hlt
  have hbound := multisetCount_sub_relDeg_le_defect
    (mem_activeRelFinset.mpr ⟨hzL, hz0, by omega⟩ : z ∈ activeRelFinset h (fourVec a b D))
  have h20 : 20 ≤ multisetCount (h - relDeg z) := by
    simpa [multisetCount_three] using multisetCount_mono (by omega : 3 ≤ h - relDeg z)
  omega

/-- Short-relation and active-direction bound: for `0 < a < b` with
`Nat.gcd (Nat.gcd a b) D = 1`, `7 ≤ h`, and `defect h (fourSet a b D) ≤ 19` (generalizing the
paper's `0 < defect h A ≤ 19` and `b < D` hypotheses), every nonzero relation in
`relLattice (fourVec a b D)` has degree at least `h - 2`, every active relation is primitive, and
there are at most `4` unsigned active directions. -/
theorem lemma_short {a b D h : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 7 ≤ h)
    (hsmall : defect h (fourSet a b D) ≤ 19) :
    (∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → h - 2 ≤ relDeg z) ∧
    (∀ z ∈ activeRelFinset h (fourVec a b D),
      ∀ k : ℤ, ∀ w ∈ relLattice (fourVec a b D), z = k • w → k.natAbs = 1) ∧
    (unsignedActiveDirs h (fourVec a b D)).card ≤ 4 := by
  have hmin := min_relDeg_ge_of_defect_le_19 hsmall
  have hdirs := card_unsignedActiveDirs_le_four_of_min_deg (h := h) ha hab hgcd fun z hzL hz0 ↦ by
    have := hmin z hzL hz0; omega
  have hfib := fibers_with_few_active_directions (a := a) (b := b) (D := D) (h := h)
    (fun z hzL hz0 ↦ by have := hmin z hzL hz0; omega) hdirs
  exact ⟨hmin, fun z hz ↦ (hfib.1 z hz).1, hdirs⟩

private lemma unsignedDir_neg (z : Fin 4 → ℤ) : unsignedDir (-z) = unsignedDir z := by
  rw [unsignedDir_def, unsignedDir_def, neg_neg, Finset.pair_comm]

private lemma unsignedDir_sub_comm (x y : Fin 4 → ℕ) :
    unsignedDir (fun i ↦ (x i : ℤ) - (y i : ℤ)) =
      unsignedDir (fun i ↦ (y i : ℤ) - (x i : ℤ)) := by
  rw [show (fun i ↦ (x i : ℤ) - (y i : ℤ)) = -(fun i ↦ (y i : ℤ) - (x i : ℤ)) by
    ext i; simp, unsignedDir_neg]

private lemma unsignedDir_eq_iff {u w : Fin 4 → ℤ} :
    unsignedDir u = unsignedDir w ↔ u = w ∨ u = -w := by
  rw [unsignedDir_def, unsignedDir_def]
  exact ⟨fun heq ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (heq ▸ Finset.mem_insert_self u {-u} : u ∈ ({w, -w} : Finset (Fin 4 → ℤ))),
    fun h ↦ h.elim (fun h1 ↦ h1 ▸ rfl) (fun h2 ↦ by rw [h2, neg_neg, Finset.pair_comm])⟩

private def edgeDir (e : Finset (Fin 4 → ℕ)) : Finset (Fin 4 → ℤ) :=
  ((e ×ˢ e).image (fun p i ↦ (p.2 i : ℤ) - (p.1 i : ℤ))).erase 0

private lemma edgeDir_pair {t t' : Fin 4 → ℕ} (hne : t ≠ t') :
    edgeDir {t, t'} = unsignedDir (fun i ↦ (t' i : ℤ) - (t i : ℤ)) := by
  have hz0 : (fun i ↦ (t' i : ℤ) - (t i : ℤ)) ≠ 0 := fun h0 ↦
    hne (funext fun i ↦ by have : (t' i : ℤ) - (t i : ℤ) = 0 := congrFun h0 i; omega)
  ext w; rw [edgeDir, Finset.mem_erase, Finset.mem_image, unsignedDir_def, Finset.mem_insert,
    Finset.mem_singleton]; constructor
  · rintro ⟨hw0, ⟨x, y⟩, hp, rfl⟩
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨rfl | rfl, rfl | rfl⟩
    · exact absurd (by ext i; simp) hw0
    · exact Or.inl rfl
    · exact Or.inr (by ext i; simp)
    · exact absurd (by ext i; simp) hw0
  · rintro (rfl | rfl)
    · exact ⟨hz0, (t, t'), Finset.mem_product.mpr ⟨by simp, by simp⟩, rfl⟩
    · exact ⟨neg_ne_zero.mpr hz0, (t', t), Finset.mem_product.mpr ⟨by simp, by simp⟩,
        by ext i; simp⟩

private lemma multisetCount_le_card_collisionEdges_filter {h : ℕ} {v z : Fin 4 → ℤ}
    (hz : z ∈ activeRelFinset h v) :
    multisetCount (h - relDeg z) ≤
      ((collisionEdges h v).filter (fun e ↦ edgeDir e = unsignedDir z)).card := by
  obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
  let pairOf : (Fin 4 → ℕ) → Finset (Fin 4 → ℕ) :=
    fun γ ↦ {fun i ↦ γ i + negPart z i, fun i ↦ γ i + posPart z i}
  rw [← card_repSimplex]
  refine Finset.card_le_card_of_injOn pairOf (fun γ hγ ↦ ?_) (fun γ₁ _ γ₂ _ heq ↦ ?_)
  · let t : Fin 4 → ℕ := fun i ↦ γ i + negPart z i
    let t' : Fin 4 → ℕ := fun i ↦ γ i + posPart z i
    have hdiff : ∀ i, (t' i : ℤ) - (t i : ℤ) = z i := fun i ↦ by
      have := posPart_sub_negPart z i; simp only [t, t']; omega
    have hne : t ≠ t' := fun h ↦ hz0 (funext fun i ↦ by
      have := congrFun h.symm i; have := hdiff i; change z i = 0; omega)
    have heval : repEval v t = repEval v t' := sub_eq_zero.mp (by
      rw [repEval_def, repEval_def, ← Finset.sum_sub_distrib, ← neg_zero,
        ← (mem_relLattice_iff.mp hzL).2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hdiff i]; ring)
    refine Finset.mem_filter.mpr ⟨mem_collisionEdges.mpr ⟨fun x hx ↦ ?_, Finset.card_pair hne,
      fun x hx y hy ↦ by
        simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | rfl | exact heval | exact heval.symm⟩,
      by rw [edgeDir_pair hne, show (fun i ↦ (t' i : ℤ) - (t i : ℤ)) = z from funext hdiff]⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [mem_repSimplex, Finset.sum_add_distrib, mem_repSimplex.mp hγ,
        sum_negPart_eq_relDeg (mem_relLattice_iff.mp hzL).1, Nat.sub_add_cancel hdeg]
    · rw [Finset.mem_singleton.mp hx, mem_repSimplex, Finset.sum_add_distrib,
        mem_repSimplex.mp hγ, (relDeg_def z).symm, Nat.sub_add_cancel hdeg]
  · have hmem : (fun i ↦ γ₁ i + negPart z i) ∈ pairOf γ₂ := heq ▸ Finset.mem_insert_self _ _
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact funext fun i ↦ by have := congrFun h1 i; omega
    · have hmem' : (fun i ↦ γ₁ i + posPart z i) ∈ pairOf γ₂ :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with h3 | h4
      · exact absurd (funext fun i ↦ by
          have := congrFun h2 i; have := congrFun h3 i
          have := posPart_sub_negPart z i; change z i = 0; omega) hz0
      · exact funext fun i ↦ by have := congrFun h4 i; omega

private lemma triple_edges_spec {h : ℕ} {v : Fin 4 → ℤ}
    (hmin : ∀ z ∈ relLattice v, z ≠ 0 → h < 2 * relDeg z)
    {t₁ t₂ t₃ : Fin 4 → ℕ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (hT : ({t₁, t₂, t₃} : Finset (Fin 4 → ℕ)) ∈ tripleFibers h v) :
    (fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)) ∈ activeRelFinset h v ∧
    (fun i ↦ (t₃ i : ℤ) - (t₁ i : ℤ)) ∈ activeRelFinset h v ∧
    (fun i ↦ (t₃ i : ℤ) - (t₂ i : ℤ)) ∈ activeRelFinset h v ∧
    unsignedDir (fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)) ≠
      unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₁ i : ℤ)) ∧
    unsignedDir (fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)) ≠
      unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₂ i : ℤ)) ∧
    unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₁ i : ℤ)) ≠
      unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₂ i : ℤ)) := by
  obtain ⟨hTsub, _, hTconst⟩ := mem_tripleFibers.mp hT
  have hmem : ∀ {x y : Fin 4 → ℕ}, x ∈ ({t₁, t₂, t₃} : Finset _) → y ∈ ({t₁, t₂, t₃} : Finset _) →
      x ≠ y → (fun i ↦ (y i : ℤ) - (x i : ℤ)) ∈ activeRelFinset h v := fun {x y} hx hy hne ↦ by
    refine mem_activeRelFinset.mpr ⟨mem_relLattice_iff.mpr ⟨by
      simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, mem_repSimplex.mp (hTsub hx),
        mem_repSimplex.mp (hTsub hy), sub_self], ?_⟩, fun h0 ↦ hne (funext fun i ↦ by
        have : (y i : ℤ) - (x i : ℤ) = 0 := congrFun h0 i; omega),
      (relDeg_def _).trans_le ((Finset.sum_le_sum fun i _ ↦ by
        rw [posPart_def]; omega).trans_eq (mem_repSimplex.mp (hTsub hy)))⟩
    have hc := hTconst y hy x hx; rw [repEval_def, repEval_def] at hc
    simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc
  have hdir_ne : ∀ {x y z' : Fin 4 → ℕ}, x ∈ ({t₁, t₂, t₃} : Finset _) →
      y ∈ ({t₁, t₂, t₃} : Finset _) → z' ∈ ({t₁, t₂, t₃} : Finset _) →
      x ≠ y → x ≠ z' → y ≠ z' →
      unsignedDir (fun i ↦ (y i : ℤ) - (x i : ℤ)) ≠
        unsignedDir (fun i ↦ (z' i : ℤ) - (x i : ℤ)) := by
    intro x y z' hx hy hz' hxy hxz hyz heq
    rcases unsignedDir_eq_iff.mp heq with h1 | h2
    · exact hyz (funext fun i ↦ by have := congrFun h1 i; omega)
    · let u : Fin 4 → ℤ := fun i ↦ (y i : ℤ) - (x i : ℤ)
      obtain ⟨huL, hu0, _⟩ := mem_activeRelFinset.mp (hmem hx hy hxy)
      have h2u : (fun i ↦ (y i : ℤ) - (z' i : ℤ)) = (2 : ℤ) • u := funext fun i ↦ by
        have hi := congrFun h2 i
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, u] at hi ⊢; omega
      have h2deg := (mem_activeRelFinset.mp (h2u ▸ hmem hz' hy hyz.symm)).2.2
      rw [relDeg_smul (2 : ℤ) (mem_relLattice_iff.mp huL).1] at h2deg
      have := hmin u huL hu0; change 2 * relDeg u ≤ h at h2deg; omega
  refine ⟨hmem (by simp) (by simp) h12, hmem (by simp) (by simp) h13,
    hmem (by simp) (by simp) h23, hdir_ne (by simp) (by simp) (by simp) h12 h13 h23, ?_, ?_⟩
  · rw [unsignedDir_sub_comm t₂ t₁]
    exact hdir_ne (by simp) (by simp) (by simp) h12.symm h23 h13
  · rw [unsignedDir_sub_comm t₃ t₁, unsignedDir_sub_comm t₃ t₂]
    exact hdir_ne (by simp) (by simp) (by simp) h13.symm h23.symm h12

private lemma triple_dirs_sub_and_card {h : ℕ} {v u₁ u₂ u₃ : Fin 4 → ℤ}
    (h1 : u₁ ∈ activeRelFinset h v) (h2 : u₂ ∈ activeRelFinset h v)
    (h3 : u₃ ∈ activeRelFinset h v)
    (h12 : unsignedDir u₁ ≠ unsignedDir u₂) (h13 : unsignedDir u₁ ≠ unsignedDir u₃)
    (h23 : unsignedDir u₂ ≠ unsignedDir u₃) :
    ({unsignedDir u₁, unsignedDir u₂, unsignedDir u₃} : Finset _) ⊆ unsignedActiveDirs h v ∧
    ({unsignedDir u₁, unsignedDir u₂, unsignedDir u₃} : Finset _).card = 3 :=
  ⟨fun _ hd ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> exact mem_unsignedActiveDirs.mpr ⟨_, by assumption, rfl⟩,
    by rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]⟩

/-- Fiber-size and degree-`(h - 2)` direction bound: under `0 < a < b`,
`Nat.gcd (Nat.gcd a b) D = 1`, `7 ≤ h`, and `defect h (fourSet a b D) ≤ 19` (generalizing the
paper's `0 < defect h A ≤ 19` and `b < D` hypotheses), every representation fiber has at most `3`
points and at most `1` unsigned active direction has degree `h - 2`. -/
theorem lemma_fibers {a b D h : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 7 ≤ h)
    (hsmall : defect h (fourSet a b D) ≤ 19) :
    (∀ s : ℤ, (repFiber h (fourVec a b D) s).card ≤ 3) ∧
    ((unsignedActiveDirs h (fourVec a b D)).filter (fun d ↦ dirDeg d = h - 2)).card ≤ 1 := by
  classical
  set v := fourVec a b D
  obtain ⟨hmin_deg, _, hdirs⟩ := lemma_short ha hab hgcd hh hsmall
  have hmin : ∀ z ∈ relLattice v, z ≠ 0 → h < 2 * relDeg z := fun z hzL hz0 ↦ by
    have := hmin_deg z hzL hz0; omega
  have htools := fibers_with_few_active_directions hmin hdirs
  have hfib : ∀ s : ℤ, (repFiber h v s).card ≤ 3 := htools.2.1
  refine ⟨hfib, ?_⟩; by_contra hgt
  obtain ⟨d₁, hd₁, d₂, hd₂, hdne⟩ := Finset.one_lt_card.mp (by omega :
    1 < ((unsignedActiveDirs h v).filter (fun d ↦ dirDeg d = h - 2)).card)
  obtain ⟨z₁, hz₁, rfl⟩ := mem_unsignedActiveDirs.mp (Finset.mem_filter.mp hd₁).1
  obtain ⟨z₂, hz₂, rfl⟩ := mem_unsignedActiveDirs.mp (Finset.mem_filter.mp hd₂).1
  have hz₁_deg : relDeg z₁ = h - 2 := by
    rw [← dirDeg_unsignedDir (mem_activeRelFinset.mp hz₁).1, (Finset.mem_filter.mp hd₁).2]
  have hz₂_deg : relDeg z₂ = h - 2 := by
    rw [← dirDeg_unsignedDir (mem_activeRelFinset.mp hz₂).1, (Finset.mem_filter.mp hd₂).2]
  set E₁ := (collisionEdges h v).filter (fun e ↦ edgeDir e = unsignedDir z₁)
  set E₂ := (collisionEdges h v).filter (fun e ↦ edgeDir e = unsignedDir z₂)
  set E := (collisionEdges h v).filter
    (fun e ↦ edgeDir e = unsignedDir z₁ ∨ edgeDir e = unsignedDir z₂)
  have hE_ge : 20 ≤ E.card := by
    have hE_eq : E = E₁ ∪ E₂ := by ext e; simp [E, E₁, E₂, and_or_left]
    have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦
      hdne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have h1 := multisetCount_le_card_collisionEdges_filter hz₁
    have h2 := multisetCount_le_card_collisionEdges_filter hz₂
    rw [hz₁_deg, show h - (h - 2) = 2 by omega, multisetCount_two] at h1
    rw [hz₂_deg, show h - (h - 2) = 2 by omega, multisetCount_two] at h2
    change 10 ≤ E₁.card at h1; change 10 ≤ E₂.card at h2
    rw [hE_eq, Finset.card_union_of_disjoint hdisj]; omega
  -- Every triple fiber uses three distinct edge directions, so at least one edge lies outside `E`.
  have hex_out : ∀ T ∈ tripleFibers h v, ∃ e ∈ collisionEdges h v \ E, e ⊆ T := by
    intro T hT; obtain ⟨hTsub, hTcard, hTconst⟩ := mem_tripleFibers.mp hT
    obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
    obtain ⟨_, _, _, hne12, hne13, hne23⟩ := triple_edges_spec hmin h12 h13 h23 hT
    by_contra hnone; push Not at hnone
    have hin : ∀ {x y : Fin 4 → ℕ}, x ∈ ({t₁, t₂, t₃} : Finset _) →
        y ∈ ({t₁, t₂, t₃} : Finset _) → x ≠ y →
        unsignedDir (fun i ↦ (y i : ℤ) - (x i : ℤ)) = unsignedDir z₁ ∨
        unsignedDir (fun i ↦ (y i : ℤ) - (x i : ℤ)) = unsignedDir z₂ := by
      intro x y hx hy hxy
      have hsub : ({x, y} : Finset (Fin 4 → ℕ)) ⊆ {t₁, t₂, t₃} := fun t ht ↦
        (Finset.mem_insert.mp ht).elim (· ▸ hx) (fun ht' ↦ Finset.mem_singleton.mp ht' ▸ hy)
      have hcol : ({x, y} : Finset (Fin 4 → ℕ)) ∈ collisionEdges h v :=
        mem_collisionEdges.mpr ⟨hsub.trans hTsub, Finset.card_pair hxy,
          fun a ha b hb ↦ hTconst a (hsub ha) b (hsub hb)⟩
      have hmemE : ({x, y} : Finset (Fin 4 → ℕ)) ∈ E := by
        by_contra hnot; exact hnone _ (Finset.mem_sdiff.mpr ⟨hcol, hnot⟩) hsub
      have hd := (Finset.mem_filter.mp hmemE).2; rwa [edgeDir_pair hxy] at hd
    rcases hin (by simp) (by simp) h12 with h1 | h1 <;>
      rcases hin (by simp) (by simp) h13 with h2 | h2 <;>
      rcases hin (by simp) (by simp) h23 with h3 | h3 <;>
      first | exact hne12 (h1.trans h2.symm) | exact hne13 (h1.trans h3.symm) |
        exact hne23 (h2.trans h3.symm)
  let outEdge : Finset (Fin 4 → ℕ) → Finset (Fin 4 → ℕ) := fun T ↦
    if hT : T ∈ tripleFibers h v then Classical.choose (hex_out T hT) else ∅
  have hT_le_sdiff : (tripleFibers h v).card ≤ (collisionEdges h v \ E).card := by
    refine Finset.card_le_card_of_injOn outEdge (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
    · have hT' : T ∈ tripleFibers h v := Finset.mem_coe.mp hT
      simp only [outEdge, hT', ↓reduceDIte, Finset.mem_coe]
      exact (Classical.choose_spec (hex_out T hT')).1
    · have hT₁' : T₁ ∈ tripleFibers h v := Finset.mem_coe.mp hT₁
      have hT₂' : T₂ ∈ tripleFibers h v := Finset.mem_coe.mp hT₂
      simp only [outEdge, hT₁', hT₂', ↓reduceDIte] at heq
      let e₁ := Classical.choose (hex_out T₁ hT₁')
      obtain ⟨he₁_mem, he₁_sub⟩ := Classical.choose_spec (hex_out T₁ hT₁')
      obtain ⟨_, he₂_sub⟩ := Classical.choose_spec (hex_out T₂ hT₂')
      have he₁_card : e₁.card = 2 := (mem_collisionEdges.mp (Finset.mem_sdiff.mp he₁_mem).1).2.1
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < e₁.card)
      have hsub_fib : ∀ {T : Finset (Fin 4 → ℕ)}, T ∈ tripleFibers h v → t₀ ∈ T →
          T = repFiber h v (repEval v t₀) := fun {T} hT ht ↦ by
        obtain ⟨hTs, hTc, hTco⟩ := mem_tripleFibers.mp hT; have := hfib (repEval v t₀)
        exact Finset.eq_of_subset_of_card_le
          (fun x hx ↦ mem_repFiber.mpr ⟨hTs hx, hTco x hx t₀ ht⟩) (by omega)
      exact (hsub_fib hT₁' (he₁_sub ht₀)).trans (hsub_fib hT₂' (he₂_sub (heq ▸ ht₀))).symm
  have hcard_sdiff : (collisionEdges h v \ E).card + E.card = (collisionEdges h v).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hdef : defect h (fourSet a b D) + (tripleFibers h v).card = (collisionEdges h v).card :=
    htools.2.2.1
  omega

end ShortRelationsAndFibers

/-! ### Uniqueness of Triangle Type and Orientation -/

section TriangleUniqueness

private def modelTri (u v : Fin 4 → ℤ) : Bool × Bool → Finset (Fin 4 → ℤ)
  | (true, true) => {0, u, v}
  | (false, false) => {0, -u, -v}
  | (true, false) => {0, u, -v}
  | (false, true) => {0, -u, v}

private lemma transHeight_le_of_triple_translate {h : ℕ} {w : Fin 4 → ℤ}
    {S : Finset (Fin 4 → ℤ)} (hS : S.Nonempty) (hsum : ∀ s ∈ S, ∑ i, s i = 0)
    {T : Finset (Fin 4 → ℕ)} (hT : T ∈ tripleFibers h w)
    {t₀ : Fin 4 → ℤ} (himg : T.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) = S.image (t₀ + ·)) :
    transHeight S ≤ (h : ℤ) :=
  (mem_repSimplex_add_iff_transHeight_le hS hsum).mp ⟨t₀, fun _ hs ↦ by
    obtain ⟨t, htT, ht_eq⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem _ hs)
    exact ⟨t, (mem_tripleFibers.mp hT).1 htT, ht_eq⟩⟩

private lemma translate_eq_of_same_model {T₁ T₂ : Finset (Fin 4 → ℕ)} {S : Finset (Fin 4 → ℤ)}
    {c₁ c₂ : Fin 4 → ℤ}
    (h₁ : T₁.image (fun t i ↦ (t i : ℤ)) = S.image (c₁ + ·))
    (h₂ : T₂.image (fun t i ↦ (t i : ℤ)) = S.image (c₂ + ·)) :
    ∃ t₀ : Fin 4 → ℤ,
      T₂.image (fun t i ↦ (t i : ℤ)) = T₁.image (fun t i ↦ t₀ i + (t i : ℤ)) := by
  refine ⟨c₂ - c₁, ?_⟩
  have hstep : T₁.image (fun t i ↦ (c₂ - c₁) i + (t i : ℤ)) =
      (T₁.image (fun t i ↦ (t i : ℤ))).image ((c₂ - c₁) + ·) := by rw [Finset.image_image]; rfl
  rw [hstep, h₁, Finset.image_image, h₂]
  exact Finset.image_congr fun _ _ ↦ by
    ext i; simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]; ring

private lemma triple_translate_of_shared_vertex {p q r : Fin 4 → ℕ} {u v : Fin 4 → ℤ}
    (hq : unsignedDir (fun i ↦ (q i : ℤ) - (p i : ℤ)) = unsignedDir u)
    (hr : unsignedDir (fun i ↦ (r i : ℤ) - (p i : ℤ)) = unsignedDir v) :
    ∃ k : Bool × Bool, ∃ c : Fin 4 → ℤ,
      ({p, q, r} : Finset (Fin 4 → ℕ)).image (fun t i ↦ (t i : ℤ)) =
        (modelTri u v k).image (c + ·) := by
  let c : Fin 4 → ℤ := fun i ↦ (p i : ℤ)
  have haux : ∀ {a b : Fin 4 → ℤ},
      (fun i ↦ (q i : ℤ) - (p i : ℤ)) = a → (fun i ↦ (r i : ℤ) - (p i : ℤ)) = b →
      ({p, q, r} : Finset (Fin 4 → ℕ)).image (fun t i ↦ (t i : ℤ)) =
        ({0, a, b} : Finset (Fin 4 → ℤ)).image (c + ·) := fun {a b} ha hb ↦ by
    have hq' : c + a = fun i ↦ (q i : ℤ) :=
      funext fun i ↦ by have := congrFun ha i; simp only [c, Pi.add_apply]; omega
    have hr' : c + b = fun i ↦ (r i : ℤ) :=
      funext fun i ↦ by have := congrFun hb i; simp only [c, Pi.add_apply]; omega
    have hp' : c + 0 = fun i ↦ (p i : ℤ) := by ext i; simp [c]
    simp only [Finset.image_insert, Finset.image_singleton, hp', hq', hr']
  rcases unsignedDir_eq_iff.mp hq with hq' | hq' <;>
    rcases unsignedDir_eq_iff.mp hr with hr' | hr'
  · exact ⟨(true, true), c, haux hq' hr'⟩
  · exact ⟨(true, false), c, haux hq' hr'⟩
  · exact ⟨(false, true), c, haux hq' hr'⟩
  · exact ⟨(false, false), c, haux hq' hr'⟩

private lemma triple_translate_of_two_dirs {t₁ t₂ t₃ : Fin 4 → ℕ} {u v : Fin 4 → ℤ}
    (hdne : unsignedDir u ≠ unsignedDir v)
    (hu : unsignedDir u ∈ ({unsignedDir (fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)),
      unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₁ i : ℤ)),
      unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₂ i : ℤ))} : Finset _))
    (hv : unsignedDir v ∈ ({unsignedDir (fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)),
      unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₁ i : ℤ)),
      unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₂ i : ℤ))} : Finset _)) :
    ∃ k : Bool × Bool, ∃ c : Fin 4 → ℤ,
      ({t₁, t₂, t₃} : Finset (Fin 4 → ℕ)).image (fun t i ↦ (t i : ℤ)) =
        (modelTri u v k).image (c + ·) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact absurd (hu.trans hv.symm) hdne
  · exact triple_translate_of_shared_vertex hu.symm hv.symm
  · rw [Finset.insert_comm t₁ t₂]
    exact triple_translate_of_shared_vertex ((unsignedDir_sub_comm t₁ t₂).trans hu.symm) hv.symm
  · rw [Finset.pair_comm t₂ t₃]; exact triple_translate_of_shared_vertex hu.symm hv.symm
  · exact absurd (hu.trans hv.symm) hdne
  · rw [Finset.pair_comm t₂ t₃, Finset.insert_comm t₁ t₃]
    exact triple_translate_of_shared_vertex
      ((unsignedDir_sub_comm t₁ t₃).trans hu.symm) ((unsignedDir_sub_comm t₂ t₃).trans hv.symm)
  · rw [Finset.insert_comm t₁ t₂, Finset.pair_comm t₁ t₃]
    exact triple_translate_of_shared_vertex hu.symm ((unsignedDir_sub_comm t₁ t₂).trans hv.symm)
  · rw [Finset.insert_comm t₁ t₂, Finset.pair_comm t₁ t₃, Finset.insert_comm t₂ t₃]
    exact triple_translate_of_shared_vertex
      ((unsignedDir_sub_comm t₂ t₃).trans hu.symm) ((unsignedDir_sub_comm t₁ t₃).trans hv.symm)
  · exact absurd (hu.trans hv.symm) hdne

private lemma two_mul_lt_transHeight_add_of_ne {h : ℕ} {w u v : Fin 4 → ℤ}
    (hh : 7 ≤ h) (hmin_deg : ∀ z ∈ relLattice w, z ≠ 0 → h - 2 ≤ relDeg z)
    (huL : u ∈ relLattice w) (hvL : v ∈ relLattice w) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hdne : unsignedDir u ≠ unsignedDir v) :
    ∀ k₁ k₂ : Bool × Bool, k₁ ≠ k₂ →
      2 * (h : ℤ) < transHeight (modelTri u v k₁) + transHeight (modelTri u v k₂) := by
  have hu_sum := (mem_relLattice_iff.mp huL).1; have hv_sum := (mem_relLattice_iff.mp hvL).1
  have hnu_sum : ∑ i, (-u) i = 0 := by simp [hu_sum]
  have hnv_sum : ∑ i, (-v) i = 0 := by simp [hv_sum]
  have hdu := hmin_deg u huL hu0; have hdv := hmin_deg v hvL hv0
  have hduv := hmin_deg (u - v) ((relLattice w).sub_mem huL hvL)
    fun h0 ↦ hdne (unsignedDir_eq_iff.mpr (Or.inl (sub_eq_zero.mp h0)))
  have hdupv := hmin_deg (u + v) ((relLattice w).add_mem huL hvL)
    fun h0 ↦ hdne (unsignedDir_eq_iff.mpr (Or.inr (eq_neg_of_add_eq_zero_left h0)))
  have h01 : 2 * (h : ℤ) < transHeight {0, u, v} + transHeight {0, -u, -v} := by
    rw [triangle_height_sum hu_sum hv_sum]; omega
  have h23 : 2 * (h : ℤ) < transHeight {0, u, -v} + transHeight {0, -u, v} := by
    have h1 := triangle_height_sum hu_sum hnv_sum
    rw [neg_neg, sub_neg_eq_add, relDeg_neg hv_sum] at h1; omega
  have h02 : 2 * (h : ℤ) < transHeight {0, u, v} + transHeight {0, u, -v} := by
    have := transHeight_add_transHeight_neg_snd hu_sum hv_sum; omega
  have h03 : 2 * (h : ℤ) < transHeight {0, u, v} + transHeight {0, -u, v} := by
    have h1 := transHeight_add_transHeight_neg_snd hv_sum hu_sum
    rw [Finset.pair_comm v u, Finset.pair_comm v (-u)] at h1; omega
  have h13 : 2 * (h : ℤ) < transHeight {0, -u, -v} + transHeight {0, -u, v} := by
    have h1 := transHeight_add_transHeight_neg_snd hnu_sum hnv_sum
    rw [neg_neg, relDeg_neg hu_sum, relDeg_neg hv_sum] at h1; omega
  have h12 : 2 * (h : ℤ) < transHeight {0, -u, -v} + transHeight {0, u, -v} := by
    have h1 := transHeight_add_transHeight_neg_snd hnv_sum hnu_sum
    rw [neg_neg, relDeg_neg hu_sum, relDeg_neg hv_sum,
      Finset.pair_comm (-v) (-u), Finset.pair_comm (-v) u] at h1; omega
  intro k₁ k₂ hne
  match k₁, k₂ with
  | (true, true), (true, true) | (false, false), (false, false)
  | (true, false), (true, false) | (false, true), (false, true) => exact absurd rfl hne
  | (true, true), (false, false) => exact h01
  | (false, false), (true, true) => rw [add_comm]; exact h01
  | (true, true), (true, false) => exact h02
  | (true, false), (true, true) => rw [add_comm]; exact h02
  | (true, true), (false, true) => exact h03
  | (false, true), (true, true) => rw [add_comm]; exact h03
  | (false, false), (true, false) => exact h12
  | (true, false), (false, false) => rw [add_comm]; exact h12
  | (false, false), (false, true) => exact h13
  | (false, true), (false, false) => rw [add_comm]; exact h13
  | (true, false), (false, true) => exact h23
  | (false, true), (true, false) => rw [add_comm]; exact h23

/-- Uniqueness of triangle type and orientation: under `0 < a < b`,
`Nat.gcd (Nat.gcd a b) D = 1`, `7 ≤ h`, and `defect h (fourSet a b D) ≤ 19` (generalizing the
paper's `0 < defect h A ≤ 19` and `b < D` hypotheses), any two triple fibers at degree `h` are
integer translates of one another. -/
theorem lemma_triangle {a b D h : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 7 ≤ h)
    (hsmall : defect h (fourSet a b D) ≤ 19) :
    ∀ T₁ ∈ tripleFibers h (fourVec a b D), ∀ T₂ ∈ tripleFibers h (fourVec a b D),
      ∃ t₀ : Fin 4 → ℤ,
        T₂.image (fun t i ↦ (t i : ℤ)) = T₁.image (fun t i ↦ t₀ i + (t i : ℤ)) := by
  set w := fourVec a b D
  obtain ⟨hmin_deg, _, hdirs⟩ := lemma_short ha hab hgcd hh hsmall
  have hmin : ∀ z ∈ relLattice w, z ≠ 0 → h < 2 * relDeg z := fun z hzL hz0 ↦ by
    have := hmin_deg z hzL hz0; omega
  intro T₁ hT₁ T₂ hT₂
  obtain ⟨t₁, t₂, t₃, ht12, ht13, ht23, rfl⟩ :=
    Finset.card_eq_three.mp (mem_tripleFibers.mp hT₁).2.1
  obtain ⟨s₁, s₂, s₃, hs12, hs13, hs23, rfl⟩ :=
    Finset.card_eq_three.mp (mem_tripleFibers.mp hT₂).2.1
  obtain ⟨hu₁, hu₂, hu₃, hdu12, hdu13, hdu23⟩ := triple_edges_spec hmin ht12 ht13 ht23 hT₁
  obtain ⟨hw₁, hw₂, hw₃, hdw12, hdw13, hdw23⟩ := triple_edges_spec hmin hs12 hs13 hs23 hT₂
  obtain ⟨hD₁_sub, hD₁_card⟩ := triple_dirs_sub_and_card hu₁ hu₂ hu₃ hdu12 hdu13 hdu23
  obtain ⟨hD₂_sub, hD₂_card⟩ := triple_dirs_sub_and_card hw₁ hw₂ hw₃ hdw12 hdw13 hdw23
  set D₁ : Finset (Finset (Fin 4 → ℤ)) :=
    {unsignedDir (fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)),
     unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₁ i : ℤ)),
     unsignedDir (fun i ↦ (t₃ i : ℤ) - (t₂ i : ℤ))}
  set D₂ : Finset (Finset (Fin 4 → ℤ)) :=
    {unsignedDir (fun i ↦ (s₂ i : ℤ) - (s₁ i : ℤ)),
     unsignedDir (fun i ↦ (s₃ i : ℤ) - (s₁ i : ℤ)),
     unsignedDir (fun i ↦ (s₃ i : ℤ) - (s₂ i : ℤ))}
  have hinter_ge : 2 ≤ (D₁ ∩ D₂).card := by
    have := (Finset.card_le_card (Finset.union_subset hD₁_sub hD₂_sub)).trans hdirs
    have := Finset.card_union_add_card_inter D₁ D₂; omega
  obtain ⟨d₁, hd₁, d₂, hd₂, hdne⟩ := Finset.one_lt_card.mp (by omega : 1 < (D₁ ∩ D₂).card)
  obtain ⟨hd₁_1, hd₁_2⟩ := Finset.mem_inter.mp hd₁; obtain ⟨hd₂_1, hd₂_2⟩ := Finset.mem_inter.mp hd₂
  obtain ⟨u, hu_act, rfl⟩ := mem_unsignedActiveDirs.mp (hD₁_sub hd₁_1)
  obtain ⟨v, hv_act, rfl⟩ := mem_unsignedActiveDirs.mp (hD₁_sub hd₂_1)
  obtain ⟨huL, hu0, _⟩ := mem_activeRelFinset.mp hu_act
  obtain ⟨hvL, hv0, _⟩ := mem_activeRelFinset.mp hv_act
  obtain ⟨k₁, c₁, hk₁⟩ := triple_translate_of_two_dirs hdne hd₁_1 hd₂_1
  obtain ⟨k₂, c₂, hk₂⟩ := triple_translate_of_two_dirs hdne hd₁_2 hd₂_2
  by_cases hkeq : k₁ = k₂
  · subst hkeq; exact translate_eq_of_same_model hk₁ hk₂
  · exfalso
    have hM_ne : ∀ k : Bool × Bool, (modelTri u v k).Nonempty := fun ⟨a, b⟩ ↦ by
      cases a <;> cases b <;> exact ⟨0, by simp [modelTri]⟩
    have hM_sum : ∀ k : Bool × Bool, ∀ s ∈ modelTri u v k, ∑ i, s i = 0 := fun ⟨a, b⟩ s hs ↦ by
      have hu_sum := (mem_relLattice_iff.mp huL).1; have hv_sum := (mem_relLattice_iff.mp hvL).1
      cases a <;> cases b <;>
        (simp only [modelTri, Finset.mem_insert, Finset.mem_singleton] at hs
         rcases hs with rfl | rfl | rfl <;> simp [hu_sum, hv_sum])
    have := transHeight_le_of_triple_translate (hM_ne k₁) (hM_sum k₁) hT₁ hk₁
    have := transHeight_le_of_triple_translate (hM_ne k₂) (hM_sum k₂) hT₂ hk₂
    have := two_mul_lt_transHeight_add_of_ne hh hmin_deg huL hvL hu0 hv0 hdne k₁ k₂ hkeq
    omega

end TriangleUniqueness

/-! ### Small-Defect Counting Proposition -/

section SmallDefectCounting

/-- Small-defect counting: for `0 < a < b` with
`Nat.gcd (Nat.gcd a b) D = 1`, `7 ≤ h`, and `defect h (fourSet a b D) ≤ 19` (generalizing the
paper's `b < D` hypothesis), every unsigned active direction has degree `h - 2`, `h - 1`, or `h`,
with counts `ε, b₀, c` satisfying `ε ≤ 1`, `ε + b₀ + c ≤ 4`, fibers of size at most `3`,
`defect h (fourSet a b D) + T = 10 * ε + 4 * b₀ + c`, `T ∈ {0, 1, 4}`, `0 < T → 3 ≤ ε + b₀ + c`,
and `T = 4 → 3 ≤ ε + b₀`. -/
theorem prop_small_defect_counting {a b D h : ℕ} (ha : 0 < a) (hab : a < b)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hh : 7 ≤ h)
    (hsmall : defect h (fourSet a b D) ≤ 19) :
    let dirs := unsignedActiveDirs h (fourVec a b D)
    let ε := (dirs.filter (fun d ↦ dirDeg d = h - 2)).card
    let b₀ := (dirs.filter (fun d ↦ dirDeg d = h - 1)).card
    let c := (dirs.filter (fun d ↦ dirDeg d = h)).card
    let T := (tripleFibers h (fourVec a b D)).card
    (∀ d ∈ dirs, dirDeg d = h - 2 ∨ dirDeg d = h - 1 ∨ dirDeg d = h) ∧
    dirs.card = ε + b₀ + c ∧
    (ε ≤ 1 ∧ ε + b₀ + c ≤ 4) ∧
    (∀ s : ℤ, (repFiber h (fourVec a b D) s).card ≤ 3) ∧
    defect h (fourSet a b D) + T = 10 * ε + 4 * b₀ + c ∧
    (T = 0 ∨ T = 1 ∨ T = 4) ∧
    (0 < T → 3 ≤ ε + b₀ + c) ∧
    (T = 4 → 3 ≤ ε + b₀) := by
  set v := fourVec a b D
  let dirs := unsignedActiveDirs h v
  let D₂ := dirs.filter (fun d ↦ dirDeg d = h - 2)
  let D₁ := dirs.filter (fun d ↦ dirDeg d = h - 1)
  let D₀ := dirs.filter (fun d ↦ dirDeg d = h)
  obtain ⟨hmin_deg, _, hdirs_le4⟩ := lemma_short ha hab hgcd hh hsmall
  obtain ⟨hfib, hε⟩ := lemma_fibers ha hab hgcd hh hsmall
  have hmin : ∀ z ∈ relLattice v, z ≠ 0 → h < 2 * relDeg z := fun z hzL hz0 ↦ by
    have := hmin_deg z hzL hz0; omega
  have htools := fibers_with_few_active_directions hmin hdirs_le4
  have hdeg_cases : ∀ d ∈ dirs, dirDeg d = h - 2 ∨ dirDeg d = h - 1 ∨ dirDeg d = h := fun d hd ↦ by
    obtain ⟨z, hz, rfl⟩ := mem_unsignedActiveDirs.mp hd
    obtain ⟨hzL, hz0, hzdeg⟩ := mem_activeRelFinset.mp hz
    rw [dirDeg_unsignedDir hzL]; have := hmin_deg z hzL hz0; omega
  have hdirs_union : dirs = D₂ ∪ (D₁ ∪ D₀) := by
    ext d; simp only [D₂, D₁, D₀, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hd ↦ ?_, fun h ↦ by rcases h with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ <;> exact hd⟩
    rcases hdeg_cases d hd with h2 | h1 | h0
    · exact Or.inl ⟨hd, h2⟩
    · exact Or.inr (Or.inl ⟨hd, h1⟩)
    · exact Or.inr (Or.inr ⟨hd, h0⟩)
  have hdisj_10 : Disjoint D₁ D₀ := Finset.disjoint_left.mpr fun _ h1 h0 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h0).2; omega
  have hdisj_21 : Disjoint D₂ D₁ := Finset.disjoint_left.mpr fun _ h2 h1 ↦ by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
  have hdisj_2_10 : Disjoint D₂ (D₁ ∪ D₀) := Finset.disjoint_left.mpr fun _ h2 h10 ↦ by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h10 with h1 | h0 <;> have := (Finset.mem_filter.mp ‹_›).2 <;> omega
  have hcard_eq : dirs.card = D₂.card + D₁.card + D₀.card := by
    rw [hdirs_union, Finset.card_union_of_disjoint hdisj_2_10,
      Finset.card_union_of_disjoint hdisj_10, add_assoc]
  have hcount : defect h (fourSet a b D) + (tripleFibers h v).card =
      10 * D₂.card + 4 * D₁.card + D₀.card := by
    have hsum_deg : ∀ k m : ℕ, multisetCount (h - k) = m →
        ∑ d ∈ dirs.filter (fun d ↦ dirDeg d = k), multisetCount (h - dirDeg d) =
          m * (dirs.filter (fun d ↦ dirDeg d = k)).card := fun k m hm ↦ by
      rw [Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2, hm],
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [htools.2.2.1, htools.2.2.2]; change ∑ d ∈ dirs, multisetCount (h - dirDeg d) = _
    rw [hdirs_union, Finset.sum_union hdisj_2_10, Finset.sum_union hdisj_10,
      hsum_deg (h - 2) 10 (by rw [show h - (h - 2) = 2 by omega, multisetCount_two]),
      hsum_deg (h - 1) 4 (by rw [show h - (h - 1) = 1 by omega, multisetCount_one]),
      hsum_deg h 1 (by rw [Nat.sub_self, multisetCount_zero]), one_mul, add_assoc]
  refine ⟨hdeg_cases, hcard_eq, ⟨hε, hcard_eq ▸ hdirs_le4⟩, hfib, hcount, ?_⟩
  by_cases hT0 : (tripleFibers h v).card = 0
  · exact ⟨Or.inl hT0, fun _ ↦ by omega, fun _ ↦ by omega⟩
  obtain ⟨T₀, hT₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hT0)
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ :=
    Finset.card_eq_three.mp (mem_tripleFibers.mp hT₀).2.1
  obtain ⟨hu_act, hw_act, hu₃_act, hd12, hd13, hd23⟩ :=
    triple_edges_spec hmin h12 h13 h23 hT₀
  set u : Fin 4 → ℤ := fun i ↦ (t₂ i : ℤ) - (t₁ i : ℤ)
  set w : Fin 4 → ℤ := fun i ↦ (t₃ i : ℤ) - (t₁ i : ℤ)
  set u₃ : Fin 4 → ℤ := fun i ↦ (t₃ i : ℤ) - (t₂ i : ℤ)
  obtain ⟨huL, hu0, _⟩ := mem_activeRelFinset.mp hu_act
  obtain ⟨hwL, hw0, _⟩ := mem_activeRelFinset.mp hw_act
  obtain ⟨hu₃L, _, _⟩ := mem_activeRelFinset.mp hu₃_act
  have huw : u ≠ w := fun heq ↦ hd12 (by rw [heq])
  obtain ⟨htri_sub, htri_card⟩ := triple_dirs_sub_and_card hu_act hw_act hu₃_act hd12 hd13 hd23
  let triDirs : Finset (Finset (Fin 4 → ℤ)) := {unsignedDir u, unsignedDir w, unsignedDir u₃}
  have hge3 : 3 ≤ D₂.card + D₁.card + D₀.card := by
    rw [← hcard_eq, ← htri_card]; exact Finset.card_le_card htri_sub
  have hT₀_img : ({t₁, t₂, t₃} : Finset (Fin 4 → ℕ)).image (fun t i ↦ (t i : ℤ)) =
      ({0, u, w} : Finset (Fin 4 → ℤ)).image ((fun i ↦ (t₁ i : ℤ)) + ·) := by
    have h1 : (fun i ↦ (t₁ i : ℤ)) + 0 = fun i ↦ (t₁ i : ℤ) := by ext i; simp
    have h2 : (fun i ↦ (t₁ i : ℤ)) + u = fun i ↦ (t₂ i : ℤ) := by ext i; simp [u]
    have h3 : (fun i ↦ (t₁ i : ℤ)) + w = fun i ↦ (t₃ i : ℤ) := by ext i; simp [w]
    simp only [Finset.image_insert, Finset.image_singleton, h1, h2, h3]
  have hu_sum := (mem_relLattice_iff.mp huL).1; have hw_sum := (mem_relLattice_iff.mp hwL).1
  have hH_le : transHeight {0, u, w} ≤ (h : ℤ) :=
    transHeight_le_of_triple_translate ⟨0, by simp⟩ (fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> simp [hu_sum, hw_sum]) hT₀ hT₀_img
  obtain ⟨hHu, hHw, hHuw⟩ := transHeight_ge_edge_relDeg hu_sum hw_sum
  have hHu₃ : (relDeg u₃ : ℤ) ≤ transHeight {0, u, w} := by
    rwa [show u - w = -u₃ by ext i; simp [u, w, u₃],
      relDeg_neg (mem_relLattice_iff.mp hu₃L).1] at hHuw
  let H : ℕ := (transHeight {0, u, w}).toNat
  have hH_cast : (H : ℤ) = transHeight {0, u, w} :=
    Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg _) hHu)
  have hfilt : @Finset.filter (Finset (Fin 4 → ℕ)) (fun T' ↦ ∃ t₀ : Fin 4 → ℤ,
      T'.image (fun t : Fin 4 → ℕ ↦ fun i ↦ (t i : ℤ)) =
        ({0, u, w} : Finset (Fin 4 → ℤ)).image (t₀ + ·))
      (Classical.decPred _) (tripleFibers h v) = tripleFibers h v := by
    refine @Finset.filter_true_of_mem _ _ (Classical.decPred _) _ fun T' hT' ↦ ?_
    obtain ⟨c₀, hc₀⟩ := lemma_triangle ha hab hgcd hh hsmall _ hT₀ T' hT'
    refine ⟨c₀ + (fun i ↦ (t₁ i : ℤ)), ?_⟩
    have hstep : ({t₁, t₂, t₃} : Finset (Fin 4 → ℕ)).image (fun t i ↦ c₀ i + (t i : ℤ)) =
        (({t₁, t₂, t₃} : Finset (Fin 4 → ℕ)).image (fun t i ↦ (t i : ℤ))).image (c₀ + ·) := by
      rw [Finset.image_image]; rfl
    rw [hc₀, hstep, hT₀_img, Finset.image_image]
    exact Finset.image_congr fun _ _ ↦ by ext i; simp [add_assoc]
  have hT_eq : (tripleFibers h v).card = multisetCount (h - H) := by
    rw [← hfilt]; exact card_tripleFibers_translate_eq huL hwL hu0 hw0 huw (by omega)
  have hH_ge : h - 1 ≤ H := by
    by_contra hlt
    have hdu := hmin_deg u huL hu0; have hdw := hmin_deg w hwL hw0
    have hsub2 : ({unsignedDir u, unsignedDir w} : Finset _) ⊆ D₂ := fun d hd ↦ by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact Finset.mem_filter.mpr
          ⟨mem_unsignedActiveDirs.mpr ⟨u, hu_act, rfl⟩, by rw [dirDeg_unsignedDir huL]; omega⟩
      · rw [Finset.mem_singleton.mp hd']
        exact Finset.mem_filter.mpr
          ⟨mem_unsignedActiveDirs.mpr ⟨w, hw_act, rfl⟩, by rw [dirDeg_unsignedDir hwL]; omega⟩
    have := Finset.card_pair hd12; have := (Finset.card_le_card hsub2).trans hε; omega
  rcases (by omega : H = h ∨ H = h - 1) with hHh | hHh1
  · have hT1 : (tripleFibers h v).card = 1 := by
      rw [hT_eq, hHh, Nat.sub_self, multisetCount_zero]
    exact ⟨Or.inr (Or.inl hT1), fun _ ↦ hge3, fun _ ↦ by omega⟩
  · have hT4 : (tripleFibers h v).card = 4 := by
      rw [hT_eq, hHh1, show h - (h - 1) = 1 by omega, multisetCount_one]
    have hsub12 : triDirs ⊆ D₂ ∪ D₁ := fun d hd ↦ by
      have hd_mem := htri_sub hd
      have hd_le : dirDeg d ≤ h - 1 := by
        simp only [triDirs, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · rw [dirDeg_unsignedDir huL]; omega
        · rw [dirDeg_unsignedDir hwL]; omega
        · rw [dirDeg_unsignedDir hu₃L]; omega
      rcases hdeg_cases d hd_mem with h2 | h1 | h0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd_mem, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd_mem, h1⟩)
      · omega
    exact ⟨Or.inr (Or.inr hT4), fun _ ↦ hge3, fun _ ↦ by
      rw [← Finset.card_union_of_disjoint hdisj_21, ← htri_card]
      exact Finset.card_le_card hsub12⟩

end SmallDefectCounting

end Papers.arxiv_2610_02216

end
