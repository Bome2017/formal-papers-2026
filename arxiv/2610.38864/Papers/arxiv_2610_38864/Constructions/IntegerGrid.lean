module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import PaperLib.Geometry.Euclidean.AllEven.Basic
public import PaperLib.Geometry.Euclidean.AllEven.Obstructions
public import Papers.arxiv_2610_38864.RigidityReduction
public import Papers.arxiv_2610_38864.Contagion
public import Mathlib.Data.Int.Interval

/-!
# Integer-Coordinate All-Even Sets and Their Contagion Properties

Formalization of Sections 6.2 and 6.3 (integer-grid constructions and contagion) of Kalmanovich
and Nivasch, *"All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$"* (`arXiv:2610.38864v1`,
`AE_paper_v4.tex`, lines 719–796, 823–829), verified under
standard Lean axioms on canonical `EuclideanGeometry` carriers:

* **Integer lattice embedding & decidable certificates**: `intPt`, `intPtSet`, cross-product
  secant parallelism (`areParallelVec_intPt_sub_iff`), non-collinearity
  (`intPt_noncollinear_three`), and integer monotone-contagion transitions (`IntMonotoneStep`,
  `isMonotoneContagiousTriangle_intPtSet_of_steps`), together with kernel-decidable `Bool`
  checkers for `IsAllEven` and `IsMonotoneContagiousTriangle`.
* **Six sporadic integer-coordinate sets**: `gridS8`, `gridS10`, `gridS10'`, `gridS14`,
  `gridS16`, and `gridS18` of cardinalities $8, 10, 10, 14, 16, 18$, each proved all-even,
  monotonically contagious, and height-rigid.
* **Infinite family $A_k$ ($k \ge 1$)**: `gridAkInt` and `gridAk` of cardinality $10k + 10$
  (`card_gridAk`), proved all-even (`isAllEven_gridAk`) via central symmetry of
  $B = B_{-1} \cup B_0 \cup B_1$ and inverse-slope analysis on $H$, $J = I \setminus H$, and $I$,
  and proved monotonically contagious (`isMonotoneContagiousTriangle_gridAk`,
  `hasMonotoneContagiousTriangle_gridAk`) and height-rigid (`isHeightRigid_gridAk`) from the
  triangle $\{(-1, 2), (-2, 1), (1, 1)\}$.
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry
open scoped LinearAlgebra.Projectivization

/-! ### Integer Grid Embedding, Parallelism, and Decidable Certificates -/

section IntegerGridBasics

/-- Embedding of an integer lattice point $p = (x, y) \in \mathbb{Z} \times \mathbb{Z}$ into
$\mathbb{R}^2$. -/
noncomputable def intPt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p.1 : ℝ), (p.2 : ℝ)]

/-- Definitional unfolding of `intPt`. -/
theorem intPt_def (p : ℤ × ℤ) :
    intPt p = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p.1 : ℝ), (p.2 : ℝ)] := by
  rfl

/-- First coordinate of `intPt p`. -/
@[simp]
theorem intPt_zero (p : ℤ × ℤ) : intPt p 0 = (p.1 : ℝ) := by
  rfl

/-- Second coordinate of `intPt p`. -/
@[simp]
theorem intPt_one (p : ℤ × ℤ) : intPt p 1 = (p.2 : ℝ) := by
  rfl

/-- The integer lattice embedding `intPt` is injective. -/
theorem intPt_injective : Function.Injective intPt := by
  intro p q hpq
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg (· 0) hpq
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg (· 1) hpq
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

/-- Finite planar point set obtained by embedding $S \subseteq \mathbb{Z} \times \mathbb{Z}$ into
$\mathbb{R}^2$. -/
noncomputable def intPtSet (S : Finset (ℤ × ℤ)) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  S.image intPt

/-- Definitional unfolding of `intPtSet`. -/
theorem intPtSet_def (S : Finset (ℤ × ℤ)) : intPtSet S = S.image intPt := by
  rfl

/-- Cardinality of `intPtSet S` equals `S.card`. -/
@[simp]
theorem card_intPtSet (S : Finset (ℤ × ℤ)) : (intPtSet S).card = S.card :=
  Finset.card_image_of_injective S intPt_injective

/-- Membership characterization for `intPtSet S`. -/
@[simp, grind =]
theorem mem_intPtSet_iff {S : Finset (ℤ × ℤ)} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ intPtSet S ↔ ∃ p ∈ S, intPt p = x := by
  rw [intPtSet_def, Finset.mem_image]

/-- Nonemptiness of `intPtSet S`. -/
@[simp]
theorem intPtSet_nonempty_iff {S : Finset (ℤ × ℤ)} :
    (intPtSet S).Nonempty ↔ S.Nonempty := by
  rw [intPtSet_def, Finset.image_nonempty]

/-- Two distinct-endpoint integer secants $q - p$ and $s - r$ are parallel in $\mathbb{R}^2$ if
and only if their integer cross product vanishes. -/
theorem areParallelVec_intPt_sub_iff {p q r s : ℤ × ℤ} (hpq : p ≠ q) (hrs : r ≠ s) :
    AreParallelVec (intPt q - intPt p) (intPt s - intPt r) ↔
      (q.1 - p.1) * (s.2 - r.2) = (q.2 - p.2) * (s.1 - r.1) := by
  rw [areParallelVec_iff]
  constructor
  · rintro ⟨c, _, hc⟩
    have h0 : (q.1 : ℝ) - p.1 = c * ((s.1 : ℝ) - r.1) := by
      simpa using congrArg (· 0) hc
    have h1 : (q.2 : ℝ) - p.2 = c * ((s.2 : ℝ) - r.2) := by
      simpa using congrArg (· 1) hc
    have hreal : ((q.1 : ℝ) - p.1) * ((s.2 : ℝ) - r.2) =
        ((q.2 : ℝ) - p.2) * ((s.1 : ℝ) - r.1) := by
      linear_combination ((s.2 : ℝ) - r.2) * h0 - ((s.1 : ℝ) - r.1) * h1
    exact_mod_cast hreal
  · intro hcross
    have hreal : ((q.1 : ℝ) - p.1) * ((s.2 : ℝ) - r.2) =
        ((q.2 : ℝ) - p.2) * ((s.1 : ℝ) - r.1) := by
      exact_mod_cast hcross
    have hpq_ne : (q.1 : ℝ) - p.1 ≠ 0 ∨ (q.2 : ℝ) - p.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hpq (Prod.ext (Int.cast_injective (sub_eq_zero.mp h.1).symm)
        (Int.cast_injective (sub_eq_zero.mp h.2).symm))
    have hrs_ne : (s.1 : ℝ) - r.1 ≠ 0 ∨ (s.2 : ℝ) - r.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hrs (Prod.ext (Int.cast_injective (sub_eq_zero.mp h.1).symm)
        (Int.cast_injective (sub_eq_zero.mp h.2).symm))
    rcases hrs_ne with hdx | hdy
    · have hnum : (q.1 : ℝ) - p.1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hreal
        have hdy1 : (q.2 : ℝ) - p.2 = 0 := (mul_eq_zero.mp hreal.symm).resolve_right hdx
        exact hpq_ne.elim (fun h ↦ h h0) (fun h ↦ h hdy1)
      refine ⟨((q.1 : ℝ) - p.1) / ((s.1 : ℝ) - r.1), div_ne_zero hnum hdx, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hdx]
      · change (q.2 : ℝ) - p.2 = ((q.1 : ℝ) - p.1) / ((s.1 : ℝ) - r.1) * ((s.2 : ℝ) - r.2)
        rw [div_mul_eq_mul_div, eq_div_iff hdx]
        linarith
    · have hnum : (q.2 : ℝ) - p.2 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hreal
        have hdx1 : (q.1 : ℝ) - p.1 = 0 := (mul_eq_zero.mp hreal).resolve_right hdy
        exact hpq_ne.elim (fun h ↦ h hdx1) (fun h ↦ h h0)
      refine ⟨((q.2 : ℝ) - p.2) / ((s.2 : ℝ) - r.2), div_ne_zero hnum hdy, ?_⟩
      ext i; fin_cases i
      · change (q.1 : ℝ) - p.1 = ((q.2 : ℝ) - p.2) / ((s.2 : ℝ) - r.2) * ((s.1 : ℝ) - r.1)
        rw [div_mul_eq_mul_div, eq_div_iff hdy]
        linarith
      · simp [div_mul_cancel₀ _ hdy]

/-- Three integer lattice points with nonzero cross product embed to a non-collinear triple in
$\mathbb{R}^2$. -/
theorem intPt_noncollinear_three {a b c : ℤ × ℤ}
    (h : (b.1 - a.1) * (c.2 - a.2) ≠ (b.2 - a.2) * (c.1 - a.1)) :
    ¬ Collinear ℝ ({intPt a, intPt b, intPt c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  rw [collinear_iff_of_mem
    (by simp : intPt a ∈ ({intPt a, intPt b, intPt c} : Set (EuclideanSpace ℝ (Fin 2))))] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨t₁, ht₁⟩ := hv (intPt b) (by simp)
  obtain ⟨t₂, ht₂⟩ := hv (intPt c) (by simp)
  have hb0 : (b.1 : ℝ) - a.1 = t₁ * v 0 := by
    have := congrArg (· 0) ht₁
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intPt_zero] at this
    linarith
  have hb1 : (b.2 : ℝ) - a.2 = t₁ * v 1 := by
    have := congrArg (· 1) ht₁
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intPt_one] at this
    linarith
  have hc0 : (c.1 : ℝ) - a.1 = t₂ * v 0 := by
    have := congrArg (· 0) ht₂
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intPt_zero] at this
    linarith
  have hc1 : (c.2 : ℝ) - a.2 = t₂ * v 1 := by
    have := congrArg (· 1) ht₂
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intPt_one] at this
    linarith
  have hreal : ((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2) =
      ((b.2 : ℝ) - a.2) * ((c.1 : ℝ) - a.1) := by
    rw [hb0, hb1, hc0, hc1]; ring
  exact h (by exact_mod_cast hreal)

private theorem lineProjectionCount_mk_eq_cross (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    lineProjectionCount A (Projectivization.mk ℝ u hu) =
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * u 1 - x 1 * u 0) '' (A : Set _)).ncard := by
  rw [lineProjectionCount_mk]
  refine ncard_image_eq_of_kernel_eq fun x _ y _ ↦ ?_
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.mem_span_singleton]
  have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i; fin_cases i <;> simp [h]
  constructor
  · rintro ⟨c, hc⟩
    have h0 : x 0 - y 0 = c * u 0 := by simpa using (congrArg (· 0) hc).symm
    have h1 : x 1 - y 1 = c * u 1 := by simpa using (congrArg (· 1) hc).symm
    linear_combination u 1 * h0 - u 0 * h1
  · intro hcross
    rcases hu01 with hu0 | hu1
    · refine ⟨(x 0 - y 0) / u 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hu0]
      · change (x 0 - y 0) / u 0 * u 1 = x 1 - y 1
        rw [div_mul_eq_mul_div, div_eq_iff hu0]
        linarith
    · refine ⟨(x 1 - y 1) / u 1, ?_⟩
      ext i; fin_cases i
      · change (x 1 - y 1) / u 1 * u 0 = x 0 - y 0
        rw [div_mul_eq_mul_div, div_eq_iff hu1]
        linarith
      · simp [div_mul_cancel₀ _ hu1]

private theorem lineProjectionCount_intPtSet_mk (S : Finset (ℤ × ℤ))
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    lineProjectionCount (intPtSet S) (Projectivization.mk ℝ u hu) =
      (S.image (fun r : ℤ × ℤ ↦ (r.1 : ℝ) * u 1 - (r.2 : ℝ) * u 0)).card := by
  rw [lineProjectionCount_mk_eq_cross]
  have himg : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * u 1 - x 1 * u 0) ''
      (intPtSet S : Set (EuclideanSpace ℝ (Fin 2)))) =
      ((S.image (fun r : ℤ × ℤ ↦ (r.1 : ℝ) * u 1 - (r.2 : ℝ) * u 0)) : Set ℝ) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, mem_intPtSet_iff, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨intPt r, ⟨r, hr, rfl⟩, rfl⟩
  rw [himg, Set.ncard_coe_finset]

private theorem lineProjectionCount_intPtSet_secant (S : Finset (ℤ × ℤ))
    {p q : ℤ × ℤ} (hpq : p ≠ q) :
    lineProjectionCount (intPtSet S)
      (Projectivization.mk ℝ (intPt q - intPt p)
        (sub_ne_zero.mpr (fun h ↦ hpq (intPt_injective h.symm)))) =
      (S.image (fun r : ℤ × ℤ ↦ r.1 * (q.2 - p.2) - r.2 * (q.1 - p.1))).card := by
  rw [lineProjectionCount_intPtSet_mk]
  have himg : S.image (fun r : ℤ × ℤ ↦ (r.1 : ℝ) * (intPt q - intPt p) 1 -
        (r.2 : ℝ) * (intPt q - intPt p) 0) =
      (S.image (fun r : ℤ × ℤ ↦ r.1 * (q.2 - p.2) - r.2 * (q.1 - p.1))).image
        (fun m : ℤ ↦ (m : ℝ)) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun r _ ↦ ?_
    simp only [Function.comp_apply, PiLp.sub_apply, intPt_zero, intPt_one]
    push_cast
    ring
  rw [himg, Finset.card_image_of_injective _ Int.cast_injective]

/-- Single integer-lattice monotone contagion step $U_1 \mapsto U_1 \cup \{z\}$, where
$z \in S \setminus U_1$ and $z - y \parallel x - w$ for $w, x, y \in U_1$ with $w \ne x$. -/
def IntMonotoneStep (S U₁ U₂ : Finset (ℤ × ℤ)) : Prop :=
  ∃ z ∈ S, z ∉ U₁ ∧ ∃ y ∈ U₁, ∃ w ∈ U₁, ∃ x ∈ U₁, w ≠ x ∧
    (z.1 - y.1) * (x.2 - w.2) = (z.2 - y.2) * (x.1 - w.1) ∧ U₂ = insert z U₁

/-- Definitional unfolding of `IntMonotoneStep`. -/
theorem intMonotoneStep_def (S U₁ U₂ : Finset (ℤ × ℤ)) :
    IntMonotoneStep S U₁ U₂ =
      (∃ z ∈ S, z ∉ U₁ ∧ ∃ y ∈ U₁, ∃ w ∈ U₁, ∃ x ∈ U₁, w ≠ x ∧
        (z.1 - y.1) * (x.2 - w.2) = (z.2 - y.2) * (x.1 - w.1) ∧ U₂ = insert z U₁) := by
  rfl

/-- Equivalence characterization of `IntMonotoneStep`. -/
@[simp, grind =]
theorem intMonotoneStep_iff {S U₁ U₂ : Finset (ℤ × ℤ)} :
    IntMonotoneStep S U₁ U₂ ↔
      ∃ z ∈ S, z ∉ U₁ ∧ ∃ y ∈ U₁, ∃ w ∈ U₁, ∃ x ∈ U₁, w ≠ x ∧
        (z.1 - y.1) * (x.2 - w.2) = (z.2 - y.2) * (x.1 - w.1) ∧ U₂ = insert z U₁ :=
  Iff.rfl

/-- A sequence of `IntMonotoneStep` transitions from a non-collinear integer triple
$\{a, b, c\} \subseteq S$ to $S$ certifies `IsMonotoneContagiousTriangle` on `intPtSet S`. -/
theorem isMonotoneContagiousTriangle_intPtSet_of_steps {S : Finset (ℤ × ℤ)} {a b c : ℤ × ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hcol : (b.1 - a.1) * (c.2 - a.2) ≠ (b.2 - a.2) * (c.1 - a.1))
    (hreach : Relation.ReflTransGen (IntMonotoneStep S) ({a, b, c} : Finset (ℤ × ℤ)) S) :
    IsMonotoneContagiousTriangle (intPtSet S) {intPt a, intPt b, intPt c} := by
  have hTcol : ¬ Collinear ℝ
      (({intPt a, intPt b, intPt c} : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa using intPt_noncollinear_three hcol
  have hab : a ≠ b := by rintro rfl; simp at hcol
  have hac : a ≠ c := by rintro rfl; simp at hcol
  have hbc : b ≠ c := by
    rintro rfl
    apply hcol
    ring
  have hTeq : intPtSet ({a, b, c} : Finset (ℤ × ℤ)) = {intPt a, intPt b, intPt c} := by
    simp [intPtSet_def]
  have hTA : ({intPt a, intPt b, intPt c} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ intPtSet S := by
    rw [← hTeq, intPtSet_def, intPtSet_def]
    refine Finset.image_subset_image ?_
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hTcard : ({intPt a, intPt b, intPt c} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
    rw [← hTeq, card_intPtSet]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  rw [isMonotoneContagiousTriangle_iff_reflTransGen_monotoneAddStep hTA hTcard hTcol, ← hTeq]
  suffices hgen : ∀ U : Finset (ℤ × ℤ),
      Relation.ReflTransGen (IntMonotoneStep S) ({a, b, c} : Finset (ℤ × ℤ)) U →
      Relation.ReflTransGen (MonotoneAddStep (intPtSet S))
        (intPtSet ({a, b, c} : Finset (ℤ × ℤ))) (intPtSet U) from
    hgen S hreach
  intro U hU
  induction hU with
  | refl => exact Relation.ReflTransGen.refl
  | @tail U₁ _ _ hstep ih =>
    rcases hstep with ⟨z, hzS, hzU, y, hyU, w, hwU, x, hxU, hwx, hcross, rfl⟩
    have hyz : y ≠ z := fun h ↦ hzU (h ▸ hyU)
    have hstep_geom : MonotoneAddStep (intPtSet S) (intPtSet U₁) (intPtSet (insert z U₁)) := by
      rw [monotoneAddStep_iff]
      refine ⟨intPt z, mem_intPtSet_iff.mpr ⟨z, hzS, rfl⟩, ?_,
        intPt y, mem_intPtSet_iff.mpr ⟨y, hyU, rfl⟩,
        intPt w, mem_intPtSet_iff.mpr ⟨w, hwU, rfl⟩,
        intPt x, mem_intPtSet_iff.mpr ⟨x, hxU, rfl⟩,
        fun h ↦ hwx (intPt_injective h),
        (areParallelVec_intPt_sub_iff hyz hwx).mpr hcross, ?_⟩
      · intro hmem
        rcases mem_intPtSet_iff.mp hmem with ⟨u, hu, huz⟩
        exact hzU (intPt_injective huz ▸ hu)
      · simp [intPtSet_def]
    exact Relation.ReflTransGen.tail ih hstep_geom

private def countDistinct {α : Type*} [BEq α] : List α → ℕ
  | [] => 0
  | x :: xs => if xs.contains x then countDistinct xs else countDistinct xs + 1

private theorem card_toFinset_eq_countDistinct {α : Type*} [DecidableEq α] (xs : List α) :
    xs.toFinset.card = countDistinct xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.toFinset_cons]
    unfold countDistinct
    by_cases hx : x ∈ rest
    · have hc : rest.contains x = true := List.contains_iff_mem.mpr hx
      have hmem : x ∈ rest.toFinset := List.mem_toFinset.mpr hx
      simp only [hc, ↓reduceIte, Finset.insert_eq_of_mem hmem, ih]
    · have hc : rest.contains x = false :=
        Bool.eq_false_iff.mpr fun h ↦ hx (List.contains_iff_mem.mp h)
      have hnotmem : x ∉ rest.toFinset := fun h ↦ hx (List.mem_toFinset.mp h)
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem hnotmem, ih]

private def checkAllEvenList (L : List (ℤ × ℤ)) : Bool :=
  !L.isEmpty && (countDistinct L % 2 == 0) &&
    L.all fun p ↦ L.all fun q ↦
      (p == q) ||
        (countDistinct (L.map fun r ↦ r.1 * (q.2 - p.2) - r.2 * (q.1 - p.1)) % 2 == 0)

private theorem isAllEven_intPtSet_of_list {S : Finset (ℤ × ℤ)} {L : List (ℤ × ℤ)}
    (hSL : S = L.toFinset) (hok : checkAllEvenList L = true) : IsAllEven (intPtSet S) := by
  subst hSL
  unfold checkAllEvenList at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hok
  rcases hok with ⟨⟨hne_nil, heven_len⟩, hdirs⟩
  have hEven : Even (intPtSet L.toFinset).card := by
    rw [card_intPtSet, card_toFinset_eq_countDistinct, Nat.even_iff]
    exact heven_len
  have hNe : (intPtSet L.toFinset).Nonempty := by
    rw [intPtSet_nonempty_iff]
    rcases List.exists_mem_of_ne_nil L hne_nil with ⟨p, hp⟩
    exact ⟨p, List.mem_toFinset.mpr hp⟩
  refine (isAllEven_finTwo_iff_forall_secantDirections _ hEven hNe).mpr fun ℓ hℓ ↦ ?_
  rcases mem_secantDirections_iff.mp hℓ with ⟨p', hp', q', hq', hpq', rfl⟩
  rcases mem_intPtSet_iff.mp hp' with ⟨p, hpS, rfl⟩
  rcases mem_intPtSet_iff.mp hq' with ⟨q, hqS, rfl⟩
  have hpq : p ≠ q := fun h ↦ hpq' (congrArg intPt h)
  rw [lineProjectionCount_intPtSet_secant L.toFinset hpq]
  have hpL : p ∈ L := List.mem_toFinset.mp hpS
  have hqL : q ∈ L := List.mem_toFinset.mp hqS
  have hd_even := (hdirs p hpL q hqL).resolve_left hpq
  have himg_eq :
      L.toFinset.image (fun r : ℤ × ℤ ↦ r.1 * (q.2 - p.2) - r.2 * (q.1 - p.1)) =
        (L.map fun r : ℤ × ℤ ↦ r.1 * (q.2 - p.2) - r.2 * (q.1 - p.1)).toFinset := by
    ext m
    simp
  rw [himg_eq, card_toFinset_eq_countDistinct, Nat.even_iff]
  exact hd_even

private def runMonotoneListSteps (L U : List (ℤ × ℤ))
    (steps : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))) : Option (List (ℤ × ℤ)) :=
  steps.foldlM
    (fun U (w, x, y, z) ↦
      if L.contains z && !U.contains z &&
         U.contains w && U.contains x && U.contains y &&
         (w != x) && ((z.1 - y.1) * (x.2 - w.2) == (z.2 - y.2) * (x.1 - w.1)) then
        some (z :: U)
      else
        none) U

private def checkMonotoneList (L : List (ℤ × ℤ)) (a b c : ℤ × ℤ)
    (steps : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))) : Bool :=
  L.contains a && L.contains b && L.contains c &&
    ((b.1 - a.1) * (c.2 - a.2) != (b.2 - a.2) * (c.1 - a.1)) &&
    match runMonotoneListSteps L [a, b, c] steps with
    | none => false
    | some finalU => L.all fun p ↦ finalU.contains p

private theorem runMonotoneListSteps_sound (L : List (ℤ × ℤ))
    (steps : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))) :
    ∀ (U finalU : List (ℤ × ℤ)),
      U.toFinset ⊆ L.toFinset →
      runMonotoneListSteps L U steps = some finalU →
      finalU.toFinset ⊆ L.toFinset ∧
        Relation.ReflTransGen (IntMonotoneStep L.toFinset) U.toFinset finalU.toFinset := by
  induction steps with
  | nil =>
    intro U finalU hU hEq
    change some U = some finalU at hEq
    injection hEq with hEq'
    subst hEq'
    exact ⟨hU, Relation.ReflTransGen.refl⟩
  | cons step rest ih =>
    rcases step with ⟨w, x, y, z⟩
    intro U finalU hU hEq
    unfold runMonotoneListSteps at hEq
    simp only [List.foldlM_cons] at hEq
    split_ifs at hEq with hcond
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
        bne_iff_ne, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨hzL, hzU_false⟩, hwU⟩, hxU⟩, hyU⟩, hwx⟩, hcross⟩
      have hzU : z ∉ U := fun h ↦ by
        rw [List.contains_iff_mem.mpr h] at hzU_false
        cases hzU_false
      have hzS : z ∈ L.toFinset := List.mem_toFinset.mpr hzL
      have hU' : (z :: U).toFinset ⊆ L.toFinset := by
        rw [List.toFinset_cons]
        exact Finset.insert_subset hzS hU
      obtain ⟨hfinalS, hrest⟩ := ih (z :: U) finalU hU' hEq
      have hstep : IntMonotoneStep L.toFinset U.toFinset (z :: U).toFinset :=
        ⟨z, hzS, by simpa using hzU, y, List.mem_toFinset.mpr hyU,
          w, List.mem_toFinset.mpr hwU, x, List.mem_toFinset.mpr hxU,
          hwx, hcross, by simp⟩
      exact ⟨hfinalS, Relation.ReflTransGen.head hstep hrest⟩
    · simp at hEq

private theorem isMonotoneContagiousTriangle_intPtSet_of_list {S : Finset (ℤ × ℤ)}
    {L : List (ℤ × ℤ)} (hSL : S = L.toFinset) {a b c : ℤ × ℤ}
    {steps : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))}
    (hok : checkMonotoneList L a b c steps = true) :
    IsMonotoneContagiousTriangle (intPtSet S) {intPt a, intPt b, intPt c} := by
  subst hSL
  unfold checkMonotoneList at hok
  simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hok
  rcases hok with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hcol⟩, hmatch⟩
  split at hmatch
  · simp at hmatch
  · rename_i finalU hrun
    simp only [List.all_eq_true, List.contains_iff_mem] at hmatch
    have hsub : L.toFinset ⊆ finalU.toFinset := fun p hp ↦
      List.mem_toFinset.mpr (hmatch p (List.mem_toFinset.mp hp))
    have haS : a ∈ L.toFinset := List.mem_toFinset.mpr ha
    have hbS : b ∈ L.toFinset := List.mem_toFinset.mpr hb
    have hcS : c ∈ L.toFinset := List.mem_toFinset.mpr hc
    have hinit : ([a, b, c] : List (ℤ × ℤ)).toFinset ⊆ L.toFinset := by
      intro u hu
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    obtain ⟨hfinalS, hreach⟩ := runMonotoneListSteps_sound L steps [a, b, c] finalU hinit hrun
    have hinit_eq : ([a, b, c] : List (ℤ × ℤ)).toFinset = {a, b, c} := by
      ext u; simp
    have hfinal_eq : finalU.toFinset = L.toFinset := Finset.Subset.antisymm hfinalS hsub
    rw [hinit_eq, hfinal_eq] at hreach
    exact isMonotoneContagiousTriangle_intPtSet_of_steps haS hbS hcS hcol hreach

end IntegerGridBasics

/-! ### Section 6.2 & 6.3: Six Sporadic Integer-Coordinate All-Even Sets -/

section SporadicIntegerSets

/-- Integer coordinates of the $8$-point set $S_8$. -/
def gridS8Int : Finset (ℤ × ℤ) :=
  {(0, -1), (3, -1), (-4, 0), (0, 0), (6, 0), (-1, 1), (2, 1), (0, 2)}

/-- Definitional unfolding of `gridS8Int`. -/
theorem gridS8Int_def :
    gridS8Int = {(0, -1), (3, -1), (-4, 0), (0, 0), (6, 0), (-1, 1), (2, 1), (0, 2)} := by rfl

/-- Planar $8$-point integer-coordinate set $S_8 \subset \mathbb{R}^2$. -/
noncomputable def gridS8 : Finset (EuclideanSpace ℝ (Fin 2)) := intPtSet gridS8Int

/-- Definitional unfolding of `gridS8`. -/
theorem gridS8_def : gridS8 = intPtSet gridS8Int := by rfl

/-- Integer coordinates of the $10$-point set $S_{10} = S_8 \cup \{(-2, 0), (4, 0)\}$. -/
def gridS10Int : Finset (ℤ × ℤ) := gridS8Int ∪ {(-2, 0), (4, 0)}

/-- Definitional unfolding of `gridS10Int`. -/
theorem gridS10Int_def : gridS10Int = gridS8Int ∪ {(-2, 0), (4, 0)} := by rfl

/-- Planar $10$-point integer-coordinate set $S_{10} \subset \mathbb{R}^2$. -/
noncomputable def gridS10 : Finset (EuclideanSpace ℝ (Fin 2)) := intPtSet gridS10Int

/-- Definitional unfolding of `gridS10`. -/
theorem gridS10_def : gridS10 = intPtSet gridS10Int := by rfl

/-- Integer coordinates of the $10$-point set $S_{10}'$. -/
def gridS10PrimeInt : Finset (ℤ × ℤ) :=
  {(1, 1), (7, 1), (2, 3), (4, 3), (5, 3), (6, 3), (7, 3), (4, 4), (1, 5), (7, 5)}

/-- Definitional unfolding of `gridS10PrimeInt`. -/
theorem gridS10PrimeInt_def :
    gridS10PrimeInt =
      {(1, 1), (7, 1), (2, 3), (4, 3), (5, 3), (6, 3), (7, 3), (4, 4), (1, 5), (7, 5)} := by rfl

/-- Planar $10$-point integer-coordinate set $S_{10}' \subset \mathbb{R}^2$. -/
noncomputable def gridS10' : Finset (EuclideanSpace ℝ (Fin 2)) := intPtSet gridS10PrimeInt

/-- Definitional unfolding of `gridS10'`. -/
theorem gridS10'_def : gridS10' = intPtSet gridS10PrimeInt := by rfl

/-- Integer coordinates of the $14$-point set $S_{14}$. -/
def gridS14Int : Finset (ℤ × ℤ) :=
  {(-5, -5), (5, -5), (-1, -2), (1, -2), (-2, -1), (-1, -1), (2, -1), (-2, 1),
   (-1, 1), (2, 1), (-1, 2), (1, 2), (-5, 5), (5, 5)}

/-- Definitional unfolding of `gridS14Int`. -/
theorem gridS14Int_def :
    gridS14Int =
      {(-5, -5), (5, -5), (-1, -2), (1, -2), (-2, -1), (-1, -1), (2, -1), (-2, 1),
       (-1, 1), (2, 1), (-1, 2), (1, 2), (-5, 5), (5, 5)} := by rfl

/-- Planar $14$-point integer-coordinate set $S_{14} \subset \mathbb{R}^2$. -/
noncomputable def gridS14 : Finset (EuclideanSpace ℝ (Fin 2)) := intPtSet gridS14Int

/-- Definitional unfolding of `gridS14`. -/
theorem gridS14_def : gridS14 = intPtSet gridS14Int := by rfl

/-- Integer coordinates of the $16$-point set $S_{16} = S_{14} \cup \{(-3, -3), (3, 3)\}$. -/
def gridS16Int : Finset (ℤ × ℤ) := gridS14Int ∪ {(-3, -3), (3, 3)}

/-- Definitional unfolding of `gridS16Int`. -/
theorem gridS16Int_def : gridS16Int = gridS14Int ∪ {(-3, -3), (3, 3)} := by rfl

/-- Planar $16$-point integer-coordinate set $S_{16} \subset \mathbb{R}^2$. -/
noncomputable def gridS16 : Finset (EuclideanSpace ℝ (Fin 2)) := intPtSet gridS16Int

/-- Definitional unfolding of `gridS16`. -/
theorem gridS16_def : gridS16 = intPtSet gridS16Int := by rfl

/-- Integer coordinates of the $18$-point set $S_{18} = S_{16} \cup \{(-3, 3), (3, -3)\}$. -/
def gridS18Int : Finset (ℤ × ℤ) := gridS16Int ∪ {(-3, 3), (3, -3)}

/-- Definitional unfolding of `gridS18Int`. -/
theorem gridS18Int_def : gridS18Int = gridS16Int ∪ {(-3, 3), (3, -3)} := by rfl

/-- Planar $18$-point integer-coordinate set $S_{18} \subset \mathbb{R}^2$. -/
noncomputable def gridS18 : Finset (EuclideanSpace ℝ (Fin 2)) := intPtSet gridS18Int

/-- Definitional unfolding of `gridS18`. -/
theorem gridS18_def : gridS18 = intPtSet gridS18Int := by rfl

private def gridS8List : List (ℤ × ℤ) :=
  [(0, -1), (3, -1), (-4, 0), (0, 0), (6, 0), (-1, 1), (2, 1), (0, 2)]

private def gridS10List : List (ℤ × ℤ) := gridS8List ++ [(-2, 0), (4, 0)]

private def gridS10PrimeList : List (ℤ × ℤ) :=
  [(1, 1), (7, 1), (2, 3), (4, 3), (5, 3), (6, 3), (7, 3), (4, 4), (1, 5), (7, 5)]

private def gridS14List : List (ℤ × ℤ) :=
  [(-5, -5), (5, -5), (-1, -2), (1, -2), (-2, -1), (-1, -1), (2, -1), (-2, 1),
   (-1, 1), (2, 1), (-1, 2), (1, 2), (-5, 5), (5, 5)]

private def gridS16List : List (ℤ × ℤ) := gridS14List ++ [(-3, -3), (3, 3)]

private def gridS18List : List (ℤ × ℤ) := gridS16List ++ [(-3, 3), (3, -3)]

private theorem gridS8Int_eq_toFinset : gridS8Int = gridS8List.toFinset := by
  ext p; simp [gridS8Int_def, gridS8List]

private theorem gridS10Int_eq_toFinset : gridS10Int = gridS10List.toFinset := by
  ext p; simp [gridS10Int_def, gridS8Int_def, gridS10List, gridS8List]; tauto

private theorem gridS10PrimeInt_eq_toFinset : gridS10PrimeInt = gridS10PrimeList.toFinset := by
  ext p; simp [gridS10PrimeInt_def, gridS10PrimeList]

private theorem gridS14Int_eq_toFinset : gridS14Int = gridS14List.toFinset := by
  ext p; simp [gridS14Int_def, gridS14List]

private theorem gridS16Int_eq_toFinset : gridS16Int = gridS16List.toFinset := by
  ext p; simp [gridS16Int_def, gridS14Int_def, gridS16List, gridS14List]; tauto

private theorem gridS18Int_eq_toFinset : gridS18Int = gridS18List.toFinset := by
  ext p; simp [gridS18Int_def, gridS16Int_def, gridS14Int_def, gridS18List, gridS16List,
    gridS14List]; tauto

/-- The set $S_8$ has cardinality $8$. -/
@[simp]
theorem card_gridS8 : gridS8.card = 8 := by
  rw [gridS8_def, card_intPtSet, gridS8Int_eq_toFinset, card_toFinset_eq_countDistinct]; decide

/-- The set $S_{10}$ has cardinality $10$. -/
@[simp]
theorem card_gridS10 : gridS10.card = 10 := by
  rw [gridS10_def, card_intPtSet, gridS10Int_eq_toFinset, card_toFinset_eq_countDistinct]; decide

/-- The set $S_{10}'$ has cardinality $10$. -/
@[simp]
theorem card_gridS10' : gridS10'.card = 10 := by
  rw [gridS10'_def, card_intPtSet, gridS10PrimeInt_eq_toFinset, card_toFinset_eq_countDistinct]
  decide

/-- The set $S_{14}$ has cardinality $14$. -/
@[simp]
theorem card_gridS14 : gridS14.card = 14 := by
  rw [gridS14_def, card_intPtSet, gridS14Int_eq_toFinset, card_toFinset_eq_countDistinct]; decide

/-- The set $S_{16}$ has cardinality $16$. -/
@[simp]
theorem card_gridS16 : gridS16.card = 16 := by
  rw [gridS16_def, card_intPtSet, gridS16Int_eq_toFinset, card_toFinset_eq_countDistinct]; decide

/-- The set $S_{18}$ has cardinality $18$. -/
@[simp]
theorem card_gridS18 : gridS18.card = 18 := by
  rw [gridS18_def, card_intPtSet, gridS18Int_eq_toFinset, card_toFinset_eq_countDistinct]; decide

/-- The $8$-point integer set $S_8$ is all-even. -/
theorem isAllEven_gridS8 : IsAllEven gridS8 := by
  rw [gridS8_def]; exact isAllEven_intPtSet_of_list gridS8Int_eq_toFinset (by decide)

/-- The $10$-point integer set $S_{10}$ is all-even. -/
theorem isAllEven_gridS10 : IsAllEven gridS10 := by
  rw [gridS10_def]; exact isAllEven_intPtSet_of_list gridS10Int_eq_toFinset (by decide)

/-- The $10$-point integer set $S_{10}'$ is all-even. -/
theorem isAllEven_gridS10' : IsAllEven gridS10' := by
  rw [gridS10'_def]; exact isAllEven_intPtSet_of_list gridS10PrimeInt_eq_toFinset (by decide)

/-- The $14$-point integer set $S_{14}$ is all-even. -/
theorem isAllEven_gridS14 : IsAllEven gridS14 := by
  rw [gridS14_def]; exact isAllEven_intPtSet_of_list gridS14Int_eq_toFinset (by decide)

/-- The $16$-point integer set $S_{16}$ is all-even. -/
theorem isAllEven_gridS16 : IsAllEven gridS16 := by
  rw [gridS16_def]; exact isAllEven_intPtSet_of_list gridS16Int_eq_toFinset (by decide)

/-- The $18$-point integer set $S_{18}$ is all-even. -/
theorem isAllEven_gridS18 : IsAllEven gridS18 := by
  rw [gridS18_def]; exact isAllEven_intPtSet_of_list gridS18Int_eq_toFinset (by decide)

private def gridS8Steps : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  [((0, -1), (3, -1), (-4, 0), (0, 0)), ((0, -1), (3, -1), (-4, 0), (6, 0)),
   ((3, -1), (-4, 0), (6, 0), (-1, 1)), ((0, -1), (3, -1), (-1, 1), (2, 1)),
   ((0, -1), (0, 0), (0, -1), (0, 2))]

private def gridS14Steps : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  [((-5, -5), (5, -5), (-1, -2), (1, -2)), ((5, -5), (-1, -2), (1, -2), (-1, -1)),
   ((-5, -5), (5, -5), (-1, -1), (-2, -1)), ((-5, -5), (5, -5), (-1, -1), (2, -1)),
   ((5, -5), (-1, -2), (2, -1), (-2, 1)), ((-5, -5), (5, -5), (-2, 1), (-1, 1)),
   ((-5, -5), (5, -5), (-2, 1), (2, 1)), ((-5, -5), (-1, -1), (-2, 1), (-1, 2)),
   ((-5, -5), (5, -5), (-1, 2), (1, 2)), ((5, -5), (-1, -2), (1, 2), (-5, 5)),
   ((-5, -5), (5, -5), (-5, 5), (5, 5))]

private def gridS16Steps : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  gridS14Steps ++ [((-5, -5), (1, -2), (-1, -2), (-3, -3)), ((-5, -5), (1, -2), (-1, 1), (3, 3))]

/-- The triangle $\{(0, -1), (3, -1), (-4, 0)\}$ is monotonically contagious in $S_8$. -/
theorem isMonotoneContagiousTriangle_gridS8 :
    IsMonotoneContagiousTriangle gridS8 {intPt (0, -1), intPt (3, -1), intPt (-4, 0)} := by
  rw [gridS8_def]
  exact isMonotoneContagiousTriangle_intPtSet_of_list gridS8Int_eq_toFinset
    (steps := gridS8Steps) (by decide)

/-- The $8$-point integer set $S_8$ has a monotonically contagious triangle. -/
theorem hasMonotoneContagiousTriangle_gridS8 : HasMonotoneContagiousTriangle gridS8 :=
  hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_gridS8⟩

/-- The $8$-point integer set $S_8$ is height-rigid. -/
theorem isHeightRigid_gridS8 : IsHeightRigid gridS8 :=
  isHeightRigid_of_hasContagiousTriangle
    hasMonotoneContagiousTriangle_gridS8.hasContagiousTriangle

/-- The triangle $\{(0, -1), (3, -1), (-4, 0)\}$ is monotonically contagious in $S_{10}$. -/
theorem isMonotoneContagiousTriangle_gridS10 :
    IsMonotoneContagiousTriangle gridS10 {intPt (0, -1), intPt (3, -1), intPt (-4, 0)} := by
  rw [gridS10_def]
  exact isMonotoneContagiousTriangle_intPtSet_of_list gridS10Int_eq_toFinset
    (steps := gridS8Steps ++
      [((0, -1), (3, -1), (-4, 0), (-2, 0)), ((0, -1), (3, -1), (-4, 0), (4, 0))]) (by decide)

/-- The $10$-point integer set $S_{10}$ has a monotonically contagious triangle. -/
theorem hasMonotoneContagiousTriangle_gridS10 : HasMonotoneContagiousTriangle gridS10 :=
  hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_gridS10⟩

/-- The $10$-point integer set $S_{10}$ is height-rigid. -/
theorem isHeightRigid_gridS10 : IsHeightRigid gridS10 :=
  isHeightRigid_of_hasContagiousTriangle
    hasMonotoneContagiousTriangle_gridS10.hasContagiousTriangle

/-- The triangle $\{(1, 1), (7, 1), (2, 3)\}$ is monotonically contagious in $S_{10}'$. -/
theorem isMonotoneContagiousTriangle_gridS10' :
    IsMonotoneContagiousTriangle gridS10' {intPt (1, 1), intPt (7, 1), intPt (2, 3)} := by
  rw [gridS10'_def]
  exact isMonotoneContagiousTriangle_intPtSet_of_list gridS10PrimeInt_eq_toFinset
    (steps := [((1, 1), (7, 1), (2, 3), (4, 3)), ((1, 1), (7, 1), (2, 3), (5, 3)),
               ((1, 1), (7, 1), (2, 3), (6, 3)), ((1, 1), (7, 1), (2, 3), (7, 3)),
               ((1, 1), (5, 3), (2, 3), (4, 4)), ((7, 1), (2, 3), (6, 3), (1, 5)),
               ((1, 1), (7, 1), (1, 5), (7, 5))]) (by decide)

/-- The $10$-point integer set $S_{10}'$ has a monotonically contagious triangle. -/
theorem hasMonotoneContagiousTriangle_gridS10' : HasMonotoneContagiousTriangle gridS10' :=
  hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_gridS10'⟩

/-- The $10$-point integer set $S_{10}'$ is height-rigid. -/
theorem isHeightRigid_gridS10' : IsHeightRigid gridS10' :=
  isHeightRigid_of_hasContagiousTriangle
    hasMonotoneContagiousTriangle_gridS10'.hasContagiousTriangle

/-- The triangle $\{(-5, -5), (5, -5), (-1, -2)\}$ is monotonically contagious in $S_{14}$. -/
theorem isMonotoneContagiousTriangle_gridS14 :
    IsMonotoneContagiousTriangle gridS14 {intPt (-5, -5), intPt (5, -5), intPt (-1, -2)} := by
  rw [gridS14_def]
  exact isMonotoneContagiousTriangle_intPtSet_of_list gridS14Int_eq_toFinset
    (steps := gridS14Steps) (by decide)

/-- The $14$-point integer set $S_{14}$ has a monotonically contagious triangle. -/
theorem hasMonotoneContagiousTriangle_gridS14 : HasMonotoneContagiousTriangle gridS14 :=
  hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_gridS14⟩

/-- The $14$-point integer set $S_{14}$ is height-rigid. -/
theorem isHeightRigid_gridS14 : IsHeightRigid gridS14 :=
  isHeightRigid_of_hasContagiousTriangle
    hasMonotoneContagiousTriangle_gridS14.hasContagiousTriangle

/-- The triangle $\{(-5, -5), (5, -5), (-1, -2)\}$ is monotonically contagious in $S_{16}$. -/
theorem isMonotoneContagiousTriangle_gridS16 :
    IsMonotoneContagiousTriangle gridS16 {intPt (-5, -5), intPt (5, -5), intPt (-1, -2)} := by
  rw [gridS16_def]
  exact isMonotoneContagiousTriangle_intPtSet_of_list gridS16Int_eq_toFinset
    (steps := gridS16Steps) (by decide)

/-- The $16$-point integer set $S_{16}$ has a monotonically contagious triangle. -/
theorem hasMonotoneContagiousTriangle_gridS16 : HasMonotoneContagiousTriangle gridS16 :=
  hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_gridS16⟩

/-- The $16$-point integer set $S_{16}$ is height-rigid. -/
theorem isHeightRigid_gridS16 : IsHeightRigid gridS16 :=
  isHeightRigid_of_hasContagiousTriangle
    hasMonotoneContagiousTriangle_gridS16.hasContagiousTriangle

/-- The triangle $\{(-5, -5), (5, -5), (-1, -2)\}$ is monotonically contagious in $S_{18}$. -/
theorem isMonotoneContagiousTriangle_gridS18 :
    IsMonotoneContagiousTriangle gridS18 {intPt (-5, -5), intPt (5, -5), intPt (-1, -2)} := by
  rw [gridS18_def]
  exact isMonotoneContagiousTriangle_intPtSet_of_list gridS18Int_eq_toFinset
    (steps := gridS16Steps ++
      [((-5, -5), (5, -5), (3, 3), (-3, 3)), ((-5, -5), (5, -5), (-3, -3), (3, -3))]) (by decide)

/-- The $18$-point integer set $S_{18}$ has a monotonically contagious triangle. -/
theorem hasMonotoneContagiousTriangle_gridS18 : HasMonotoneContagiousTriangle gridS18 :=
  hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_gridS18⟩

/-- The $18$-point integer set $S_{18}$ is height-rigid. -/
theorem isHeightRigid_gridS18 : IsHeightRigid gridS18 :=
  isHeightRigid_of_hasContagiousTriangle
    hasMonotoneContagiousTriangle_gridS18.hasContagiousTriangle

end SporadicIntegerSets

/-! ### Section 6.2 & 6.3: The Infinite Integer-Coordinate Family $A_k$ -/

section InfiniteFamilyAk

/-- Integer coordinates of the infinite family
$A_k = \{(3i - 1, -1) \mid -k \le i \le k + 1\}
  \cup \{(2i - 1, 0) \mid -3k - 2 \le i \le 3k + 3,\; i \ne 1\}
  \cup \{(3i + 1, 1) \mid -k - 1 \le i \le k\} \cup \{(-1, 2)\}$. -/
def gridAkInt (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ)) ((k : ℤ) + 1)).image (fun i : ℤ ↦ (3 * i - 1, -1)) ∪
    ((Finset.Icc (-3 * (k : ℤ) - 2) (3 * (k : ℤ) + 3)).filter (· ≠ 1)).image
      (fun i : ℤ ↦ (2 * i - 1, 0)) ∪
    (Finset.Icc (-(k : ℤ) - 1) (k : ℤ)).image (fun i : ℤ ↦ (3 * i + 1, 1)) ∪
    {(-1, 2)}

/-- Definitional unfolding of `gridAkInt`. -/
theorem gridAkInt_def (k : ℕ) :
    gridAkInt k =
      (Finset.Icc (-(k : ℤ)) ((k : ℤ) + 1)).image (fun i : ℤ ↦ (3 * i - 1, -1)) ∪
        ((Finset.Icc (-3 * (k : ℤ) - 2) (3 * (k : ℤ) + 3)).filter (· ≠ 1)).image
          (fun i : ℤ ↦ (2 * i - 1, 0)) ∪
        (Finset.Icc (-(k : ℤ) - 1) (k : ℤ)).image (fun i : ℤ ↦ (3 * i + 1, 1)) ∪
        {(-1, 2)} := by
  rfl

/-- Membership characterization for `gridAkInt k`. -/
@[simp, grind =]
theorem mem_gridAkInt_iff {k : ℕ} {r : ℤ × ℤ} :
    r ∈ gridAkInt k ↔
      (∃ i : ℤ, -(k : ℤ) ≤ i ∧ i ≤ (k : ℤ) + 1 ∧ r = (3 * i - 1, -1)) ∨
      (∃ i : ℤ, -3 * (k : ℤ) - 2 ≤ i ∧ i ≤ 3 * (k : ℤ) + 3 ∧ i ≠ 1 ∧ r = (2 * i - 1, 0)) ∨
      (∃ i : ℤ, -(k : ℤ) - 1 ≤ i ∧ i ≤ (k : ℤ) ∧ r = (3 * i + 1, 1)) ∨
      r = (-1, 2) := by
  simp only [gridAkInt_def, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro (((⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨⟨h1, h2⟩, hne⟩, rfl⟩) | ⟨i, ⟨h1, h2⟩, rfl⟩) | rfl)
    · exact Or.inl ⟨i, h1, h2, rfl⟩
    · exact Or.inr (Or.inl ⟨i, h1, h2, hne, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, h1, h2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, hne, rfl⟩ | ⟨i, h1, h2, rfl⟩ | rfl)
    · exact Or.inl (Or.inl (Or.inl ⟨i, ⟨h1, h2⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, ⟨⟨h1, h2⟩, hne⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨i, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr rfl

/-- Planar point set $A_k \subset \mathbb{R}^2$ of size $10k + 10$. -/
noncomputable def gridAk (k : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  intPtSet (gridAkInt k)

/-- Definitional unfolding of `gridAk`. -/
theorem gridAk_def (k : ℕ) : gridAk k = intPtSet (gridAkInt k) := by
  rfl

/-- For every $k \ge 1$, the set $A_k$ has cardinality $10k + 10$. -/
theorem card_gridAk {k : ℕ} (_hk : 1 ≤ k) : (gridAk k).card = 10 * k + 10 := by
  rw [gridAk_def, card_intPtSet, gridAkInt_def]
  set R₁ := (Finset.Icc (-(k : ℤ)) ((k : ℤ) + 1)).image (fun i : ℤ ↦ (3 * i - 1, (-1 : ℤ)))
  set R₀ := ((Finset.Icc (-3 * (k : ℤ) - 2) (3 * (k : ℤ) + 3)).filter (· ≠ 1)).image
    (fun i : ℤ ↦ (2 * i - 1, (0 : ℤ)))
  set R₂ := (Finset.Icc (-(k : ℤ) - 1) (k : ℤ)).image (fun i : ℤ ↦ (3 * i + 1, (1 : ℤ)))
  set R₃ : Finset (ℤ × ℤ) := {(-1, 2)}
  have hy₁ : ∀ r ∈ R₁, r.2 = -1 := by
    rintro _ hp; rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
  have hy₀ : ∀ r ∈ R₀, r.2 = 0 := by
    rintro _ hp; rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
  have hy₂ : ∀ r ∈ R₂, r.2 = 1 := by
    rintro _ hp; rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
  have hy₃ : ∀ r ∈ R₃, r.2 = 2 := by
    rintro _ hp; rw [Finset.mem_singleton.mp hp]
  have hd₁₀ : Disjoint R₁ R₀ := Finset.disjoint_left.mpr fun r h1 h0 ↦ by
    have := hy₁ r h1; have := hy₀ r h0; omega
  have hd₁₀_₂ : Disjoint (R₁ ∪ R₀) R₂ := Finset.disjoint_left.mpr fun r h10 h2 ↦ by
    have := hy₂ r h2
    rcases Finset.mem_union.mp h10 with h1 | h0
    · have := hy₁ r h1; omega
    · have := hy₀ r h0; omega
  have hd₁₀₂_₃ : Disjoint (R₁ ∪ R₀ ∪ R₂) R₃ := Finset.disjoint_left.mpr fun r h102 h3 ↦ by
    have := hy₃ r h3
    rcases Finset.mem_union.mp h102 with h10 | h2
    · rcases Finset.mem_union.mp h10 with h1 | h0
      · have := hy₁ r h1; omega
      · have := hy₀ r h0; omega
    · have := hy₂ r h2; omega
  rw [Finset.card_union_of_disjoint hd₁₀₂_₃, Finset.card_union_of_disjoint hd₁₀_₂,
    Finset.card_union_of_disjoint hd₁₀]
  have hc₁ : R₁.card = 2 * k + 2 := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ by
      have := congrArg Prod.fst h; dsimp only at this; omega), Int.card_Icc]
    omega
  have hc₀ : R₀.card = 6 * k + 5 := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ by
      have := congrArg Prod.fst h; dsimp only at this; omega)]
    have herase : (Finset.Icc (-3 * (k : ℤ) - 2) (3 * (k : ℤ) + 3)).filter (· ≠ 1) =
        (Finset.Icc (-3 * (k : ℤ) - 2) (3 * (k : ℤ) + 3)).erase 1 := by
      ext i; simp [and_comm]
    have hmem1 : (1 : ℤ) ∈ Finset.Icc (-3 * (k : ℤ) - 2) (3 * (k : ℤ) + 3) := by
      rw [Finset.mem_Icc]; omega
    rw [herase, Finset.card_erase_of_mem hmem1, Int.card_Icc]
    omega
  have hc₂ : R₂.card = 2 * k + 2 := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ by
      have := congrArg Prod.fst h; dsimp only at this; omega), Int.card_Icc]
    omega
  have hc₃ : R₃.card = 1 := Finset.card_singleton _
  rw [hc₁, hc₀, hc₂, hc₃]
  omega

private def gridBkNeg1 (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ)) ((k : ℤ) + 1)).image (fun i : ℤ ↦ (3 * i - 1, -1))

private def gridBkZero (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-3 * (k : ℤ) - 2) (3 * (k : ℤ) + 3)).image (fun i : ℤ ↦ (2 * i - 1, 0))

private def gridBkPos1 (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ) - 1) (k : ℤ)).image (fun i : ℤ ↦ (3 * i + 1, 1))

private def gridBk (k : ℕ) : Finset (ℤ × ℤ) :=
  gridBkNeg1 k ∪ gridBkZero k ∪ gridBkPos1 k

private theorem mem_gridBk_iff {k : ℕ} {r : ℤ × ℤ} :
    r ∈ gridBk k ↔
      (∃ i : ℤ, -(k : ℤ) ≤ i ∧ i ≤ (k : ℤ) + 1 ∧ r = (3 * i - 1, -1)) ∨
      (∃ i : ℤ, -3 * (k : ℤ) - 2 ≤ i ∧ i ≤ 3 * (k : ℤ) + 3 ∧ r = (2 * i - 1, 0)) ∨
      (∃ i : ℤ, -(k : ℤ) - 1 ≤ i ∧ i ≤ (k : ℤ) ∧ r = (3 * i + 1, 1)) := by
  simp only [gridBk, gridBkNeg1, gridBkZero, gridBkPos1, Finset.mem_union, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro ((⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩) | ⟨i, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨i, h1, h2, rfl⟩
    · exact Or.inr (Or.inl ⟨i, h1, h2, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, h1, h2, rfl⟩)
  · rintro (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr ⟨i, ⟨h1, h2⟩, rfl⟩

private theorem neg_mem_gridBk {k : ℕ} {r : ℤ × ℤ} (hr : r ∈ gridBk k) : -r ∈ gridBk k := by
  rw [mem_gridBk_iff] at hr ⊢
  rcases hr with ⟨i, hi1, hi2, rfl⟩ | ⟨i, hi1, hi2, rfl⟩ | ⟨i, hi1, hi2, rfl⟩
  · right; right
    exact ⟨-i, by omega, by omega, Prod.ext (by dsimp; omega) (by dsimp)⟩
  · right; left
    exact ⟨1 - i, by omega, by omega, Prod.ext (by dsimp; omega) (by dsimp)⟩
  · left
    exact ⟨-i, by omega, by omega, Prod.ext (by dsimp; omega) (by dsimp)⟩

private theorem one_zero_mem_gridBk (k : ℕ) : ((1 : ℤ), (0 : ℤ)) ∈ gridBk k :=
  mem_gridBk_iff.mpr (Or.inr (Or.inl ⟨1, by omega, by omega, rfl⟩))

private theorem gridAkInt_eq_insert_erase (k : ℕ) :
    gridAkInt k = insert (-1, 2) ((gridBk k).erase (1, 0)) := by
  ext r
  rw [mem_gridAkInt_iff, Finset.mem_insert, Finset.mem_erase, mem_gridBk_iff]
  constructor
  · rintro (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, hne, rfl⟩ | ⟨i, h1, h2, rfl⟩ | rfl)
    · exact Or.inr ⟨by intro h; injection h with _ h'; omega, Or.inl ⟨i, h1, h2, rfl⟩⟩
    · refine Or.inr ⟨?_, Or.inr (Or.inl ⟨i, h1, h2, rfl⟩)⟩
      intro h; injection h with h' _; omega
    · exact Or.inr ⟨by intro h; injection h with _ h'; omega, Or.inr (Or.inr ⟨i, h1, h2, rfl⟩)⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hne, ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩⟩)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl ⟨i, h1, h2, rfl⟩
    · exact Or.inr (Or.inl ⟨i, h1, h2, fun hi ↦ hne (by subst hi; rfl), rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, h1, h2, rfl⟩))

private theorem card_finset_neg_symm (V : Finset ℝ) (hsym : ∀ x : ℝ, x ∈ V ↔ -x ∈ V) :
    V.card = 2 * (V.filter (0 < ·)).card + (if (0 : ℝ) ∈ V then 1 else 0) := by
  have hpart : V = V.filter (0 < ·) ∪ V.filter (· < 0) ∪ V.filter (· = 0) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases lt_trichotomy 0 x with hpos | rfl | hneg
    · exact ⟨fun hx ↦ Or.inl (Or.inl ⟨hx, hpos⟩), fun h ↦ by tauto⟩
    · exact ⟨fun hx ↦ Or.inr ⟨hx, rfl⟩, fun h ↦ by tauto⟩
    · exact ⟨fun hx ↦ Or.inl (Or.inr ⟨hx, hneg⟩), fun h ↦ by tauto⟩
  have hd12 : Disjoint (V.filter (0 < ·)) (V.filter (· < 0)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hd12_0 : Disjoint (V.filter (0 < ·) ∪ V.filter (· < 0)) (V.filter (· = 0)) :=
    Finset.disjoint_left.mpr fun x h12 h0 ↦ by
      have hx0 := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · linarith [(Finset.mem_filter.mp h1).2]
      · linarith [(Finset.mem_filter.mp h2).2]
  have hneg_card : (V.filter (· < 0)).card = (V.filter (0 < ·)).card := by
    refine Finset.card_bij (fun x _ ↦ -x)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨(hsym x).mp (Finset.mem_filter.mp hx).1, neg_pos.mpr (Finset.mem_filter.mp hx).2⟩)
      (fun x _ y _ hxy ↦ neg_inj.mp hxy)
      (fun y hy ↦ ⟨-y, Finset.mem_filter.mpr
        ⟨(hsym (-y)).mpr (by simpa using (Finset.mem_filter.mp hy).1),
          neg_lt_zero.mpr (Finset.mem_filter.mp hy).2⟩, neg_neg y⟩)
  have hzero_card : (V.filter (· = 0)).card = if (0 : ℝ) ∈ V then 1 else 0 := by
    split_ifs with h0
    · have heq : V.filter (· = 0) = {0} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0, h⟩⟩
      rw [heq, Finset.card_singleton]
    · have heq : V.filter (· = 0) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl⟩; exact h0 hx
      rw [heq, Finset.card_empty]
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hd12_0, Finset.card_union_of_disjoint hd12,
    hneg_card, hzero_card]
  omega

private def invSlopeH (k : ℕ) : Set ℝ :=
  { t : ℝ | ∃ j : ℤ, -(k : ℤ) - 1 ≤ j ∧ j ≤ (k : ℤ) ∧ t = ((3 * j + 1 : ℤ) : ℝ) }

private def invSlopeJ (k : ℕ) : Set ℝ :=
  { t : ℝ | ∃ j : ℤ, -(k : ℤ) - 1 ≤ j ∧ j ≤ (k : ℤ) ∧
      (t = ((3 * j : ℤ) : ℝ) ∨ t = ((3 * j + 2 : ℤ) : ℝ)) }

private def invSlopeI (k : ℕ) : Set ℝ :=
  { t : ℝ | ∃ m : ℤ, -3 * (k : ℤ) - 3 ≤ m ∧ m ≤ 3 * (k : ℤ) + 2 ∧ t = (m : ℝ) }

private theorem invSlope_disjoint_H_J (k : ℕ) : Disjoint (invSlopeH k) (invSlopeJ k) := by
  rw [Set.disjoint_left]
  rintro t ⟨j₁, _, _, rfl⟩ ⟨j₂, _, _, h2 | h2⟩
  · have : 3 * j₁ + 1 = 3 * j₂ := Int.cast_injective h2
    omega
  · have : 3 * j₁ + 1 = 3 * j₂ + 2 := Int.cast_injective h2
    omega

private theorem invSlopeI_eq_union (k : ℕ) : invSlopeI k = invSlopeH k ∪ invSlopeJ k := by
  ext t
  constructor
  · rintro ⟨m, hm1, hm2, rfl⟩
    set j : ℤ := m / 3
    have hj1 : -(k : ℤ) - 1 ≤ j := by omega
    have hj2 : j ≤ (k : ℤ) := by omega
    have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · right; exact ⟨j, hj1, hj2, Or.inl (congrArg Int.cast (by omega : m = 3 * j))⟩
    · left; exact ⟨j, hj1, hj2, congrArg Int.cast (by omega : m = 3 * j + 1)⟩
    · right; exact ⟨j, hj1, hj2, Or.inr (congrArg Int.cast (by omega : m = 3 * j + 2))⟩
  · rintro (⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl | rfl⟩)
    · exact ⟨3 * j + 1, by omega, by omega, rfl⟩
    · exact ⟨3 * j, by omega, by omega, rfl⟩
    · exact ⟨3 * j + 2, by omega, by omega, rfl⟩

/-- **All-evenness of the infinite family $A_k$**: for every $k \ge 1$, the planar integer set
$A_k$ is all-even. -/
theorem isAllEven_gridAk {k : ℕ} (_hk : 1 ≤ k) : IsAllEven (gridAk k) := by
  rw [isAllEven_finTwo_iff_isLineAllEven, isLineAllEven_iff]
  refine ⟨by rw [gridAk_def, intPtSet_nonempty_iff]; exact ⟨(-1, 2), by simp⟩, fun ℓ ↦ ?_⟩
  induction ℓ using Projectivization.ind with
  | h u hu =>
    by_cases hu1 : u 1 = 0
    · -- Horizontal direction: covered by the 4 lines y ∈ {-1, 0, 1, 2}
      have hu0 : u 0 ≠ 0 := by
        intro h0
        apply hu
        ext i; fin_cases i <;> simp [h0, hu1]
      rw [gridAk_def, lineProjectionCount_intPtSet_mk]
      have himg : (gridAkInt k).image (fun r : ℤ × ℤ ↦ (r.1 : ℝ) * u 1 - (r.2 : ℝ) * u 0) =
          ((gridAkInt k).image Prod.snd).image (fun y : ℤ ↦ -(y : ℝ) * u 0) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun r _ ↦ ?_
        simp [hu1]
      have hinj : Function.Injective (fun y : ℤ ↦ -(y : ℝ) * u 0) := by
        intro y₁ y₂ h
        have h' : -(y₁ : ℝ) = -(y₂ : ℝ) := mul_right_cancel₀ hu0 h
        exact Int.cast_injective (neg_inj.mp h')
      have hy_eq : (gridAkInt k).image Prod.snd = ({-1, 0, 1, 2} : Finset ℤ) := by
        ext y
        simp only [Finset.mem_image, mem_gridAkInt_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨r, (⟨i, _, _, rfl⟩ | ⟨i, _, _, _, rfl⟩ | ⟨i, _, _, rfl⟩ | rfl), rfl⟩ <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨(-1, -1), Or.inl ⟨0, by omega, by omega, rfl⟩, rfl⟩
          · exact ⟨(-1, 0), Or.inr (Or.inl ⟨0, by omega, by omega, by omega, rfl⟩), rfl⟩
          · exact ⟨(1, 1), Or.inr (Or.inr (Or.inl ⟨0, by omega, by omega, rfl⟩)), rfl⟩
          · exact ⟨(-1, 2), Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      have hcard4 : ({-1, 0, 1, 2} : Finset ℤ).card = 4 := by
        have h4 : ({-1, 0, 1, 2} : Finset ℤ) = ([-1, 0, 1, 2] : List ℤ).toFinset := by
          ext y; simp
        rw [h4, card_toFinset_eq_countDistinct]
        decide
      rw [himg, Finset.card_image_of_injective _ hinj, hy_eq, hcard4]
      exact ⟨2, rfl⟩
    · -- Non-horizontal direction with inverse-slope t = u 0 / u 1
      set t : ℝ := u 0 / u 1
      let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, 1]
      have hv : v ≠ 0 := by
        intro h0
        have h1 : v 1 = 0 := congrArg (· 1) h0
        change (1 : ℝ) = 0 at h1
        norm_num at h1
      have hproj : Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv := by
        rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff]
        refine ⟨u 1, hu1, ?_⟩
        ext i; fin_cases i
        · change u 0 = u 1 * t
          dsimp [t]
          rw [mul_div_cancel₀ _ hu1]
        · change u 1 = u 1 * 1
          ring
      let φ : ℤ × ℤ → ℝ := fun r ↦ (r.1 : ℝ) - t * (r.2 : ℝ)
      have hcount_eq : lineProjectionCount (gridAk k) (Projectivization.mk ℝ u hu) =
          ((gridAkInt k).image φ).card := by
        rw [hproj, gridAk_def, lineProjectionCount_intPtSet_mk]
        congr 1
        refine Finset.image_congr fun r _ ↦ ?_
        change (r.1 : ℝ) * 1 - (r.2 : ℝ) * t = (r.1 : ℝ) - t * (r.2 : ℝ)
        ring
      rw [hcount_eq]
      set VB : Finset ℝ := (gridBk k).image φ
      set VB' : Finset ℝ := ((gridBk k).erase (1, 0)).image φ
      set VA : Finset ℝ := (gridAkInt k).image φ
      -- 1. Central symmetry of VB around 0
      have hVB_sym : ∀ x : ℝ, x ∈ VB ↔ -x ∈ VB := by
        have haux : ∀ x : ℝ, x ∈ VB → -x ∈ VB := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          refine Finset.mem_image.mpr ⟨-r, neg_mem_gridBk hr, ?_⟩
          dsimp [φ]; push_cast; ring
        exact fun x ↦ ⟨haux x, fun hx ↦ by simpa using haux (-x) hx⟩
      have h0_mem_VB : (0 : ℝ) ∈ VB ↔ t ∈ invSlopeH k := by
        simp only [VB, Finset.mem_image, mem_gridBk_iff, invSlopeH, Set.mem_ofPred, φ]
        constructor
        · rintro ⟨r, (⟨i, h1, h2, rfl⟩ | ⟨i, _, _, rfl⟩ | ⟨j, h1, h2, rfl⟩), hφ⟩
          · refine ⟨-i, by omega, by omega, ?_⟩
            push_cast at hφ ⊢; linarith
          · dsimp at hφ; push_cast at hφ
            have hodd : (2 * i - 1 : ℤ) = 0 :=
              Int.cast_injective (by push_cast; linarith : ((2 * i - 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ))
            omega
          · refine ⟨j, h1, h2, ?_⟩
            push_cast at hφ ⊢; linarith
        · rintro ⟨j, h1, h2, ht⟩
          refine ⟨(3 * j + 1, 1), Or.inr (Or.inr ⟨j, h1, h2, rfl⟩), ?_⟩
          rw [ht]; dsimp; push_cast; ring
      have hVB_card := card_finset_neg_symm VB hVB_sym
      -- 2. Removing q = (1, 0) from B
      have hVB_eq_ins : VB = insert (1 : ℝ) VB' := by
        have hB_ins : gridBk k = insert (1, 0) ((gridBk k).erase (1, 0)) :=
          (Finset.insert_erase (one_zero_mem_gridBk k)).symm
        calc VB = (insert (1, 0) ((gridBk k).erase (1, 0))).image φ := by rw [← hB_ins]
          _ = insert (φ (1, 0)) VB' := Finset.image_insert _ _ _
          _ = insert (1 : ℝ) VB' := by
            have hφ10 : φ (1, 0) = 1 := by dsimp [φ]; ring
            rw [hφ10]
      have h1_mem_VB' : (1 : ℝ) ∈ VB' ↔ t ∈ invSlopeJ k := by
        simp only [VB', Finset.mem_image, Finset.mem_erase, mem_gridBk_iff, invSlopeJ,
          Set.mem_ofPred, φ]
        constructor
        · rintro ⟨r, ⟨hne, ⟨i, h1, h2, rfl⟩ | ⟨i, _, _, rfl⟩ | ⟨j, h1, h2, rfl⟩⟩, hφ⟩
          · refine ⟨-i, by omega, by omega, Or.inr ?_⟩
            push_cast at hφ ⊢; linarith
          · dsimp at hφ; push_cast at hφ
            have hi1 : 2 * i - 1 = 1 :=
              Int.cast_injective (by push_cast; linarith : ((2 * i - 1 : ℤ) : ℝ) = ((1 : ℤ) : ℝ))
            exact absurd (by rw [hi1]) hne
          · refine ⟨j, h1, h2, Or.inl ?_⟩
            push_cast at hφ ⊢; linarith
        · rintro ⟨j, h1, h2, ht | ht⟩
          · refine ⟨(3 * j + 1, 1), ⟨by intro h; injection h with _ h'; omega,
              Or.inr (Or.inr ⟨j, h1, h2, rfl⟩)⟩, ?_⟩
            rw [ht]; dsimp; push_cast; ring
          · refine ⟨(3 * (-j) - 1, -1), ⟨by intro h; injection h with _ h'; omega,
              Or.inl ⟨-j, by omega, by omega, rfl⟩⟩, ?_⟩
            rw [ht]; dsimp; push_cast; ring
      -- 3. Adding p = (-1, 2) to B \ {q}
      have hVA_eq_ins : VA = insert (-1 - 2 * t) VB' := by
        calc VA = (insert (-1, 2) ((gridBk k).erase (1, 0))).image φ := by
              rw [← gridAkInt_eq_insert_erase]
          _ = insert (φ (-1, 2)) VB' := Finset.image_insert _ _ _
          _ = insert (-1 - 2 * t) VB' := by
            have hφp : φ (-1, 2) = -1 - 2 * t := by dsimp [φ]; ring
            rw [hφp]
      have hp_mem_VB' : -1 - 2 * t ∈ VB' ↔ t ∈ invSlopeI k := by
        simp only [VB', Finset.mem_image, Finset.mem_erase, mem_gridBk_iff, invSlopeI,
          Set.mem_ofPred, φ]
        constructor
        · rintro ⟨r, ⟨_, ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩ | ⟨j, h1, h2, rfl⟩⟩, hφ⟩
          · refine ⟨-i, by omega, by omega, ?_⟩
            push_cast at hφ ⊢; linarith
          · refine ⟨-i, by omega, by omega, ?_⟩
            push_cast at hφ ⊢; linarith
          · refine ⟨-3 * j - 2, by omega, by omega, ?_⟩
            push_cast at hφ ⊢; linarith
        · rintro ⟨m, hm1, hm2, ht⟩
          by_cases hm_neg1 : m = -1
          · subst hm_neg1
            refine ⟨(2, -1), ⟨by intro h; injection h with _ h'; omega,
              Or.inl ⟨1, by omega, by omega, rfl⟩⟩, ?_⟩
            rw [ht]; dsimp; push_cast; ring
          · refine ⟨(2 * (-m) - 1, 0), ⟨by intro h; injection h with h' _; omega,
              Or.inr (Or.inl ⟨-m, by omega, by omega, rfl⟩)⟩, ?_⟩
            rw [ht]; dsimp; push_cast; ring
      -- 4. Parity summary across H, J = I \ H, and ℝ \ I
      by_cases htI : t ∈ invSlopeI k
      · have hp_in : -1 - 2 * t ∈ VB' := hp_mem_VB'.mpr htI
        have hVA_card : VA.card = VB'.card := by
          rw [hVA_eq_ins, Finset.insert_eq_of_mem hp_in]
        rcases (invSlopeI_eq_union k ▸ htI) with htH | htJ
        · -- Case t ∈ H: VB odd, loses 1 at q, gains 0 at p
          have h0_in : (0 : ℝ) ∈ VB := h0_mem_VB.mpr htH
          have ht_notJ : t ∉ invSlopeJ k :=
            Set.disjoint_left.mp (invSlope_disjoint_H_J k) htH
          have h1_not : (1 : ℝ) ∉ VB' := fun h ↦ ht_notJ (h1_mem_VB'.mp h)
          have hVB_succ : VB.card = VB'.card + 1 := by
            rw [hVB_eq_ins, Finset.card_insert_of_notMem h1_not]
          simp only [h0_in, ↓reduceIte] at hVB_card
          rw [hVA_card]
          exact ⟨(VB.filter (0 < ·)).card, by omega⟩
        · -- Case t ∈ J = I \ H: VB even, loses 0 at q, gains 0 at p
          have ht_notH : t ∉ invSlopeH k := fun h ↦
            Set.disjoint_left.mp (invSlope_disjoint_H_J k) h htJ
          have h0_not : (0 : ℝ) ∉ VB := fun h ↦ ht_notH (h0_mem_VB.mp h)
          have h1_in : (1 : ℝ) ∈ VB' := h1_mem_VB'.mpr htJ
          have hVB_eq' : VB.card = VB'.card := by
            rw [hVB_eq_ins, Finset.insert_eq_of_mem h1_in]
          simp only [h0_not, ↓reduceIte] at hVB_card
          rw [hVA_card, ← hVB_eq']
          exact ⟨(VB.filter (0 < ·)).card, by omega⟩
      · -- Case t ∉ I: VB even, loses 1 at q, gains 1 at p
        have ht_notH : t ∉ invSlopeH k := fun h ↦
          htI ((invSlopeI_eq_union k).symm ▸ Or.inl h)
        have ht_notJ : t ∉ invSlopeJ k := fun h ↦
          htI ((invSlopeI_eq_union k).symm ▸ Or.inr h)
        have h0_not : (0 : ℝ) ∉ VB := fun h ↦ ht_notH (h0_mem_VB.mp h)
        have h1_not : (1 : ℝ) ∉ VB' := fun h ↦ ht_notJ (h1_mem_VB'.mp h)
        have hp_not : -1 - 2 * t ∉ VB' := fun h ↦ htI (hp_mem_VB'.mp h)
        have hVB_succ : VB.card = VB'.card + 1 := by
          rw [hVB_eq_ins, Finset.card_insert_of_notMem h1_not]
        have hVA_succ : VA.card = VB'.card + 1 := by
          rw [hVA_eq_ins, Finset.card_insert_of_notMem hp_not]
        simp only [h0_not, ↓reduceIte] at hVB_card
        rw [hVA_succ, ← hVB_succ]
        exact ⟨(VB.filter (0 < ·)).card, by omega⟩

/-- For every $k \ge 1$, the triangle $\{(-1, 2), (-2, 1), (1, 1)\}$ is monotonically contagious
in $A_k$: direction $ab = (-1, -1)$ infects $(-3, 0)$ and $(-4, -1)$, after which the horizontal
direction $bc = (3, 0)$ infects all remaining points of $A_k$. -/
theorem isMonotoneContagiousTriangle_gridAk {k : ℕ} (hk : 1 ≤ k) :
    IsMonotoneContagiousTriangle (gridAk k) {intPt (-1, 2), intPt (-2, 1), intPt (1, 1)} := by
  rw [gridAk_def]
  have ha : ((-1 : ℤ), (2 : ℤ)) ∈ gridAkInt k :=
    mem_gridAkInt_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hb : ((-2 : ℤ), (1 : ℤ)) ∈ gridAkInt k :=
    mem_gridAkInt_iff.mpr (Or.inr (Or.inr (Or.inl ⟨-1, by omega, by omega, rfl⟩)))
  have hc : ((1 : ℤ), (1 : ℤ)) ∈ gridAkInt k :=
    mem_gridAkInt_iff.mpr (Or.inr (Or.inr (Or.inl ⟨0, by omega, by omega, rfl⟩)))
  have hd : ((-3 : ℤ), (0 : ℤ)) ∈ gridAkInt k :=
    mem_gridAkInt_iff.mpr (Or.inr (Or.inl ⟨-1, by omega, by omega, by omega, rfl⟩))
  have he : ((-4 : ℤ), (-1 : ℤ)) ∈ gridAkInt k :=
    mem_gridAkInt_iff.mpr (Or.inl ⟨-1, by omega, by omega, rfl⟩)
  have hcol :
      (((-2 : ℤ) - (-1)) * ((1 : ℤ) - 2)) ≠ (((1 : ℤ) - 2) * ((1 : ℤ) - (-1))) := by omega
  refine isMonotoneContagiousTriangle_intPtSet_of_steps ha hb hc hcol ?_
  let T₀ : Finset (ℤ × ℤ) := {(-1, 2), (-2, 1), (1, 1)}
  let U₁ : Finset (ℤ × ℤ) := insert (-3, 0) T₀
  let U₂ : Finset (ℤ × ℤ) := insert (-4, -1) U₁
  have hmemT₀_a : ((-1 : ℤ), (2 : ℤ)) ∈ T₀ := Finset.mem_insert_self _ _
  have hmemT₀_b : ((-2 : ℤ), (1 : ℤ)) ∈ T₀ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmemT₀_c : ((1 : ℤ), (1 : ℤ)) ∈ T₀ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hd_not_T₀ : ((-3 : ℤ), (0 : ℤ)) ∉ T₀ := by
    simp only [T₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have he_not_U₁ : ((-4 : ℤ), (-1 : ℤ)) ∉ U₁ := by
    simp only [U₁, T₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hstep1 : IntMonotoneStep (gridAkInt k) T₀ U₁ :=
    ⟨(-3, 0), hd, hd_not_T₀, (-2, 1), hmemT₀_b, (-1, 2), hmemT₀_a,
      (-2, 1), hmemT₀_b, fun h ↦ by injection h with h1 _; omega, by omega, rfl⟩
  have hstep2 : IntMonotoneStep (gridAkInt k) U₁ U₂ :=
    ⟨(-4, -1), he, he_not_U₁, (-3, 0), Finset.mem_insert_self _ _,
      (-1, 2), Finset.mem_insert_of_mem hmemT₀_a,
      (-2, 1), Finset.mem_insert_of_mem hmemT₀_b,
      fun h ↦ by injection h with h1 _; omega, by omega, rfl⟩
  have hmemU₂_e : ((-4 : ℤ), (-1 : ℤ)) ∈ U₂ := Finset.mem_insert_self _ _
  have hmemU₂_d : ((-3 : ℤ), (0 : ℤ)) ∈ U₂ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmemU₂_a : ((-1 : ℤ), (2 : ℤ)) ∈ U₂ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemT₀_a)
  have hmemU₂_b : ((-2 : ℤ), (1 : ℤ)) ∈ U₂ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemT₀_b)
  have hmemU₂_c : ((1 : ℤ), (1 : ℤ)) ∈ U₂ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemT₀_c)
  have hU₂_sub : U₂ ⊆ gridAkInt k := by
    intro u hu
    simp only [U₂, U₁, T₀, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hrest : ∀ F : Finset (ℤ × ℤ), F ⊆ gridAkInt k \ U₂ →
      Relation.ReflTransGen (IntMonotoneStep (gridAkInt k)) U₂ (U₂ ∪ F) := by
    intro F
    refine Finset.induction_on F (fun _ ↦ by rw [Finset.union_empty]) ?_
    intro z F hzF ih hins
    have hF_sub : F ⊆ gridAkInt k \ U₂ := (Finset.subset_insert z F).trans hins
    have hz_diff : z ∈ gridAkInt k \ U₂ := hins (Finset.mem_insert_self z F)
    have hzA : z ∈ gridAkInt k := (Finset.mem_sdiff.mp hz_diff).1
    have hzU₂ : z ∉ U₂ := (Finset.mem_sdiff.mp hz_diff).2
    have hzUF : z ∉ U₂ ∪ F := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hzU₂, hzF⟩
    have hy_ex : ∃ y ∈ U₂, z.2 = y.2 := by
      rcases mem_gridAkInt_iff.mp hzA with
        ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl
      · exact ⟨(-4, -1), hmemU₂_e, rfl⟩
      · exact ⟨(-3, 0), hmemU₂_d, rfl⟩
      · exact ⟨(-2, 1), hmemU₂_b, rfl⟩
      · exact absurd hmemU₂_a hzU₂
    rcases hy_ex with ⟨y, hyU₂, hy_eq⟩
    have hstepF : IntMonotoneStep (gridAkInt k) (U₂ ∪ F) (insert z (U₂ ∪ F)) :=
      ⟨z, hzA, hzUF, y, Finset.mem_union_left F hyU₂,
        (-2, 1), Finset.mem_union_left F hmemU₂_b,
        (1, 1), Finset.mem_union_left F hmemU₂_c,
        fun h ↦ by injection h with h1 _; omega, by rw [hy_eq]; ring, rfl⟩
    rw [Finset.union_insert z U₂ F]
    exact Relation.ReflTransGen.tail (ih hF_sub) hstepF
  have hreach_rest := hrest (gridAkInt k \ U₂) Finset.Subset.rfl
  rw [Finset.union_sdiff_of_subset hU₂_sub] at hreach_rest
  exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.head hstep2 hreach_rest)

/-- For every $k \ge 1$, the set $A_k$ has a monotonically contagious triangle. -/
theorem hasMonotoneContagiousTriangle_gridAk {k : ℕ} (hk : 1 ≤ k) :
    HasMonotoneContagiousTriangle (gridAk k) :=
  hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_gridAk hk⟩

/-- For every $k \ge 1$, the set $A_k$ is height-rigid. -/
theorem isHeightRigid_gridAk {k : ℕ} (hk : 1 ≤ k) : IsHeightRigid (gridAk k) :=
  isHeightRigid_of_hasContagiousTriangle
    (hasMonotoneContagiousTriangle_gridAk hk).hasContagiousTriangle

end InfiniteFamilyAk

end Papers.arxiv_2610_38864
