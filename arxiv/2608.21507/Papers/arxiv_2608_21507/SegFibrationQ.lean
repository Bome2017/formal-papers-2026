module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hofscheier, Vadym Kurylenko,
   Benjamin Nill, "A very ample lattice polytope with a non-unimodal $h^*$-vector",
   arXiv:2608.21507, https://arxiv.org/abs/2608.21507. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21507.CycleEdgePolytope

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Segmental Fibration $Q_a = \mathcal{P}_{15, a}$ and Proposition 1.2

This module constructs the lattice segmental fibration
$$Q_a = \mathcal{P}_{15, a}
  = \mathrm{conv}\bigl((u_0, a), (u_0, a+1), (u_i, 0), (u_i, 1) : 1 \le i \le 29\bigr)
  \subset \mathbb{R}^{31}$$
over `cycleEdgePolytope`, with the paper's target polytope $Q = \mathcal{P}_{15, 332}$. We prove
all properties in Proposition 1.2 of `arXiv:2608.21507`:

1. `affineDim_segFibration`: $\dim_{\mathrm{aff}}(Q_a) = 29$ for all $a \in \mathbb{N}$.
2. `extremePoints_segFibration`, `card_extremePoints_segFibration`: the vertices of $Q_a$ are
   precisely the $60$ generating lattice points.
3. `isVeryAmple_segFibration`: $Q_a$ is very ample whenever $a \ge 1$ (with threshold $N = a$).
4. `not_hasIDP_segFibration`: $Q_a$ is not IDP whenever $a \ge 17$, witnessed by
   $((1, \dots, 1), 16) \in L_{15}(Q_a)$.

The exact Ehrhart polynomial and $h^*$-polynomial of $Q_a$ (completing Proposition 1.2) are
established in `Papers.arxiv_2608_21507.HStarPolyQ`.

## Main declarations

- `Papers.arxiv_2608_21507.liftVec31`, `Papers.arxiv_2608_21507.fibrationVert`,
  `Papers.arxiv_2608_21507.fibrationVerts`, `Papers.arxiv_2608_21507.segFibration`,
  `Papers.arxiv_2608_21507.polytopeQ`.
- `Papers.arxiv_2608_21507.mem_smul_segFibration_iff`,
  `Papers.arxiv_2608_21507.mem_latticeSet_segFibration_iff`.
- `Papers.arxiv_2608_21507.affineDim_segFibration`,
  `Papers.arxiv_2608_21507.extremePoints_segFibration`,
  `Papers.arxiv_2608_21507.card_extremePoints_segFibration`.
- `Papers.arxiv_2608_21507.isVeryAmple_segFibration`,
  `Papers.arxiv_2608_21507.not_hasIDP_segFibration`.

## Source correspondence

- `main.tex` lines 166–188 and 210: definition of $Q$ and
  $\mathcal{P}_{15, a}$, and Proposition 1.2(1)–(3).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise Polynomial

namespace Papers.arxiv_2608_21507

open LatticePolytope

/-! ### 1. Construction and membership characterization of $Q_a = \mathcal{P}_{15, a}$ -/

section FibrationDef

/-- Append a $31$-st coordinate $y$ to a vector $u \in \alpha^{30}$ as `Fin 31 → α`. -/
def liftVec31 {α : Type*} (u : Fin 30 → α) (y : α) : Fin 31 → α := Fin.snoc u y

/-- Definitional characterization of `liftVec31`. -/
theorem liftVec31_def {α : Type*} (u : Fin 30 → α) (y : α) :
    liftVec31 u y = Fin.snoc u y := by rfl

@[simp, grind =] lemma liftVec31_castSucc {α : Type*} (u : Fin 30 → α) (y : α) (i : Fin 30) :
    liftVec31 u y i.castSucc = u i := by
  simp [liftVec31_def]

lemma liftVec31_last {α : Type*} (u : Fin 30 → α) (y : α) :
    liftVec31 u y (Fin.last 30) = y := by
  rw [liftVec31_def]; exact Fin.snoc_last (α := fun _ ↦ α) y u

@[simp, grind =] lemma liftVec31_thirty {α : Type*} (u : Fin 30 → α) (y : α) :
    liftVec31 u y 30 = y := liftVec31_last u y

lemma liftVec31_eq_self {α : Type*} (z : Fin 31 → α) :
    liftVec31 (fun i : Fin 30 ↦ z i.castSucc) (z (Fin.last 30)) = z := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i; simp

lemma liftVec31_injective {α : Type*} :
    Function.Injective (fun p : (Fin 30 → α) × α ↦ liftVec31 p.1 p.2) := by
  rintro ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ h
  have hu : u₁ = u₂ := funext fun i ↦ by simpa using congrFun h i.castSucc
  have hy : y₁ = y₂ := by simpa using congrFun h (Fin.last 30)
  rw [hu, hy]

@[simp] lemma liftVec31_zero {α : Type*} [Zero α] :
    liftVec31 (0 : Fin 30 → α) (0 : α) = 0 := by
  ext j; refine Fin.lastCases ?_ ?_ j <;> simp

@[simp] lemma liftVec31_add {α : Type*} [Add α] (u₁ u₂ : Fin 30 → α) (y₁ y₂ : α) :
    liftVec31 u₁ y₁ + liftVec31 u₂ y₂ = liftVec31 (u₁ + u₂) (y₁ + y₂) := by
  ext j; refine Fin.lastCases ?_ ?_ j <;> simp

@[simp] lemma liftVec31_sub {α : Type*} [Sub α] (u₁ u₂ : Fin 30 → α) (y₁ y₂ : α) :
    liftVec31 u₁ y₁ - liftVec31 u₂ y₂ = liftVec31 (u₁ - u₂) (y₁ - y₂) := by
  ext j; refine Fin.lastCases ?_ ?_ j <;> simp

lemma liftVec31_smul {R α : Type*} [SMul R α] (r : R) (u : Fin 30 → α) (y : α) :
    r • liftVec31 u y = liftVec31 (r • u) (r • y) := by
  ext j; refine Fin.lastCases ?_ ?_ j <;> simp

lemma liftVec31_sum {ι α : Type*} [AddCommMonoid α] (s : Finset ι)
    (u : ι → Fin 30 → α) (y : ι → α) :
    (∑ i ∈ s, liftVec31 (u i) (y i)) = liftVec31 (∑ i ∈ s, u i) (∑ i ∈ s, y i) := by
  ext j
  rw [Finset.sum_apply]
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro k; simp [Finset.sum_apply]

@[simp] lemma intCast_liftVec31 (u : Fin 30 → ℤ) (y : ℤ) :
    intCast (liftVec31 u y) = liftVec31 (intCast u) (y : ℝ) := by
  ext j
  refine Fin.lastCases ?_ ?_ j <;> simp [intCast_apply]

/-- The $60$ generating lattice vertices of the segmental fibration $\mathcal{P}_{15, a}$:
$(u_0, a), (u_0, a+1)$ over $u_0$, and $(u_i, 0), (u_i, 1)$ over $u_i$ for $1 \le i \le 29$. -/
def fibrationVert (a : ℕ) (i : Fin 30) (upper : Bool) : Fin 31 → ℤ :=
  liftVec31 (cycleEdgeVec i) ((if i = 0 then (a : ℤ) else 0) + (if upper then 1 else 0))

/-- Definitional characterization of `fibrationVert`. -/
theorem fibrationVert_def (a : ℕ) (i : Fin 30) (upper : Bool) :
    fibrationVert a i upper =
      liftVec31 (cycleEdgeVec i) ((if i = 0 then (a : ℤ) else 0) + (if upper then 1 else 0)) := by
  rfl

/-- Distinct parameters `(i, upper)` yield distinct lattice vertices `fibrationVert a i upper`. -/
theorem fibrationVert_injective (a : ℕ) :
    Function.Injective (fun p : Fin 30 × Bool ↦ fibrationVert a p.1 p.2) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hbase : cycleEdgeVec i₁ = cycleEdgeVec i₂ := funext fun j ↦ by
    simpa [fibrationVert] using congrFun h j.castSucc
  have hi : i₁ = i₂ := cycleEdgeVec_injective hbase
  subst hi
  have hlast : (if b₁ then (1 : ℤ) else 0) = (if b₂ then 1 else 0) := by
    have h0 := congrFun h (Fin.last 30)
    simp only [fibrationVert, liftVec31_last] at h0
    linarith
  cases b₁ <;> cases b₂ <;> simp at hlast ⊢

/-- The finite set of $60$ generating lattice vertices of $\mathcal{P}_{15, a}$. -/
def fibrationVerts (a : ℕ) : Finset (Fin 31 → ℤ) :=
  (Finset.univ : Finset (Fin 30 × Bool)).image (fun p ↦ fibrationVert a p.1 p.2)

/-- Definitional characterization of `fibrationVerts`. -/
theorem fibrationVerts_def (a : ℕ) :
    fibrationVerts a =
      (Finset.univ : Finset (Fin 30 × Bool)).image (fun p ↦ fibrationVert a p.1 p.2) := by rfl

/-- The generating vertex finset `fibrationVerts a` has cardinality $60$. -/
theorem card_fibrationVerts (a : ℕ) : (fibrationVerts a).card = 60 := by
  rw [fibrationVerts_def, Finset.card_image_of_injective _ (fibrationVert_injective a),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- Canonical bijection between `Fin 30 × Bool` and `fibrationVerts a`. -/
noncomputable def fibrationVertEquiv (a : ℕ) : Fin 30 × Bool ≃ fibrationVerts a :=
  Equiv.ofBijective
    (fun p ↦ ⟨fibrationVert a p.1 p.2, by simp [fibrationVerts_def]⟩)
    ⟨fun _ _ h ↦ fibrationVert_injective a (congrArg Subtype.val h),
     fun ⟨v, hv⟩ ↦ by
       rw [fibrationVerts_def, Finset.mem_image] at hv
       rcases hv with ⟨p, _, rfl⟩
       exact ⟨p, rfl⟩⟩

@[simp] lemma fibrationVertEquiv_apply_val (a : ℕ) (p : Fin 30 × Bool) :
    (fibrationVertEquiv a p).1 = fibrationVert a p.1 p.2 := by
  exact congrArg Subtype.val (Equiv.ofBijective_apply _ _ p)

/-- The Lasoń–Michałek lattice segmental fibration $\mathcal{P}_{15, a} \subset \mathbb{R}^{31}$.
-/
def segFibration (a : ℕ) : Set (Fin 31 → ℝ) := latticePolytope (fibrationVerts a)

/-- Definitional characterization of `segFibration`. -/
theorem segFibration_def (a : ℕ) :
    segFibration a = latticePolytope (fibrationVerts a) := by rfl

/-- The target $29$-dimensional lattice polytope $Q = \mathcal{P}_{15, 332} \subset \mathbb{R}^{31}$
from `arXiv:2608.21507`. -/
def polytopeQ : Set (Fin 31 → ℝ) := segFibration 332

/-- Definitional characterization of `polytopeQ`. -/
theorem polytopeQ_def : polytopeQ = segFibration 332 := by rfl

/-- `segFibration a` is nonempty. -/
theorem segFibration_nonempty (a : ℕ) : (segFibration a).Nonempty := by
  rw [segFibration_def, latticePolytope_nonempty_iff, fibrationVerts_def]
  exact Finset.univ_nonempty.image _

/-- `segFibration a` is a lattice polytope. -/
theorem isLatticePolytope_segFibration (a : ℕ) : IsLatticePolytope (segFibration a) :=
  ⟨fibrationVerts a, segFibration_def a⟩

/-- Nonnegative weight parameterization of the $k$-th dilation `k • segFibration a`. -/
theorem mem_smul_segFibration_iff_exists_weights {a k : ℕ} {z : Fin 31 → ℝ} :
    z ∈ (k : ℝ) • segFibration a ↔
      ∃ w s : Fin 30 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i : Fin 30, w i = (k : ℝ)) ∧
        z = liftVec31 (∑ i : Fin 30, w i • intCast (cycleEdgeVec i))
          ((a : ℝ) * w 0 + ∑ i : Fin 30, s i) := by
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.cast_zero]
    rw [Set.zero_smul_set (segFibration_nonempty a), Set.mem_zero]
    constructor
    · rintro rfl
      exact ⟨0, 0, fun _ ↦ ⟨le_rfl, le_rfl⟩, by simp, by simp⟩
    · rintro ⟨w, s, hsw, hwsum, rfl⟩
      have hw0 : ∀ i, w i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hsw j).1.trans (hsw j).2).mp hwsum i
          (Finset.mem_univ i)
      have hs0 : ∀ i, s i = 0 := fun i ↦ le_antisymm ((hsw i).2.trans (hw0 i).le) (hsw i).1
      have hsumw : (∑ i : Fin 30, w i • intCast (cycleEdgeVec i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hw0 i, zero_smul]
      have hsums : (∑ i : Fin 30, s i) = 0 := Finset.sum_eq_zero fun i _ ↦ hs0 i
      simp [hsumw, hsums, hw0 0]
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [segFibration_def, mem_latticePolytope_iff_exists_weights] at hq
      rcases hq with ⟨c, hc0, hcsum, hq_eq⟩
      rw [hq_eq]
      let w₀ : Fin 30 → ℝ := fun i ↦ (k : ℝ) * c (fibrationVertEquiv a (i, false))
      let w₁ : Fin 30 → ℝ := fun i ↦ (k : ℝ) * c (fibrationVertEquiv a (i, true))
      refine ⟨fun i ↦ w₀ i + w₁ i, w₁, fun i ↦
        ⟨mul_nonneg hkpos.le (hc0 _), le_add_of_nonneg_left (mul_nonneg hkpos.le (hc0 _))⟩, ?_, ?_⟩
      · have hpair : ∑ p : Fin 30 × Bool, c (fibrationVertEquiv a p) = 1 := by
          rw [Fintype.sum_equiv (fibrationVertEquiv a) _ (fun v ↦ c v) (fun _ ↦ rfl), hcsum]
        rw [Fintype.sum_prod_type] at hpair
        have hpair' : ∑ i : Fin 30,
            (c (fibrationVertEquiv a (i, false)) + c (fibrationVertEquiv a (i, true))) = 1 := by
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hpair
          simp [add_comm]
        simp only [w₀, w₁, ← mul_add, ← Finset.mul_sum, hpair', mul_one]
      · rw [Finset.smul_sum, ← Fintype.sum_equiv (fibrationVertEquiv a)
          (fun p ↦ ((k : ℝ) * c (fibrationVertEquiv a p)) •
            intCast (fibrationVert a p.1 p.2))
          (fun v ↦ (k : ℝ) • c v • intCast v.1) (fun p ↦ by rw [smul_smul]; rfl)]
        rw [Fintype.sum_prod_type]
        have hstep : ∀ i : Fin 30,
            (∑ b : Bool, ((k : ℝ) * c (fibrationVertEquiv a (i, b))) •
              intCast (fibrationVert a i b)) =
              liftVec31 ((w₀ i + w₁ i) • intCast (cycleEdgeVec i))
                ((if i = 0 then (a : ℝ) else 0) * (w₀ i + w₁ i) + w₁ i) := fun i ↦ by
          simp only [Fintype.sum_bool, fibrationVert, intCast_liftVec31, liftVec31_smul,
            liftVec31_add, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_ite,
            Int.cast_natCast, Int.cast_zero, Int.cast_one]
          refine congrArg₂ liftVec31 ?_ ?_
          · rw [add_smul, add_comm]
          · simp only [w₀, w₁, smul_eq_mul]; split_ifs <;> ring
        simp_rw [hstep, liftVec31_sum, Finset.sum_add_distrib]
        refine congrArg (liftVec31 _) ?_
        rw [Finset.sum_eq_single (0 : Fin 30)]
        · simp
        · intro i _ hi; simp [hi]
        · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    · rintro ⟨w, s, hsw, hwsum, rfl⟩
      let cFun : Fin 30 × Bool → ℝ := fun p ↦
        if p.2 then s p.1 / (k : ℝ) else (w p.1 - s p.1) / (k : ℝ)
      let c : fibrationVerts a → ℝ := fun v ↦ cFun ((fibrationVertEquiv a).symm v)
      have hc0 : ∀ v, 0 ≤ c v := fun v ↦ by
        dsimp only [c, cFun]
        split_ifs
        · exact div_nonneg (hsw _).1 hkpos.le
        · exact div_nonneg (sub_nonneg.mpr (hsw _).2) hkpos.le
      have hcsum : ∑ v : fibrationVerts a, c v = 1 := by
        rw [← Fintype.sum_equiv (fibrationVertEquiv a) cFun c (fun p ↦ by simp [c])]
        rw [Fintype.sum_prod_type]
        have hstep : ∀ i : Fin 30, (∑ b : Bool, cFun (i, b)) = w i / (k : ℝ) := fun i ↦ by
          simp only [Fintype.sum_bool, cFun, ↓reduceIte, Bool.false_eq_true]
          ring
        simp_rw [hstep, ← Finset.sum_div, hwsum, div_self hkpos.ne']
      refine ⟨∑ v : fibrationVerts a, c v • intCast v.1, ?_, ?_⟩
      · rw [segFibration_def, mem_latticePolytope_iff_exists_weights]
        exact ⟨c, hc0, hcsum, rfl⟩
      · rw [Finset.smul_sum, ← Fintype.sum_equiv (fibrationVertEquiv a)
          (fun p ↦ ((k : ℝ) * cFun p) • intCast (fibrationVert a p.1 p.2))
          (fun v ↦ (k : ℝ) • c v • intCast v.1) (fun p ↦ by simp [c, smul_smul])]
        rw [Fintype.sum_prod_type]
        have hstep : ∀ i : Fin 30,
            (∑ b : Bool, ((k : ℝ) * cFun (i, b)) • intCast (fibrationVert a i b)) =
              liftVec31 (w i • intCast (cycleEdgeVec i))
                ((if i = 0 then (a : ℝ) else 0) * w i + s i) := fun i ↦ by
          have hk0 : (k : ℝ) * (s i / (k : ℝ)) = s i := mul_div_cancel₀ _ hkpos.ne'
          have hk1 : (k : ℝ) * ((w i - s i) / (k : ℝ)) = w i - s i := mul_div_cancel₀ _ hkpos.ne'
          simp only [Fintype.sum_bool, cFun, ↓reduceIte, Bool.false_eq_true, hk0, hk1,
            fibrationVert, intCast_liftVec31, liftVec31_smul, liftVec31_add, Int.cast_add,
            Int.cast_ite, Int.cast_natCast, Int.cast_zero, Int.cast_one]
          refine congrArg₂ liftVec31 ?_ ?_
          · rw [← add_smul, add_sub_cancel]
          · simp only [smul_eq_mul]; split_ifs <;> ring
        simp_rw [hstep, liftVec31_sum, Finset.sum_add_distrib]
        refine congrArg (liftVec31 _) ?_
        rw [Finset.sum_eq_single (0 : Fin 30)]
        · simp
        · intro i _ hi; simp [hi]
        · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- Exact inequality characterization of membership in the real dilation `k • segFibration a`. -/
theorem mem_smul_segFibration_iff {a k : ℕ} {x : Fin 30 → ℝ} {y : ℝ} :
    liftVec31 x y ∈ (k : ℝ) • segFibration a ↔
      x ∈ (k : ℝ) • cycleEdgePolytope ∧
        (a : ℝ) * realLowerBound x ≤ y ∧ y ≤ (a : ℝ) * realUpperBound x + (k : ℝ) := by
  rw [mem_smul_segFibration_iff_exists_weights]
  constructor
  · rintro ⟨w, s, hsw, hwsum, hzeq⟩
    have hx : x = ∑ i : Fin 30, w i • intCast (cycleEdgeVec i) := funext fun j ↦ by
      simpa using congrFun hzeq j.castSucc
    have hy : y = (a : ℝ) * w 0 + ∑ i : Fin 30, s i := by
      simpa using congrFun hzeq (Fin.last 30)
    have hxB : x ∈ (k : ℝ) • cycleEdgePolytope :=
      mem_smul_cycleEdgePolytope_iff_exists_weights.mpr
        ⟨w, fun i ↦ (hsw i).1.trans (hsw i).2, hwsum, hx⟩
    obtain ⟨hwf, _, _⟩ := weights_formula_of_sum_smul hx
    have hbounds := (forall_nonneg_realAltPrefix_add_iff x (w 0)).mp fun i ↦ by
      rw [← hwf i]; exact (hsw i).1.trans (hsw i).2
    have hs0 : 0 ≤ ∑ i : Fin 30, s i := Finset.sum_nonneg fun i _ ↦ (hsw i).1
    have hsk : ∑ i : Fin 30, s i ≤ (k : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ (hsw i).2).trans hwsum.le
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    exact ⟨hxB, by nlinarith [hbounds.1], by nlinarith [hbounds.2]⟩
  · rintro ⟨hxB, hlo, hhi⟩
    rcases mem_smul_cycleEdgePolytope_iff_exists_weights.mp hxB with ⟨w', hw'0, hw'sum, hx⟩
    obtain ⟨hw'f, halt, h2w'⟩ := weights_formula_of_sum_smul hx
    have hbounds' := (forall_nonneg_realAltPrefix_add_iff x (w' 0)).mp fun i ↦ by
      rw [← hw'f i]; exact hw'0 i
    have hLU : realLowerBound x ≤ realUpperBound x := hbounds'.1.trans hbounds'.2
    have hexists : ∃ w₀ t : ℝ,
        realLowerBound x ≤ w₀ ∧ w₀ ≤ realUpperBound x ∧ 0 ≤ t ∧ t ≤ (k : ℝ) ∧
          (a : ℝ) * w₀ + t = y := by
      by_cases hy : y ≤ (a : ℝ) * realLowerBound x + (k : ℝ)
      · exact ⟨realLowerBound x, y - (a : ℝ) * realLowerBound x, le_rfl, hLU, sub_nonneg.mpr hlo,
          sub_le_iff_le_add'.mpr hy, by ring⟩
      · have hgt : (a : ℝ) * realLowerBound x + (k : ℝ) < y := not_le.mp hy
        have hapos : (0 : ℝ) < (a : ℝ) := by
          by_contra ha0
          have haz : (a : ℝ) = 0 := le_antisymm (not_lt.mp ha0) (Nat.cast_nonneg a)
          rw [haz, zero_mul] at hgt hhi
          linarith
        refine ⟨(y - (k : ℝ)) / (a : ℝ), (k : ℝ), ?_, ?_, Nat.cast_nonneg k, le_rfl, ?_⟩
        · exact (le_div_iff₀ hapos).mpr (by linarith)
        · exact (div_le_iff₀ hapos).mpr (by linarith)
        · rw [mul_div_cancel₀ _ hapos.ne']; ring
    rcases hexists with ⟨w₀, t, hw₀L, hw₀U, ht0, htk, hyt⟩
    let w : Fin 30 → ℝ := fun i ↦ realAltPrefix x i + (-1 : ℝ) ^ i.1 * w₀
    have hw_nonneg : ∀ i, 0 ≤ w i :=
      (forall_nonneg_realAltPrefix_add_iff x w₀).mpr ⟨hw₀L, hw₀U⟩
    have hw_eq : ∑ i : Fin 30, w i • intCast (cycleEdgeVec i) = x :=
      sum_smul_realAltPrefix_add x halt w₀
    obtain ⟨_, _, h2w⟩ := weights_formula_of_sum_smul hw_eq.symm
    have hsumx : ∑ j : Fin 30, x j = 2 * (k : ℝ) := by linarith [h2w', hw'sum]
    have hwsum : ∑ i : Fin 30, w i = (k : ℝ) := by linarith
    have hw0 : w 0 = w₀ := by simp [w, realAltPrefix_def]
    by_cases hk : k = 0
    · subst hk
      have htz : t = 0 := le_antisymm (by simpa using htk) ht0
      refine ⟨w, 0, fun i ↦ ⟨le_rfl, hw_nonneg i⟩, hwsum, ?_⟩
      simp only [hw_eq, Pi.zero_apply, Finset.sum_const_zero, add_zero, hw0]
      rw [htz, add_zero] at hyt
      rw [hyt]
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      let s : Fin 30 → ℝ := fun i ↦ (t / (k : ℝ)) * w i
      have htle1 : t / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr htk
      have ht0' : 0 ≤ t / (k : ℝ) := div_nonneg ht0 hkpos.le
      refine ⟨w, s, fun i ↦
        ⟨mul_nonneg ht0' (hw_nonneg i), mul_le_of_le_one_left (hw_nonneg i) htle1⟩, hwsum, ?_⟩
      rw [hw_eq, hw0]
      have hssum : ∑ i : Fin 30, s i = t := by
        simp only [s, ← Finset.mul_sum, hwsum, div_mul_cancel₀ _ hkpos.ne']
      rw [hssum, hyt]

/-- Exact characterization of integer lattice points in `k • segFibration a`. -/
theorem mem_latticeSet_segFibration_iff {a k : ℕ} {x : Fin 30 → ℤ} {y : ℤ} :
    liftVec31 x y ∈ latticeSet (segFibration a) k ↔
      x ∈ latticeSet cycleEdgePolytope k ∧
        (a : ℤ) * intLowerBound x ≤ y ∧ y ≤ (a : ℤ) * intUpperBound x + (k : ℤ) := by
  rw [mem_latticeSet]
  change intCast (liftVec31 x y) ∈ (k : ℝ) • segFibration a ↔ _
  rw [intCast_liftVec31, mem_smul_segFibration_iff, mem_latticeSet, ← cast_intLowerBound,
    ← cast_intUpperBound]
  have h1 : ((a : ℝ) * (intLowerBound x : ℝ) ≤ (y : ℝ)) ↔ (a : ℤ) * intLowerBound x ≤ y := by
    exact_mod_cast Iff.rfl (a := (a : ℤ) * intLowerBound x ≤ y)
  have h2 : ((y : ℝ) ≤ (a : ℝ) * (intUpperBound x : ℝ) + (k : ℝ)) ↔
      y ≤ (a : ℤ) * intUpperBound x + (k : ℤ) := by
    exact_mod_cast Iff.rfl (a := y ≤ (a : ℤ) * intUpperBound x + (k : ℤ))
  exact ⟨fun ⟨hx, ha, hb⟩ ↦ ⟨hx, h1.mp ha, h2.mp hb⟩,
    fun ⟨hx, ha, hb⟩ ↦ ⟨hx, h1.mpr ha, h2.mpr hb⟩⟩

end FibrationDef

/-! ### 2. Affine dimension and exact vertex set of $Q_a$ -/

section DimensionAndVertices

/-- Every `segFibration a` has affine dimension $29$. -/
theorem affineDim_segFibration (a : ℕ) : affineDim (segFibration a) = 29 := by
  let φ : (Fin 31 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v ↦ (∑ j : Fin 30, v j.castSucc,
        ∑ j : Fin 30, (-1 : ℝ) ^ j.1 * v j.castSucc)
      map_add' := fun u v ↦ Prod.ext
        (by simp [Finset.sum_add_distrib])
        (by simp [mul_add, Finset.sum_add_distrib])
      map_smul' := fun r v ↦ Prod.ext
        (by simp [Finset.mul_sum])
        (by
          change (∑ j : Fin 30, (-1 : ℝ) ^ j.1 * (r * v j.castSucc)) =
            r * ∑ j : Fin 30, (-1 : ℝ) ^ j.1 * v j.castSucc
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring) }
  have hphi_vert : ∀ (i : Fin 30) (b : Bool),
      φ (intCast (fibrationVert a i b)) = (2, 0) := fun i b ↦ by
    have hcoord : ∀ j : Fin 30,
        (intCast (fibrationVert a i b) : Fin 31 → ℝ) j.castSucc =
          (if j = i then (1 : ℝ) else 0) + (if j = i + 1 then (1 : ℝ) else 0) := fun j ↦ by
      simp only [fibrationVert, liftVec31_castSucc, intCast_apply, cycleEdgeVec_apply]
      have hne : i ≠ i + 1 := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.add_def] at hv
        omega
      by_cases h1 : j = i <;> by_cases h2 : j = i + 1
      · exfalso; exact hne (h1.symm.trans h2)
      · simp [h1]
      · simp [h2]
      · simp [h1, h2]
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    refine Prod.ext ?_ ?_
    · change ∑ j : Fin 30, (intCast (fibrationVert a i b) : Fin 31 → ℝ) j.castSucc = 2
      simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    · change ∑ j : Fin 30,
          (-1 : ℝ) ^ j.1 * (intCast (fibrationVert a i b) : Fin 31 → ℝ) j.castSucc = 0
      simp_rw [hcoord, mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ j : Fin 30, (-1 : ℝ) ^ j.1 * (if j = i then (1 : ℝ) else 0) =
          (-1 : ℝ) ^ i.1 := by
        rw [Finset.sum_eq_single i] <;> simp
      have hs2 : ∑ j : Fin 30, (-1 : ℝ) ^ j.1 * (if j = i + 1 then (1 : ℝ) else 0) =
          (-1 : ℝ) ^ (i + 1 : Fin 30).1 := by
        rw [Finset.sum_eq_single (i + 1)] <;> simp
      rw [hs1, hs2]
      by_cases hi : i.1 < 29
      · have hval : (i + 1 : Fin 30).1 = i.1 + 1 := by
          simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : i.1 + 1 < 30)]
        rw [hval, pow_succ]
        ring
      · have hi29 : i.1 = 29 := by omega
        have hval : (i + 1 : Fin 30).1 = 0 := by simp [Fin.add_def, hi29]
        rw [hi29, hval]
        norm_num
  have hle : vectorSpan ℝ (segFibration a) ≤ LinearMap.ker φ := by
    rw [segFibration_def, vectorSpan_latticePolytope, vectorSpan_def, Submodule.span_le]
    rintro v ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases hx₁ with ⟨z₁, hz₁, rfl⟩
    rcases hx₂ with ⟨z₂, hz₂, rfl⟩
    rw [fibrationVerts_def, Finset.mem_coe, Finset.mem_image] at hz₁ hz₂
    rcases hz₁ with ⟨⟨i₁, b₁⟩, _, rfl⟩
    rcases hz₂ with ⟨⟨i₂, b₂⟩, _, rfl⟩
    change φ (intCast (fibrationVert a i₁ b₁) - intCast (fibrationVert a i₂ b₂)) = 0
    rw [map_sub, hphi_vert i₁ b₁, hphi_vert i₂ b₂, sub_self]
  have hge : LinearMap.ker φ ≤ vectorSpan ℝ (segFibration a) := by
    have hvert_mem : ∀ (i : Fin 30) (b : Bool),
        intCast (fibrationVert a i b) ∈ segFibration a := fun i b ↦ by
      rw [segFibration_def]
      refine intCast_mem_latticePolytope ?_
      rw [fibrationVerts_def]
      exact Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩
    have heLast : liftVec31 (0 : Fin 30 → ℝ) 1 ∈ vectorSpan ℝ (segFibration a) := by
      have h1 : (1 : Fin 30) ≠ 0 := by decide
      have heq : liftVec31 (0 : Fin 30 → ℝ) 1 =
          intCast (fibrationVert a 1 true) -ᵥ intCast (fibrationVert a 1 false) := by
        simp [fibrationVert, h1, vsub_eq_sub]
      rw [heq]
      exact vsub_mem_vectorSpan ℝ (hvert_mem 1 true) (hvert_mem 1 false)
    have huDiff : ∀ i : Fin 30,
        liftVec31 (intCast (cycleEdgeVec i) - intCast (cycleEdgeVec 0)) 0 ∈
          vectorSpan ℝ (segFibration a) := fun i ↦ by
      have hvsub :
          intCast (fibrationVert a i false) -ᵥ intCast (fibrationVert a 0 false) ∈
            vectorSpan ℝ (segFibration a) :=
        vsub_mem_vectorSpan ℝ (hvert_mem i false) (hvert_mem 0 false)
      have heq : liftVec31 (intCast (cycleEdgeVec i) - intCast (cycleEdgeVec 0)) 0 =
          (intCast (fibrationVert a i false) -ᵥ intCast (fibrationVert a 0 false)) +
            (if i = 0 then (0 : ℝ) else (a : ℝ)) • liftVec31 (0 : Fin 30 → ℝ) 1 := by
        simp only [fibrationVert, vsub_eq_sub, intCast_liftVec31, liftVec31_sub, liftVec31_smul,
          liftVec31_add, smul_zero, add_zero, smul_eq_mul, mul_one, ↓reduceIte, Int.cast_add,
          Int.cast_ite, Int.cast_natCast, Int.cast_zero]
        congr 1
        by_cases hi : i = 0 <;> simp [hi]
      rw [heq]
      exact (vectorSpan ℝ (segFibration a)).add_mem hvsub
        ((vectorSpan ℝ (segFibration a)).smul_mem _ heLast)
    intro v hv
    have hvsum : ∑ j : Fin 30, v j.castSucc = 0 := congrArg Prod.fst hv
    have hvalt : realAltSum (fun j : Fin 30 ↦ v j.castSucc) = 0 := by
      rw [realAltSum_def]
      exact congrArg Prod.snd hv
    let vBase : Fin 30 → ℝ := fun j ↦ v j.castSucc
    have hvBase_eq : vBase = ∑ i : Fin 30, realAltPrefix vBase i • intCast (cycleEdgeVec i) :=
      (sum_smul_realAltPrefix_add vBase hvalt 0).symm.trans (by simp)
    have hcoeff_sum : ∑ i : Fin 30, realAltPrefix vBase i = 0 := by
      have h := (weights_formula_of_sum_smul hvBase_eq).2.2
      linarith
    have hvBase_diff : vBase =
        ∑ i : Fin 30, realAltPrefix vBase i •
          (intCast (cycleEdgeVec i) - intCast (cycleEdgeVec 0)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcoeff_sum, zero_smul,
        sub_zero]
      exact hvBase_eq
    have hv_eq : v =
        (∑ i : Fin 30, realAltPrefix vBase i •
          liftVec31 (intCast (cycleEdgeVec i) - intCast (cycleEdgeVec 0)) 0) +
        v (Fin.last 30) • liftVec31 (0 : Fin 30 → ℝ) 1 := by
      simp_rw [liftVec31_smul, liftVec31_sum, smul_zero, Finset.sum_const_zero, smul_eq_mul,
        mul_one, liftVec31_add, add_zero, zero_add, ← hvBase_diff]
      exact (liftVec31_eq_self v).symm
    rw [hv_eq]
    exact (vectorSpan ℝ (segFibration a)).add_mem
      (Submodule.sum_mem _ fun i _ ↦ (vectorSpan ℝ (segFibration a)).smul_mem _ (huDiff i))
      ((vectorSpan ℝ (segFibration a)).smul_mem _ heLast)
  have hker : vectorSpan ℝ (segFibration a) = LinearMap.ker φ := le_antisymm hle hge
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨r, s⟩ _
    let v : Fin 31 → ℝ := liftVec31 (fun j : Fin 30 ↦
      if j = 0 then (r + s) / 2 else if j = 1 then (r - s) / 2 else 0) 0
    refine ⟨v, ?_⟩
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    refine Prod.ext ?_ ?_
    · change ∑ j : Fin 30, v j.castSucc = r
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 30))]
      have h1mem : (1 : Fin 30) ∈ Finset.univ.erase (0 : Fin 30) := by decide
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hzero : ∑ x ∈ (Finset.univ.erase (0 : Fin 30)).erase 1, v x.castSucc = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 := Finset.ne_of_mem_erase hx
          have hx0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          simp [v, liftVec31_castSucc, hx0, hx1]
      rw [hzero]
      simp only [v, liftVec31_castSucc, ↓reduceIte, one_ne_zero, add_zero]
      ring
    · change ∑ j : Fin 30, (-1 : ℝ) ^ j.1 * v j.castSucc = s
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 30))]
      have h1mem : (1 : Fin 30) ∈ Finset.univ.erase (0 : Fin 30) := by decide
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hzero : ∑ x ∈ (Finset.univ.erase (0 : Fin 30)).erase 1,
          (-1 : ℝ) ^ x.1 * v x.castSucc = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 := Finset.ne_of_mem_erase hx
          have hx0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          simp [v, liftVec31_castSucc, hx0, hx1]
      rw [hzero]
      simp only [v, liftVec31_castSucc, Fin.val_zero, pow_zero, one_mul, ↓reduceIte,
        one_ne_zero, Fin.val_one, pow_one, neg_one_mul, add_zero]
      ring
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  rw [affineDim_def, hker]
  omega

private lemma mem_extremePoints_convexHull_of_strict_max {E : Type*}
    [AddCommGroup E] [Module ℝ E] {s : Finset E} {v : E} (hv : v ∈ s)
    (L : E →ₗ[ℝ] ℝ) (hmax : ∀ w ∈ s, w ≠ v → L w < L v) :
    v ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ := by
  refine ⟨subset_convexHull ℝ (s : Set E) hv, fun x hx y hy hvxy ↦ ?_⟩
  have hmem_weights : ∀ z ∈ convexHull ℝ (s : Set E),
      ∃ c : s → ℝ, (∀ w, 0 ≤ c w) ∧ (∑ w : s, c w = 1) ∧ z = ∑ w : s, c w • w.1 := by
    intro z hz
    have hconv : Convex ℝ
        {u : E | ∃ c : s → ℝ, (∀ w, 0 ≤ c w) ∧ (∑ w : s, c w = 1) ∧
          u = ∑ w : s, c w • w.1} := by
      rintro _ ⟨c₁, hc₁0, hc₁1, rfl⟩ _ ⟨c₂, hc₂0, hc₂1, rfl⟩ a b ha hb hab
      exact ⟨fun w ↦ a * c₁ w + b * c₂ w,
        fun w ↦ add_nonneg (mul_nonneg ha (hc₁0 w)) (mul_nonneg hb (hc₂0 w)),
        by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hc₁1, hc₂1, mul_one, hab],
        by simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, add_smul]⟩
    refine convexHull_min (fun u hu ↦ ?_) hconv hz
    classical
    let w₀ : s := ⟨u, hu⟩
    refine ⟨fun w ↦ if w = w₀ then 1 else 0,
      fun w ↦ by dsimp only; split_ifs <;> norm_num, by simp, ?_⟩
    rw [Finset.sum_eq_single w₀]
    · simp [w₀]
    · intro w _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ w₀) hmem
  have hle : ∀ z ∈ convexHull ℝ (s : Set E), L z ≤ L v := fun z hz ↦ by
    rcases hmem_weights z hz with ⟨c, hc0, hc1, rfl⟩
    rw [map_sum]
    calc ∑ w : s, L (c w • w.1)
        = ∑ w : s, c w * L w.1 := Finset.sum_congr rfl fun w _ ↦ map_smul L (c w) w.1
      _ ≤ ∑ w : s, c w * L v := Finset.sum_le_sum fun w _ ↦ by
          by_cases hwv : w.1 = v
          · rw [hwv]
          · exact mul_le_mul_of_nonneg_left (hmax w.1 w.2 hwv).le (hc0 w)
      _ = L v := by rw [← Finset.sum_mul, hc1, one_mul]
  rcases hvxy with ⟨a, b, ha, hb, hab, hcomb⟩
  have hLeq : a * L x + b * L y = L v := by
    simpa [map_add, map_smul, smul_eq_mul] using congrArg L hcomb
  have hsum_v : a * L v + b * L v = L v := by
    calc a * L v + b * L v = (a + b) * L v := by ring
      _ = 1 * L v := by rw [hab]
      _ = L v := one_mul _
  have hLx : L x = L v := by
    nlinarith [hle x hx, hle y hy, hsum_v,
      mul_nonneg ha.le (sub_nonneg.mpr (hle x hx)),
      mul_nonneg hb.le (sub_nonneg.mpr (hle y hy))]
  have hLy : L y = L v := by
    nlinarith [hle x hx, hle y hy, hsum_v,
      mul_nonneg ha.le (sub_nonneg.mpr (hle x hx)),
      mul_nonneg hb.le (sub_nonneg.mpr (hle y hy))]
  have huniq : ∀ z ∈ convexHull ℝ (s : Set E), L z = L v → z = v := fun z hz hLz ↦ by
    rcases hmem_weights z hz with ⟨c, hc0, hc1, rfl⟩
    have hdiff : ∑ w : s, c w * (L v - L w.1) = 0 := by
      have hLsum : ∑ w : s, c w * L w.1 = L v := by
        simpa [map_sum, map_smul, smul_eq_mul] using hLz
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul, hLsum, sub_self]
    have hterm0 : ∀ w : s, c w * (L v - L w.1) = 0 := fun w ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ mul_nonneg (hc0 u) <| by
        by_cases hwv : u.1 = v
        · rw [hwv, sub_self]
        · exact sub_nonneg.mpr (hmax u.1 u.2 hwv).le).mp hdiff w (Finset.mem_univ w)
    have hcw0 : ∀ w : s, w.1 ≠ v → c w = 0 := fun w hwv ↦
      (mul_eq_zero.mp (hterm0 w)).resolve_right (sub_ne_zero.mpr (hmax w.1 w.2 hwv).ne')
    let v₀ : s := ⟨v, hv⟩
    have hcv₀ : c v₀ = 1 := by
      rw [← hc1, Finset.sum_eq_single v₀]
      · intro w _ hwv; exact hcw0 w fun h ↦ hwv (Subtype.ext h)
      · intro hmem; exact absurd (Finset.mem_univ v₀) hmem
    rw [Finset.sum_eq_single v₀]
    · simp [v₀, hcv₀]
    · intro w _ hwv; rw [hcw0 w fun h ↦ hwv (Subtype.ext h), zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ v₀) hmem
  have hx_eq : x = v := huniq x hx hLx
  have hy_eq : y = v := huniq y hy hLy
  subst hx_eq
  subst hy_eq
  simp

/-- The extreme points of `segFibration a` are precisely its $60$ generating lattice vertices. -/
theorem extremePoints_segFibration (a : ℕ) :
    (segFibration a).extremePoints ℝ = intCast '' (fibrationVerts a : Set (Fin 31 → ℤ)) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rw [segFibration_def, latticePolytope_def]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨v, hv, rfl⟩
    rw [Finset.mem_coe, fibrationVerts_def, Finset.mem_image] at hv
    rcases hv with ⟨⟨i, b⟩, _, rfl⟩
    rw [segFibration_def, latticePolytope_def, ← Finset.coe_image]
    let L : (Fin 31 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦
          ((a : ℝ) + 2) * (z i.castSucc + z (i + 1).castSucc) +
            (if b then (1 : ℝ) else -1) * z (Fin.last 30)
        map_add' := fun z₁ z₂ ↦ by simp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun r z ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    have hi_ne : i ≠ i + 1 := by
      intro h; have := congrArg Fin.val h; simp [Fin.add_def] at this; omega
    have hi2_ne : ∀ k : Fin 30, k + 1 + 1 ≠ k := fun k h ↦ by
      have := congrArg Fin.val h; simp [Fin.add_def] at this; omega
    have hbase_self : ∀ d : Bool, intCast (fibrationVert a i d) i.castSucc +
        intCast (fibrationVert a i d) (i + 1).castSucc = 2 := fun d ↦ by
      simp [fibrationVert, intCast_apply, cycleEdgeVec_apply]
      norm_num
    have hbase_other : ∀ (j : Fin 30) (c : Bool), j ≠ i →
        intCast (fibrationVert a j c) i.castSucc +
          intCast (fibrationVert a j c) (i + 1).castSucc ≤ 1 := fun j c hji ↦ by
      simp only [fibrationVert, liftVec31_castSucc, intCast_apply, cycleEdgeVec_apply]
      by_cases hij : i = j
      · exact absurd hij hji.symm
      · by_cases hi1j1 : i + 1 = j + 1
        · exact absurd (add_right_cancel hi1j1) hji.symm
        · by_cases hij1 : i = j + 1 <;> by_cases hi1j : i + 1 = j
          · exact absurd (by rw [← hi1j] at hij1; exact hij1.symm) (hi2_ne i)
          · simp [hij1, hi2_ne j]
          · simp [hij, hij1, hi1j]
          · simp [hij, hi1j1, hij1, hi1j]
    have hv_mem : intCast (fibrationVert a i b) ∈ (fibrationVerts a).image intCast :=
      Finset.mem_image.mpr ⟨fibrationVert a i b,
        Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩, rfl⟩
    refine mem_extremePoints_convexHull_of_strict_max hv_mem L fun w hw hwne ↦ ?_
    rw [Finset.mem_image] at hw
    rcases hw with ⟨u, hu, rfl⟩
    rw [fibrationVerts_def, Finset.mem_image] at hu
    rcases hu with ⟨⟨j, c⟩, _, rfl⟩
    have hjb : (j, c) ≠ (i, b) := fun h ↦
      hwne (congrArg (fun p : Fin 30 × Bool ↦ (intCast (fibrationVert a p.1 p.2) : Fin 31 → ℝ)) h)
    by_cases hji : j = i
    · subst hji
      have hcb : c ≠ b := fun h ↦ hjb (by subst h; rfl)
      have hlast_i : (intCast (fibrationVert a j b) : Fin 31 → ℝ) (Fin.last 30) =
          (if j = 0 then (a : ℝ) else 0) + (if b then 1 else 0) := by
        simp only [intCast_apply, fibrationVert, liftVec31_last, Int.cast_add, Int.cast_ite,
          Int.cast_natCast, Int.cast_zero, Int.cast_one]
      have hlast_j : (intCast (fibrationVert a j c) : Fin 31 → ℝ) (Fin.last 30) =
          (if j = 0 then (a : ℝ) else 0) + (if c then 1 else 0) := by
        simp only [intCast_apply, fibrationVert, liftVec31_last, Int.cast_add, Int.cast_ite,
          Int.cast_natCast, Int.cast_zero, Int.cast_one]
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hbase_self b, hbase_self c, hlast_i, hlast_j]
      by_cases hj0 : j = 0 <;> cases b <;> cases c <;> simp [hj0] at hcb ⊢; linarith
    · have hb1 := hbase_other j c hji
      have hlast_i : (intCast (fibrationVert a i b) : Fin 31 → ℝ) (Fin.last 30) =
          (if i = 0 then (a : ℝ) else 0) + (if b then 1 else 0) := by
        simp only [intCast_apply, fibrationVert, liftVec31_last, Int.cast_add, Int.cast_ite,
          Int.cast_natCast, Int.cast_zero, Int.cast_one]
      have hlast_j : (intCast (fibrationVert a j c) : Fin 31 → ℝ) (Fin.last 30) =
          (if j = 0 then (a : ℝ) else 0) + (if c then 1 else 0) := by
        simp only [intCast_apply, fibrationVert, liftVec31_last, Int.cast_add, Int.cast_ite,
          Int.cast_natCast, Int.cast_zero, Int.cast_one]
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hbase_self b, hlast_i, hlast_j]
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have ha2 : (0 : ℝ) < (a : ℝ) + 2 := by linarith
      have hmul : ((a : ℝ) + 2) *
          (intCast (fibrationVert a j c) i.castSucc +
            intCast (fibrationVert a j c) (i + 1).castSucc) ≤ (a : ℝ) + 2 := by
        nlinarith
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> cases b <;> cases c <;>
        simp [hi0, hj0] at hji hmul ⊢ <;> linarith

/-- `segFibration a` has exactly $60$ extreme points (vertices). -/
theorem card_extremePoints_segFibration (a : ℕ) :
    Set.ncard ((segFibration a).extremePoints ℝ) = 60 := by
  rw [extremePoints_segFibration, ← Finset.coe_image, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ intCast_injective, card_fibrationVerts]

end DimensionAndVertices

/-! ### 3. Very ampleness and failure of IDP -/

section VeryAmpleAndNonIDP

/-- For any $a \ge 1$, the segmental fibration `segFibration a` is very ample (with $N = a$). -/
theorem isVeryAmple_segFibration {a : ℕ} (ha : 1 ≤ a) : IsVeryAmple (segFibration a) := by
  rw [isVeryAmple_iff]
  refine ⟨isLatticePolytope_segFibration a, a, ha, fun k hk ↦ ?_⟩
  rw [hasIntegerDecompAt_iff]
  intro z hz
  let x : Fin 30 → ℤ := fun i ↦ z i.castSucc
  let y : ℤ := z (Fin.last 30)
  have hzeq : z = liftVec31 x y := (liftVec31_eq_self z).symm
  rw [hzeq] at hz
  obtain ⟨hxB, hylo, hyhi⟩ := mem_latticeSet_segFibration_iff.mp hz
  obtain ⟨hsumZ, haltZ, hLU⟩ := mem_latticeSet_cycleEdgePolytope_iff.mp hxB
  have haZpos : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
  have hy0 : 0 ≤ y := le_trans (mul_nonneg haZpos.le (zero_le_intLowerBound x)) hylo
  let w₀ : ℤ := min (intUpperBound x) (y / (a : ℤ))
  have hw₀L : intLowerBound x ≤ w₀ := le_min hLU ((Int.le_ediv_iff_mul_le haZpos).mpr (by
    rw [mul_comm]; exact hylo))
  have hw₀U : w₀ ≤ intUpperBound x := min_le_left _ _
  have haw₀_le : (a : ℤ) * w₀ ≤ y := by
    dsimp only [w₀]
    rcases le_total (intUpperBound x) (y / (a : ℤ)) with h | h
    · rw [min_eq_left h]
      calc (a : ℤ) * intUpperBound x ≤ (a : ℤ) * (y / (a : ℤ)) :=
            Int.mul_le_mul_of_nonneg_left h haZpos.le
        _ ≤ y := by rw [mul_comm]; exact Int.ediv_mul_le y haZpos.ne'
    · rw [min_eq_right h, mul_comm]
      exact Int.ediv_mul_le y haZpos.ne'
  have hy_le : y ≤ (a : ℤ) * w₀ + (k : ℤ) := by
    dsimp only [w₀]
    rcases le_total (intUpperBound x) (y / (a : ℤ)) with h | h
    · rw [min_eq_left h]; exact hyhi
    · rw [min_eq_right h]
      have hmod : y % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos y haZpos
      have hdiv : (a : ℤ) * (y / (a : ℤ)) + y % (a : ℤ) = y := Int.mul_ediv_add_emod y (a : ℤ)
      have hka : (a : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      linarith
  let cZ : Fin 30 → ℤ := fun i ↦ intAltPrefix x i + (-1 : ℤ) ^ i.1 * w₀
  have hcZ0 : ∀ i, 0 ≤ cZ i := (forall_nonneg_intAltPrefix_add_iff x w₀).mpr ⟨hw₀L, hw₀U⟩
  let c : Fin 30 → ℕ := fun i ↦ (cZ i).toNat
  have hccast : ∀ i, (c i : ℤ) = cZ i := fun i ↦ Int.toNat_of_nonneg (hcZ0 i)
  have hcx : (∑ i : Fin 30, c i • cycleEdgeVec i) = x := by
    have h1 : (∑ i : Fin 30, cZ i • cycleEdgeVec i) = x :=
      sum_zsmul_intAltPrefix_add x haltZ w₀
    have h2 : (∑ i : Fin 30, c i • cycleEdgeVec i) = ∑ i : Fin 30, cZ i • cycleEdgeVec i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← natCast_zsmul, hccast i]
    exact h2.trans h1
  have hcxZ : (∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i) = x := by
    simpa only [natCast_zsmul] using hcx
  obtain ⟨_, _, h2c⟩ := int_weights_formula_of_sum_zsmul hcxZ.symm
  have hcsum : ∑ i : Fin 30, c i = k := by
    apply Int.ofNat_inj.mp
    push_cast
    omega
  let r : ℕ := (y - (a : ℤ) * w₀).toNat
  have hr_cast : (r : ℤ) = y - (a : ℤ) * w₀ := Int.toNat_of_nonneg (sub_nonneg.mpr haw₀_le)
  have hr_le : r ≤ k := by omega
  let S : Finset (Σ _ : Fin 30, ℕ) := Finset.univ.sigma (fun i ↦ Finset.range (c i))
  have hScard : S.card = k := by
    rw [Finset.card_sigma]
    simpa [Finset.card_range] using hcsum
  let e : Fin k ≃ S :=
    ((Fintype.equivFin S).trans (Equiv.cast (by rw [Fintype.card_coe, hScard]))).symm
  let idx : Fin k → Fin 30 := fun j ↦ (e j).1.1
  let f : Fin k → (Fin 31 → ℤ) := fun j ↦ fibrationVert a (idx j) (decide (j.1 < r))
  refine ⟨f, fun j ↦ ?_, ?_⟩
  · rw [mem_latticeSet_one_iff, segFibration_def]
    refine intCast_mem_latticePolytope ?_
    rw [fibrationVerts_def]
    exact Finset.mem_image.mpr ⟨(idx j, decide (j.1 < r)), Finset.mem_univ _, rfl⟩
  · have hsum_idx : ∀ {M : Type} [AddCommMonoid M] (g : Fin 30 → M),
        (∑ j : Fin k, g (idx j)) = ∑ i : Fin 30, c i • g i := fun g ↦ by
      rw [Fintype.sum_equiv e (fun j ↦ g (idx j)) (fun p ↦ g p.1.1) (fun _ ↦ rfl)]
      rw [Finset.sum_coe_sort S (fun p ↦ g p.1), Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finset.sum_const, Finset.card_range]
    have hbase : ∑ j : Fin k, cycleEdgeVec (idx j) = x :=
      (hsum_idx cycleEdgeVec).trans hcx
    have hlast_a : ∑ j : Fin k, (if idx j = 0 then (a : ℤ) else 0) = (a : ℤ) * w₀ := by
      rw [hsum_idx (fun i ↦ if i = 0 then (a : ℤ) else 0), Finset.sum_eq_single (0 : Fin 30)]
      · have hc0_eq : (c 0 : ℤ) = w₀ := by
          rw [hccast 0]
          simp [cZ, intAltPrefix_def]
        simp only [↓reduceIte, nsmul_eq_mul, hc0_eq, mul_comm]
      · intro i _ hi; simp [hi]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    have hlast_r : ∑ j : Fin k, (if decide (j.1 < r) then (1 : ℤ) else 0) = (r : ℤ) := by
      simp only [decide_eq_true_eq, Finset.sum_boole]
      have hflt : (Finset.univ.filter fun j : Fin k ↦ j.1 < r) =
          Finset.attachFin (Finset.range r) (fun m hm ↦
            (Finset.mem_range.mp hm).trans_le hr_le) := by
        ext ⟨j, hj⟩; simp
      rw [hflt, Finset.card_attachFin, Finset.card_range]
    have hsum_f : ∑ j : Fin k, f j = liftVec31 x y := by
      simp only [f, fibrationVert, liftVec31_sum, Finset.sum_add_distrib, hbase, hlast_a,
        hlast_r, hr_cast, add_sub_cancel]
    exact hsum_f.trans hzeq.symm

/-- For any $a \ge 17$, `segFibration a` fails `HasIDP` (witnessed by
$((1,\dots,1), 16) \in L_{15}(\mathcal{P}_{15, a})$). -/
theorem not_hasIDP_segFibration {a : ℕ} (ha : 17 ≤ a) : ¬ HasIDP (segFibration a) := by
  intro hidp
  let x₀ : Fin 30 → ℤ := fun _ ↦ 1
  let z₀ : Fin 31 → ℤ := liftVec31 x₀ 16
  have hx₀_alt : intAltSum x₀ = 0 := by
    rw [intAltSum_def,
      ← Finset.sum_range (n := 30) (fun k ↦ (-1 : ℤ) ^ k * x₀ ⟨k % 30, Nat.mod_lt _ (by decide)⟩)]
    simp only [x₀, mul_one]
    decide
  have hx₀_pref : ∀ n : ℕ, intAltPrefixNat x₀ n = if n % 2 = 0 then 0 else 1 := fun n ↦ by
    induction n with
    | zero => simp [intAltPrefixNat_zero]
    | succ n ih =>
      rw [intAltPrefixNat_succ, ih]
      dsimp only [x₀]
      omega
  have hx₀L : intLowerBound x₀ = 0 := by
    apply le_antisymm _ (zero_le_intLowerBound x₀)
    rw [intLowerBound_def]
    refine Finset.sup'_le evenModIndices_nonempty _ fun i hi ↦ ?_
    have hi0 := (Finset.mem_filter.mp (evenModIndices_def ▸ hi)).2
    simp [intAltPrefix_def, hx₀_pref i.1, hi0]
  have hx₀U : intUpperBound x₀ = 1 := by
    rw [intUpperBound_def]
    have h1mem : (1 : Fin 30) ∈ oddModIndices :=
      oddModIndices_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ (1 : Fin 30), rfl⟩
    apply le_antisymm
    · exact (Finset.inf'_le (fun j ↦ intAltPrefix x₀ j) h1mem).trans_eq
        (by simp [intAltPrefix_def, hx₀_pref, x₀])
    · refine Finset.le_inf' oddModIndices_nonempty _ fun i hi ↦ ?_
      have hi1 := (Finset.mem_filter.mp (oddModIndices_def ▸ hi)).2
      simp [intAltPrefix_def, hx₀_pref i.1, hi1]
  have hz₀ : z₀ ∈ latticeSet (segFibration a) 15 := by
    refine mem_latticeSet_segFibration_iff.mpr ⟨mem_latticeSet_cycleEdgePolytope_iff.mpr ?_, ?_, ?_⟩
    · refine ⟨by simp [x₀], hx₀_alt, ?_⟩
      omega
    · rw [hx₀L]; omega
    · rw [hx₀U]; omega
  have h15 := (hasIDP_iff.mp hidp).2 15 (by decide)
  rw [hasIntegerDecompAt_iff] at h15
  obtain ⟨f, hfmem, hfsum⟩ := h15 z₀ hz₀
  have hU_eq_L : ∀ z : Fin 30 → ℤ, z ∈ latticeSet cycleEdgePolytope 1 →
      intUpperBound z = intLowerBound z ∧ (intLowerBound z = 0 ∨ intLowerBound z = 1) := by
    intro z hz1
    obtain ⟨c, ⟨hcsum, hceq, hceven_raw⟩, _⟩ :=
      existsUnique_canonical_tuple_of_mem_latticeSet hz1
    obtain ⟨hcw, _, _⟩ := int_weights_formula_of_sum_zsmul hceq.symm
    have hex_odd0 : ∃ i ∈ oddModIndices, c i = 0 := by
      by_contra hall
      push Not at hall
      have hge : 15 ≤ ∑ i ∈ oddModIndices, c i := by
        calc 15 = oddModIndices.card := card_oddModIndices.symm
          _ = ∑ _ ∈ oddModIndices, 1 := by simp
          _ ≤ ∑ i ∈ oddModIndices, c i :=
            Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (hall i hi)
      have hle : ∑ i ∈ oddModIndices, c i ≤ ∑ i : Fin 30, c i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega
    have hc0_le : intLowerBound z ≤ (c 0 : ℤ) :=
      ((forall_nonneg_intAltPrefix_add_iff z (c 0 : ℤ)).mp fun i ↦ by
        rw [← hcw i]; exact Int.natCast_nonneg _).1
    have hL_le_U : intLowerBound z ≤ intUpperBound z :=
      (mem_latticeSet_cycleEdgePolytope_iff.mp hz1).2.2
    have hceven : ∃ i ∈ evenModIndices, c i = 0 := by
      rcases hceven_raw with ⟨i, hi, hci⟩
      exact ⟨i, evenModIndices_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hci⟩
    have hc0_eq_L : (c 0 : ℤ) = intLowerBound z := by
      rcases hceven with ⟨i₀, hi₀, hci₀⟩
      have hi₀_pow : (-1 : ℤ) ^ i₀.1 = 1 := by
        have hi₀m := (Finset.mem_filter.mp (evenModIndices_def ▸ hi₀)).2
        have : ∃ m, i₀.1 = 2 * m := ⟨i₀.1 / 2, by omega⟩
        rcases this with ⟨m, hm⟩; rw [hm, pow_mul]; norm_num
      have hci := hcw i₀
      rw [hci₀, Nat.cast_zero, hi₀_pow, one_mul] at hci
      have hle : -intAltPrefix z i₀ ≤ intLowerBound z := by
        rw [intLowerBound_def]
        exact Finset.le_sup' (fun j ↦ -intAltPrefix z j) hi₀
      omega
    rcases hex_odd0 with ⟨j₀, hj₀, hcj₀⟩
    have hj₀_pow : (-1 : ℤ) ^ j₀.1 = -1 := by
      have hj₀m := (Finset.mem_filter.mp (oddModIndices_def ▸ hj₀)).2
      have : ∃ m, j₀.1 = 2 * m + 1 := ⟨j₀.1 / 2, by omega⟩
      rcases this with ⟨m, hm⟩; rw [hm, pow_succ, pow_mul]; norm_num
    have hcj := hcw j₀
    rw [hcj₀, Nat.cast_zero, hj₀_pow] at hcj
    have hj_ge : intUpperBound z ≤ intAltPrefix z j₀ := by
      rw [intUpperBound_def]
      exact Finset.inf'_le (fun j ↦ intAltPrefix z j) hj₀
    have hU_eq : intUpperBound z = intLowerBound z := by omega
    have hc0_le1 : c 0 ≤ 1 := by
      calc c 0 ≤ ∑ i : Fin 30, c i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        _ = 1 := hcsum
    refine ⟨hU_eq, ?_⟩
    omega
  have hcomp : ∀ r : Fin 15,
      let xr : Fin 30 → ℤ := fun i ↦ f r i.castSucc
      xr ∈ latticeSet cycleEdgePolytope 1 ∧
        intUpperBound xr = intLowerBound xr ∧
        (intLowerBound xr = 0 ∨ intLowerBound xr = 1) ∧
        (a : ℤ) * intLowerBound xr ≤ f r (Fin.last 30) ∧
        f r (Fin.last 30) ≤ (a : ℤ) * intLowerBound xr + 1 := fun r ↦ by
    have hfr := hfmem r
    rw [← liftVec31_eq_self (f r), mem_latticeSet_segFibration_iff] at hfr
    obtain ⟨hL_eq, h01⟩ := hU_eq_L _ hfr.1
    exact ⟨hfr.1, hL_eq, h01, hfr.2.1, hL_eq ▸ hfr.2.2⟩
  have hsum_last : ∑ r : Fin 15, f r (Fin.last 30) = 16 := by
    have h := congrFun hfsum (Fin.last 30)
    rw [Finset.sum_apply] at h
    dsimp only [z₀] at h
    rw [liftVec31_last] at h
    exact h
  by_cases hex : ∃ r : Fin 15, intLowerBound (fun i ↦ f r i.castSucc) = 1
  · rcases hex with ⟨r₀, hr₀⟩
    have hnonneg : ∀ r : Fin 15, 0 ≤ f r (Fin.last 30) := fun r ↦
      le_trans (mul_nonneg (Int.natCast_nonneg a) (zero_le_intLowerBound _))
        (hcomp r).2.2.2.1
    have hr₀_ge : (a : ℤ) ≤ f r₀ (Fin.last 30) := by
      have h := (hcomp r₀).2.2.2.1
      rw [hr₀, mul_one] at h
      exact h
    have hle_sum : f r₀ (Fin.last 30) ≤ ∑ r : Fin 15, f r (Fin.last 30) :=
      Finset.single_le_sum (fun r _ ↦ hnonneg r) (Finset.mem_univ r₀)
    omega
  · push Not at hex
    have hall0 : ∀ r : Fin 15, intLowerBound (fun i ↦ f r i.castSucc) = 0 := fun r ↦ by
      rcases (hcomp r).2.2.1 with h0 | h1
      · exact h0
      · exact absurd h1 (hex r)
    have hle1 : ∀ r : Fin 15, f r (Fin.last 30) ≤ 1 := fun r ↦ by
      have h := (hcomp r).2.2.2.2
      rw [hall0 r, mul_zero, zero_add] at h
      exact h
    have hsum_le : ∑ r : Fin 15, f r (Fin.last 30) ≤ 15 := by
      calc ∑ r : Fin 15, f r (Fin.last 30)
          ≤ ∑ _ : Fin 15, (1 : ℤ) := Finset.sum_le_sum fun r _ ↦ hle1 r
        _ = 15 := by simp
    omega

end VeryAmpleAndNonIDP

end Papers.arxiv_2608_21507
