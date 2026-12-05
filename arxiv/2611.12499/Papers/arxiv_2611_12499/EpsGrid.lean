module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fern\'andez-Duque, "Dynamic
   Topological Completeness for $\mathbb R^2$", arXiv:2611.12499,
   https://arxiv.org/abs/2611.12499v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12499.OpenBallTrees

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue

/-!
# $\varepsilon$-Grids on Open Ball Trees and Segment Complements

Formalization of the $\varepsilon$-grid finiteness machinery for Section 3 (and its
segment-complement generalization used in Section 5) of David Fern\'andez-Duque, *Dynamic
Topological Completeness for $\mathbb R^2$* (`arXiv:2611.12499`, `DTLR2.tex` Section 3):

- **Grid boxes and $\varepsilon$-grids**: `openRect`, `gridBox`, `horizSeg`, `vertSeg`,
  `epsGridOpen`, and `epsGrid`.
- **Finiteness of $\varepsilon$-grids**: `epsGrid_finite_diff_hv` (for `treeInterior` minus
  finitely many horizontal and vertical segments) and `epsGrid_finite` (`\Gamma_\varepsilon(\Theta)`
  is finite for any finite `OpenBallTree`).
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section EpsGrid

/-- Open rectangle `(a, b) × (c, d)` in `Plane`. -/
def openRect (a b c d : ℝ) : Set Plane :=
  {p : Plane | a < p 0 ∧ p 0 < b ∧ c < p 1 ∧ p 1 < d}

lemma isOpen_openRect (a b c d : ℝ) : IsOpen (openRect a b c d) := by
  have hc0 : Continuous (fun p : Plane ↦ p 0) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
  have hc1 : Continuous (fun p : Plane ↦ p 1) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
  exact (isOpen_Ioi.preimage hc0).inter
    ((isOpen_Iio.preimage hc0).inter ((isOpen_Ioi.preimage hc1).inter (isOpen_Iio.preimage hc1)))

/-- Open grid cell `(n * ε, (n + 1) * ε) × (m * ε, (m + 1) * ε)`. -/
def gridBox (ε : ℝ) (n m : ℤ) : Set Plane :=
  openRect ((n : ℝ) * ε) (((n : ℝ) + 1) * ε) ((m : ℝ) * ε) (((m : ℝ) + 1) * ε)

lemma isOpen_gridBox (ε : ℝ) (n m : ℤ) : IsOpen (gridBox ε n m) := isOpen_openRect _ _ _ _

lemma gridBox_disjoint {ε : ℝ} (hε : 0 < ε) {n₁ m₁ n₂ m₂ : ℤ}
    (hne : (n₁, m₁) ≠ (n₂, m₂)) :
    Disjoint (gridBox ε n₁ m₁) (gridBox ε n₂ m₂) := by
  rw [Set.disjoint_left]; intro p hp1 hp2
  rcases hp1 with ⟨hn1a, hn1b, hm1a, hm1b⟩; rcases hp2 with ⟨hn2a, hn2b, hm2a, hm2b⟩
  have hn : n₁ = n₂ := by
    by_contra h; rcases lt_or_gt_of_ne h with hlt | hgt
    · have : ((n₁ : ℝ) + 1) * ε ≤ (n₂ : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt hlt) hε.le; linarith
    · have : ((n₂ : ℝ) + 1) * ε ≤ (n₁ : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt hgt) hε.le; linarith
  have hm : m₁ = m₂ := by
    by_contra h; rcases lt_or_gt_of_ne h with hlt | hgt
    · have : ((m₁ : ℝ) + 1) * ε ≤ (m₂ : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt hlt) hε.le; linarith
    · have : ((m₂ : ℝ) + 1) * ε ≤ (m₁ : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt hgt) hε.le; linarith
  exact hne (Prod.ext hn hm)

/-- Closed horizontal segment `(y, x_lo, x_hi)` in `Plane`. -/
def horizSeg (s : ℝ × ℝ × ℝ) : Set Plane :=
  {p : Plane | p 1 = s.1 ∧ s.2.1 ≤ p 0 ∧ p 0 ≤ s.2.2}

/-- Closed vertical segment `(x, y_lo, y_hi)` in `Plane`. -/
def vertSeg (s : ℝ × ℝ × ℝ) : Set Plane :=
  {p : Plane | p 0 = s.1 ∧ s.2.1 ≤ p 1 ∧ p 1 ≤ s.2.2}

@[simp] lemma mem_horizSeg_iff {s : ℝ × ℝ × ℝ} {p : Plane} :
    p ∈ horizSeg s ↔ p 1 = s.1 ∧ s.2.1 ≤ p 0 ∧ p 0 ≤ s.2.2 := Iff.rfl

@[simp] lemma mem_vertSeg_iff {s : ℝ × ℝ × ℝ} {p : Plane} :
    p ∈ vertSeg s ↔ p 0 = s.1 ∧ s.2.1 ≤ p 1 ∧ p 1 ≤ s.2.2 := Iff.rfl

lemma isClosed_horizSeg (s : ℝ × ℝ × ℝ) : IsClosed (horizSeg s) :=
  (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))

lemma isClosed_vertSeg (s : ℝ × ℝ × ℝ) : IsClosed (vertSeg s) :=
  (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))

/-- The union of open `ε`-grid cells intersected with `U`. -/
def epsGridOpen (ε : ℝ) (U : Set Plane) : Set Plane :=
  U ∩ ⋃ (n : ℤ) (m : ℤ), gridBox ε n m

lemma isOpen_epsGridOpen {ε : ℝ} {U : Set Plane} (hU : IsOpen U) : IsOpen (epsGridOpen ε U) :=
  hU.inter (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_gridBox ε _ _)

/-- The `ε`-grid `Γ_ε(U)` of connected components of `epsGridOpen ε U` (`DTLR2.tex:241`). -/
noncomputable def epsGrid (ε : ℝ) (U : Set Plane) : Set (Set Plane) :=
  connectedComponentIn (epsGridOpen ε U) '' epsGridOpen ε U

lemma isOpen_mem_epsGrid {ε : ℝ} {U : Set Plane} (hU : IsOpen U) {C : Set Plane}
    (hC : C ∈ epsGrid ε U) : IsOpen C := by
  obtain ⟨_, _, rfl⟩ := hC; exact (isOpen_epsGridOpen hU).connectedComponentIn

lemma isConnected_mem_epsGrid {ε : ℝ} {U : Set Plane} {C : Set Plane} (hC : C ∈ epsGrid ε U) :
    IsConnected C := by
  obtain ⟨_, hp, rfl⟩ := hC; exact isConnected_connectedComponentIn_iff.mpr hp

private lemma connectedComponentIn_eq_of_clopen_part {S A B : Set Plane}
    (hS : S = A ∪ B) (hDisj : Disjoint A B)
    (hAopen : IsOpen (Subtype.val ⁻¹' A : Set S))
    (hBopen : IsOpen (Subtype.val ⁻¹' B : Set S))
    {p : Plane} (hpA : p ∈ A) :
    connectedComponentIn S p = connectedComponentIn A p := by
  have hpS : p ∈ S := hS ▸ Or.inl hpA
  have hSubA : connectedComponentIn S p ⊆ A := by
    have hcDisj : Disjoint (Subtype.val ⁻¹' A : Set S) (Subtype.val ⁻¹' B) := by
      rw [Set.disjoint_left]; intro ⟨_, _⟩ hxA hxB; exact Set.disjoint_left.mp hDisj hxA hxB
    have hcCov : connectedComponent ⟨p, hpS⟩ ⊆
        (Subtype.val ⁻¹' A : Set S) ∪ (Subtype.val ⁻¹' B) := by
      rintro ⟨x, hxS⟩ _; rw [hS] at hxS; exact hxS
    have hcA := isConnected_connectedComponent.isPreconnected.subset_left_of_subset_union
      hAopen hBopen hcDisj hcCov ⟨⟨p, hpS⟩, mem_connectedComponent, hpA⟩
    rw [connectedComponentIn_eq_image hpS]
    rintro _ ⟨⟨x, hxS⟩, hxC, rfl⟩; exact hcA hxC
  refine Set.Subset.antisymm ?_ (connectedComponentIn_mono p (hS ▸ Set.subset_union_left))
  exact (isConnected_connectedComponentIn_iff.mpr hpS).isPreconnected.subset_connectedComponentIn
    (mem_connectedComponentIn hpS) hSubA

lemma mem_epsGrid_eq_component_box {ε : ℝ} (hε : 0 < ε) {U : Set Plane} {p : Plane}
    (hp : p ∈ epsGridOpen ε U) :
    ∃ n m : ℤ, p ∈ U ∩ gridBox ε n m ∧
      connectedComponentIn (epsGridOpen ε U) p =
        connectedComponentIn (U ∩ gridBox ε n m) p := by
  obtain ⟨hpU, hpG⟩ := hp; simp only [Set.mem_iUnion] at hpG; obtain ⟨n, m, hnm⟩ := hpG
  refine ⟨n, m, ⟨hpU, hnm⟩, ?_⟩
  let A : Set Plane := U ∩ gridBox ε n m
  let B : Set Plane := U ∩ ⋃ (nm : ℤ × ℤ) (_ : nm ≠ (n, m)), gridBox ε nm.1 nm.2
  have hS : epsGridOpen ε U = A ∪ B := by
    ext q; simp only [epsGridOpen, A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨hqU, n', m', hqnm⟩
      by_cases hEq : (n', m') = (n, m)
      · left; exact ⟨hqU, by cases hEq; exact hqnm⟩
      · right; exact ⟨hqU, (n', m'), hEq, hqnm⟩
    · rintro (⟨hqU, hq⟩ | ⟨hqU, nm, _, hq⟩)
      · exact ⟨hqU, n, m, hq⟩
      · exact ⟨hqU, nm.1, nm.2, hq⟩
  have hDisj : Disjoint A B := by
    rw [Set.disjoint_left]; rintro q ⟨_, hq1⟩ ⟨_, hq2⟩
    simp only [Set.mem_iUnion] at hq2; obtain ⟨nm, hne, hqnm⟩ := hq2
    exact Set.disjoint_left.mp (gridBox_disjoint hε hne.symm) hq1 hqnm
  have hAopen : IsOpen (Subtype.val ⁻¹' A : Set (epsGridOpen ε U)) := by
    have hEq :
        (Subtype.val ⁻¹' A : Set (epsGridOpen ε U)) = Subtype.val ⁻¹' gridBox ε n m := by
      ext ⟨q, hq⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hq.1, h⟩⟩
    rw [hEq]; exact (isOpen_gridBox ε n m).preimage continuous_subtype_val
  have hBopen : IsOpen (Subtype.val ⁻¹' B : Set (epsGridOpen ε U)) := by
    have hEq : (Subtype.val ⁻¹' B : Set (epsGridOpen ε U)) =
        Subtype.val ⁻¹' ⋃ (nm : ℤ × ℤ) (_ : nm ≠ (n, m)), gridBox ε nm.1 nm.2 := by
      ext ⟨q, hq⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hq.1, h⟩⟩
    rw [hEq]
    exact (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_gridBox ε _ _).preimage
      continuous_subtype_val
  exact connectedComponentIn_eq_of_clopen_part hS hDisj hAopen hBopen ⟨hpU, hnm⟩

private inductive CurveTag (Bfin : Finset OpenBall) (Hfin : Finset (ℝ × ℝ × ℝ)) : Type
  | botLine : CurveTag Bfin Hfin
  | topLine : CurveTag Bfin Hfin
  | hseg (s : {s : ℝ × ℝ × ℝ // s ∈ Hfin}) : CurveTag Bfin Hfin
  | arc (B : {B : OpenBall // B ∈ Bfin}) (upper : Bool) : CurveTag Bfin Hfin

private noncomputable instance instFintypeCurveTag (Bfin : Finset OpenBall)
    (Hfin : Finset (ℝ × ℝ × ℝ)) : Fintype (CurveTag Bfin Hfin) := by
  classical
  let e : CurveTag Bfin Hfin ≃
      Unit ⊕ Unit ⊕ {s : ℝ × ℝ × ℝ // s ∈ Hfin} ⊕
        ({B : OpenBall // B ∈ Bfin} × Bool) :=
    { toFun := fun
        | .botLine => Sum.inl ()
        | .topLine => Sum.inr (Sum.inl ())
        | .hseg s => Sum.inr (Sum.inr (Sum.inl s))
        | .arc B u => Sum.inr (Sum.inr (Sum.inr (B, u)))
      invFun := fun
        | Sum.inl () => .botLine
        | Sum.inr (Sum.inl ()) => .topLine
        | Sum.inr (Sum.inr (Sum.inl s)) => .hseg s
        | Sum.inr (Sum.inr (Sum.inr (B, u))) => .arc B u
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with _ | _ | _ | ⟨_, _⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private noncomputable def curveVal {Bfin : Finset OpenBall} {Hfin : Finset (ℝ × ℝ × ℝ)}
    (c d : ℝ) : CurveTag Bfin Hfin → ℝ → ℝ
  | .botLine, _ => c
  | .topLine, _ => d
  | .hseg s, _ => s.1.1
  | .arc B true, x => B.1.center 1 + Real.sqrt (B.1.radius ^ 2 - (x - B.1.center 0) ^ 2)
  | .arc B false, x => B.1.center 1 - Real.sqrt (B.1.radius ^ 2 - (x - B.1.center 0) ^ 2)

private lemma continuous_curveVal {Bfin : Finset OpenBall} {Hfin : Finset (ℝ × ℝ × ℝ)}
    (c d : ℝ) (t : CurveTag Bfin Hfin) : Continuous (curveVal c d t) := by
  cases t with
  | botLine | topLine | hseg _ => exact continuous_const
  | arc B u =>
    have hrad : Continuous (fun x : ℝ ↦ Real.sqrt (B.1.radius ^ 2 - (x - B.1.center 0) ^ 2)) :=
      ((continuous_const (y := B.1.radius ^ 2)).sub
        ((continuous_id.sub (continuous_const (y := B.1.center 0))).pow 2)).sqrt
    cases u <;> [exact continuous_const.sub hrad; exact continuous_const.add hrad]

private lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have hc := ih hne (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hEq : (fun x ↦ (insert a s).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hne (fun i ↦ f i x)) := by
        funext x; exact Finset.sup'_insert hne (fun i ↦ f i x)
      rw [hEq]; exact (hf a (Finset.mem_insert_self a s)).max hc
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma continuous_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have hc := ih hne (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hEq : (fun x ↦ (insert a s).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (s.inf' hne (fun i ↦ f i x)) := by
        funext x; exact Finset.inf'_insert hne (fun i ↦ f i x)
      rw [hEq]; exact (hf a (Finset.mem_insert_self a s)).min hc
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      simpa using hf a (Finset.mem_insert_self a ∅)

private noncomputable def activeTag {Bfin : Finset OpenBall} {Hfin : Finset (ℝ × ℝ × ℝ)}
    (lo hi : ℝ) : CurveTag Bfin Hfin → Prop
  | .botLine | .topLine => True
  | .hseg s => s.1.2.1 ≤ lo ∧ hi ≤ s.1.2.2
  | .arc B _ => B.1.center 0 - B.1.radius ≤ lo ∧ hi ≤ B.1.center 0 + B.1.radius

private lemma arc_same_ball_contra {Bfin : Finset OpenBall} {Hfin : Finset (ℝ × ℝ × ℝ)}
    {c d lo hi z p0 : ℝ} {B : {B : OpenBall // B ∈ Bfin}} {u₁ u₂ : Bool}
    (hne : u₁ ≠ u₂) (hlo : B.1.center 0 - B.1.radius ≤ lo)
    (hhi : hi ≤ B.1.center 0 + B.1.radius)
    (hz : z ∈ Set.Ioo lo hi) (hp : p0 ∈ Set.Ioo lo hi)
    (hp_lt : curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc B u₁) p0 <
      curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc B u₂) p0)
    (hz_eq : curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc B u₁) z =
      curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc B u₂) z) : False := by
  have hz1 : |z - B.1.center 0| < B.1.radius :=
    abs_lt.mpr ⟨by linarith only [hlo, hz.1], by linarith only [hhi, hz.2]⟩
  have hz_pos : 0 < B.1.radius ^ 2 - (z - B.1.center 0) ^ 2 :=
    sub_pos.mpr (sq_lt_sq' (by linarith only [(abs_lt.mp hz1).1, B.1.radius_pos]) (abs_lt.mp hz1).2)
  have hp1 : |p0 - B.1.center 0| < B.1.radius :=
    abs_lt.mpr ⟨by linarith only [hlo, hp.1], by linarith only [hhi, hp.2]⟩
  have hp_pos : 0 < B.1.radius ^ 2 - (p0 - B.1.center 0) ^ 2 :=
    sub_pos.mpr (sq_lt_sq' (by linarith only [(abs_lt.mp hp1).1, B.1.radius_pos]) (abs_lt.mp hp1).2)
  have hsz := Real.sqrt_pos.mpr hz_pos
  have hsp := Real.sqrt_pos.mpr hp_pos
  cases u₁ <;> cases u₂
  · exact hne rfl
  · simp only [curveVal] at hz_eq; linarith only [hz_eq, hsz]
  · simp only [curveVal] at hp_lt; linarith only [hp_lt, hsp]
  · exact hne rfl

private lemma arc_on_sphere {Bfin : Finset OpenBall} {Hfin : Finset (ℝ × ℝ × ℝ)}
    {c d lo hi z : ℝ} {B : {B : OpenBall // B ∈ Bfin}} (u : Bool)
    (hlo : B.1.center 0 - B.1.radius ≤ lo) (hhi : hi ≤ B.1.center 0 + B.1.radius)
    (hz : z ∈ Set.Ioo lo hi) :
    mkPlane z (curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc B u) z) ∈
      Metric.sphere B.1.center B.1.radius := by
  have h1 : |z - B.1.center 0| < B.1.radius :=
    abs_lt.mpr ⟨by linarith only [hlo, hz.1], by linarith only [hhi, hz.2]⟩
  have hsq : (z - B.1.center 0) ^ 2 < B.1.radius ^ 2 :=
    sq_lt_sq' (by linarith only [(abs_lt.mp h1).1, B.1.radius_pos]) (abs_lt.mp h1).2
  have hdist_sq : dist (mkPlane z (curveVal (Bfin := Bfin) (Hfin := Hfin)
      c d (.arc B u) z)) B.1.center ^ 2 = B.1.radius ^ 2 := by
    rw [dist_sq_plane, mkPlane_zero, mkPlane_one]
    cases u <;> simp only [curveVal]
    · rw [sub_sub_cancel_left, neg_sq, Real.sq_sqrt (by linarith only [hsq])]; ring
    · rw [add_sub_cancel_left, Real.sq_sqrt (by linarith only [hsq])]; ring
  rw [Metric.mem_sphere]
  nlinarith only [hdist_sq, dist_nonneg (x := mkPlane z (curveVal (Bfin := Bfin) (Hfin := Hfin)
    c d (.arc B u) z)) (y := B.1.center), B.1.radius_pos]

private lemma rect_diff_interval_connected {a b c d lo hi : ℝ}
    {Bfin : Finset OpenBall} {Hfin Vfin : Finset (ℝ × ℝ × ℝ)}
    (hDisj : ∀ B₁ ∈ Bfin, ∀ B₂ ∈ Bfin, B₁ ≠ B₂ →
      Disjoint (Metric.sphere B₁.center B₁.radius) (Metric.sphere B₂.center B₂.radius))
    (halo : a ≤ lo) (hhib : hi ≤ b)
    (hno_ball_lo : ∀ B ∈ Bfin, ¬ (lo < B.center 0 - B.radius ∧ B.center 0 - B.radius < hi))
    (hno_ball_hi : ∀ B ∈ Bfin, ¬ (lo < B.center 0 + B.radius ∧ B.center 0 + B.radius < hi))
    (hno_hseg_lo : ∀ s ∈ Hfin, ¬ (lo < s.2.1 ∧ s.2.1 < hi))
    (hno_hseg_hi : ∀ s ∈ Hfin, ¬ (lo < s.2.2 ∧ s.2.2 < hi))
    (hno_vseg : ∀ s ∈ Vfin, ¬ (lo < s.1 ∧ s.1 < hi))
    (hno_arc_c : ∀ z ∈ Set.Ioo lo hi, ∀ (B : {B : OpenBall // B ∈ Bfin}) (u : Bool),
      B.1.center 0 - B.1.radius ≤ lo → hi ≤ B.1.center 0 + B.1.radius →
      curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc B u) z = c → False)
    (hno_arc_d : ∀ z ∈ Set.Ioo lo hi, ∀ (B : {B : OpenBall // B ∈ Bfin}) (u : Bool),
      B.1.center 0 - B.1.radius ≤ lo → hi ≤ B.1.center 0 + B.1.radius →
      curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc B u) z = d → False)
    (hno_arc_h : ∀ z ∈ Set.Ioo lo hi, ∀ s ∈ Hfin,
      ∀ (B : {B : OpenBall // B ∈ Bfin}) (u : Bool),
      B.1.center 0 - B.1.radius ≤ lo → hi ≤ B.1.center 0 + B.1.radius →
      curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc B u) z = s.1 → False)
    (actSet T : Finset (CurveTag Bfin Hfin))
    (hactSet : ∀ t, t ∈ actSet ↔ activeTag lo hi t) (hT_sub : T ⊆ actSet)
    (hbotT : .botLine ∈ T) (htopNT_act : .topLine ∈ actSet) (htopNT_not : .topLine ∉ T)
    {p q' : Plane} (hpIoo : p 0 ∈ Set.Ioo lo hi) (hq'Ioo : q' 0 ∈ Set.Ioo lo hi)
    (hq'_rel : ∀ tag ∈ actSet,
      (tag ∈ T → curveVal (Bfin := Bfin) (Hfin := Hfin) c d tag (q' 0) < q' 1) ∧
      (tag ∉ T → q' 1 < curveVal (Bfin := Bfin) (Hfin := Hfin) c d tag (q' 0)))
    (hp_rel : ∀ tag ∈ actSet,
      (tag ∈ T → curveVal (Bfin := Bfin) (Hfin := Hfin) c d tag (p 0) < p 1) ∧
      (tag ∉ T → p 1 < curveVal (Bfin := Bfin) (Hfin := Hfin) c d tag (p 0))) :
    connectedComponentIn
      (openRect a b c d \
        ((⋃ B ∈ Bfin, Metric.sphere B.center B.radius) ∪
          (⋃ s ∈ Hfin, horizSeg s) ∪ (⋃ s ∈ Vfin, vertSeg s))) p =
    connectedComponentIn
      (openRect a b c d \
        ((⋃ B ∈ Bfin, Metric.sphere B.center B.radius) ∪
          (⋃ s ∈ Hfin, horizSeg s) ∪ (⋃ s ∈ Vfin, vertSeg s))) q' := by
  classical
  have htopNT : .topLine ∈ actSet \ T := Finset.mem_sdiff.mpr ⟨htopNT_act, htopNT_not⟩
  let W : Set Plane := openRect a b c d \
    ((⋃ B ∈ Bfin, Metric.sphere B.center B.radius) ∪
      (⋃ s ∈ Hfin, horizSeg s) ∪ (⋃ s ∈ Vfin, vertSeg s))
  have hOrder : ∀ t₁ ∈ T, ∀ t₂ ∈ actSet \ T, ∀ x ∈ Set.Ioo lo hi,
      curveVal c d t₁ x < curveVal c d t₂ x := by
    intro t₁ ht₁ t₂ ht₂ x hxIoo
    have ht₁act := hT_sub ht₁
    have ht₂act := (Finset.mem_sdiff.mp ht₂).1
    have ht₂NT := (Finset.mem_sdiff.mp ht₂).2
    have h_at_p : curveVal c d t₁ (p 0) < curveVal c d t₂ (p 0) :=
      ((hp_rel t₁ ht₁act).1 ht₁).trans ((hp_rel t₂ ht₂act).2 ht₂NT)
    by_contra hle; push Not at hle
    let diff : ℝ → ℝ := fun z ↦ curveVal c d t₂ z - curveVal c d t₁ z
    have hdiff_cont : Continuous diff :=
      (continuous_curveVal c d t₂).sub (continuous_curveVal c d t₁)
    obtain ⟨z, hzIoo, hz0⟩ : ∃ z ∈ Set.Ioo lo hi, diff z = 0 := by
      rcases le_total x (p 0) with hxp | hpx
      · obtain ⟨z, hzIcc, hz⟩ := intermediate_value_Icc hxp hdiff_cont.continuousOn
          ⟨sub_nonpos.mpr hle, (sub_pos.mpr h_at_p).le⟩
        exact ⟨z, ⟨lt_of_lt_of_le hxIoo.1 hzIcc.1, lt_of_le_of_lt hzIcc.2 hpIoo.2⟩, hz⟩
      · obtain ⟨z, hzIcc, hz⟩ := intermediate_value_Icc' hpx hdiff_cont.continuousOn
          ⟨sub_nonpos.mpr hle, (sub_pos.mpr h_at_p).le⟩
        exact ⟨z, ⟨lt_of_lt_of_le hpIoo.1 hzIcc.1, lt_of_le_of_lt hzIcc.2 hxIoo.2⟩, hz⟩
    have hzEq : curveVal c d t₁ z = curveVal c d t₂ z := (sub_eq_zero.mp hz0).symm
    have hact1 : activeTag lo hi t₁ := (hactSet t₁).mp ht₁act
    have hact2 : activeTag lo hi t₂ := (hactSet t₂).mp ht₂act
    cases t₁ with
    | botLine =>
      cases t₂ with
      | botLine | topLine | hseg _ => simp only [curveVal] at hzEq h_at_p; linarith
      | arc B u => exact hno_arc_c z hzIoo B u hact2.1 hact2.2 hzEq.symm
    | topLine =>
      cases t₂ with
      | botLine | topLine | hseg _ => simp only [curveVal] at hzEq h_at_p; linarith
      | arc B u => exact hno_arc_d z hzIoo B u hact2.1 hact2.2 hzEq.symm
    | hseg s =>
      cases t₂ with
      | botLine | topLine | hseg _ => simp only [curveVal] at hzEq h_at_p; linarith
      | arc B u => exact hno_arc_h z hzIoo s.1 s.2 B u hact2.1 hact2.2 hzEq.symm
    | arc B₁ u₁ =>
      cases t₂ with
      | botLine => exact hno_arc_c z hzIoo B₁ u₁ hact1.1 hact1.2 hzEq
      | topLine => exact hno_arc_d z hzIoo B₁ u₁ hact1.1 hact1.2 hzEq
      | hseg s => exact hno_arc_h z hzIoo s.1 s.2 B₁ u₁ hact1.1 hact1.2 hzEq
      | arc B₂ u₂ =>
        by_cases hB : B₁.1 = B₂.1
        · have hEqB : B₁ = B₂ := Subtype.ext hB
          by_cases hu : u₁ = u₂
          · exact ht₂NT (hEqB ▸ hu ▸ ht₁)
          · rw [← hEqB] at h_at_p hzEq
            exact arc_same_ball_contra hu hact1.1 hact1.2 hzIoo hpIoo h_at_p hzEq
        · have h2 := arc_on_sphere (Hfin := Hfin) (c := c) (d := d) u₂ hact2.1 hact2.2 hzIoo
          rw [← hzEq] at h2
          exact Set.disjoint_left.mp (hDisj B₁.1 B₁.2 B₂.1 B₂.2 hB)
            (arc_on_sphere (Hfin := Hfin) (c := c) (d := d) u₁ hact1.1 hact1.2 hzIoo) h2
  let gLo : ℝ → ℝ := fun x ↦
    T.sup' ⟨.botLine, hbotT⟩ (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t x)
  let gHi : ℝ → ℝ := fun x ↦
    (actSet \ T).inf' ⟨.topLine, htopNT⟩
      (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t x)
  have hgLo_cont : Continuous gLo :=
    continuous_finset_sup' T ⟨.botLine, hbotT⟩ (curveVal (Bfin := Bfin) (Hfin := Hfin) c d)
      (fun t _ ↦ continuous_curveVal c d t)
  have hgHi_cont : Continuous gHi :=
    continuous_finset_inf' (actSet \ T) ⟨.topLine, htopNT⟩
      (curveVal (Bfin := Bfin) (Hfin := Hfin) c d) (fun t _ ↦ continuous_curveVal c d t)
  have hg_lt : ∀ x ∈ Set.Ioo lo hi, gLo x < gHi x := fun x hx ↦ by
    obtain ⟨t₁, ht₁, h1⟩ := Finset.exists_mem_eq_sup' ⟨.botLine, hbotT⟩
      (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t x)
    obtain ⟨t₂, ht₂, h2⟩ := Finset.exists_mem_eq_inf' ⟨.topLine, htopNT⟩
      (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t x)
    dsimp only [gLo, gHi]; rw [h1, h2]; exact hOrder t₁ ht₁ t₂ ht₂ x hx
  let Band : Set Plane :=
    {r : Plane | r 0 ∈ Set.Ioo lo hi ∧ gLo (r 0) < r 1 ∧ r 1 < gHi (r 0)}
  have hq'Band : q' ∈ Band := by
    refine ⟨hq'Ioo, ?_, ?_⟩
    · obtain ⟨t₁, ht₁, h1⟩ := Finset.exists_mem_eq_sup' ⟨.botLine, hbotT⟩
        (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t (q' 0))
      dsimp only [gLo]; rw [h1]; exact (hq'_rel t₁ (hT_sub ht₁)).1 ht₁
    · obtain ⟨t₂, ht₂, h2⟩ := Finset.exists_mem_eq_inf' ⟨.topLine, htopNT⟩
        (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t (q' 0))
      dsimp only [gHi]; rw [h2]
      have hs := Finset.mem_sdiff.mp ht₂; exact (hq'_rel t₂ hs.1).2 hs.2
  have hpBand : p ∈ Band := by
    refine ⟨hpIoo, ?_, ?_⟩
    · obtain ⟨t₁, ht₁, h1⟩ := Finset.exists_mem_eq_sup' ⟨.botLine, hbotT⟩
        (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t (p 0))
      dsimp only [gLo]; rw [h1]; exact (hp_rel t₁ (hT_sub ht₁)).1 ht₁
    · obtain ⟨t₂, ht₂, h2⟩ := Finset.exists_mem_eq_inf' ⟨.topLine, htopNT⟩
        (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t (p 0))
      dsimp only [gHi]; rw [h2]
      have hs := Finset.mem_sdiff.mp ht₂; exact (hp_rel t₂ hs.1).2 hs.2
  have hBandW : Band ⊆ W := by
    rintro r ⟨hrIoo, hrg1, hrg2⟩
    refine ⟨⟨halo.trans_lt hrIoo.1, hrIoo.2.trans_le hhib,
      (Finset.le_sup' (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t (r 0)) hbotT).trans_lt
        hrg1,
      hrg2.trans_le (Finset.inf'_le
        (fun t ↦ curveVal (Bfin := Bfin) (Hfin := Hfin) c d t (r 0)) htopNT)⟩, ?_⟩
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists]
    refine ⟨⟨fun B hB hrSph ↦ ?_, fun s hs hrH ↦ ?_⟩, fun s hs hrV ↦ ?_⟩
    · rw [Metric.mem_sphere] at hrSph
      have hsq : (r 0 - B.center 0) ^ 2 ≤ B.radius ^ 2 := by
        have := dist_sq_plane r B.center; rw [hrSph] at this
        nlinarith only [this, sq_nonneg (r 1 - B.center 1)]
      have habs := abs_le_of_sq_le_sq' hsq B.radius_pos.le
      have hlo_le : B.center 0 - B.radius ≤ lo := by
        by_contra hlt; push Not at hlt
        exact hno_ball_lo B hB ⟨hlt, by linarith only [habs.1, hrIoo.2]⟩
      have hi_le : hi ≤ B.center 0 + B.radius := by
        by_contra hlt; push Not at hlt
        exact hno_ball_hi B hB ⟨by linarith only [habs.2, hrIoo.1], hlt⟩
      have hdy : (r 1 - B.center 1) ^ 2 = B.radius ^ 2 - (r 0 - B.center 0) ^ 2 := by
        have := dist_sq_plane r B.center; rw [hrSph] at this; linarith only [this]
      rcases le_or_gt (B.center 1) (r 1) with hy | hy
      · have hEq :
            r 1 = curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc ⟨B, hB⟩ true) (r 0) := by
          have := Real.sqrt_sq (sub_nonneg.mpr hy); rw [hdy] at this
          simp only [curveVal]; linarith only [this]
        have hact : CurveTag.arc ⟨B, hB⟩ true ∈ actSet :=
          (hactSet _).mpr ⟨hlo_le, hi_le⟩
        by_cases ht : CurveTag.arc ⟨B, hB⟩ true ∈ T
        · exact absurd (hrg1.trans_le' (Finset.le_sup' (fun t ↦ curveVal c d t (r 0)) ht))
            (not_lt_of_ge hEq.le)
        · exact absurd (hrg2.trans_le (Finset.inf'_le (fun t ↦ curveVal c d t (r 0))
            (Finset.mem_sdiff.mpr ⟨hact, ht⟩))) (not_lt_of_ge hEq.ge)
      · have hEq :
            r 1 = curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc ⟨B, hB⟩ false) (r 0) := by
          have hdy' : (B.center 1 - r 1) ^ 2 = B.radius ^ 2 - (r 0 - B.center 0) ^ 2 := by
            linarith only [hdy]
          have := Real.sqrt_sq (sub_nonneg.mpr hy.le); rw [hdy'] at this
          simp only [curveVal]; linarith only [this]
        have hact : CurveTag.arc ⟨B, hB⟩ false ∈ actSet :=
          (hactSet _).mpr ⟨hlo_le, hi_le⟩
        by_cases ht : CurveTag.arc ⟨B, hB⟩ false ∈ T
        · exact absurd (hrg1.trans_le' (Finset.le_sup' (fun t ↦ curveVal c d t (r 0)) ht))
            (not_lt_of_ge hEq.le)
        · exact absurd (hrg2.trans_le (Finset.inf'_le (fun t ↦ curveVal c d t (r 0))
            (Finset.mem_sdiff.mpr ⟨hact, ht⟩))) (not_lt_of_ge hEq.ge)
    · have hlo_le : s.2.1 ≤ lo := by
        by_contra hlt; push Not at hlt
        exact hno_hseg_lo s hs ⟨hlt, lt_of_le_of_lt hrH.2.1 hrIoo.2⟩
      have hi_le : hi ≤ s.2.2 := by
        by_contra hlt; push Not at hlt
        exact hno_hseg_hi s hs ⟨lt_of_lt_of_le hrIoo.1 hrH.2.2, hlt⟩
      have hact : CurveTag.hseg ⟨s, hs⟩ ∈ actSet :=
        (hactSet _).mpr ⟨hlo_le, hi_le⟩
      by_cases ht : CurveTag.hseg ⟨s, hs⟩ ∈ T
      · have hle : s.1 ≤ gLo (r 0) := Finset.le_sup' (fun t ↦ curveVal c d t (r 0)) ht
        linarith only [hle, hrH.1, hrg1]
      · have hle : gHi (r 0) ≤ s.1 := Finset.inf'_le (fun t ↦ curveVal c d t (r 0))
          (Finset.mem_sdiff.mpr ⟨hact, ht⟩)
        linarith only [hle, hrH.1, hrg2]
    · exact hno_vseg s hs ⟨hrV.1 ▸ hrIoo.1, hrV.1 ▸ hrIoo.2⟩
  have hBandConn : IsPreconnected Band := by
    let φ : ℝ × ℝ → Plane :=
      fun xt ↦ mkPlane xt.1 ((1 - xt.2) * gLo xt.1 + xt.2 * gHi xt.1)
    have hφ_cont : Continuous φ := by
      have hEq : φ = fun xt ↦ xt.1 • mkPlane 1 0 +
          ((1 - xt.2) * gLo xt.1 + xt.2 * gHi xt.1) • mkPlane 0 1 := by
        funext xt; ext i; fin_cases i <;> simp [φ, mkPlane_def]
      rw [hEq]
      exact (continuous_fst.smul continuous_const).add
        ((((continuous_const.sub continuous_snd).mul (hgLo_cont.comp continuous_fst)).add
          (continuous_snd.mul (hgHi_cont.comp continuous_fst))).smul continuous_const)
    have hBandEq : Band = φ '' (Set.Ioo lo hi ×ˢ Set.Ioo (0 : ℝ) 1) := by
      ext r; constructor
      · rintro ⟨hrIoo, hrg1, hrg2⟩
        let t : ℝ := (r 1 - gLo (r 0)) / (gHi (r 0) - gLo (r 0))
        have hden := sub_pos.mpr (hg_lt (r 0) hrIoo)
        refine ⟨(r 0, t), ⟨hrIoo, div_pos (sub_pos.mpr hrg1) hden,
          (div_lt_one hden).mpr (by linarith only [hrg2])⟩, ?_⟩
        have h1 : (1 - t) * gLo (r 0) + t * gHi (r 0) = r 1 := by dsimp [t]; field_simp; ring
        ext i; fin_cases i <;> simp [φ, mkPlane_def, h1]
      · rintro ⟨⟨x, t⟩, ⟨hxIoo, ht0, ht1⟩, rfl⟩
        have hlt := sub_pos.mpr (hg_lt x hxIoo)
        have h1 : 0 < t * (gHi x - gLo x) := mul_pos ht0 hlt
        have h2 : 0 < (1 - t) * (gHi x - gLo x) := mul_pos (sub_pos.mpr ht1) hlt
        refine ⟨hxIoo, ?_, ?_⟩ <;> simp only [φ, mkPlane_zero, mkPlane_one] <;>
          linarith only [h1, h2]
    rw [hBandEq]
    have hProdConn : IsPreconnected (Set.Ioo lo hi ×ˢ Set.Ioo (0 : ℝ) 1) :=
      (convex_Ioo lo hi).isPreconnected.prod (convex_Ioo (0 : ℝ) 1).isPreconnected
    exact hProdConn.image _ hφ_cont.continuousOn
  exact (connectedComponentIn_eq (hBandConn.subset_connectedComponentIn hq'Band hBandW hpBand)).symm

private lemma rect_diff_components_finite {a b c d : ℝ}
    (Bfin : Finset OpenBall)
    (hDisj : ∀ B₁ ∈ Bfin, ∀ B₂ ∈ Bfin, B₁ ≠ B₂ →
      Disjoint (Metric.sphere B₁.center B₁.radius) (Metric.sphere B₂.center B₂.radius))
    (Hfin Vfin : Finset (ℝ × ℝ × ℝ)) :
    (connectedComponentIn
      (openRect a b c d \
        ((⋃ B ∈ Bfin, Metric.sphere B.center B.radius) ∪
          (⋃ s ∈ Hfin, horizSeg s) ∪ (⋃ s ∈ Vfin, vertSeg s))) ''
      (openRect a b c d \
        ((⋃ B ∈ Bfin, Metric.sphere B.center B.radius) ∪
          (⋃ s ∈ Hfin, horizSeg s) ∪ (⋃ s ∈ Vfin, vertSeg s)))).Finite := by
  classical
  let W : Set Plane := openRect a b c d \
    ((⋃ B ∈ Bfin, Metric.sphere B.center B.radius) ∪
      (⋃ s ∈ Hfin, horizSeg s) ∪ (⋃ s ∈ Vfin, vertSeg s))
  have hWopen : IsOpen W := (isOpen_openRect a b c d).sdiff
    (((Bfin.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_sphere).union
      (Hfin.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_horizSeg _)).union
      (Vfin.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_vertSeg _))
  let Ylines : Finset ℝ := {c, d} ∪ Hfin.image Prod.fst
  let Xcrit : Finset ℝ :=
    {a, b} ∪ Bfin.image (fun B ↦ B.center 0 - B.radius) ∪
    Bfin.image (fun B ↦ B.center 0 + B.radius) ∪ Hfin.image (fun s ↦ s.2.1) ∪
    Hfin.image (fun s ↦ s.2.2) ∪ Vfin.image (fun s ↦ s.1) ∪
    (Bfin ×ˢ Ylines).image
      (fun p ↦ p.1.center 0 + Real.sqrt (p.1.radius ^ 2 - (p.2 - p.1.center 1) ^ 2)) ∪
    (Bfin ×ˢ Ylines).image
      (fun p ↦ p.1.center 0 - Real.sqrt (p.1.radius ^ 2 - (p.2 - p.1.center 1) ^ 2))
  have haX : a ∈ Xcrit := by simp [Xcrit]
  have hbX : b ∈ Xcrit := by simp [Xcrit]
  let actSet (lo hi : ℝ) : Finset (CurveTag Bfin Hfin) :=
    Finset.univ.filter (fun t ↦ activeTag lo hi t)
  let Triples : Type :=
    {t : ℝ × ℝ × Finset (CurveTag Bfin Hfin) //
      t.1 ∈ Xcrit ∧ t.2.1 ∈ Xcrit ∧ t.1 < t.2.1 ∧
      (∃ q ∈ W, q 0 ∈ Set.Ioo t.1 t.2.1 ∧
        t.2.2 = (actSet t.1 t.2.1).filter (fun tag ↦ curveVal c d tag (q 0) < q 1))}
  have hTriplesFin : Finite Triples := by
    let emb : Triples → (Xcrit × Xcrit × Finset (CurveTag Bfin Hfin)) :=
      fun ⟨⟨lo, hi, T⟩, h1, h2, _⟩ ↦ (⟨lo, h1⟩, ⟨hi, h2⟩, T)
    refine Finite.of_injective emb (fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h ↦ ?_)
    simp only [emb, Prod.mk.injEq, Subtype.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  let rep : Triples → Set Plane := fun tr ↦ connectedComponentIn W tr.2.2.2.2.choose
  have hNoCrit : ∀ lo hi : ℝ, (∀ z ∈ Xcrit, ¬ (lo < z ∧ z < hi)) →
      ∀ r ∈ W, r 0 ∈ Set.Ioo lo hi →
      let T := (actSet lo hi).filter (fun tag ↦ curveVal c d tag (r 0) < r 1)
      ∀ tag ∈ actSet lo hi,
        (tag ∈ T → curveVal c d tag (r 0) < r 1) ∧
        (tag ∉ T → r 1 < curveVal c d tag (r 0)) := by
    intro lo hi hno r hrW hrIoo T tag htag
    have hnotS := hrW.2
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnotS
    refine ⟨fun hm ↦ (Finset.mem_filter.mp hm).2, fun hn ↦ ?_⟩
    have hle : r 1 ≤ curveVal c d tag (r 0) := by
      by_contra hlt; exact hn (Finset.mem_filter.mpr ⟨htag, not_le.mp hlt⟩)
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hact : activeTag lo hi tag := (Finset.mem_filter.mp htag).2
    cases tag with
    | botLine => simp only [curveVal] at hEq; linarith [hrW.1.2.2.1]
    | topLine => simp only [curveVal] at hEq; linarith [hrW.1.2.2.2]
    | hseg s => exact hnotS.1.2 s.1 s.2 ⟨hEq, hact.1.trans hrIoo.1.le, hrIoo.2.le.trans hact.2⟩
    | arc B u =>
      have hdx : |r 0 - B.1.center 0| < B.1.radius :=
        abs_lt.mpr ⟨by linarith [hact.1, hrIoo.1], by linarith [hact.2, hrIoo.2]⟩
      have hsq_pos : 0 ≤ B.1.radius ^ 2 - (r 0 - B.1.center 0) ^ 2 := by
        have := sq_lt_sq' (by linarith [abs_lt.mp hdx]) (abs_lt.mp hdx).2; linarith
      have hdy : (r 1 - B.1.center 1) ^ 2 = B.1.radius ^ 2 - (r 0 - B.1.center 0) ^ 2 := by
        cases u <;> simp only [curveVal] at hEq
        · rw [hEq, sub_sub_cancel_left, neg_sq, Real.sq_sqrt hsq_pos]
        · rw [hEq, add_sub_cancel_left, Real.sq_sqrt hsq_pos]
      have hdist : dist r B.1.center = B.1.radius := by
        have hsq : dist r B.1.center ^ 2 = B.1.radius ^ 2 := by rw [dist_sq_plane, hdy]; ring
        nlinarith [dist_nonneg (x := r) (y := B.1.center), B.1.radius_pos]
      exact hnotS.1.1 B.1 B.2 (Metric.mem_sphere.mpr hdist)
  have hSurj : connectedComponentIn W '' W ⊆ Set.range rep := by
    rintro _ ⟨q₀, hq₀W, rfl⟩
    obtain ⟨δ, hδ, hBallW⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hq₀W)
    obtain ⟨x', hx'Ioo, hx'notX⟩ := ((Set.Ioo_infinite
      (lt_min (by linarith) hq₀W.1.2.1 : q₀ 0 < min (q₀ 0 + δ) b)).sdiff
        Xcrit.finite_toSet).nonempty
    let q' : Plane := mkPlane x' (q₀ 1)
    have hq'Ball : q' ∈ Metric.ball q₀ δ := by
      rw [Metric.mem_ball]
      have hsq : dist q' q₀ ^ 2 < δ ^ 2 := by
        rw [dist_sq_plane]; simp only [q', mkPlane_zero, mkPlane_one, sub_self,
          zero_pow (by norm_num : 2 ≠ 0), add_zero]
        have h1 : 0 < x' - q₀ 0 := sub_pos.mpr hx'Ioo.1
        have h2 : x' - q₀ 0 < δ := by linarith [lt_of_lt_of_le hx'Ioo.2 (min_le_left _ _)]
        nlinarith
      nlinarith [dist_nonneg (x := q') (y := q₀)]
    have hq'W : q' ∈ W := hBallW hq'Ball
    have hCompEq : connectedComponentIn W q₀ = connectedComponentIn W q' := by
      let seg : ℝ → Plane := fun t ↦ mkPlane ((1 - t) * q₀ 0 + t * x') (q₀ 1)
      have hseg_cont : Continuous seg := by
        have hEq : seg = fun t ↦ ((1 - t) * q₀ 0 + t * x') • mkPlane 1 0 +
            (q₀ 1) • mkPlane 0 1 := by
          funext t; ext i; fin_cases i <;> simp [seg, mkPlane_def]
        rw [hEq]
        exact (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).smul continuous_const |>.add continuous_const
      have hseg_sub : seg '' Set.Icc 0 1 ⊆ W := by
        rintro _ ⟨t, ht, rfl⟩; refine hBallW (Metric.mem_ball.mpr ?_)
        have hsq : dist (seg t) q₀ ^ 2 < δ ^ 2 := by
          rw [dist_sq_plane]; simp only [seg, mkPlane_zero, mkPlane_one, sub_self,
            zero_pow (by norm_num : 2 ≠ 0), add_zero]
          rw [show (1 - t) * q₀ 0 + t * x' - q₀ 0 = t * (x' - q₀ 0) by ring, mul_pow]
          have h1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          have h2 : (x' - q₀ 0) ^ 2 < δ ^ 2 := by
            have ha : 0 < x' - q₀ 0 := sub_pos.mpr hx'Ioo.1
            have hb : x' - q₀ 0 < δ := by linarith [lt_of_lt_of_le hx'Ioo.2 (min_le_left _ _)]
            nlinarith
          nlinarith [sq_nonneg (x' - q₀ 0)]
        nlinarith [dist_nonneg (x := seg t) (y := q₀)]
      have hq0_in : q₀ ∈ seg '' Set.Icc 0 1 :=
        ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; fin_cases i <;> simp [seg, mkPlane_def]⟩
      have hq'_in : q' ∈ seg '' Set.Icc 0 1 :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, by ext i; fin_cases i <;> simp [seg, q', mkPlane_def]⟩
      have hsub := ((isConnected_Icc zero_le_one).image seg
        hseg_cont.continuousOn).isPreconnected.subset_connectedComponentIn hq0_in hseg_sub
      exact connectedComponentIn_eq (hsub hq'_in)
    let Xlo := Xcrit.filter (· < x')
    let Xhi := Xcrit.filter (x' < ·)
    have hXlo : Xlo.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haX, hq₀W.1.1.trans hx'Ioo.1⟩⟩
    have hXhi : Xhi.Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨hbX, lt_of_lt_of_le hx'Ioo.2 (min_le_right _ _)⟩⟩
    let lo := Xlo.max' hXlo; let hi := Xhi.min' hXhi
    have hlo_mem := (Finset.mem_filter.mp (Xlo.max'_mem hXlo)).1
    have hlo_lt : lo < x' := (Finset.mem_filter.mp (Xlo.max'_mem hXlo)).2
    have hhi_mem := (Finset.mem_filter.mp (Xhi.min'_mem hXhi)).1
    have hhi_gt : x' < hi := (Finset.mem_filter.mp (Xhi.min'_mem hXhi)).2
    have halo : a ≤ lo :=
      Xlo.le_max' a (Finset.mem_filter.mpr ⟨haX, hq₀W.1.1.trans hx'Ioo.1⟩)
    have hhib : hi ≤ b :=
      Xhi.min'_le b (Finset.mem_filter.mpr ⟨hbX, lt_of_lt_of_le hx'Ioo.2 (min_le_right _ _)⟩)
    have hno : ∀ z ∈ Xcrit, ¬ (lo < z ∧ z < hi) := fun z hz ⟨hlz, hzh⟩ ↦ by
      by_cases hEq : z = x'
      · rw [hEq] at hz; exact hx'notX (Finset.mem_coe.mpr hz)
      · rcases lt_or_gt_of_ne hEq with hlt | hgt
        · exact absurd (Xlo.le_max' z (Finset.mem_filter.mpr ⟨hz, hlt⟩)) (not_le_of_gt hlz)
        · exact absurd (Xhi.min'_le z (Finset.mem_filter.mpr ⟨hz, hgt⟩)) (not_le_of_gt hzh)
    let T := (actSet lo hi).filter (fun tag ↦ curveVal c d tag (q' 0) < q' 1)
    let tr : Triples := ⟨(lo, hi, T), hlo_mem, hhi_mem, hlo_lt.trans hhi_gt,
      q', hq'W, ⟨hlo_lt, hhi_gt⟩, rfl⟩
    refine ⟨tr, ?_⟩; rw [hCompEq]; dsimp only [rep]
    let p := tr.2.2.2.2.choose; have hp_spec := tr.2.2.2.2.choose_spec
    have hpW := hp_spec.1; have hpIoo := hp_spec.2.1; have hpT := hp_spec.2.2
    dsimp only [tr] at hpIoo hpT
    have hq'_rel : ∀ tag ∈ actSet lo hi,
        (tag ∈ T → curveVal c d tag (q' 0) < q' 1) ∧
        (tag ∉ T → q' 1 < curveVal c d tag (q' 0)) :=
      hNoCrit lo hi hno q' hq'W ⟨hlo_lt, hhi_gt⟩
    have hp_rel : ∀ tag ∈ actSet lo hi,
        (tag ∈ T → curveVal c d tag (p 0) < p 1) ∧
        (tag ∉ T → p 1 < curveVal c d tag (p 0)) := by
      have := hNoCrit lo hi hno p hpW hpIoo; rwa [← hpT] at this
    have hT_sub : T ⊆ actSet lo hi := Finset.filter_subset _ _
    have hbotT : CurveTag.botLine ∈ T :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩, hq'W.1.2.2.1⟩
    have htopNT_act : CurveTag.topLine ∈ actSet lo hi :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
    have htopNT_not : CurveTag.topLine ∉ T := fun hm ↦ by
      have hlt := (hq'_rel .topLine htopNT_act).1 hm
      simp only [curveVal] at hlt; linarith [hq'W.1.2.2.2]
    have hconst_arc : ∀ z ∈ Set.Ioo lo hi, ∀ y₀ ∈ Ylines,
        ∀ (B : {B : OpenBall // B ∈ Bfin}) (u : Bool),
        B.1.center 0 - B.1.radius ≤ lo → hi ≤ B.1.center 0 + B.1.radius →
        curveVal (Bfin := Bfin) (Hfin := Hfin) c d (.arc B u) z = y₀ → False := by
      intro z hzIoo y₀ hy₀ B u hloB hhiB hEq
      have h1 : |z - B.1.center 0| < B.1.radius :=
        abs_lt.mpr ⟨by linarith only [hloB, hzIoo.1], by linarith only [hhiB, hzIoo.2]⟩
      have hdx : (z - B.1.center 0) ^ 2 < B.1.radius ^ 2 :=
        sq_lt_sq' (by linarith only [(abs_lt.mp h1).1, B.1.radius_pos]) (abs_lt.mp h1).2
      have hdy : (y₀ - B.1.center 1) ^ 2 = B.1.radius ^ 2 - (z - B.1.center 0) ^ 2 := by
        cases u <;> simp only [curveVal] at hEq
        · have : B.1.center 1 - y₀ = Real.sqrt (B.1.radius ^ 2 - (z - B.1.center 0) ^ 2) := by
            linarith only [hEq]
          rw [← neg_sub, neg_sq, this, Real.sq_sqrt (by linarith only [hdx])]
        · have : y₀ - B.1.center 1 = Real.sqrt (B.1.radius ^ 2 - (z - B.1.center 0) ^ 2) := by
            linarith only [hEq]
          rw [this, Real.sq_sqrt (by linarith only [hdx])]
      have hzx : (z - B.1.center 0) ^ 2 = B.1.radius ^ 2 - (y₀ - B.1.center 1) ^ 2 := by
        linarith only [hdy]
      rcases le_or_gt (B.1.center 0) z with hle | hgt
      · have hz_eq :
            z = B.1.center 0 + Real.sqrt (B.1.radius ^ 2 - (y₀ - B.1.center 1) ^ 2) := by
          have := Real.sqrt_sq (sub_nonneg.mpr hle); rw [hzx] at this; linarith only [this]
        refine hno z ?_ hzIoo
        rw [hz_eq]; simp only [Xcrit, Finset.mem_union, Finset.mem_image, Finset.mem_product]
        left; right; exact ⟨(B.1, y₀), ⟨B.2, hy₀⟩, rfl⟩
      · have hz_eq :
            z = B.1.center 0 - Real.sqrt (B.1.radius ^ 2 - (y₀ - B.1.center 1) ^ 2) := by
          have hsq' : (B.1.center 0 - z) ^ 2 = B.1.radius ^ 2 - (y₀ - B.1.center 1) ^ 2 := by
            linarith only [hzx]
          have := Real.sqrt_sq (sub_nonneg.mpr hgt.le); rw [hsq'] at this; linarith only [this]
        refine hno z ?_ hzIoo
        rw [hz_eq]; simp only [Xcrit, Finset.mem_union, Finset.mem_image, Finset.mem_product]
        right; exact ⟨(B.1, y₀), ⟨B.2, hy₀⟩, rfl⟩
    exact rect_diff_interval_connected hDisj halo hhib
      (fun B hB ↦ hno _ (by
        simp only [Xcrit, Finset.mem_union, Finset.mem_image]
        left; left; left; left; left; left; right; exact ⟨B, hB, rfl⟩))
      (fun B hB ↦ hno _ (by
        simp only [Xcrit, Finset.mem_union, Finset.mem_image]
        left; left; left; left; left; right; exact ⟨B, hB, rfl⟩))
      (fun s hs ↦ hno _ (by
        simp only [Xcrit, Finset.mem_union, Finset.mem_image]
        left; left; left; left; right; exact ⟨s, hs, rfl⟩))
      (fun s hs ↦ hno _ (by
        simp only [Xcrit, Finset.mem_union, Finset.mem_image]
        left; left; left; right; exact ⟨s, hs, rfl⟩))
      (fun s hs ↦ hno _ (by
        simp only [Xcrit, Finset.mem_union, Finset.mem_image]
        left; left; right; exact ⟨s, hs, rfl⟩))
      (fun z hz B u h1 h2 hEq ↦ hconst_arc z hz c (by simp [Ylines]) B u h1 h2 hEq)
      (fun z hz B u h1 h2 hEq ↦ hconst_arc z hz d (by simp [Ylines]) B u h1 h2 hEq)
      (fun z hz s hs B u h1 h2 hEq ↦
        hconst_arc z hz s.1 (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨s, hs, rfl⟩)))
          B u h1 h2 hEq)
      (actSet lo hi) T
      (fun t ↦
        (Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩))
      hT_sub hbotT htopNT_act htopNT_not hpIoo ⟨hlo_lt, hhi_gt⟩ hq'_rel hp_rel
  exact (Set.finite_range rep).subset hSurj

/-- Re-usable finiteness of the `ε`-grid on `Θ.treeInterior` minus finitely many horizontal
and vertical closed segments `(anchor, lo, hi)`. -/
theorem epsGrid_finite_diff_hv {ε : ℝ} (hε : 0 < ε) (Θ : OpenBallTree)
    (hΘ : Θ.balls.Finite) {H V : Set (ℝ × ℝ × ℝ)} (hH : H.Finite) (hV : V.Finite) :
    (epsGrid ε
      (Θ.treeInterior \ ((⋃ s ∈ H, horizSeg s) ∪ (⋃ s ∈ V, vertSeg s)))).Finite := by
  classical
  let U := Θ.treeInterior \ ((⋃ s ∈ H, horizSeg s) ∪ (⋃ s ∈ V, vertSeg s))
  let Bfin := hΘ.toFinset; let Hfin := hH.toFinset; let Vfin := hV.toFinset
  have hDisj : ∀ B₁ ∈ Bfin, ∀ B₂ ∈ Bfin, B₁ ≠ B₂ →
      Disjoint (Metric.sphere B₁.center B₁.radius) (Metric.sphere B₂.center B₂.radius) := by
    intro B₁ h1 B₂ h2 hne; rw [Set.disjoint_left]; intro p hp1 hp2
    rw [← OpenBall.frontier_toSet] at hp1 hp2
    exact hne (Θ.disjoint_frontier B₁ (hΘ.mem_toFinset.mp h1)
      B₂ (hΘ.mem_toFinset.mp h2) ⟨p, hp1, hp2⟩)
  let c := Θ.root.center; let r := Θ.root.radius
  let boxes : Finset (ℤ × ℤ) :=
    Finset.Icc (Int.floor ((c 0 - r) / ε) - 1) (Int.ceil ((c 0 + r) / ε) + 1) ×ˢ
      Finset.Icc (Int.floor ((c 1 - r) / ε) - 1) (Int.ceil ((c 1 + r) / ε) + 1)
  let Wbox (n m : ℤ) : Set Plane :=
    openRect ((n : ℝ) * ε) (((n : ℝ) + 1) * ε) ((m : ℝ) * ε) (((m : ℝ) + 1) * ε) \
      ((⋃ B ∈ Bfin, Metric.sphere B.center B.radius) ∪
        (⋃ s ∈ Hfin, horizSeg s) ∪ (⋃ s ∈ Vfin, vertSeg s))
  have hBoxesCov :
      ∀ {n m : ℤ} {p : Plane}, p ∈ U ∩ gridBox ε n m → (n, m) ∈ boxes := by
    intro n m p ⟨hpU, hpBox⟩
    have hpRoot : dist p c < r := hpU.1.1
    have h0 : -r < p 0 - c 0 ∧ p 0 - c 0 < r := by
      have hsq : (p 0 - c 0) ^ 2 ≤ dist p c ^ 2 := by
        rw [dist_sq_plane]; linarith [sq_nonneg (p 1 - c 1)]
      exact abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hsq (by nlinarith [dist_nonneg (x := p) (y := c)]))
        Θ.root.radius_pos.le
    have h1 : -r < p 1 - c 1 ∧ p 1 - c 1 < r := by
      have hsq : (p 1 - c 1) ^ 2 ≤ dist p c ^ 2 := by
        rw [dist_sq_plane]; linarith [sq_nonneg (p 0 - c 0)]
      exact abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hsq (by nlinarith [dist_nonneg (x := p) (y := c)]))
        Θ.root.radius_pos.le
    have hfl0 : Int.floor ((c 0 - r) / ε) - 1 ≤ n := by
      have hlt : (Int.floor ((c 0 - r) / ε) : ℝ) < ((n + 1 : ℤ) : ℝ) := by
        calc (Int.floor ((c 0 - r) / ε) : ℝ) ≤ (c 0 - r) / ε := Int.floor_le _
          _ < (n : ℝ) + 1 := (div_lt_iff₀ hε).mpr (by linarith [h0.1, hpBox.2.1])
          _ = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
      have : Int.floor ((c 0 - r) / ε) < n + 1 := Int.cast_lt.mp hlt
      omega
    have hcl0 : n ≤ Int.ceil ((c 0 + r) / ε) + 1 := by
      have hlt : ((n : ℝ) - 1) < (c 0 + r) / ε :=
        (lt_div_iff₀ hε).mpr (by linarith [h0.2, hpBox.1, hε])
      have : n ≤ Int.ceil ((c 0 + r) / ε) := Int.le_ceil_iff.mpr hlt
      omega
    have hfl1 : Int.floor ((c 1 - r) / ε) - 1 ≤ m := by
      have hlt : (Int.floor ((c 1 - r) / ε) : ℝ) < ((m + 1 : ℤ) : ℝ) := by
        calc (Int.floor ((c 1 - r) / ε) : ℝ) ≤ (c 1 - r) / ε := Int.floor_le _
          _ < (m : ℝ) + 1 := (div_lt_iff₀ hε).mpr (by linarith [h1.1, hpBox.2.2.2])
          _ = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
      have : Int.floor ((c 1 - r) / ε) < m + 1 := Int.cast_lt.mp hlt
      omega
    have hcl1 : m ≤ Int.ceil ((c 1 + r) / ε) + 1 := by
      have hlt : ((m : ℝ) - 1) < (c 1 + r) / ε :=
        (lt_div_iff₀ hε).mpr (by linarith [h1.2, hpBox.2.2.1, hε])
      have : m ≤ Int.ceil ((c 1 + r) / ε) := Int.le_ceil_iff.mpr hlt
      omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hfl0, hcl0⟩, Finset.mem_Icc.mpr ⟨hfl1, hcl1⟩⟩
  have hSub : epsGrid ε U ⊆
      ⋃ nm ∈ boxes, connectedComponentIn (Wbox nm.1 nm.2) '' Wbox nm.1 nm.2 := by
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨n, m, hpBox, hEq⟩ := mem_epsGrid_eq_component_box hε hp
    refine Set.mem_biUnion (hBoxesCov hpBox) ⟨p, ?_, ?_⟩
    · refine ⟨hpBox.2, ?_⟩; simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists]
      refine ⟨⟨fun B hB hr ↦ hpBox.1.1.2 (Set.mem_biUnion (hΘ.mem_toFinset.mp hB)
        (B.frontier_toSet ▸ hr)), fun s hs hr ↦ hpBox.1.2 (Or.inl (Set.mem_biUnion
        (hH.mem_toFinset.mp hs) hr))⟩, fun s hs hr ↦ hpBox.1.2 (Or.inr (Set.mem_biUnion
        (hV.mem_toFinset.mp hs) hr))⟩
    · dsimp only; rw [hEq]
      have hSplit :
          Wbox n m = (Wbox n m ∩ Θ.root.toSet) ∪ (Wbox n m \ closure Θ.root.toSet) := by
        ext q; constructor
        · intro hq; by_cases hqr : q ∈ Θ.root.toSet
          · exact Or.inl ⟨hq, hqr⟩
          · refine Or.inr ⟨hq, fun hcl ↦ hq.2 (Or.inl (Or.inl (Set.mem_biUnion
              (hΘ.mem_toFinset.mpr Θ.root_mem) (Θ.root.frontier_toSet ▸
                ⟨hcl, fun hi ↦ hqr (Θ.root.isOpen_toSet.interior_eq ▸ hi)⟩))))⟩
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      have hDisjW : Disjoint (Wbox n m ∩ Θ.root.toSet) (Wbox n m \ closure Θ.root.toSet) := by
        rw [Set.disjoint_left]; intro q ⟨_, hq1⟩ ⟨_, hq2⟩; exact hq2 (subset_closure hq1)
      have hUW : U ∩ gridBox ε n m = Wbox n m ∩ Θ.root.toSet := by
        ext q
        simp only [U, OpenBallTree.treeInterior_def, Wbox, gridBox, Set.mem_inter_iff,
          Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, OpenBall.frontier_toSet,
          Bfin, Hfin, Vfin, Set.Finite.mem_toFinset]
        constructor
        · rintro ⟨⟨⟨hqr, hnotB⟩, hnotHV⟩, hrect⟩
          refine ⟨⟨hrect, ?_⟩, hqr⟩
          rintro ((⟨B, hB, hqB⟩ | ⟨s, hs, hqs⟩) | ⟨s, hs, hqs⟩)
          · exact hnotB ⟨B, hB, hqB⟩
          · exact hnotHV (Or.inl ⟨s, hs, hqs⟩)
          · exact hnotHV (Or.inr ⟨s, hs, hqs⟩)
        · rintro ⟨⟨hrect, hnotAll⟩, hqr⟩
          refine ⟨⟨⟨hqr, fun ⟨B, hB, hqB⟩ ↦
            hnotAll (Or.inl (Or.inl ⟨B, hB, hqB⟩))⟩, ?_⟩, hrect⟩
          rintro (⟨s, hs, hqs⟩ | ⟨s, hs, hqs⟩)
          · exact hnotAll (Or.inl (Or.inr ⟨s, hs, hqs⟩))
          · exact hnotAll (Or.inr ⟨s, hs, hqs⟩)
      have hAop : IsOpen (Subtype.val ⁻¹' (Wbox n m ∩ Θ.root.toSet) : Set (Wbox n m)) := by
        have hEq1 : (Subtype.val ⁻¹' (Wbox n m ∩ Θ.root.toSet) : Set (Wbox n m)) =
            Subtype.val ⁻¹' Θ.root.toSet := by
          ext ⟨q, hq⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hq, h⟩⟩
        rw [hEq1]; exact Θ.root.isOpen_toSet.preimage continuous_subtype_val
      have hBop :
          IsOpen (Subtype.val ⁻¹' (Wbox n m \ closure Θ.root.toSet) : Set (Wbox n m)) := by
        have hEq2 : (Subtype.val ⁻¹' (Wbox n m \ closure Θ.root.toSet) : Set (Wbox n m)) =
            Subtype.val ⁻¹' (closure Θ.root.toSet)ᶜ := by
          ext ⟨q, hq⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hq, h⟩⟩
        rw [hEq2]; exact isClosed_closure.isOpen_compl.preimage continuous_subtype_val
      rw [hUW]
      exact connectedComponentIn_eq_of_clopen_part hSplit hDisjW hAop hBop
        (by rw [← hUW]; exact hpBox)
  refine (boxes.finite_toSet.biUnion fun nm _ ↦
    rect_diff_components_finite Bfin hDisj Hfin Vfin).subset hSub

/-- **Finiteness of the `ε`-grid** (`DTLR2.tex` Section 3): for `ε > 0` and finite `Θ`,
`epsGrid ε Θ.treeInterior` is finite. -/
theorem epsGrid_finite {ε : ℝ} (hε : 0 < ε) (Θ : OpenBallTree) (hΘ : Θ.balls.Finite) :
    (epsGrid ε Θ.treeInterior).Finite := by
  have h := epsGrid_finite_diff_hv hε Θ hΘ (H := ∅) (V := ∅)
    Set.finite_empty Set.finite_empty
  simpa using h

lemma mem_epsGrid_subset_left {ε : ℝ} {U C : Set Plane} (hC : C ∈ epsGrid ε U) : C ⊆ U := by
  obtain ⟨p, _, rfl⟩ := hC
  exact (connectedComponentIn_subset (epsGridOpen ε U) p).trans Set.inter_subset_left

end EpsGrid

end Papers.arxiv_2611_12499
