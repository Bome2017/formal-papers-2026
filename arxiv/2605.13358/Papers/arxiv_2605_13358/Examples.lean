module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Sahin, Mustafa Aslantas, Ishak ALtun,
   "Petrov type extension for multivalued contraction mappings", arXiv:2605.13358,
   https://arxiv.org/abs/2605.13358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Nadler
public import Papers.arxiv_2605_13358.MainTheorem

/-!
# Concrete Separating Examples and Sharpness Witnesses

Formalization of Examples 1--3 of Section 2 and the $\lambda \ge 3/4$ sharpness construction of
Section 3 of Sahin, Aslantas, and Altun, *Petrov type extension for multivalued contraction
mappings* (`arXiv:2605.13358`).

## Main declarations

- `Papers.arxiv_2605_13358.Ex1Point`, `Papers.arxiv_2605_13358.ex1Map`:
  $6$-point metric space $\{0, 1, 2, 3, 4, 5\}$ with parity metric $\rho(x, y) \in \{0, 1, 2\}$ and
  cyclic multivalued map $T$ satisfying
  `IsMultivaluedTrianglePerimeterContractionWith lambda ex1Map` for every $\lambda \in [3/4, 1)$,
  failing `IsMultivaluedContraction`, and admitting no fixed point (demonstrating the Section 3
  sharpness remark for $\lambda \ge 3/4$).
- `Papers.arxiv_2605_13358.Ex2Point`, `Papers.arxiv_2605_13358.ex2Map`:
  $7$-point parity metric space $\{0, \dots, 6\}$ with $4$-element shifts $T$ satisfying
  `HasFormingTriangleProp` while admitting periodic points of prime period $2$.
- `Papers.arxiv_2605_13358.ex3Space`, `Papers.arxiv_2605_13358.ex3Map`:
  complete subspace $\{0, 1, 4, 5, 6\} \subseteq \mathbb{R}$ (with $|X| \ge 3$) on which
  $T(0) = \{0\}$, $T(1) = \{1\}$, $T(x) = \{0, 1\}$ ($x \in \{4, 5, 6\}$) fails
  `IsMultivaluedContraction`, satisfies
  `IsMultivaluedTrianglePerimeterContractionWith (3 / 8) ex3Map`, has no periodic points of prime
  period $2$ (hence `HasFormingTriangleProp`), and realizes all hypotheses of the main fixed-point
  theorem cleanly in a concrete non-degenerate setting.
-/

@[expose] public section

namespace Papers.arxiv_2605_13358

open Function Metric Set

section HelperParityMetric

private lemma parityMetric_triangle (n : ℕ) (x y z : Fin n) :
    (if x = z then (0 : ℝ) else if x.val % 2 = z.val % 2 then 2 else 1) ≤
      (if x = y then (0 : ℝ) else if x.val % 2 = y.val % 2 then 2 else 1) +
        (if y = z then (0 : ℝ) else if y.val % 2 = z.val % 2 then 2 else 1) := by
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  · by_cases hxy : x = y
    · subst hxy
      simp [hxz]
    · by_cases hyz : y = z
      · subst hyz
        simp [hxz]
      · simp only [hxz, hxy, hyz, ↓reduceIte]
        have hx2 : x.val % 2 = 0 ∨ x.val % 2 = 1 := Nat.mod_two_eq_zero_or_one x.val
        have hy2 : y.val % 2 = 0 ∨ y.val % 2 = 1 := Nat.mod_two_eq_zero_or_one y.val
        have hz2 : z.val % 2 = 0 ∨ z.val % 2 = 1 := Nat.mod_two_eq_zero_or_one z.val
        rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> rcases hz2 with hz2 | hz2 <;>
          simp [hx2, hy2, hz2] <;> norm_num

private lemma parity_eq_comm {a b : ℕ} : (a % 2 = b % 2) = (b % 2 = a % 2) :=
  propext eq_comm

end HelperParityMetric

section Example1

/-- Underlying $6$-element carrier $\{0, 1, 2, 3, 4, 5\}$ equipped with the parity metric
$\rho(x, y) = 0$ ($x = y$), $2$ (same parity, $x \ne y$), $1$ (opposite parity). -/
@[ext]
structure Ex1Point where
  /-- Underlying element in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq, Fintype

namespace Ex1Point

/-- Discrete parity metric on `Ex1Point`, taking values in $\{0, 1, 2\}$. -/
instance : MetricSpace Ex1Point where
  dist x y := if x = y then 0 else if x.val.val % 2 = y.val.val % 2 then 2 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp only [h, ne_comm.mp h, ↓reduceIte, parity_eq_comm]
  dist_triangle x y z := by
    have h := parityMetric_triangle 6 x.val y.val z.val
    simpa only [Ex1Point.ext_iff] using h
  eq_of_dist_eq_zero {x y} h := by
    by_contra hxy
    simp only [hxy, ↓reduceIte] at h
    split_ifs at h <;> norm_num at h

/-- Explicit distance formula on `Ex1Point`. -/
@[simp, grind =]
lemma dist_eq (x y : Ex1Point) :
    dist x y = if x = y then 0 else if x.val.val % 2 = y.val.val % 2 then 2 else 1 :=
  rfl

/-- `Ex1Point` is nonempty (`⟨0⟩`). -/
instance : Nonempty Ex1Point := ⟨⟨0⟩⟩

/-- `Ex1Point` is complete (finite discrete metric space). -/
instance : CompleteSpace Ex1Point := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  have hlt := hN n hn N le_rfl
  rw [Ex1Point.dist_eq] at hlt
  split_ifs at hlt with heq <;> [exact heq; norm_num at hlt; norm_num at hlt]

/-- `Ex1Point` has cardinality $6 \ge 3$. -/
theorem three_le_encard : 3 ≤ ENat.card Ex1Point := by
  rw [ENat.card_eq_coe_fintype_card]
  have hcard : Fintype.card (Fin 6) = Fintype.card Ex1Point :=
    Fintype.card_of_bijective (f := Ex1Point.mk)
      ⟨fun _ _ h ↦ by cases h; rfl, fun ⟨v⟩ ↦ ⟨v, rfl⟩⟩
  rw [← hcard, Fintype.card_fin]
  norm_num

end Ex1Point

/-- Multivalued mapping `ex1Map` on `Ex1Point`: $\{0, 1\} \mapsto \{2, 3\}$,
$\{2, 3\} \mapsto \{4, 5\}$, $\{4, 5\} \mapsto \{0, 1\}$. -/
def ex1Map (x : Ex1Point) : Set Ex1Point :=
  if x.val.val < 2 then {⟨2⟩, ⟨3⟩}
  else if x.val.val < 4 then {⟨4⟩, ⟨5⟩}
  else {⟨0⟩, ⟨1⟩}

/-- Definitional unfolding of `ex1Map`. -/
lemma ex1Map_def (x : Ex1Point) :
    ex1Map x =
      if x.val.val < 2 then {⟨2⟩, ⟨3⟩}
      else if x.val.val < 4 then {⟨4⟩, ⟨5⟩}
      else {⟨0⟩, ⟨1⟩} :=
  rfl

private lemma ex1Map_pair_cases (x : Ex1Point) :
    ex1Map x = ({⟨2⟩, ⟨3⟩} : Set Ex1Point) ∨
      ex1Map x = ({⟨4⟩, ⟨5⟩} : Set Ex1Point) ∨
      ex1Map x = ({⟨0⟩, ⟨1⟩} : Set Ex1Point) := by
  rw [ex1Map_def]
  split_ifs <;> simp

/-- `ex1Map` is closed-bounded valued on `Ex1Point`. -/
theorem isClosedBoundedValued_ex1Map : IsClosedBoundedValued ex1Map := by
  intro x
  have hcb : ∀ a b : Ex1Point, IsClosedBounded ({a, b} : Set Ex1Point) := fun a b ↦
    ⟨⟨a, Or.inl rfl⟩, (Set.finite_singleton b |>.insert a).isClosed,
      (Set.finite_singleton b |>.insert a).isBounded⟩
  rcases ex1Map_pair_cases x with h | h | h <;> rw [h] <;> exact hcb _ _

private lemma hausdorffDist_ex1_pairs (a b c d : Ex1Point)
    (h1 : a.val.val % 2 ≠ b.val.val % 2) (h2 : c.val.val % 2 ≠ d.val.val % 2) :
    hausdorffDist ({a, b} : Set Ex1Point) ({c, d} : Set Ex1Point) ≤ 1 := by
  have hstep : ∀ {p q r : Ex1Point}, q.val.val % 2 ≠ r.val.val % 2 →
      ∃ w ∈ ({q, r} : Set Ex1Point), dist p w ≤ 1 := by
    intro p q r hqr
    by_cases hmod : p.val.val % 2 = q.val.val % 2
    · refine ⟨r, Or.inr rfl, ?_⟩
      by_cases hpr : p = r
      · subst hpr; simp
      · have hm : p.val.val % 2 ≠ r.val.val % 2 := fun heq ↦ hqr (hmod.symm.trans heq)
        simp only [Ex1Point.dist_eq, hpr, hm, ↓reduceIte, le_refl]
    · refine ⟨q, Or.inl rfl, ?_⟩
      by_cases hpq : p = q
      · subst hpq; simp
      · simp only [Ex1Point.dist_eq, hpq, hmod, ↓reduceIte, le_refl]
  exact hausdorffDist_le_of_mem_dist zero_le_one
    (fun _ _ ↦ hstep h2) (fun _ _ ↦ hstep h1)

private lemma ex1Map_hausdorffDist_le_one (x y : Ex1Point) :
    hausdorffDist (ex1Map x) (ex1Map y) ≤ 1 := by
  rcases ex1Map_pair_cases x with hx | hx | hx <;> rcases ex1Map_pair_cases y with hy | hy | hy <;>
    rw [hx, hy]
  all_goals first
    | (rw [hausdorffDist_self_zero]; norm_num)
    | exact hausdorffDist_ex1_pairs _ _ _ _ (by decide) (by decide)

private lemma ex1_trianglePerimeter_ge_four {x y z : Ex1Point}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    4 ≤ trianglePerimeter x y z := by
  rw [trianglePerimeter_def, Ex1Point.dist_eq, Ex1Point.dist_eq, Ex1Point.dist_eq]
  simp only [hxy, hyz, hxz, ↓reduceIte]
  have hx2 : x.val.val % 2 = 0 ∨ x.val.val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hy2 : y.val.val % 2 = 0 ∨ y.val.val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hz2 : z.val.val % 2 = 0 ∨ z.val.val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> rcases hz2 with hz2 | hz2 <;>
    simp [hx2, hy2, hz2] <;> norm_num

/-- On `Ex1Point`, `hausdorffDist (ex1Map ⟨0⟩) (ex1Map ⟨3⟩) = 1` and
`dist (⟨0⟩ : Ex1Point) ⟨3⟩ = 1`. -/
theorem hausdorffDist_ex1Map_zero_three :
    hausdorffDist (ex1Map ⟨0⟩) (ex1Map ⟨3⟩) = 1 ∧ dist (⟨0⟩ : Ex1Point) ⟨3⟩ = 1 := by
  have hdist03 : dist (⟨0⟩ : Ex1Point) ⟨3⟩ = 1 := by
    rw [Ex1Point.dist_eq]
    norm_num [Ex1Point.ext_iff]
  refine ⟨le_antisymm (ex1Map_hausdorffDist_le_one ⟨0⟩ ⟨3⟩) ?_, hdist03⟩
  have hcb := isClosedBoundedValued_ex1Map
  have hdube := (hcb ⟨0⟩).infDist_le_hausdorffDist_of_mem (hcb ⟨3⟩)
    (show (⟨2⟩ : Ex1Point) ∈ ex1Map ⟨0⟩ by simp [ex1Map_def])
  have hle : 1 ≤ infDist (⟨2⟩ : Ex1Point) (ex1Map ⟨3⟩) := by
    refine (le_infDist ((hcb ⟨3⟩).nonempty)).mpr fun y hy ↦ ?_
    have hy' : y = ⟨4⟩ ∨ y = ⟨5⟩ := by simpa [ex1Map_def] using hy
    rcases hy' with rfl | rfl <;> rw [Ex1Point.dist_eq] <;> norm_num [Ex1Point.ext_iff]
  exact hle.trans hdube

/-- `ex1Map` is not a multivalued contraction for any parameter $\lambda \in [0, 1)$. -/
theorem not_isMultivaluedContraction_ex1Map : ¬ IsMultivaluedContraction ex1Map := by
  rintro ⟨lambda, hT⟩
  have hbd := hT.hausdorffDist_le_mul ⟨0⟩ ⟨3⟩
  obtain ⟨hH, hD⟩ := hausdorffDist_ex1Map_zero_three
  rw [hH, hD, mul_one] at hbd
  linarith [hT.lt_one]

/-- For every $\lambda \in [3/4, 1)$, `ex1Map` is a multivalued $\lambda$-contracting perimeters
of triangles mapping. -/
theorem isMultivaluedTrianglePerimeterContractionWith_ex1Map {lambda : ℝ}
    (hlo : 3 / 4 ≤ lambda) (hhi : lambda < 1) :
    IsMultivaluedTrianglePerimeterContractionWith lambda ex1Map := by
  refine ⟨isClosedBoundedValued_ex1Map, by linarith, hhi, fun x y z hxy hyz hxz ↦ ?_⟩
  have h1 := ex1Map_hausdorffDist_le_one x y
  have h2 := ex1Map_hausdorffDist_le_one y z
  have h3 := ex1Map_hausdorffDist_le_one x z
  have h4 := ex1_trianglePerimeter_ge_four hxy hyz hxz
  nlinarith

/-- Sharpness of $\lambda < 1/2$: for every $\lambda \in [3/4, 1)$, `ex1Map` is a multivalued
$\lambda$-contracting perimeters of triangles mapping on a complete metric space with $|X| \ge 3$,
yet admits no fixed points. -/
theorem not_isMultivaluedFixedPt_ex1Map (x : Ex1Point) : ¬ IsMultivaluedFixedPt ex1Map x := by
  rw [isMultivaluedFixedPt_iff, ex1Map_def]
  rcases x with ⟨v⟩
  fin_cases v <;> simp [Ex1Point.ext_iff]

end Example1

section Example2

/-- Underlying $7$-element carrier $\{0, 1, 2, 3, 4, 5, 6\}$ equipped with the parity metric
$\rho(x, y) \in \{0, 1, 2\}$. -/
@[ext]
structure Ex2Point where
  /-- Underlying element in `Fin 7`. -/
  val : Fin 7
  deriving DecidableEq, Fintype

namespace Ex2Point

/-- Parity metric on `Ex2Point`, taking values in $\{0, 1, 2\}$. -/
instance : MetricSpace Ex2Point where
  dist x y := if x = y then 0 else if x.val.val % 2 = y.val.val % 2 then 2 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp only [h, ne_comm.mp h, ↓reduceIte, parity_eq_comm]
  dist_triangle x y z := by
    have h := parityMetric_triangle 7 x.val y.val z.val
    simpa only [Ex2Point.ext_iff] using h
  eq_of_dist_eq_zero {x y} h := by
    by_contra hxy
    simp only [hxy, ↓reduceIte] at h
    split_ifs at h <;> norm_num at h

/-- Explicit distance formula on `Ex2Point`. -/
@[simp, grind =]
lemma dist_eq (x y : Ex2Point) :
    dist x y = if x = y then 0 else if x.val.val % 2 = y.val.val % 2 then 2 else 1 :=
  rfl

/-- `Ex2Point` is nonempty (`⟨0⟩`). -/
instance : Nonempty Ex2Point := ⟨⟨0⟩⟩

end Ex2Point

/-- Cyclic $4$-element multivalued mapping `ex2Map` on `Ex2Point`, sending `x : Ex2Point` to
`{⟨x.val + 1⟩, ⟨x.val + 2⟩, ⟨x.val + 3⟩, ⟨x.val + 4⟩}` modulo $7$. -/
def ex2Map (x : Ex2Point) : Set Ex2Point :=
  {⟨x.val + 1⟩, ⟨x.val + 2⟩, ⟨x.val + 3⟩, ⟨x.val + 4⟩}

/-- Definitional unfolding of `ex2Map`. -/
lemma ex2Map_def (x : Ex2Point) :
    ex2Map x = {⟨x.val + 1⟩, ⟨x.val + 2⟩, ⟨x.val + 3⟩, ⟨x.val + 4⟩} := rfl

private lemma mem_ex2Map_iff (x z : Ex2Point) :
    z ∈ ex2Map x ↔
      z = ⟨x.val + 1⟩ ∨ z = ⟨x.val + 2⟩ ∨ z = ⟨x.val + 3⟩ ∨ z = ⟨x.val + 4⟩ := by
  rw [ex2Map_def]
  simp only [mem_insert_iff, mem_singleton_iff]

/-- `ex2Map` is closed-bounded valued on `Ex2Point`. -/
theorem isClosedBoundedValued_ex2Map : IsClosedBoundedValued ex2Map := by
  intro x
  have hfin : (ex2Map x).Finite := by
    rw [ex2Map_def]
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  exact ⟨⟨⟨x.val + 1⟩, by simp [ex2Map_def]⟩, hfin.isClosed, hfin.isBounded⟩

private lemma ex2_contains_both_parities (y : Ex2Point) :
    (∃ z ∈ ex2Map y, z.val.val % 2 = 0) ∧ (∃ z ∈ ex2Map y, z.val.val % 2 = 1) := by
  have hy0 : (⟨y.val + 1⟩ ∈ ex2Map y ∧ (y.val + 1).val % 2 = 0) ∨
      (⟨y.val + 2⟩ ∈ ex2Map y ∧ (y.val + 2).val % 2 = 0) ∨
      (⟨y.val + 3⟩ ∈ ex2Map y ∧ (y.val + 3).val % 2 = 0) ∨
      (⟨y.val + 4⟩ ∈ ex2Map y ∧ (y.val + 4).val % 2 = 0) := by
    rcases y with ⟨v⟩
    fin_cases v <;> simp only [mem_ex2Map_iff, Ex2Point.ext_iff] <;> decide
  have hy1 : (⟨y.val + 1⟩ ∈ ex2Map y ∧ (y.val + 1).val % 2 = 1) ∨
      (⟨y.val + 2⟩ ∈ ex2Map y ∧ (y.val + 2).val % 2 = 1) ∨
      (⟨y.val + 3⟩ ∈ ex2Map y ∧ (y.val + 3).val % 2 = 1) ∨
      (⟨y.val + 4⟩ ∈ ex2Map y ∧ (y.val + 4).val % 2 = 1) := by
    rcases y with ⟨v⟩
    fin_cases v <;> simp only [mem_ex2Map_iff, Ex2Point.ext_iff] <;> decide
  refine ⟨?_, ?_⟩
  · rcases hy0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨_, h1, h2⟩
  · rcases hy1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨_, h1, h2⟩

/-- On `Ex2Point`, `hausdorffDist (ex2Map x) (ex2Map y) = 1` whenever `x ≠ y`. -/
theorem hausdorffDist_ex2Map_of_ne {x y : Ex2Point} (hxy : x ≠ y) :
    hausdorffDist (ex2Map x) (ex2Map y) = 1 := by
  have hcb := isClosedBoundedValued_ex2Map
  have hstep : ∀ u w : Ex2Point, ∃ v ∈ ex2Map w, dist u v ≤ 1 := by
    intro u w
    rcases Nat.mod_two_eq_zero_or_one u.val.val with hu0 | hu1
    · obtain ⟨v, hv, hv1⟩ := (ex2_contains_both_parities w).2
      have huv : u ≠ v := fun h ↦ by subst h; omega
      have hm : u.val.val % 2 ≠ v.val.val % 2 := by omega
      exact ⟨v, hv, by simp only [Ex2Point.dist_eq, huv, hm, ↓reduceIte, le_refl]⟩
    · obtain ⟨v, hv, hv0⟩ := (ex2_contains_both_parities w).1
      have huv : u ≠ v := fun h ↦ by subst h; omega
      have hm : u.val.val % 2 ≠ v.val.val % 2 := by omega
      exact ⟨v, hv, by simp only [Ex2Point.dist_eq, huv, hm, ↓reduceIte, le_refl]⟩
  refine le_antisymm ?_ ?_
  · exact hausdorffDist_le_of_mem_dist zero_le_one
      (fun u _ ↦ hstep u y) (fun v _ ↦ hstep v x)
  · by_contra hlt
    push Not at hlt
    have hnonempty : ∃ z ∈ ex2Map x, z ∉ ex2Map y := by
      have hex : ∃ i : Fin 4,
          (⟨x.val + (⟨i.val + 1, by omega⟩ : Fin 7)⟩ : Ex2Point) ∈ ex2Map x ∧
          (⟨x.val + (⟨i.val + 1, by omega⟩ : Fin 7)⟩ : Ex2Point) ∉ ex2Map y := by
        rcases x with ⟨vx⟩
        rcases y with ⟨vy⟩
        have hv : vx ≠ vy := fun h ↦ hxy (by subst h; rfl)
        fin_cases vx <;> fin_cases vy <;>
          simp only [mem_ex2Map_iff, Ex2Point.ext_iff] <;>
          first | exact absurd rfl hv | decide
      obtain ⟨i, hi1, hi2⟩ := hex
      exact ⟨_, hi1, hi2⟩
    obtain ⟨z, hzx, hzy⟩ := hnonempty
    obtain ⟨w, hwy, hdw⟩ := (hcb x).exists_dist_lt_of_hausdorffDist_lt (hcb y) hzx hlt
    have hzw : z ≠ w := fun h ↦ hzy (h ▸ hwy)
    simp only [Ex2Point.dist_eq, hzw, ↓reduceIte] at hdw
    split_ifs at hdw <;> norm_num at hdw

private lemma ex2_triangle_witness (x y : Ex2Point) (hxy : x ≠ y) :
    ∃ z ∈ ex2Map y, z ≠ x ∧ dist y z = 1 := by
  have hex : ∃ i : Fin 4,
      (⟨y.val + (⟨i.val + 1, by omega⟩ : Fin 7)⟩ : Ex2Point) ∈ ex2Map y ∧
      (⟨y.val + (⟨i.val + 1, by omega⟩ : Fin 7)⟩ : Ex2Point) ≠ x ∧
      y.val.val % 2 ≠ (y.val + (⟨i.val + 1, by omega⟩ : Fin 7)).val % 2 := by
    rcases x with ⟨vx⟩
    rcases y with ⟨vy⟩
    have hv : vx ≠ vy := fun h ↦ hxy (by subst h; rfl)
    fin_cases vx <;> fin_cases vy <;>
      simp only [mem_ex2Map_iff, Ex2Point.ext_iff] <;>
      first | exact absurd rfl hv | decide
  obtain ⟨i, hzy, hzx, hmod⟩ := hex
  let z : Ex2Point := ⟨y.val + (⟨i.val + 1, by omega⟩ : Fin 7)⟩
  have hmod' : y.val.val % 2 ≠ z.val.val % 2 := hmod
  have hyz : y ≠ z := fun h ↦ hmod' (by rw [h])
  refine ⟨z, hzy, hzx, ?_⟩
  simp only [Ex2Point.dist_eq, hyz, hmod', ↓reduceIte]

/-- `ex2Map` has the property of forming a triangle (`HasFormingTriangleProp`). -/
theorem hasFormingTriangleProp_ex2Map : HasFormingTriangleProp ex2Map := by
  refine ⟨isClosedBoundedValued_ex2Map, fun x y _ hxy α hα ↦ ?_⟩
  have hHxy : hausdorffDist (ex2Map x) (ex2Map y) = 1 := hausdorffDist_ex2Map_of_ne hxy
  obtain ⟨z, hzy, hzx, hdyz⟩ := ex2_triangle_witness x y hxy
  have hHxz : 0 < hausdorffDist (ex2Map x) (ex2Map z) := by
    rw [hausdorffDist_ex2Map_of_ne (Ne.symm hzx)]
    exact zero_lt_one
  refine ⟨z, hzy, hHxz, ?_⟩
  linarith

/-- `ex2Map` admits `⟨0⟩ : Ex2Point` as a periodic point of prime period $2$:
`⟨0⟩ ∉ ex2Map ⟨0⟩` (`ex2Map ⟨0⟩ = {⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩}`), while `⟨4⟩ ∈ ex2Map ⟨0⟩` and
`⟨0⟩ ∈ ex2Map ⟨4⟩` (`ex2Map ⟨4⟩ = {⟨5⟩, ⟨6⟩, ⟨0⟩, ⟨1⟩}`). -/
theorem hasMultivaluedPrimePeriod_ex2Map_zero : HasMultivaluedPrimePeriod ex2Map 2 ⟨0⟩ := by
  rw [hasMultivaluedPrimePeriod_two_iff]
  constructor
  · exact mem_multivaluedIterate_two.mpr
      ⟨⟨4⟩, by simp [ex2Map_def], by simp [ex2Map_def]⟩
  · simp [ex2Map_def, Ex2Point.ext_iff]

end Example2

section Example3

/-- The $5$-point subset $\{0, 1, 4, 5, 6\} \subseteq \mathbb{R}$ equipped with the usual
Euclidean subspace metric. -/
def ex3Space : Set ℝ := {0, 1, 4, 5, 6}

/-- Definitional unfolding of `ex3Space`. -/
lemma ex3Space_def : ex3Space = ({0, 1, 4, 5, 6} : Set ℝ) := rfl

/-- Membership characterization for `ex3Space`. -/
@[simp, grind =]
lemma mem_ex3Space_iff {x : ℝ} :
    x ∈ ex3Space ↔ x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  simp [ex3Space_def]

/-- `ex3Space` is closed in $\mathbb{R}$, hence complete as a metric subspace. -/
theorem isClosed_ex3Space : IsClosed ex3Space := by
  rw [ex3Space_def]
  exact (((Set.finite_singleton (6 : ℝ)).insert 5).insert 4).insert 1 |>.insert 0 |>.isClosed

/-- Completeness of `ex3Space` as a subtype of $\mathbb{R}$. -/
instance instCompleteSpaceEx3Space : CompleteSpace ex3Space :=
  isClosed_ex3Space.completeSpace_coe

/-- `ex3Space` has cardinality $5 \ge 3$. -/
theorem three_le_encard_ex3Space : 3 ≤ ENat.card ex3Space := by
  have hinj : Injective (fun k : Fin 5 ↦ match k with
      | 0 => (⟨0, by simp⟩ : ex3Space)
      | 1 => ⟨1, by simp⟩
      | 2 => ⟨4, by simp⟩
      | 3 => ⟨5, by simp⟩
      | 4 => ⟨6, by simp⟩) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Subtype.ext_iff]
  have hle : (5 : ℕ∞) ≤ ENat.card ex3Space := by
    have hfin : (5 : ℕ∞) = ENat.card (Fin 5) := by simp
    rw [hfin]
    exact ENat.card_le_card_of_injective hinj
  exact (by decide : (3 : ℕ∞) ≤ 5).trans hle

/-- Canonical element $0$ of `ex3Space`. -/
def ex3Pt0 : ex3Space := ⟨0, by simp⟩

/-- Canonical element $1$ of `ex3Space`. -/
def ex3Pt1 : ex3Space := ⟨1, by simp⟩

/-- Definitional unfolding of `ex3Pt0`. -/
lemma ex3Pt0_def : ex3Pt0 = (⟨0, by simp⟩ : ex3Space) := rfl

/-- Definitional unfolding of `ex3Pt1`. -/
lemma ex3Pt1_def : ex3Pt1 = (⟨1, by simp⟩ : ex3Space) := rfl

/-- Multivalued mapping `ex3Map` on `ex3Space`, sending `ex3Pt0` to `{ex3Pt0}`, `ex3Pt1` to
`{ex3Pt1}`, and `x : ex3Space` with `x.1 ∈ ({4, 5, 6} : Set ℝ)` to `{ex3Pt0, ex3Pt1}`. -/
noncomputable def ex3Map (x : ex3Space) : Set ex3Space :=
  if x.1 = 0 then {ex3Pt0}
  else if x.1 = 1 then {ex3Pt1}
  else {ex3Pt0, ex3Pt1}

/-- Definitional unfolding of `ex3Map`. -/
lemma ex3Map_def (x : ex3Space) :
    ex3Map x =
      if x.1 = 0 then {ex3Pt0}
      else if x.1 = 1 then {ex3Pt1}
      else {ex3Pt0, ex3Pt1} :=
  rfl

/-- `ex3Map` is closed-bounded valued on `ex3Space`. -/
theorem isClosedBoundedValued_ex3Map : IsClosedBoundedValued ex3Map := by
  intro x
  rw [ex3Map_def]
  split_ifs
  · exact isClosedBounded_singleton ex3Pt0
  · exact isClosedBounded_singleton ex3Pt1
  · exact ⟨⟨ex3Pt0, Or.inl rfl⟩,
      ((Set.finite_singleton ex3Pt1).insert ex3Pt0).isClosed,
      ((Set.finite_singleton ex3Pt1).insert ex3Pt0).isBounded⟩

private lemma ex3Map_pt0 : ex3Map ex3Pt0 = {ex3Pt0} := by
  have h0 : ex3Pt0.1 = 0 := rfl
  simp only [ex3Map_def, h0, ↓reduceIte]

private lemma ex3Map_pt1 : ex3Map ex3Pt1 = {ex3Pt1} := by
  have h11 : ex3Pt1.1 = 1 := rfl
  simp only [ex3Map_def, h11, one_ne_zero, ↓reduceIte]

private lemma hausdorffDist_ex3_0_1 :
    hausdorffDist (ex3Map ex3Pt0) (ex3Map ex3Pt1) = 1 := by
  rw [ex3Map_pt0, ex3Map_pt1, hausdorffDist_singleton, Subtype.dist_eq, Real.dist_eq]
  norm_num [ex3Pt0, ex3Pt1]

private lemma dist_ex3_0_1 : dist ex3Pt0 ex3Pt1 = 1 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  norm_num [ex3Pt0, ex3Pt1]

private lemma mem_ex3Map_eq_zero_or_one {x u : ex3Space} (hu : u ∈ ex3Map x) :
    u = ex3Pt0 ∨ u = ex3Pt1 := by
  rw [ex3Map_def] at hu
  split_ifs at hu
  · exact Or.inl hu
  · exact Or.inr hu
  · exact hu

private lemma ex3Map_exists_dist_le_one (x y u : ex3Space) (hu : u ∈ ex3Map x) :
    ∃ v ∈ ex3Map y, dist u v ≤ 1 := by
  rcases mem_ex3Map_eq_zero_or_one hu with rfl | rfl
  · by_cases hy0 : y.1 = 0
    · exact ⟨ex3Pt0, by simp only [ex3Map_def, hy0, ↓reduceIte, mem_singleton_iff], by simp⟩
    · by_cases hy1 : y.1 = 1
      · refine ⟨ex3Pt1, by
          simp only [ex3Map_def, hy1, one_ne_zero, ↓reduceIte, mem_singleton_iff], ?_⟩
        rw [dist_ex3_0_1]
      · exact ⟨ex3Pt0, by
          simp only [ex3Map_def, hy0, hy1, ↓reduceIte, mem_insert_iff, true_or], by simp⟩
  · by_cases hy0 : y.1 = 0
    · refine ⟨ex3Pt0, by simp only [ex3Map_def, hy0, ↓reduceIte, mem_singleton_iff], ?_⟩
      rw [dist_comm, dist_ex3_0_1]
    · by_cases hy1 : y.1 = 1
      · exact ⟨ex3Pt1, by
          simp only [ex3Map_def, hy1, one_ne_zero, ↓reduceIte, mem_singleton_iff], by simp⟩
      · exact ⟨ex3Pt1, by
          simp only [ex3Map_def, hy0, hy1, ↓reduceIte, mem_insert_iff, mem_singleton_iff, or_true],
          by simp⟩

private lemma hausdorffDist_ex3_le_one (x y : ex3Space) :
    hausdorffDist (ex3Map x) (ex3Map y) ≤ 1 :=
  hausdorffDist_le_of_mem_dist zero_le_one
    (fun u hu ↦ ex3Map_exists_dist_le_one x y u hu)
    (fun v hv ↦ ex3Map_exists_dist_le_one y x v hv)

private lemma hausdorffDist_ex3_of_both_ge_four {x y : ex3Space}
    (hx0 : x.1 ≠ 0) (hx1 : x.1 ≠ 1) (hy0 : y.1 ≠ 0) (hy1 : y.1 ≠ 1) :
    hausdorffDist (ex3Map x) (ex3Map y) = 0 := by
  have hx : ex3Map x = {ex3Pt0, ex3Pt1} := by
    simp only [ex3Map_def, hx0, hx1, ↓reduceIte]
  have hy : ex3Map y = {ex3Pt0, ex3Pt1} := by
    simp only [ex3Map_def, hy0, hy1, ↓reduceIte]
  rw [hx, hy, hausdorffDist_self_zero]

private lemma ex3_trianglePerimeter_ge_eight_of_mem01 {x y z : ex3Space}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h01 : x.1 = 0 ∨ x.1 = 1 ∨ y.1 = 0 ∨ y.1 = 1) :
    8 ≤ trianglePerimeter x y z := by
  rw [trianglePerimeter_def, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases x with ⟨xv, hxv⟩
  rcases y with ⟨yv, hyv⟩
  rcases z with ⟨zv, hzv⟩
  have hxne : xv ≠ yv := fun h ↦ hxy (Subtype.ext h)
  have hyne : yv ≠ zv := fun h ↦ hyz (Subtype.ext h)
  have hzne : xv ≠ zv := fun h ↦ hxz (Subtype.ext h)
  dsimp only at h01 ⊢
  rcases mem_ex3Space_iff.mp hxv with rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_ex3Space_iff.mp hyv with rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_ex3Space_iff.mp hzv with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxne
    | exact absurd rfl hyne
    | exact absurd rfl hzne
    | (norm_num at h01; done)
    | norm_num

/-- `ex3Map` is not a multivalued contraction, because
`hausdorffDist (ex3Map ex3Pt0) (ex3Map ex3Pt1) = 1` and `dist ex3Pt0 ex3Pt1 = 1`. -/
theorem not_isMultivaluedContraction_ex3Map : ¬ IsMultivaluedContraction ex3Map := by
  rintro ⟨lambda, hT⟩
  have hbd := hT.hausdorffDist_le_mul ex3Pt0 ex3Pt1
  rw [hausdorffDist_ex3_0_1, dist_ex3_0_1, mul_one] at hbd
  linarith [hT.lt_one]

/-- `ex3Map` is a multivalued $(3/8)$-contracting perimeters of triangles mapping on `ex3Space`. -/
theorem isMultivaluedTrianglePerimeterContractionWith_ex3Map :
    IsMultivaluedTrianglePerimeterContractionWith (3 / 8) ex3Map := by
  refine ⟨isClosedBoundedValued_ex3Map, by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  by_cases h01 : x.1 = 0 ∨ x.1 = 1 ∨ y.1 = 0 ∨ y.1 = 1 ∨ z.1 = 0 ∨ z.1 = 1
  · have hsum3 : hausdorffDist (ex3Map x) (ex3Map y) + hausdorffDist (ex3Map y) (ex3Map z) +
        hausdorffDist (ex3Map x) (ex3Map z) ≤ 3 := by
      linarith [hausdorffDist_ex3_le_one x y, hausdorffDist_ex3_le_one y z,
        hausdorffDist_ex3_le_one x z]
    have h8 : 8 ≤ trianglePerimeter x y z := by
      rcases h01 with h | h | h | h | h | h
      · exact ex3_trianglePerimeter_ge_eight_of_mem01 hxy hyz hxz (Or.inl h)
      · exact ex3_trianglePerimeter_ge_eight_of_mem01 hxy hyz hxz (Or.inr (Or.inl h))
      · exact ex3_trianglePerimeter_ge_eight_of_mem01 hxy hyz hxz (Or.inr (Or.inr (Or.inl h)))
      · exact ex3_trianglePerimeter_ge_eight_of_mem01 hxy hyz hxz (Or.inr (Or.inr (Or.inr h)))
      · rw [trianglePerimeter_comm_outer]
        exact ex3_trianglePerimeter_ge_eight_of_mem01 hyz.symm hxy.symm hxz.symm (Or.inl h)
      · rw [trianglePerimeter_comm_outer]
        exact ex3_trianglePerimeter_ge_eight_of_mem01 hyz.symm hxy.symm hxz.symm (Or.inr (Or.inl h))
    linarith
  · push Not at h01
    rcases h01 with ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
    rw [hausdorffDist_ex3_of_both_ge_four hx0 hx1 hy0 hy1,
      hausdorffDist_ex3_of_both_ge_four hy0 hy1 hz0 hz1,
      hausdorffDist_ex3_of_both_ge_four hx0 hx1 hz0 hz1]
    simp only [add_zero]
    exact mul_nonneg (by norm_num) (trianglePerimeter_nonneg x y z)

/-- `ex3Map` admits no periodic points of prime period $2$. -/
theorem not_hasMultivaluedPrimePeriod_two_ex3Map (x : ex3Space) :
    ¬ HasMultivaluedPrimePeriod ex3Map 2 x := by
  rw [hasMultivaluedPrimePeriod_two_iff]
  rintro ⟨hx2, hx1⟩
  obtain ⟨y, hyx, hxy⟩ := mem_multivaluedIterate_two.mp hx2
  rw [ex3Map_def] at hyx
  split_ifs at hyx with hx0 hx1_eq
  · obtain rfl := hyx
    have : x = ex3Pt0 := Subtype.ext hx0
    exact hx1 (by rw [this, ex3Map_pt0]; rfl)
  · obtain rfl := hyx
    have : x = ex3Pt1 := Subtype.ext hx1_eq
    exact hx1 (by rw [this, ex3Map_pt1]; rfl)
  · rcases hyx with rfl | rfl
    · rw [ex3Map_pt0] at hxy
      obtain rfl := hxy
      exact hx0 rfl
    · rw [ex3Map_pt1] at hxy
      obtain rfl := hxy
      exact hx1_eq rfl

/-- `ex3Map` satisfies `HasFormingTriangleProp` on the complete metric space `ex3Space`,
supplying the forming-triangle hypothesis of `exists_isMultivaluedFixedPt_of_lt_half` where
Nadler's contraction theorem does not apply. -/
theorem hasFormingTriangleProp_ex3Map : HasFormingTriangleProp ex3Map := by
  refine ⟨isClosedBoundedValued_ex3Map, fun x y hy hxy α hα ↦ ?_⟩
  rw [ex3Map_def] at hy
  split_ifs at hy with hx0 hx1
  · obtain rfl := hy
    exact absurd (Subtype.ext hx0) hxy
  · obtain rfl := hy
    exact absurd (Subtype.ext hx1) hxy
  · rcases hy with rfl | rfl
    · refine ⟨ex3Pt0, by rw [ex3Map_pt0]; rfl, ?_, ?_⟩
      · have hmem : ex3Pt1 ∈ ex3Map x := by
          simp only [ex3Map_def, hx0, hx1, ↓reduceIte, mem_insert_iff, mem_singleton_iff, or_true]
        have hinf := (isClosedBoundedValued_ex3Map x).infDist_le_hausdorffDist_of_mem
          (isClosedBoundedValued_ex3Map ex3Pt0) hmem
        have hval : infDist ex3Pt1 (ex3Map ex3Pt0) = 1 := by
          rw [ex3Map_pt0, infDist_singleton, dist_comm, dist_ex3_0_1]
        linarith
      · simp only [dist_self]
        exact add_nonneg hausdorffDist_nonneg hα.le
    · refine ⟨ex3Pt1, by rw [ex3Map_pt1]; rfl, ?_, ?_⟩
      · have hmem : ex3Pt0 ∈ ex3Map x := by
          simp only [ex3Map_def, hx0, hx1, ↓reduceIte, mem_insert_iff, true_or]
        have hinf := (isClosedBoundedValued_ex3Map x).infDist_le_hausdorffDist_of_mem
          (isClosedBoundedValued_ex3Map ex3Pt1) hmem
        have hval : infDist ex3Pt0 (ex3Map ex3Pt1) = 1 := by
          rw [ex3Map_pt1, infDist_singleton, dist_ex3_0_1]
        linarith
      · simp only [dist_self]
        exact add_nonneg hausdorffDist_nonneg hα.le

/-- Joint non-vacuity check: applying `exists_isMultivaluedFixedPt_of_lt_half` directly to
`ex3Space` and `ex3Map` (where $3/8 < 1/2$ and `ex3Map` is not a multivalued contraction) yields a
fixed point, and indeed `0` and `1` are fixed points of `ex3Map`. -/
theorem ex3Map_joint_nonvacuity :
    (∃ x : ex3Space, IsMultivaluedFixedPt ex3Map x) ∧
      IsMultivaluedFixedPt ex3Map ⟨0, by simp⟩ ∧
      IsMultivaluedFixedPt ex3Map ⟨1, by simp⟩ :=
  ⟨exists_isMultivaluedFixedPt_of_lt_half three_le_encard_ex3Space
      isMultivaluedTrianglePerimeterContractionWith_ex3Map (by norm_num)
      hasFormingTriangleProp_ex3Map,
    by rw [isMultivaluedFixedPt_iff, ← ex3Pt0_def, ex3Map_pt0]; rfl,
    by rw [isMultivaluedFixedPt_iff, ← ex3Pt1_def, ex3Map_pt1]; rfl⟩

end Example3

end Papers.arxiv_2605_13358
