module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gabriel Gutierrez Alva, Jorge Luis
   Neira Riveros, "Distance-k Domination Number in Triangular Matchstick Graphs",
   arXiv:2605.30655, https://arxiv.org/abs/2605.30655. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.TriangularGrid
public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.Combinatorics.SimpleGraph.DistanceDomination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Foundations for Distance-k Domination in Triangular Matchstick Graphs

Core definitions and bridge lemmas linking the triangular matchstick graph $T_d$
(`Combinatorics.Grid.triangularGridGraph d`), the infinite triangular lattice $T_\infty$
(`SimpleGraph.triangularLatticeGraph`), distance-$k$ domination (`SimpleGraph.distDomNum`),
exact shortest-path graph distance in $T_d$, a 1-Lipschitz projection from $\mathbb{Z} \times
\mathbb{Z}$ onto $T_d$, hexagonal ball cardinality $D_k = 3k^2 + 3k + 1$, and the periodic
dominating pattern $P_{k+1,1}$.

## Main declarations

- `Papers.arxiv_2605_30655.domRadiusSize`: the centered hexagonal number $D_k = 3k^2 + 3k + 1$.
- `Papers.arxiv_2605_30655.toLat`, `Papers.arxiv_2605_30655.triangularVertexToLattice`,
  `Papers.arxiv_2605_30655.euclideanEmbed`: canonical embedding of $T_d$ into $T_\infty$ and
  the planar Euclidean realization of $T_\infty$.
- `Papers.arxiv_2605_30655.triangularGridGraph_dist_eq_triangularDist`,
  `Papers.arxiv_2605_30655.triangularGridGraph_edist_eq_triangularDist`: exact closed-form
  graph distance in $T_d$.
- `Papers.arxiv_2605_30655.projToTriangularVertex`,
  `Papers.arxiv_2605_30655.distDomNum_triangularGridGraph_le_card_of_cover`: 1-Lipschitz
  retraction from $\mathbb{Z} \times \mathbb{Z}$ onto $T_d$ and covering upper bound for
  `distDomNum`.
- `Papers.arxiv_2605_30655.card_triangularBall`: cardinality $|B^{\mathrm{tri}}_k(c)| = D_k$.
- `Papers.arxiv_2605_30655.literalPattern`, `Papers.arxiv_2605_30655.domPattern`,
  `Papers.arxiv_2605_30655.isDistDominatingSet_triangularLatticeGraph_domPattern`: the literal
  printed pattern formula (repaired in `domPattern`) and proof that `domPattern k` is a
  distance-$k$ dominating set of $T_\infty$ with minimum distance $2k + 1$.

## Source correspondence

- `sections/intro.tex`: $T_\infty$, $T_d$, $D_k$.
- `sections/1_correction/reason.tex`: $P_{k+1,1}$.
- `sections/4_radius/radius.tex`:
  shortest-path distance formula in $T_d$.

## Formalization Notes

In `sections/1_correction/reason.tex:12`, $P_{k+1,1}$ is printed as
$\{((2k+1)x + ky)\alpha_1 + (kx + (2k+1)y)\alpha_2 : x, y \in \mathbb{Z}\}$, recorded here as
`literalPattern k`. We define the repaired pattern `domPattern k` using $(k+1)y$ in the first
coordinate and prove it is distance-$k$ dominating in `SimpleGraph.triangularLatticeGraph`.
-/

public section

namespace Papers.arxiv_2605_30655

open Combinatorics.Grid

/-! ### 1. Centered Hexagonal Size $D_k = 3k^2 + 3k + 1$ -/

/-- The centered hexagonal number $D_k = 3k^2 + 3k + 1$, giving the cardinality of a closed
ball of radius $k$ in the triangular lattice and the period of $P_{k+1,1}$. -/
@[expose] def domRadiusSize (k : ℕ) : ℕ := 3 * k ^ 2 + 3 * k + 1

/-- Definitional unfolding of `domRadiusSize`. -/
lemma domRadiusSize_def (k : ℕ) : domRadiusSize k = 3 * k ^ 2 + 3 * k + 1 := rfl

@[simp]
lemma domRadiusSize_zero : domRadiusSize 0 = 1 := rfl

@[simp]
lemma domRadiusSize_one : domRadiusSize 1 = 7 := rfl

@[simp]
lemma domRadiusSize_two : domRadiusSize 2 = 19 := rfl

lemma domRadiusSize_pos (k : ℕ) : 0 < domRadiusSize k := by
  simp [domRadiusSize_def]

lemma two_dvd_domRadiusSize_add_five (k : ℕ) : 2 ∣ domRadiusSize k + 5 := by
  have hk : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  rcases hk with ⟨m, hm⟩
  refine ⟨3 * m + 3, ?_⟩
  rw [domRadiusSize_def]
  have hsq : k ^ 2 + k = k * (k + 1) := by ring
  omega

/-! ### 2. Lattice Embedding and Euclidean Realization -/

/-- Map a vertex `(x, z)` of $T_d$ (with $y = x + z \le d$) to $(a, b) = (x + z, z) \in
\mathbb{Z} \times \mathbb{Z}$ satisfying $0 \le b \le a \le d$. -/
@[expose] def toLat {d : ℕ} (v : TriangularVertex d) : ℤ × ℤ :=
  (((v.fst + v.snd : ℕ) : ℤ), ((v.snd : ℕ) : ℤ))

/-- Definitional unfolding of `toLat`. -/
lemma toLat_def {d : ℕ} (v : TriangularVertex d) :
    toLat v = (((v.fst + v.snd : ℕ) : ℤ), ((v.snd : ℕ) : ℤ)) := rfl

@[simp, grind =]
lemma toLat_mk {d : ℕ} (a b : ℕ) (h : a + b ≤ d) :
    toLat (⟨a, b, h⟩ : TriangularVertex d) = (((a + b : ℕ) : ℤ), ((b : ℕ) : ℤ)) := rfl

@[simp, grind =]
lemma toLat_fst {d : ℕ} (v : TriangularVertex d) :
    (toLat v).1 = ((v.fst + v.snd : ℕ) : ℤ) := rfl

@[simp, grind =]
lemma toLat_snd {d : ℕ} (v : TriangularVertex d) : (toLat v).2 = ((v.snd : ℕ) : ℤ) := rfl

lemma toLat_injective (d : ℕ) : Function.Injective (@toLat d) := by
  rintro ⟨u1, u2, hu⟩ ⟨v1, v2, hv⟩ h
  simp only [toLat_mk, Prod.mk.injEq] at h
  ext <;> dsimp only <;> omega

lemma mem_range_toLat_iff {d : ℕ} {p : ℤ × ℤ} :
    p ∈ Set.range (@toLat d) ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ (d : ℤ) := by
  constructor
  · rintro ⟨v, rfl⟩
    have hv := v.sum_le
    simp only [toLat_fst, toLat_snd]
    omega
  · rintro ⟨hb, hba, had⟩
    refine ⟨⟨(p.1 - p.2).toNat, p.2.toNat, by omega⟩, ?_⟩
    simp only [toLat_mk]
    ext <;> dsimp only <;> omega

@[simp]
lemma triangularDist_toLat {d : ℕ} (u v : TriangularVertex d) :
    triangularDist (toLat u) (toLat v) =
      max (max ((u.fst + u.snd : ℤ) - (v.fst + v.snd : ℤ)).natAbs
          ((u.snd : ℤ) - (v.snd : ℤ)).natAbs)
        ((u.fst : ℤ) - (v.fst : ℤ)).natAbs := by
  simp only [triangularDist_def, toLat_def, Prod.mk_sub_mk, triangularNorm_mk]
  push_cast
  have hsub : ((u.fst : ℤ) + u.snd - (v.fst + v.snd) - (u.snd - v.snd)) =
      (u.fst : ℤ) - v.fst := by ring
  rw [hsub]

lemma triangularGridGraph_adj_iff_triangularDist {d : ℕ} {u v : TriangularVertex d} :
    (triangularGridGraph d).Adj u v ↔ triangularDist (toLat u) (toLat v) = 1 := by
  simp only [triangularGridGraph_adj, triangularDist_toLat]
  omega

/-- Induced graph embedding of $T_d$ (`triangularGridGraph d`) into $T_\infty$
(`SimpleGraph.triangularLatticeGraph`) onto $\{(a, b) \in \mathbb{Z}^2 \mid 0 \le b \le a \le d\}$.
-/
@[expose] def triangularVertexToLattice (d : ℕ) :
    triangularGridGraph d ↪g SimpleGraph.triangularLatticeGraph where
  toFun := toLat
  inj' := toLat_injective d
  map_rel_iff' := by
    intro u v
    change SimpleGraph.triangularLatticeGraph.Adj (toLat u) (toLat v) ↔
      (triangularGridGraph d).Adj u v
    rw [SimpleGraph.triangularLatticeGraph_adj, triangularGridGraph_adj_iff_triangularDist]

@[simp, grind =]
lemma triangularVertexToLattice_apply {d : ℕ} (v : TriangularVertex d) :
    triangularVertexToLattice d v = toLat v := rfl

/-- The planar Euclidean embedding $(a, b) \mapsto (a - b/2, b\sqrt{3}/2)$ of the triangular
lattice $T_\infty$. -/
@[expose] noncomputable def euclideanEmbed (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ) - (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2)

/-- Definitional unfolding of `euclideanEmbed`. -/
lemma euclideanEmbed_def (p : ℤ × ℤ) :
    euclideanEmbed p = ((p.1 : ℝ) - (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2) := rfl

private lemma euclideanDistSq_eq_int (p q : ℤ × ℤ) :
    ((euclideanEmbed p).1 - (euclideanEmbed q).1) ^ 2 +
      ((euclideanEmbed p).2 - (euclideanEmbed q).2) ^ 2 =
      (((p.1 - q.1) ^ 2 - (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 : ℤ) : ℝ) := by
  simp only [euclideanEmbed_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  calc
    ((p.1 : ℝ) - (p.2 : ℝ) / 2 - ((q.1 : ℝ) - (q.2 : ℝ) / 2)) ^ 2 +
        ((p.2 : ℝ) * Real.sqrt 3 / 2 - (q.2 : ℝ) * Real.sqrt 3 / 2) ^ 2
      = ((p.1 : ℝ) - q.1) ^ 2 - ((p.1 : ℝ) - q.1) * ((p.2 : ℝ) - q.2) +
          ((p.2 : ℝ) - q.2) ^ 2 * ((1 + Real.sqrt 3 ^ 2) / 4) := by ring
    _ = ((p.1 : ℝ) - q.1) ^ 2 - ((p.1 : ℝ) - q.1) * ((p.2 : ℝ) - q.2) +
          ((p.2 : ℝ) - q.2) ^ 2 := by rw [hsq]; ring

/-- Two points in $\mathbb{Z} \times \mathbb{Z}$ have Euclidean distance $1$ under `euclideanEmbed`
if and only if they are adjacent in `SimpleGraph.triangularLatticeGraph`. -/
theorem euclideanDistSq_eq_one_iff_adj (p q : ℤ × ℤ) :
    ((euclideanEmbed p).1 - (euclideanEmbed q).1) ^ 2 +
      ((euclideanEmbed p).2 - (euclideanEmbed q).2) ^ 2 = 1 ↔
      SimpleGraph.triangularLatticeGraph.Adj p q := by
  rw [euclideanDistSq_eq_int, SimpleGraph.triangularLatticeGraph_adj, triangularDist_def,
    Prod.mk_sub_mk, triangularNorm_mk]
  have hcast :
      (((p.1 - q.1) ^ 2 - (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) ↔
        (p.1 - q.1) ^ 2 - (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 = 1 :=
    Int.cast_inj
  rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, hcast]
  set da : ℤ := p.1 - q.1
  set db : ℤ := p.2 - q.2
  have hid : 4 * (da ^ 2 - da * db + db ^ 2) = (2 * da - db) ^ 2 + 3 * db ^ 2 := by ring
  constructor
  · intro h
    have h4 : (2 * da - db) ^ 2 + 3 * db ^ 2 = 4 := by linarith
    have hdb_sq : db ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * da - db)]
    have hdb_b : -1 ≤ db ∧ db ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rcases (by omega : db = -1 ∨ db = 0 ∨ db = 1) with hdb | hdb | hdb
    · have hda_sq : (2 * da + 1) ^ 2 = 1 := by rw [hdb] at h4; linarith
      have hda_b : -1 ≤ da ∧ da ≤ 0 := ⟨by nlinarith, by nlinarith⟩
      rcases (by omega : da = 0 ∨ da = -1) with hda | hda <;> rw [hda, hdb] <;> decide
    · have hda_sq : da ^ 2 = 1 := by rw [hdb] at h4; linarith
      have hda_b : -1 ≤ da ∧ da ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      rcases (by omega : da = -1 ∨ da = 0 ∨ da = 1) with hda | hda | hda
      · rw [hda, hdb]; decide
      · rw [hda] at hda_sq; norm_num at hda_sq
      · rw [hda, hdb]; decide
    · have hda_sq : (2 * da - 1) ^ 2 = 1 := by rw [hdb] at h4; linarith
      have hda_b : 0 ≤ da ∧ da ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      rcases (by omega : da = 0 ∨ da = 1) with hda | hda <;> rw [hda, hdb] <;> decide
  · intro h
    have hcases : (da = 1 ∧ db = 0) ∨ (da = -1 ∧ db = 0) ∨ (da = 0 ∧ db = 1) ∨
        (da = 0 ∧ db = -1) ∨ (da = 1 ∧ db = 1) ∨ (da = -1 ∧ db = -1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2]

/-! ### 3. Shortest-Path Distance in $T_d$ -/

private lemma exists_grid_step_triangularDist_pred {d : ℕ} {u v : TriangularVertex d} {n : ℕ}
    (hd : triangularDist (toLat u) (toLat v) = n + 1) :
    ∃ u' : TriangularVertex d,
      (triangularGridGraph d).Adj u u' ∧ triangularDist (toLat u') (toLat v) = n := by
  have hu := u.sum_le
  have hv := v.sum_le
  rw [triangularDist_toLat] at hd
  by_cases h1 : u.fst < v.fst ∧ v.snd < u.snd
  · refine ⟨⟨u.fst + 1, u.snd - 1, by omega⟩, ?_, ?_⟩
    · rw [triangularGridGraph_adj]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega⟩))
    · rw [triangularDist_toLat]
      dsimp only
      omega
  · by_cases h2 : v.fst < u.fst ∧ u.snd < v.snd
    · refine ⟨⟨u.fst - 1, u.snd + 1, by omega⟩, ?_, ?_⟩
      · rw [triangularGridGraph_adj]
        exact Or.inr (Or.inr (Or.inr ⟨by dsimp only; omega, rfl⟩))
      · rw [triangularDist_toLat]
        dsimp only
        omega
    · by_cases h3 : u.fst < v.fst
      · refine ⟨⟨u.fst + 1, u.snd, by omega⟩, ?_, ?_⟩
        · rw [triangularGridGraph_adj]
          exact Or.inl ⟨rfl, Or.inl rfl⟩
        · rw [triangularDist_toLat]
          dsimp only
          omega
      · by_cases h4 : v.fst < u.fst
        · refine ⟨⟨u.fst - 1, u.snd, by omega⟩, ?_, ?_⟩
          · rw [triangularGridGraph_adj]
            exact Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩
          · rw [triangularDist_toLat]
            dsimp only
            omega
        · by_cases h5 : u.snd < v.snd
          · refine ⟨⟨u.fst, u.snd + 1, by omega⟩, ?_, ?_⟩
            · rw [triangularGridGraph_adj]
              exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
            · rw [triangularDist_toLat]
              dsimp only
              omega
          · refine ⟨⟨u.fst, u.snd - 1, by omega⟩, ?_, ?_⟩
            · rw [triangularGridGraph_adj]
              exact Or.inr (Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩)
            · rw [triangularDist_toLat]
              dsimp only
              omega

private lemma exists_walk_triangularGridGraph_length_eq (d : ℕ) (u v : TriangularVertex d) :
    ∃ w : (triangularGridGraph d).Walk u v, w.length = triangularDist (toLat u) (toLat v) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, triangularDist (toLat u) (toLat v) = n := ⟨_, rfl⟩
  induction n generalizing u with
  | zero =>
    have heq : u = v := toLat_injective d (triangularDist_eq_zero_iff.mp hn)
    subst heq
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ n ih =>
    obtain ⟨u', hadj, hdist'⟩ := exists_grid_step_triangularDist_pred hn
    obtain ⟨w, hw⟩ := ih u' hdist'
    exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw, hdist', hn]⟩

/-- Graph distance in $T_d$ equals hexagonal lattice distance under `toLat`. -/
@[simp, grind =]
theorem triangularGridGraph_dist_eq_triangularDist (d : ℕ) (u v : TriangularVertex d) :
    (triangularGridGraph d).dist u v = triangularDist (toLat u) (toLat v) := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_triangularGridGraph_length_eq d u v
    exact ((triangularGridGraph d).dist_le w).trans hw.le
  · have hhom : SimpleGraph.triangularLatticeGraph.dist (toLat u) (toLat v) ≤
        (triangularGridGraph d).dist u v :=
      (triangularVertexToLattice d).toHom.dist_le
        ((connected_triangularGridGraph d).preconnected u v)
    simpa [SimpleGraph.triangularLatticeGraph_dist_eq_triangularDist] using hhom

/-- Extended graph distance in $T_d$ equals the coerced hexagonal lattice distance. -/
@[simp, grind =]
theorem triangularGridGraph_edist_eq_triangularDist (d : ℕ) (u v : TriangularVertex d) :
    (triangularGridGraph d).edist u v = (triangularDist (toLat u) (toLat v) : ℕ∞) := by
  have hr : (triangularGridGraph d).Reachable u v :=
    (connected_triangularGridGraph d).preconnected u v
  rw [← hr.coe_dist_eq_edist, triangularGridGraph_dist_eq_triangularDist]

/-! ### 4. 1-Lipschitz Projection onto $T_d$ -/

/-- Retract any lattice point $p \in \mathbb{Z} \times \mathbb{Z}$ onto a vertex of $T_d$. -/
def projToTriangularVertex (d : ℕ) (p : ℤ × ℤ) : TriangularVertex d :=
  let b₀ := max p.2 0
  let a₁ := min p.1 (d : ℤ)
  let b₁ := min b₀ (d : ℤ)
  let a₂ := max a₁ 0
  let b₂ := min b₁ a₂
  ⟨(a₂ - b₂).toNat, b₂.toNat, by omega⟩

lemma toLat_projToTriangularVertex (d : ℕ) (p : ℤ × ℤ) :
    toLat (projToTriangularVertex d p) =
      (max (min p.1 (d : ℤ)) 0, min (min (max p.2 0) (d : ℤ)) (max (min p.1 (d : ℤ)) 0)) := by
  dsimp only [projToTriangularVertex, toLat]
  ext <;> dsimp only <;> omega

lemma projToTriangularVertex_toLat {d : ℕ} (v : TriangularVertex d) :
    projToTriangularVertex d (toLat v) = v := by
  apply toLat_injective d
  rw [toLat_projToTriangularVertex]
  have hv := v.sum_le
  ext <;> simp <;> omega

private lemma triangularDist_clamp_fst_snd_le (d : ℕ) (p : ℤ × ℤ) (u : TriangularVertex d) :
    triangularDist (min p.1 (d : ℤ), min (max p.2 0) (d : ℤ)) (toLat u) ≤
      triangularDist p (toLat u) := by
  rcases p with ⟨pa, pb⟩
  have hu := u.sum_le
  simp only [triangularDist_def, toLat_def, Prod.mk_sub_mk, triangularNorm_mk]
  set r : ℕ :=
    max (max (pa - (u.fst + u.snd : ℕ)).natAbs (pb - (u.snd : ℕ)).natAbs)
      (pa - (u.fst + u.snd : ℕ) - (pb - (u.snd : ℕ))).natAbs
  have hr1 : (pa - (u.fst + u.snd : ℕ)).natAbs ≤ r :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hr2 : (pb - (u.snd : ℕ)).natAbs ≤ r :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hr3 : (pa - (u.fst + u.snd : ℕ) - (pb - (u.snd : ℕ))).natAbs ≤ r :=
    le_max_right _ _
  refine max_le (max_le ?_ ?_) ?_
  · by_cases hpa : pa ≤ (d : ℤ)
    · rw [min_eq_left hpa]; exact hr1
    · rw [min_eq_right (le_of_not_ge hpa)]; omega
  · by_cases hpb0 : 0 ≤ pb <;> by_cases hpb1 : pb ≤ (d : ℤ)
    · rw [max_eq_left hpb0, min_eq_left hpb1]; exact hr2
    · rw [max_eq_left hpb0, min_eq_right (le_of_not_ge hpb1)]; omega
    · rw [max_eq_right (le_of_not_ge hpb0), min_eq_left (Int.natCast_nonneg _)]; omega
    · exfalso; omega
  · by_cases hpa : pa ≤ (d : ℤ) <;> by_cases hpb0 : 0 ≤ pb <;> by_cases hpb1 : pb ≤ (d : ℤ)
    · rw [min_eq_left hpa, max_eq_left hpb0, min_eq_left hpb1]; exact hr3
    · rw [min_eq_left hpa, max_eq_left hpb0, min_eq_right (le_of_not_ge hpb1)]; omega
    · rw [min_eq_left hpa, max_eq_right (le_of_not_ge hpb0),
        min_eq_left (Int.natCast_nonneg _)]; omega
    · exfalso; omega
    · rw [min_eq_right (le_of_not_ge hpa), max_eq_left hpb0, min_eq_left hpb1]; omega
    · rw [min_eq_right (le_of_not_ge hpa), max_eq_left hpb0,
        min_eq_right (le_of_not_ge hpb1)]; omega
    · rw [min_eq_right (le_of_not_ge hpa), max_eq_right (le_of_not_ge hpb0),
        min_eq_left (Int.natCast_nonneg _)]; omega
    · exfalso; omega

private lemma triangularDist_clamp_diag_le (d : ℕ) (q : ℤ × ℤ) (hq0 : 0 ≤ q.2)
    (hqa : q.1 ≤ (d : ℤ)) (hqb : q.2 ≤ (d : ℤ)) (u : TriangularVertex d) :
    triangularDist (max q.1 0, min q.2 (max q.1 0)) (toLat u) ≤
      triangularDist q (toLat u) := by
  rcases q with ⟨qa, qb⟩
  dsimp only at hq0 hqa hqb
  have hu := u.sum_le
  simp only [triangularDist_def, toLat_def, Prod.mk_sub_mk, triangularNorm_mk]
  set r : ℕ :=
    max (max (qa - (u.fst + u.snd : ℕ)).natAbs (qb - (u.snd : ℕ)).natAbs)
      (qa - (u.fst + u.snd : ℕ) - (qb - (u.snd : ℕ))).natAbs
  have hr1 : (qa - (u.fst + u.snd : ℕ)).natAbs ≤ r :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hr2 : (qb - (u.snd : ℕ)).natAbs ≤ r :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hr3 : (qa - (u.fst + u.snd : ℕ) - (qb - (u.snd : ℕ))).natAbs ≤ r :=
    le_max_right _ _
  refine max_le (max_le ?_ ?_) ?_
  · by_cases hqa0 : 0 ≤ qa
    · rw [max_eq_left hqa0]; exact hr1
    · rw [max_eq_right (le_of_not_ge hqa0)]; omega
  · by_cases hqa0 : 0 ≤ qa <;> by_cases hqbq : qb ≤ qa
    · rw [max_eq_left hqa0, min_eq_left hqbq]; exact hr2
    · rw [max_eq_left hqa0, min_eq_right (le_of_not_ge hqbq)]; omega
    · exfalso; omega
    · rw [max_eq_right (le_of_not_ge hqa0), min_eq_right hq0]; omega
  · by_cases hqa0 : 0 ≤ qa <;> by_cases hqbq : qb ≤ qa
    · rw [max_eq_left hqa0, min_eq_left hqbq]; exact hr3
    · rw [max_eq_left hqa0, min_eq_right (le_of_not_ge hqbq)]; omega
    · exfalso; omega
    · rw [max_eq_right (le_of_not_ge hqa0), min_eq_right hq0]; omega

/-- The retraction `projToTriangularVertex d` is 1-Lipschitz with respect to `triangularDist` to
every vertex of $T_d$. -/
theorem triangularDist_projToTriangularVertex_le (d : ℕ) (p : ℤ × ℤ) (u : TriangularVertex d) :
    triangularDist (toLat (projToTriangularVertex d p)) (toLat u) ≤ triangularDist p (toLat u) := by
  rw [toLat_projToTriangularVertex]
  have h1 := triangularDist_clamp_diag_le d (min p.1 (d : ℤ), min (max p.2 0) (d : ℤ))
    (by omega) (by omega) (by omega) u
  exact h1.trans (triangularDist_clamp_fst_snd_le d p u)

/-- Any finite subset $S \subseteq \mathbb{Z} \times \mathbb{Z}$ that $k$-covers $T_d$ in the
lattice distance bounds $\gamma_k(T_d)$ by $|S|$. -/
theorem distDomNum_triangularGridGraph_le_card_of_cover {d k : ℕ} (S : Finset (ℤ × ℤ))
    (hcov : ∀ u : TriangularVertex d, ∃ p ∈ S, triangularDist (toLat u) p ≤ k) :
    (triangularGridGraph d).distDomNum k ≤ S.card := by
  classical
  let T : Finset (TriangularVertex d) := S.image (projToTriangularVertex d)
  have hdom : (triangularGridGraph d).IsDistDominatingSet k (T : Set (TriangularVertex d)) := by
    intro u
    obtain ⟨p, hpS, hpdist⟩ := hcov u
    refine ⟨projToTriangularVertex d p, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hpS), ?_⟩
    rw [triangularGridGraph_edist_eq_triangularDist]
    exact Nat.cast_le.mpr (by
      rw [triangularDist_comm]
      exact (triangularDist_projToTriangularVertex_le d p u).trans (by
        rw [triangularDist_comm]; exact hpdist))
  exact ((triangularGridGraph d).distDomNum_le_of_isDistDominatingSet hdom).trans
    Finset.card_image_le

/-! ### 5. Hexagonal Ball Cardinality $|B^{\mathrm{tri}}_k(c)| = D_k$ -/

private lemma card_triangularBall_zero_succ (k : ℕ) :
    (triangularBall 0 (k + 1)).card = (triangularBall 0 k).card + 6 * (k + 1) := by
  have hsplit : triangularBall 0 (k + 1) = triangularBall 0 k ∪ triangularSphere 0 (k + 1) := by
    ext p
    simp only [Finset.mem_union, mem_triangularBall, mem_triangularSphere]
    omega
  have hdisj : Disjoint (triangularBall 0 k) (triangularSphere 0 (k + 1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_triangularBall] at hp1
    simp only [mem_triangularSphere] at hp2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  let f : Fin 6 → Fin (k + 1) → ℤ × ℤ := fun s i ↦
    let m : ℤ := (k : ℤ) + 1
    let j : ℤ := (i : ℕ)
    match s with
    | 0 => (m, j)
    | 1 => (m - j, m)
    | 2 => (-j, m - j)
    | 3 => (-m, -j)
    | 4 => (j - m, -m)
    | 5 => (j, j - m)
  have hf_mem : ∀ s i, f s i ∈ triangularSphere 0 (k + 1) := by
    intro s i
    rw [mem_triangularSphere, triangularDist_zero_left]
    fin_cases s <;> dsimp only [f] <;> rw [triangularNorm_mk] <;> omega
  have hf_inj : Function.Injective (fun p : Fin 6 × Fin (k + 1) ↦ f p.1 p.2) := by
    intro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ heq
    dsimp only at heq
    have hi₁ : (i₁ : ℕ) < k + 1 := i₁.isLt
    have hi₂ : (i₂ : ℕ) < k + 1 := i₂.isLt
    by_cases hs : s₁ = s₂
    · subst hs
      congr 1
      apply Fin.ext
      fin_cases s₁ <;> dsimp only [f] at heq <;> rw [Prod.mk.injEq] at heq <;> omega
    · exfalso
      fin_cases s₁ <;> fin_cases s₂ <;>
        first
        | exact hs rfl
        | (dsimp only [f] at heq; rw [Prod.mk.injEq] at heq; omega)
  have hf_surj : ∀ p ∈ triangularSphere 0 (k + 1), ∃ si : Fin 6 × Fin (k + 1), f si.1 si.2 = p := by
    rintro ⟨a, b⟩ hp
    rw [mem_triangularSphere, triangularDist_zero_left, triangularNorm_mk] at hp
    by_cases h0 : a = (k : ℤ) + 1 ∧ 0 ≤ b ∧ b < (k : ℤ) + 1
    · exact ⟨(0, ⟨b.toNat, by omega⟩), by simp [f]; omega⟩
    · by_cases h1 : b = (k : ℤ) + 1 ∧ 0 < a ∧ a ≤ (k : ℤ) + 1
      · exact ⟨(1, ⟨((k : ℤ) + 1 - a).toNat, by omega⟩), by simp [f]; omega⟩
      · by_cases h2 : b - a = (k : ℤ) + 1 ∧ -((k : ℤ) + 1) < a ∧ a ≤ 0
        · exact ⟨(2, ⟨(-a).toNat, by omega⟩), by simp [f]; omega⟩
        · by_cases h3 : a = -((k : ℤ) + 1) ∧ -((k : ℤ) + 1) < b ∧ b ≤ 0
          · exact ⟨(3, ⟨(-b).toNat, by omega⟩), by simp [f]; omega⟩
          · by_cases h4 : b = -((k : ℤ) + 1) ∧ -((k : ℤ) + 1) ≤ a ∧ a < 0
            · exact ⟨(4, ⟨(a + ((k : ℤ) + 1)).toNat, by omega⟩), by simp [f]; omega⟩
            · refine ⟨(5, ⟨a.toNat, by omega⟩), ?_⟩
              simp only [f]
              ext <;> dsimp only <;> omega
  have hcard : (triangularSphere 0 (k + 1)).card = Fintype.card (Fin 6 × Fin (k + 1)) := by
    symm
    refine Finset.card_bij (fun si _ ↦ f si.1 si.2) ?_ ?_ ?_
    · intro si _; exact hf_mem si.1 si.2
    · intro si₁ _ si₂ _ h; exact hf_inj h
    · intro p hp; obtain ⟨si, hsi⟩ := hf_surj p hp; exact ⟨si, Finset.mem_univ si, hsi⟩
  simpa [Fintype.card_prod] using hcard

/-- Every closed hexagonal ball of radius $k$ in $T_\infty$ has cardinality $D_k = 3k^2 + 3k + 1$.
-/
theorem card_triangularBall (c : ℤ × ℤ) (k : ℕ) :
    (triangularBall c k).card = domRadiusSize k := by
  have htr : (triangularBall c k).card = (triangularBall 0 k).card := by
    refine Finset.card_bij (fun p _ ↦ p - c) ?_ ?_ ?_
    · intro p hp
      rw [mem_triangularBall] at hp
      rw [mem_triangularBall, triangularDist_zero_left, ← triangularDist_def, triangularDist_comm]
      exact hp
    · intro p₁ _ p₂ _ h
      exact sub_left_inj.mp h
    · intro q hq
      rw [mem_triangularBall, triangularDist_zero_left] at hq
      refine ⟨c + q, ?_, add_sub_cancel_left c q⟩
      rw [mem_triangularBall, triangularDist_def, sub_add_cancel_left, triangularNorm_neg]
      exact hq
  have hzero : ∀ n : ℕ, (triangularBall 0 n).card = domRadiusSize n := by
    intro n
    induction n with
    | zero => simp [triangularBall_zero]
    | succ n ih =>
      rw [card_triangularBall_zero_succ, ih, domRadiusSize_def, domRadiusSize_def]
      ring
  exact htr.trans (hzero k)

/-! ### 6. The Periodic Pattern $P_{k+1, 1}$ -/

/-- The literal pattern formula printed in `sections/1_correction/reason.tex:12`:
$\{((2k+1)x + ky)\alpha_1 + (kx + (2k+1)y)\alpha_2 : x, y \in \mathbb{Z}\}$. -/
@[expose] def literalPattern (k : ℕ) : Set (ℤ × ℤ) :=
  {p | ∃ x y : ℤ,
    p.1 = (2 * (k : ℤ) + 1) * x + (k : ℤ) * y ∧
      p.2 = (k : ℤ) * x + (2 * (k : ℤ) + 1) * y}

lemma literalPattern_def (k : ℕ) :
    literalPattern k = {p | ∃ x y : ℤ,
      p.1 = (2 * (k : ℤ) + 1) * x + (k : ℤ) * y ∧
        p.2 = (k : ℤ) * x + (2 * (k : ℤ) + 1) * y} := rfl

@[simp, grind =]
lemma mem_literalPattern {k : ℕ} {p : ℤ × ℤ} :
    p ∈ literalPattern k ↔ ∃ x y : ℤ,
      p.1 = (2 * (k : ℤ) + 1) * x + (k : ℤ) * y ∧
        p.2 = (k : ℤ) * x + (2 * (k : ℤ) + 1) * y := Iff.rfl

/-- The repaired periodic pattern $P_{k+1,1}$ on $T_\infty$:
$\{((2k+1)x + (k+1)y, kx + (2k+1)y) : x, y \in \mathbb{Z}\}$. -/
@[expose] def domPattern (k : ℕ) : Set (ℤ × ℤ) :=
  {p | ∃ x y : ℤ,
    p.1 = (2 * (k : ℤ) + 1) * x + ((k : ℤ) + 1) * y ∧
      p.2 = (k : ℤ) * x + (2 * (k : ℤ) + 1) * y}

lemma domPattern_def (k : ℕ) :
    domPattern k = {p | ∃ x y : ℤ,
      p.1 = (2 * (k : ℤ) + 1) * x + ((k : ℤ) + 1) * y ∧
        p.2 = (k : ℤ) * x + (2 * (k : ℤ) + 1) * y} := rfl

@[simp, grind =]
lemma mem_domPattern {k : ℕ} {p : ℤ × ℤ} :
    p ∈ domPattern k ↔ ∃ x y : ℤ,
      p.1 = (2 * (k : ℤ) + 1) * x + ((k : ℤ) + 1) * y ∧
        p.2 = (k : ℤ) * x + (2 * (k : ℤ) + 1) * y := Iff.rfl

/-- Congruence characterization of `domPattern k`: $(a, b) \in P_{k+1,1}$ if and only if
$D_k \mid k a - (2k + 1) b$. -/
theorem mem_domPattern_iff_dvd (k : ℕ) (p : ℤ × ℤ) :
    p ∈ domPattern k ↔ ((domRadiusSize k : ℤ) ∣ (k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) := by
  rcases p with ⟨a, b⟩
  have hD : (domRadiusSize k : ℤ) = 3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1 := by
    rw [domRadiusSize_def]; push_cast; ring
  constructor
  · rintro ⟨x, y, rfl, rfl⟩
    refine ⟨-y, ?_⟩
    rw [hD]
    ring
  · rintro ⟨m, hm⟩
    dsimp only at hm
    let x : ℤ := (2 * (k : ℤ) + 1) * a - ((k : ℤ) + 1) * b -
      3 * ((k : ℤ) + 1) * ((2 * (k : ℤ) + 1) * m + b)
    let y : ℤ := -m
    have hDx : (domRadiusSize k : ℤ) * x = (2 * (k : ℤ) + 1) * a - ((k : ℤ) + 1) * b := by
      have hid : (3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1) * x -
          ((2 * (k : ℤ) + 1) * a - ((k : ℤ) + 1) * b) =
          3 * ((k : ℤ) + 1) * (2 * (k : ℤ) + 1) *
            ((k : ℤ) * a - (2 * (k : ℤ) + 1) * b -
              (3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1) * m) := by
        dsimp only [x]; ring
      rw [← hD] at hid
      rw [hm] at hid
      linarith
    have hDpos : (domRadiusSize k : ℤ) ≠ 0 := by
      exact_mod_cast (domRadiusSize_pos k).ne'
    refine ⟨x, y, ?_, ?_⟩
    · apply mul_left_cancel₀ hDpos
      have hid1 : (domRadiusSize k : ℤ) * a -
          (domRadiusSize k : ℤ) * ((2 * (k : ℤ) + 1) * x + ((k : ℤ) + 1) * y) =
          (2 * (k : ℤ) + 1) * ((2 * (k : ℤ) + 1) * a - ((k : ℤ) + 1) * b -
            (domRadiusSize k : ℤ) * x) -
            ((k : ℤ) + 1) * ((k : ℤ) * a - (2 * (k : ℤ) + 1) * b -
              (domRadiusSize k : ℤ) * m) := by
        dsimp only [y]; rw [hD]; ring
      rw [hDx, hm] at hid1
      linarith
    · apply mul_left_cancel₀ hDpos
      have hid2 : (domRadiusSize k : ℤ) * b -
          (domRadiusSize k : ℤ) * ((k : ℤ) * x + (2 * (k : ℤ) + 1) * y) =
          (k : ℤ) * ((2 * (k : ℤ) + 1) * a - ((k : ℤ) + 1) * b -
            (domRadiusSize k : ℤ) * x) -
            (2 * (k : ℤ) + 1) * ((k : ℤ) * a - (2 * (k : ℤ) + 1) * b -
              (domRadiusSize k : ℤ) * m) := by
        dsimp only [y]; rw [hD]; ring
      rw [hDx, hm] at hid2
      linarith

lemma zero_mem_domPattern (k : ℕ) : (0 : ℤ × ℤ) ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd]; simp

lemma add_mem_domPattern {k : ℕ} {p q : ℤ × ℤ}
    (hp : p ∈ domPattern k) (hq : q ∈ domPattern k) : p + q ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd] at hp hq ⊢
  have hlin : (k : ℤ) * (p + q).1 - (2 * (k : ℤ) + 1) * (p + q).2 =
      ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) +
        ((k : ℤ) * q.1 - (2 * (k : ℤ) + 1) * q.2) := by simp; ring
  rw [hlin]
  exact dvd_add hp hq

lemma sub_mem_domPattern {k : ℕ} {p q : ℤ × ℤ}
    (hp : p ∈ domPattern k) (hq : q ∈ domPattern k) : p - q ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd] at hp hq ⊢
  have hlin : (k : ℤ) * (p - q).1 - (2 * (k : ℤ) + 1) * (p - q).2 =
      ((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) -
        ((k : ℤ) * q.1 - (2 * (k : ℤ) + 1) * q.2) := by simp; ring
  rw [hlin]
  exact dvd_sub hp hq

lemma neg_mem_domPattern_iff {k : ℕ} {p : ℤ × ℤ} :
    -p ∈ domPattern k ↔ p ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd, mem_domPattern_iff_dvd]
  have hlin : (k : ℤ) * (-p).1 - (2 * (k : ℤ) + 1) * (-p).2 =
      -((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2) := by simp; ring
  rw [hlin, dvd_neg]

lemma domRadiusSize_fst_mem_domPattern (k : ℕ) (i : ℤ) :
    ((domRadiusSize k : ℤ) * i, (0 : ℤ)) ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd]
  refine ⟨(k : ℤ) * i, ?_⟩
  simp; ring

lemma domRadiusSize_snd_mem_domPattern (k : ℕ) (j : ℤ) :
    ((0 : ℤ), (domRadiusSize k : ℤ) * j) ∈ domPattern k := by
  rw [mem_domPattern_iff_dvd]
  refine ⟨-((2 * (k : ℤ) + 1) * j), ?_⟩
  simp; ring

lemma domRadiusSize_mul_mem_domPattern (k : ℕ) (i j : ℤ) :
    ((domRadiusSize k : ℤ) * i, (domRadiusSize k : ℤ) * j) ∈ domPattern k := by
  simpa using add_mem_domPattern (domRadiusSize_fst_mem_domPattern k i)
    (domRadiusSize_snd_mem_domPattern k j)

private lemma one_add_mul_add_sq_ne_two (x y : ℤ) : x ^ 2 + x * y + y ^ 2 ≠ 2 := by
  intro h
  have h2 : x ^ 2 + y ^ 2 + (x + y) ^ 2 = 4 := by linarith
  have hx_abs : -2 ≤ x ∧ x ≤ 2 :=
    ⟨by nlinarith [sq_nonneg y, sq_nonneg (x + y)], by nlinarith [sq_nonneg y, sq_nonneg (x + y)]⟩
  have hy_abs : -2 ≤ y ∧ y ≤ 2 :=
    ⟨by nlinarith [sq_nonneg x, sq_nonneg (x + y)], by nlinarith [sq_nonneg x, sq_nonneg (x + y)]⟩
  rcases (by omega : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2) with
      rfl | rfl | rfl | rfl | rfl <;>
    norm_num at h

/-- Every nonzero point of `domPattern k` has hexagonal norm at least $2k + 1$. -/
theorem two_mul_add_one_le_triangularNorm_of_mem_domPattern {k : ℕ} {w : ℤ × ℤ}
    (hw : w ∈ domPattern k) (hne : w ≠ 0) :
    2 * k + 1 ≤ triangularNorm w := by
  rw [mem_domPattern] at hw
  obtain ⟨x, y, hw1, hw2⟩ := hw
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (by ext <;> simp [hw1, hw2, h0.1, h0.2])
  have hq_pos : 1 ≤ x ^ 2 + x * y + y ^ 2 := by
    have h2 : 0 < x ^ 2 + y ^ 2 + (x + y) ^ 2 := by
      rcases hxy with hx | hy
      · nlinarith [sq_pos_iff.mpr hx, sq_nonneg y, sq_nonneg (x + y)]
      · nlinarith [sq_pos_iff.mpr hy, sq_nonneg x, sq_nonneg (x + y)]
    linarith
  have hq_ne2 : x ^ 2 + x * y + y ^ 2 ≠ 2 := one_add_mul_add_sq_ne_two x y
  rcases eq_or_lt_of_le hq_pos with hq1 | hqgt
  · have hsum : x ^ 2 + y ^ 2 + (x + y) ^ 2 = 2 := by linarith
    have hx_le : -1 ≤ x ∧ x ≤ 1 :=
      ⟨by nlinarith [sq_nonneg y, sq_nonneg (x + y)], by nlinarith [sq_nonneg y, sq_nonneg (x + y)]⟩
    have hy_le : -1 ≤ y ∧ y ≤ 1 :=
      ⟨by nlinarith [sq_nonneg x, sq_nonneg (x + y)], by nlinarith [sq_nonneg x, sq_nonneg (x + y)]⟩
    rw [triangularNorm_def, hw1, hw2]
    rcases (by omega : x = -1 ∨ x = 0 ∨ x = 1) with rfl | rfl | rfl <;>
      rcases (by omega : y = -1 ∨ y = 0 ∨ y = 1) with rfl | rfl | rfl <;>
      first | (exfalso; norm_num at hq1; done) | omega
  · have hq3 : 3 ≤ x ^ 2 + x * y + y ^ 2 := by omega
    have hnorm_sq : w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2 =
        (3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1) * (x ^ 2 + x * y + y ^ 2) := by
      rw [hw1, hw2]; ring
    have hbound : 9 * (k : ℤ) ^ 2 + 9 * (k : ℤ) + 3 ≤ w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2 := by
      have hkpos : 0 ≤ 3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1 := by positivity
      nlinarith only [hq3, hkpos, hnorm_sq]
    have hr_sq : w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2 ≤ ((triangularNorm w : ℤ)) ^ 2 := by
      set r : ℤ := (triangularNorm w : ℤ)
      have h1 : w.1.natAbs ≤ triangularNorm w := by rw [triangularNorm_def]; omega
      have h2 : w.2.natAbs ≤ triangularNorm w := by rw [triangularNorm_def]; omega
      have h3 : (w.1 - w.2).natAbs ≤ triangularNorm w := by rw [triangularNorm_def]; omega
      have ha : -r ≤ w.1 ∧ w.1 ≤ r := by omega
      have hb : -r ≤ w.2 ∧ w.2 ≤ r := by omega
      have hab : -r ≤ w.1 - w.2 ∧ w.1 - w.2 ≤ r := by omega
      by_cases ha0 : 0 ≤ w.1 <;> by_cases hb0 : 0 ≤ w.2
      · by_cases hle : w.1 ≤ w.2
        · nlinarith only [ha0, hb0, hle, hb.2]
        · nlinarith only [ha0, hb0, hle, ha.2]
      · have hmul : w.1 * w.2 ≤ 0 := by nlinarith only [ha0, hb0]
        have hsq : (w.1 - w.2) ^ 2 ≤ r ^ 2 := by nlinarith only [hab.1, hab.2]
        linarith
      · have hmul : w.1 * w.2 ≤ 0 := by nlinarith only [ha0, hb0]
        have hsq : (w.1 - w.2) ^ 2 ≤ r ^ 2 := by nlinarith only [hab.1, hab.2]
        linarith
      · by_cases hle : w.1 ≤ w.2
        · nlinarith only [ha0, hb0, hle, ha.1]
        · nlinarith only [ha0, hb0, hle, hb.1]
    have hlt_sq : (2 * (k : ℤ)) ^ 2 < ((triangularNorm w : ℤ)) ^ 2 := by
      have : (2 * (k : ℤ)) ^ 2 < 9 * (k : ℤ) ^ 2 + 9 * (k : ℤ) + 3 := by
        nlinarith only [sq_nonneg (k : ℤ)]
      linarith
    have hlt_z : 2 * (k : ℤ) < (triangularNorm w : ℤ) := by
      have hk0 : 0 ≤ (k : ℤ) := by positivity
      have hr0 : 0 ≤ (triangularNorm w : ℤ) := by positivity
      nlinarith only [hlt_sq, hk0, hr0]
    omega

/-- The periodic pattern `domPattern k` is a distance-$k$ dominating set of
`SimpleGraph.triangularLatticeGraph`. -/
theorem isDistDominatingSet_triangularLatticeGraph_domPattern (k : ℕ) :
    SimpleGraph.triangularLatticeGraph.IsDistDominatingSet k (domPattern k) := by
  intro p
  let key : ℤ × ℤ → Fin (domRadiusSize k) := fun q ↦
    ⟨((k : ℤ) * q.1 - (2 * (k : ℤ) + 1) * q.2).natMod (domRadiusSize k),
      Int.natMod_lt (by exact_mod_cast (domRadiusSize_pos k).ne')⟩
  have hinj : Set.InjOn key (triangularBall 0 k) := by
    intro u hu v hv heq
    rw [Finset.mem_coe, mem_triangularBall, triangularDist_zero_left] at hu hv
    have heq_val : ((k : ℤ) * u.1 - (2 * (k : ℤ) + 1) * u.2).natMod (domRadiusSize k) =
        ((k : ℤ) * v.1 - (2 * (k : ℤ) + 1) * v.2).natMod (domRadiusSize k) :=
      congrArg Fin.val heq
    have hdvd : ((domRadiusSize k : ℤ) ∣
        (k : ℤ) * (u - v).1 - (2 * (k : ℤ) + 1) * (u - v).2) := by
      have hsub : (k : ℤ) * (u - v).1 - (2 * (k : ℤ) + 1) * (u - v).2 =
          ((k : ℤ) * u.1 - (2 * (k : ℤ) + 1) * u.2) -
            ((k : ℤ) * v.1 - (2 * (k : ℤ) + 1) * v.2) := by simp; ring
      rw [hsub]
      have hne0 : (domRadiusSize k : ℤ) ≠ 0 := by exact_mod_cast (domRadiusSize_pos k).ne'
      have hmod : ((k : ℤ) * u.1 - (2 * (k : ℤ) + 1) * u.2) % (domRadiusSize k : ℤ) =
          ((k : ℤ) * v.1 - (2 * (k : ℤ) + 1) * v.2) % (domRadiusSize k : ℤ) := by
        have h1 : (((k : ℤ) * u.1 - (2 * (k : ℤ) + 1) * u.2).natMod (domRadiusSize k) : ℤ) =
            ((k : ℤ) * u.1 - (2 * (k : ℤ) + 1) * u.2) % (domRadiusSize k : ℤ) := by
          rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hne0)]
        have h2 : (((k : ℤ) * v.1 - (2 * (k : ℤ) + 1) * v.2).natMod (domRadiusSize k) : ℤ) =
            ((k : ℤ) * v.1 - (2 * (k : ℤ) + 1) * v.2) % (domRadiusSize k : ℤ) := by
          rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hne0)]
        rw [← h1, ← h2, heq_val]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    have hmem : u - v ∈ domPattern k := (mem_domPattern_iff_dvd k (u - v)).mpr hdvd
    by_contra hne
    have hne0 : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hge := two_mul_add_one_le_triangularNorm_of_mem_domPattern hmem hne0
    have hle : triangularNorm (u - v) ≤ 2 * k := by
      have htri : triangularDist u v ≤ triangularDist u 0 + triangularDist 0 v :=
        triangularDist_triangle u 0 v
      rw [triangularDist_zero_right, triangularDist_zero_left, triangularDist_def] at htri
      omega
    omega
  have hcard_img :
      ((triangularBall 0 k).image key).card = Fintype.card (Fin (domRadiusSize k)) := by
    rw [Finset.card_image_of_injOn hinj, card_triangularBall, Fintype.card_fin]
  have himg_univ : (triangularBall 0 k).image key = Finset.univ :=
    Finset.eq_univ_of_card _ hcard_img
  let target : Fin (domRadiusSize k) :=
    ⟨(-((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2)).natMod (domRadiusSize k),
      Int.natMod_lt (by exact_mod_cast (domRadiusSize_pos k).ne')⟩
  have hmem_img : target ∈ (triangularBall 0 k).image key := by
    rw [himg_univ]; exact Finset.mem_univ _
  obtain ⟨δ, hδ_ball, hδ_eq⟩ := Finset.mem_image.mp hmem_img
  refine ⟨p + δ, ?_, ?_⟩
  · rw [mem_domPattern_iff_dvd]
    have hval : ((k : ℤ) * δ.1 - (2 * (k : ℤ) + 1) * δ.2).natMod (domRadiusSize k) =
        (-((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2)).natMod (domRadiusSize k) :=
      congrArg Fin.val hδ_eq
    have hmod : ((k : ℤ) * δ.1 - (2 * (k : ℤ) + 1) * δ.2) % (domRadiusSize k : ℤ) =
        (-((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2)) % (domRadiusSize k : ℤ) := by
      have hne0 : (domRadiusSize k : ℤ) ≠ 0 := by exact_mod_cast (domRadiusSize_pos k).ne'
      have h1 : (((k : ℤ) * δ.1 - (2 * (k : ℤ) + 1) * δ.2).natMod (domRadiusSize k) : ℤ) =
          ((k : ℤ) * δ.1 - (2 * (k : ℤ) + 1) * δ.2) % (domRadiusSize k : ℤ) := by
        rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hne0)]
      have h2 : ((-((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2)).natMod (domRadiusSize k) : ℤ) =
          (-((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2)) % (domRadiusSize k : ℤ) := by
        rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hne0)]
      rw [← h1, ← h2, hval]
    have hdvd : ((domRadiusSize k : ℤ) ∣
        ((k : ℤ) * δ.1 - (2 * (k : ℤ) + 1) * δ.2) -
          (-((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2))) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    have hlin : (k : ℤ) * (p + δ).1 - (2 * (k : ℤ) + 1) * (p + δ).2 =
        ((k : ℤ) * δ.1 - (2 * (k : ℤ) + 1) * δ.2) -
          (-((k : ℤ) * p.1 - (2 * (k : ℤ) + 1) * p.2)) := by simp; ring
    rw [hlin]
    exact hdvd
  · have hr : SimpleGraph.triangularLatticeGraph.Reachable p (p + δ) :=
      SimpleGraph.connected_triangularLatticeGraph.preconnected p (p + δ)
    rw [← hr.coe_dist_eq_edist, SimpleGraph.triangularLatticeGraph_dist_eq_triangularDist]
    rw [mem_triangularBall, triangularDist_zero_left] at hδ_ball
    have hdist : triangularDist p (p + δ) = triangularNorm δ := by
      rw [triangularDist_def, sub_add_cancel_left, triangularNorm_neg]
    rw [hdist]
    exact Nat.cast_le.mpr hδ_ball

/-- Every lattice point $p \in \mathbb{Z} \times \mathbb{Z}$ lies within hexagonal distance $k$ of
a point in `domPattern k`. -/
theorem exists_mem_domPattern_triangularDist_le (k : ℕ) (p : ℤ × ℤ) :
    ∃ q ∈ domPattern k, triangularDist p q ≤ k := by
  obtain ⟨q, hq, hle⟩ := isDistDominatingSet_triangularLatticeGraph_domPattern k p
  have hr : SimpleGraph.triangularLatticeGraph.Reachable p q :=
    SimpleGraph.connected_triangularLatticeGraph.preconnected p q
  rw [← hr.coe_dist_eq_edist, SimpleGraph.triangularLatticeGraph_dist_eq_triangularDist] at hle
  exact ⟨q, hq, Nat.cast_le.mp hle⟩

end Papers.arxiv_2605_30655
