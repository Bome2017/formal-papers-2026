module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Equicontinuity of the
   Hutchinson operator $F$ and sensitivity of $F_-$", arXiv:2601.18530,
   https://arxiv.org/abs/2601.18530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18530.Defs
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Equicontinuity Criteria for Hutchinson Operators

General equicontinuity criteria for the Hutchinson operator $F : \mathcal{K}(X) \to \mathcal{K}(X)$
of a finite iterated function system of homeomorphisms on a compact metric space $(X, d)$,
corresponding to the attractor-to-equicontinuity arguments in Section 2 of Sarizadeh
(`arXiv:2601.18530`).

## Main declarations
- `Papers.arxiv_2601_18530.hausdorffDist_iterate_singleton_le_of_word_bound`: Hausdorff distance
  bound between $F^n(\{x\})$ and $F^n(\{y\})$ from uniform word bounds.
- `Papers.arxiv_2601_18530.exists_delta_wordMap_dist_lt`: uniform continuity of word maps
  `wordMap f ω n` across all words `ω : ℕ → ι`.
- `Papers.arxiv_2601_18530.isEquicontinuousOp_of_uniform_dense`: uniform eventual density of
  $F^n(\{x\})$ implies equicontinuity of $F$.
- `Papers.arxiv_2601_18530.isPhaseSpaceAttractor_of_reflexive_minimal_isometry` and
  `Papers.arxiv_2601_18530.isEquicontinuousOp_of_reflexive_minimal_isometry`: an IFS containing a
  minimal isometry and covering the identity ($x \in F(\{x\})$ for all $x \in X$) has $X$ as an
  attractor and an equicontinuous Hutchinson operator $F$.
- `Papers.arxiv_2601_18530.isPhaseSpaceAttractor_of_minimal_attracting_fixed_point` and
  `Papers.arxiv_2601_18530.isEquicontinuousOp_of_minimal_attracting_fixed_point`: a minimal IFS
  containing a generator with an attracting fixed point has $X$ as an attractor and an
  equicontinuous Hutchinson operator $F$ (Sarizadeh, *Collect. Math.* 76 (2025), Theorem A).
-/

public section

namespace Papers.arxiv_2601_18530

open TopologicalSpace Metric Filter

section UniformContinuity

variable {ι X : Type*} [MetricSpace X]

/-- If every length-`n` word sends `x` and `y` within distance `r ≥ 0`, then
$d_H(F^n(\{x\}), F^n(\{y\})) \le r$. -/
lemma hausdorffDist_iterate_singleton_le_of_word_bound [Fintype ι] [Nonempty ι]
    (f : ι → X ≃ₜ X) (n : ℕ) (x y : X) {r : ℝ} (hr : 0 ≤ r)
    (hword : ∀ ω : ℕ → ι, dist (wordMap f ω n x) (wordMap f ω n y) ≤ r) :
    Metric.hausdorffDist
      (((hutchinsonOpOfHomeo f)^[n] {x} : NonemptyCompacts X) : Set X)
      (((hutchinsonOpOfHomeo f)^[n] {y} : NonemptyCompacts X) : Set X) ≤ r := by
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · intro a ha
    obtain ⟨ω, rfl⟩ := exists_word_of_mem_hutchinsonOp_iterate f n x a ha
    exact ⟨wordMap f ω n y, wordMap_mem_hutchinsonOp_iterate f ω n y, hword ω⟩
  · intro b hb
    obtain ⟨ω, rfl⟩ := exists_word_of_mem_hutchinsonOp_iterate f n y b hb
    refine ⟨wordMap f ω n x, wordMap_mem_hutchinsonOp_iterate f ω n x, ?_⟩
    rw [dist_comm]
    exact hword ω

/-- On a compact metric space, the family `{wordMap f ω n | ω : ℕ → ι}` is uniformly
equicontinuous for each fixed length `n : ℕ`. -/
lemma exists_delta_wordMap_dist_lt [Finite ι] [Nonempty ι] [CompactSpace X]
    (f : ι → X ≃ₜ X) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ ω : ℕ → ι,
      dist (wordMap f ω n x) (wordMap f ω n y) < ε := by
  cases nonempty_fintype ι
  induction n generalizing ε with
  | zero =>
      exact ⟨ε, hε, fun x y hxy _ ↦ by simpa using hxy⟩
  | succ n ih =>
      have hunif : ∀ i : ι, ∃ δ > 0, ∀ u v : X, dist u v < δ → dist (f i u) (f i v) < ε := by
        intro i
        have huc := CompactSpace.uniformContinuous_of_continuous (f i).continuous
        exact Metric.uniformContinuous_iff.mp huc ε hε
      choose δi hδi_pos hδi using hunif
      let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty δi
      have hδ₁_pos : 0 < δ₁ :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδi_pos i
      obtain ⟨δ, hδ_pos, hδ⟩ := ih hδ₁_pos
      refine ⟨δ, hδ_pos, fun x y hxy ω ↦ ?_⟩
      simp only [wordMap_succ]
      have hstep : dist (wordMap f ω n x) (wordMap f ω n y) < δ₁ := hδ x y hxy ω
      have hle : δ₁ ≤ δi (ω n) := Finset.inf'_le δi (Finset.mem_univ (ω n))
      exact hδi (ω n) _ _ (lt_of_lt_of_le hstep hle)

/-- Uniform continuity of `x ↦ F^n({x})` for each fixed `n : ℕ`. -/
lemma exists_delta_hausdorffDist_iterate_lt [Fintype ι] [Nonempty ι] [CompactSpace X]
    (f : ι → X ≃ₜ X) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ →
      Metric.hausdorffDist
        (((hutchinsonOpOfHomeo f)^[n] {x} : NonemptyCompacts X) : Set X)
        (((hutchinsonOpOfHomeo f)^[n] {y} : NonemptyCompacts X) : Set X) ≤ ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_wordMap_dist_lt f n hε
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  exact hausdorffDist_iterate_singleton_le_of_word_bound f n x y hε.le
    fun ω ↦ (hδ x y hxy ω).le

/-- Uniform continuity of `x ↦ F^n({x})` simultaneously for all `n ≤ N`. -/
lemma exists_delta_hausdorffDist_iterate_le_of_le [Fintype ι] [Nonempty ι] [CompactSpace X]
    (f : ι → X ≃ₜ X) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n ≤ N,
      Metric.hausdorffDist
        (((hutchinsonOpOfHomeo f)^[n] {x} : NonemptyCompacts X) : Set X)
        (((hutchinsonOpOfHomeo f)^[n] {y} : NonemptyCompacts X) : Set X) ≤ ε := by
  have hfin : ∀ k : Fin (N + 1), ∃ δ > 0, ∀ x y : X, dist x y < δ →
      Metric.hausdorffDist
        (((hutchinsonOpOfHomeo f)^[k.1] {x} : NonemptyCompacts X) : Set X)
        (((hutchinsonOpOfHomeo f)^[k.1] {y} : NonemptyCompacts X) : Set X) ≤ ε :=
    fun k ↦ exists_delta_hausdorffDist_iterate_lt f k.1 hε
  choose δk hδk_pos hδk using hfin
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δk
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hδk_pos k
  refine ⟨δ, hδ_pos, fun x y hxy n hn ↦ ?_⟩
  let k : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  have hle : δ ≤ δk k := Finset.inf'_le δk (Finset.mem_univ k)
  exact hδk k x y (lt_of_lt_of_le hxy hle)

end UniformContinuity

section EquicontinuityCriteria

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MetricSpace X] [CompactSpace X]

/-- If for every `η > 0` there is a uniform time `N` beyond which every iterate `F^n({x})` is
`η`-dense in `X`, then the Hutchinson operator `F` is equicontinuous. -/
theorem isEquicontinuousOp_of_uniform_dense (f : ι → X ≃ₜ X)
    (hdense : ∀ η > 0, ∃ N : ℕ, ∀ x : X, ∀ n ≥ N,
      ∀ z : X, ∃ w ∈ (((hutchinsonOpOfHomeo f)^[n] {x} : NonemptyCompacts X) : Set X),
        dist z w ≤ η) :
    IsEquicontinuousOp (hutchinsonOpOfHomeo f) := by
  rw [isEquicontinuousOp_iff]
  intro x ε hε
  obtain ⟨N, hN⟩ := hdense (ε / 2) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_hausdorffDist_iterate_le_of_le f N (by linarith : 0 < ε / 2)
  refine ⟨δ, hδ_pos, fun y hyx ↦ ?_⟩
  have hbound : hutchinsonSupDist (hutchinsonOpOfHomeo f) y x ≤ ε / 2 := by
    refine hutchinsonSupDist_le_of_forall (hutchinsonOpOfHomeo f) fun n ↦ ?_
    rcases le_or_gt n N with hn | hn
    · exact hδ y x hyx n hn
    · refine Metric.hausdorffDist_le_of_mem_dist (by linarith) ?_ ?_
      · intro a _
        exact hN x n hn.le a
      · intro b _
        exact hN y n hn.le b
  linarith

omit [CompactSpace X] in
/-- If every point $x \in X$ satisfies $x \in F(\{x\})$ (equivalently $\mathrm{id}_X \subseteq
\bigcup_i \mathrm{graph}(f_i)$), then iterates of singletons are nested: $F^m(\{x\}) \subseteq
F^n(\{x\})$ for $m \le n$. -/
lemma iterate_singleton_le_of_mem_hutchinsonOp (f : ι → X ≃ₜ X)
    (hrefl : ∀ x : X, x ∈ hutchinsonOpOfHomeo f {x}) (x : X) {m n : ℕ} (hmn : m ≤ n) :
    (hutchinsonOpOfHomeo f)^[m] {x} ≤ (hutchinsonOpOfHomeo f)^[n] {x} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc]
      refine (ih (Nat.le_add_right m k)).trans ?_
      have hstep : {x} ≤ hutchinsonOpOfHomeo f {x} :=
        NonemptyCompacts.singleton_le_iff.mpr (hrefl x)
      have hmono := hutchinsonOpOfHomeo_iterate_mono f (m + k) hstep
      simpa only [Function.iterate_succ_apply] using hmono

/-- Under reflexive covering ($x \in F(\{x\})$ for all $x$) and an isometry generator $f_{i_0}$
with a dense forward orbit, iterates `(f i₀)^[m] x` lie in `F^n({x})` for `m ≤ n` and become
uniformly dense in `X`. -/
lemma uniform_dense_of_reflexive_minimal_isometry (f : ι → X ≃ₜ X)
    (hrefl : ∀ x : X, x ∈ hutchinsonOpOfHomeo f {x})
    (i₀ : ι) (hiso : Isometry (f i₀)) {x₀ : X}
    (horb : DenseRange (fun m : ℕ ↦ (f i₀)^[m] x₀)) :
    ∀ η > 0, ∃ N : ℕ, ∀ x : X, ∀ n ≥ N,
      ∀ z : X, ∃ w ∈ (((hutchinsonOpOfHomeo f)^[n] {x} : NonemptyCompacts X) : Set X),
        dist z w ≤ η := by
  intro η hη
  have hη3 : 0 < η / 3 := by linarith
  obtain ⟨t, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun c : X ↦ Metric.ball c (η / 3)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hη3⟩)
  have hreach : ∀ c ∈ t, ∃ m : ℕ, dist ((f i₀)^[m] x₀) c < η / 3 := by
    intro c _
    obtain ⟨m, hm⟩ := horb.mem_nhds (Metric.ball_mem_nhds c hη3)
    exact ⟨m, Metric.mem_ball.mp hm⟩
  choose mf hmf using hreach
  let N : ℕ := t.attach.sup fun c ↦ mf c.1 c.2
  refine ⟨N, fun x n hn z ↦ ?_⟩
  obtain ⟨k, hk⟩ := horb.mem_nhds (Metric.ball_mem_nhds x hη3)
  have hk_dist : dist ((f i₀)^[k] x₀) x < η / 3 := Metric.mem_ball.mp hk
  let w₀ : X := ((f i₀).symm)^[k] z
  have hw₀_cov := ht (Set.mem_univ w₀)
  simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hw₀_cov
  rcases hw₀_cov with ⟨c, hct, hw₀c⟩
  let m : ℕ := mf c hct
  have hmN : m ≤ N := Finset.le_sup (f := fun u : {u // u ∈ t} ↦ mf u.1 u.2)
    (Finset.mem_attach t ⟨c, hct⟩)
  have hmn : m ≤ n := le_trans hmN hn
  have hword_iter : ∀ (r : ℕ) (z : X), wordMap f (fun _ ↦ i₀) r z = (f i₀)^[r] z := by
    intro r z
    induction r with
    | zero => rfl
    | succ r ihr =>
        rw [wordMap_succ, Function.iterate_succ_apply', ihr]
  have hmem_m :
      (f i₀)^[m] x ∈ (((hutchinsonOpOfHomeo f)^[m] {x} : NonemptyCompacts X) : Set X) := by
    rw [← hword_iter m x]
    exact wordMap_mem_hutchinsonOp_iterate f (fun _ ↦ i₀) m x
  have hmem_n : (f i₀)^[m] x ∈ (((hutchinsonOpOfHomeo f)^[n] {x} : NonemptyCompacts X) : Set X) :=
    iterate_singleton_le_of_mem_hutchinsonOp f hrefl x hmn hmem_m
  refine ⟨(f i₀)^[m] x, hmem_n, ?_⟩
  have hiso_iter : ∀ r : ℕ, Isometry ((f i₀)^[r]) := by
    intro r
    induction r with
    | zero => exact isometry_id
    | succ r ihr =>
        rw [Function.iterate_succ']
        exact hiso.comp ihr
  have hiso_m : Isometry ((f i₀)^[m]) := hiso_iter m
  have hiso_k : Isometry ((f i₀)^[k]) := hiso_iter k
  have hfk_inv : ∀ (r : ℕ) (y : X), (f i₀)^[r] (((f i₀).symm)^[r] y) = y := by
    intro r y
    induction r generalizing y with
    | zero => rfl
    | succ r ihr =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
          ihr ((f i₀).symm y), Homeomorph.apply_symm_apply]
  have hfk_w₀ : (f i₀)^[k] w₀ = z := hfk_inv k z
  have hcomm : (f i₀)^[m] ((f i₀)^[k] x₀) = (f i₀)^[k] ((f i₀)^[m] x₀) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
  have d1 : dist z ((f i₀)^[m] ((f i₀)^[k] x₀)) < 2 * (η / 3) := by
    rw [← hfk_w₀, hcomm, hiso_k.dist_eq]
    calc dist w₀ ((f i₀)^[m] x₀)
        ≤ dist w₀ c + dist c ((f i₀)^[m] x₀) := dist_triangle _ _ _
      _ = dist w₀ c + dist ((f i₀)^[m] x₀) c := by rw [dist_comm c]
      _ < η / 3 + η / 3 := add_lt_add hw₀c (hmf c hct)
      _ = 2 * (η / 3) := by ring
  have d2 : dist ((f i₀)^[m] ((f i₀)^[k] x₀)) ((f i₀)^[m] x) < η / 3 := by
    rw [hiso_m.dist_eq]
    exact hk_dist
  calc dist z ((f i₀)^[m] x)
      ≤ dist z ((f i₀)^[m] ((f i₀)^[k] x₀)) + dist ((f i₀)^[m] ((f i₀)^[k] x₀)) ((f i₀)^[m] x) :=
        dist_triangle _ _ _
    _ ≤ 2 * (η / 3) + η / 3 := add_le_add d1.le d2.le
    _ = η := by ring

/-- Under reflexive covering and an isometry generator with dense forward orbit, the phase space
`X` is an attractor for `f` (`IsPhaseSpaceAttractor f`). -/
theorem isPhaseSpaceAttractor_of_reflexive_minimal_isometry (f : ι → X ≃ₜ X)
    (hrefl : ∀ x : X, x ∈ hutchinsonOpOfHomeo f {x})
    (i₀ : ι) (hiso : Isometry (f i₀)) {x₀ : X}
    (horb : DenseRange (fun m : ℕ ↦ (f i₀)^[m] x₀)) :
    IsPhaseSpaceAttractor f := by
  intro K
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_dense_of_reflexive_minimal_isometry f hrefl i₀ hiso horb
    (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  obtain ⟨x, hx⟩ := K.nonempty
  have hsub : (((hutchinsonOpOfHomeo f)^[n] {x} : NonemptyCompacts X) : Set X) ⊆
      (((hutchinsonOpOfHomeo f)^[n] K : NonemptyCompacts X) : Set X) :=
    hutchinsonOpOfHomeo_iterate_mono f n (NonemptyCompacts.singleton_le_iff.mpr hx)
  have hle : Metric.hausdorffDist
      (((hutchinsonOpOfHomeo f)^[n] K : NonemptyCompacts X) : Set X) Set.univ ≤ ε / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by linarith) ?_ ?_
    · intro a _
      exact ⟨a, Set.mem_univ a, by rw [dist_self]; linarith⟩
    · intro z _
      obtain ⟨w, hw, hzw⟩ := hN x n hn z
      exact ⟨w, hsub hw, hzw⟩
  linarith

/-- Under reflexive covering and an isometry generator with dense forward orbit, the Hutchinson
operator `F` is equicontinuous (`IsEquicontinuousOp (hutchinsonOpOfHomeo f)`). -/
theorem isEquicontinuousOp_of_reflexive_minimal_isometry (f : ι → X ≃ₜ X)
    (hrefl : ∀ x : X, x ∈ hutchinsonOpOfHomeo f {x})
    (i₀ : ι) (hiso : Isometry (f i₀)) {x₀ : X}
    (horb : DenseRange (fun m : ℕ ↦ (f i₀)^[m] x₀)) :
    IsEquicontinuousOp (hutchinsonOpOfHomeo f) :=
      isEquicontinuousOp_of_uniform_dense f
        (uniform_dense_of_reflexive_minimal_isometry f hrefl i₀ hiso horb)

omit [Fintype ι] [Nonempty ι] [MetricSpace X] [CompactSpace X] in
/-- Concatenation formula for `wordMap`: running `ω₁` for `m` steps followed by `ω₂` for `k`
steps equals `wordMap f ω₂ k (wordMap f ω₁ m x)`. -/
lemma wordMap_append [TopologicalSpace X] (f : ι → X ≃ₜ X)
    (ω₁ ω₂ : ℕ → ι) (m k : ℕ) (x : X) :
    wordMap f (fun j ↦ if j < m then ω₁ j else ω₂ (j - m)) (m + k) x =
      wordMap f ω₂ k (wordMap f ω₁ m x) := by
  induction k with
  | zero =>
      simp only [Nat.add_zero, wordMap_zero]
      have hcongr : ∀ (r : ℕ) (u v : ℕ → ι),
          (∀ j < r, u j = v j) → wordMap f u r x = wordMap f v r x := by
        intro r u v huv
        induction r with
        | zero => rfl
        | succ r ihr =>
            simp only [wordMap_succ]
            rw [huv r (Nat.lt_succ_self r), ihr (fun j hj ↦ huv j (Nat.lt_succ_of_lt hj))]
      exact hcongr m _ _ fun j hj ↦ by simp [hj]
  | succ k ih =>
      rw [← Nat.add_assoc, wordMap_succ, wordMap_succ, ← ih]
      have hlt : ¬ m + k < m := by omega
      simp [hlt]

omit [Fintype ι] [Nonempty ι] [MetricSpace X] [CompactSpace X] in
/-- Constant word `fun _ ↦ i` iterates `f i`. -/
lemma wordMap_const [TopologicalSpace X] (f : ι → X ≃ₜ X) (i : ι) (n : ℕ) (x : X) :
    wordMap f (fun _ ↦ i) n x = (f i)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordMap_succ, Function.iterate_succ_apply', ih]

/-- **Sarizadeh (2025), Theorem A (uniform density step):** If `f` is a minimal IFS on a compact
metric space `X` and `f i₀` has a locally contracting fixed point `p` (`dist (f i₀ y) p ≤ dist y p`
on `ball p r₀` for some `r₀ > 0`), then `F^n({x})` is uniformly `η`-dense in `X` for sufficiently
large `n`. -/
lemma uniform_dense_of_minimal_attracting_fixed_point (f : ι → X ≃ₜ X)
    (hmin : IsMinimalIFS f) (i₀ : ι) {p : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hstab : ∀ y : X, dist y p < r₀ → dist (f i₀ y) p ≤ dist y p) :
    ∀ η > 0, ∃ N : ℕ, ∀ x : X, ∀ n ≥ N,
      ∀ z : X, ∃ w ∈ (((hutchinsonOpOfHomeo f)^[n] {x} : NonemptyCompacts X) : Set X),
        dist z w ≤ η := by
  intro η hη
  have hη3 : 0 < η / 3 := by linarith
  obtain ⟨t, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun c : X ↦ Metric.ball c (η / 3)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hη3⟩)
  have hreach_c : ∀ c ∈ t, ∃ (k : ℕ) (ω : ℕ → ι), dist (wordMap f ω k p) c < η / 3 := by
    intro c _
    obtain ⟨y, hy_mem, hy_orb⟩ := (hmin p).inter_open_nonempty (Metric.ball c (η / 3))
      Metric.isOpen_ball ⟨c, Metric.mem_ball_self hη3⟩
    rcases hy_orb with ⟨k, ω, rfl⟩
    exact ⟨k, ω, Metric.mem_ball.mp hy_mem⟩
  choose kc ωc hkc_dist using hreach_c
  let Kmax : ℕ := t.attach.sup fun c ↦ kc c.1 c.2
  have hword_unif : ∃ δw > 0, ∀ u v : X, dist u v < δw → ∀ k ≤ Kmax, ∀ ω : ℕ → ι,
      dist (wordMap f ω k u) (wordMap f ω k v) < η / 3 := by
    have hfin : ∀ j : Fin (Kmax + 1), ∃ δj > 0, ∀ u v : X, dist u v < δj → ∀ ω : ℕ → ι,
        dist (wordMap f ω j.1 u) (wordMap f ω j.1 v) < η / 3 :=
      fun j ↦ exists_delta_wordMap_dist_lt f j.1 hη3
    choose δj hδj_pos hδj using hfin
    let δw : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
    have hδw_pos : 0 < δw := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j
    refine ⟨δw, hδw_pos, fun u v huv k hk ω ↦ ?_⟩
    let j : Fin (Kmax + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact hδj j u v (lt_of_lt_of_le huv (Finset.inf'_le δj (Finset.mem_univ j))) ω
  obtain ⟨δw, hδw_pos, hδw⟩ := hword_unif
  let r : ℝ := min r₀ δw
  have hr_pos : 0 < r := lt_min hr₀ hδw_pos
  have hiter_ball : ∀ (s : ℕ) {y : X}, dist y p < r → dist ((f i₀)^[s] y) p < r := by
    intro s
    induction s with
    | zero => intro y hy; simpa using hy
    | succ s ihs =>
        intro y hy
        rw [Function.iterate_succ_apply']
        have hsy : dist ((f i₀)^[s] y) p < r := ihs hy
        exact lt_of_le_of_lt (hstab _ (lt_of_lt_of_le hsy (min_le_left _ _))) hsy
  have hcov_x : ∀ x : X, ∃ (m : ℕ) (ω : ℕ → ι), wordMap f ω m x ∈ Metric.ball p r := by
    intro x
    obtain ⟨y, hy_ball, hy_orb⟩ := (hmin x).inter_open_nonempty (Metric.ball p r)
      Metric.isOpen_ball ⟨p, Metric.mem_ball_self hr_pos⟩
    rcases hy_orb with ⟨m, ω, rfl⟩
    exact ⟨m, ω, hy_ball⟩
  choose mx ωx hmx using hcov_x
  have hopen_pre : ∀ x : X, IsOpen ((wordMap f (ωx x) (mx x)) ⁻¹' Metric.ball p r) :=
    fun x ↦ Metric.isOpen_ball.preimage (continuous_wordMap f (ωx x) (mx x))
  obtain ⟨tx, htx⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x : X ↦ (wordMap f (ωx x) (mx x)) ⁻¹' Metric.ball p r)
    hopen_pre
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmx x⟩)
  let Mmax : ℕ := tx.attach.sup fun x ↦ mx x.1
  refine ⟨Mmax + Kmax, fun x n hn z ↦ ?_⟩
  have hx_cov := htx (Set.mem_univ x)
  simp only [Set.mem_iUnion, exists_prop, Set.mem_preimage, Metric.mem_ball] at hx_cov
  rcases hx_cov with ⟨x₁, hx₁t, hx₁_dist⟩
  have hz_cov := ht (Set.mem_univ z)
  simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hz_cov
  rcases hz_cov with ⟨c, hct, hzc⟩
  let m : ℕ := mx x₁
  let k : ℕ := kc c hct
  have hm_le : m ≤ Mmax := Finset.le_sup (f := fun u : {u // u ∈ tx} ↦ mx u.1)
    (Finset.mem_attach tx ⟨x₁, hx₁t⟩)
  have hk_le : k ≤ Kmax := Finset.le_sup (f := fun u : {u // u ∈ t} ↦ kc u.1 u.2)
    (Finset.mem_attach t ⟨c, hct⟩)
  have hmk_le : m + k ≤ n := by omega
  let s : ℕ := n - (m + k)
  have hsum : (m + s) + k = n := by omega
  let u₁ : X := wordMap f (ωx x₁) m x
  let u₂ : X := (f i₀)^[s] u₁
  have hu₂_dist : dist u₂ p < δw :=
    lt_of_lt_of_le (hiter_ball s hx₁_dist) (min_le_right _ _)
  let ω_mid : ℕ → ι := fun j ↦ if j < m then ωx x₁ j else i₀
  let ω_full : ℕ → ι := fun j ↦ if j < m + s then ω_mid j else ωc c hct (j - (m + s))
  have hw_eq : wordMap f ω_full n x = wordMap f (ωc c hct) k u₂ := by
    rw [← hsum, wordMap_append f ω_mid (ωc c hct) (m + s) k x]
    congr 1
    have hmid : wordMap f ω_mid (m + s) x = wordMap f (fun _ ↦ i₀) s u₁ :=
      wordMap_append f (ωx x₁) (fun _ ↦ i₀) m s x
    rw [hmid, wordMap_const]
  refine ⟨wordMap f ω_full n x, wordMap_mem_hutchinsonOp_iterate f ω_full n x, ?_⟩
  rw [hw_eq]
  have hclose : dist (wordMap f (ωc c hct) k u₂) (wordMap f (ωc c hct) k p) < η / 3 :=
    hδw u₂ p hu₂_dist k hk_le (ωc c hct)
  have hc_dist : dist (wordMap f (ωc c hct) k p) c < η / 3 := hkc_dist c hct
  calc dist z (wordMap f (ωc c hct) k u₂)
      ≤ dist z c + (dist c (wordMap f (ωc c hct) k p) +
          dist (wordMap f (ωc c hct) k p) (wordMap f (ωc c hct) k u₂)) := by
        linarith [dist_triangle z c (wordMap f (ωc c hct) k u₂),
          dist_triangle c (wordMap f (ωc c hct) k p) (wordMap f (ωc c hct) k u₂)]
    _ = dist z c + (dist (wordMap f (ωc c hct) k p) c +
          dist (wordMap f (ωc c hct) k u₂) (wordMap f (ωc c hct) k p)) := by
        rw [dist_comm c (wordMap f (ωc c hct) k p),
          dist_comm (wordMap f (ωc c hct) k p) (wordMap f (ωc c hct) k u₂)]
    _ ≤ η / 3 + (η / 3 + η / 3) :=
        add_le_add hzc.le (add_le_add hc_dist.le hclose.le)
    _ = η := by ring

/-- **Sarizadeh (2025), Theorem A (attractor part):** For a minimal IFS `f` on a compact metric
space `X` containing a generator `f i₀` with a locally contracting fixed point `p`, the phase
space `X` is an attractor (`IsPhaseSpaceAttractor f`). -/
theorem isPhaseSpaceAttractor_of_minimal_attracting_fixed_point (f : ι → X ≃ₜ X)
    (hmin : IsMinimalIFS f) (i₀ : ι) {p : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hstab : ∀ y : X, dist y p < r₀ → dist (f i₀ y) p ≤ dist y p) :
    IsPhaseSpaceAttractor f := by
  intro K
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_dense_of_minimal_attracting_fixed_point f hmin i₀ hr₀ hstab
    (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  obtain ⟨x, hx⟩ := K.nonempty
  have hsub : (((hutchinsonOpOfHomeo f)^[n] {x} : NonemptyCompacts X) : Set X) ⊆
      (((hutchinsonOpOfHomeo f)^[n] K : NonemptyCompacts X) : Set X) :=
    hutchinsonOpOfHomeo_iterate_mono f n (NonemptyCompacts.singleton_le_iff.mpr hx)
  have hle : Metric.hausdorffDist
      (((hutchinsonOpOfHomeo f)^[n] K : NonemptyCompacts X) : Set X) Set.univ ≤ ε / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by linarith) ?_ ?_
    · intro a _
      exact ⟨a, Set.mem_univ a, by rw [dist_self]; linarith⟩
    · intro z _
      obtain ⟨w, hw, hzw⟩ := hN x n hn z
      exact ⟨w, hsub hw, hzw⟩
  linarith

/-- **Sarizadeh (2025), Theorem A (equicontinuity part):** For a minimal IFS `f` on a compact
metric space `X` containing a generator `f i₀` with a locally contracting fixed point `p`, the
Hutchinson operator `F` is equicontinuous (`IsEquicontinuousOp (hutchinsonOpOfHomeo f)`). -/
theorem isEquicontinuousOp_of_minimal_attracting_fixed_point (f : ι → X ≃ₜ X)
    (hmin : IsMinimalIFS f) (i₀ : ι) {p : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hstab : ∀ y : X, dist y p < r₀ → dist (f i₀ y) p ≤ dist y p) :
    IsEquicontinuousOp (hutchinsonOpOfHomeo f) :=
  isEquicontinuousOp_of_uniform_dense f
    (uniform_dense_of_minimal_attracting_fixed_point f hmin i₀ hr₀ hstab)

end EquicontinuityCriteria

end Papers.arxiv_2601_18530

