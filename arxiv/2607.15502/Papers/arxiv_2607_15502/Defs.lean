module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "Sharp Bounds for Discrete
   Cube Skeletons", arXiv:2607.15502v2, https://arxiv.org/abs/2607.15502. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Cube Skeleta, Extremal Carrier Cardinality, and Scaling Exponents

This module formalizes the core combinatorial objects, extremal carrier cardinality function,
and scaling exponents for filled axis-parallel discrete cube skeleta in $\mathbb{Z}^n$ under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.15502».discreteCubeSkeleton`: the filled discrete $k$-skeleton
  $\mathcal{S}_k(x, r) \subseteq \mathbb{Z}^n$ centered at $x$ with half-side $r$, together with
  membership characterizations, nonemptiness, vertex ($k = 0$) and cube-boundary ($k = n - 1$)
  specializations, and the planar square-boundary cardinality $|\mathcal{S}_1(x, r)| = 8r$.
* `Papers.«arxiv-2607.15502».minSkeletonCard`: the minimum cardinality $F_{n,k}(N)$ of a finite
  carrier $B \subseteq \mathbb{Z}^n$ containing $\mathcal{S}_k(x, r_x)$ for some $N$-element set
  $S \subseteq \mathbb{Z}^n$ and positive integer radii $r_x \ge 1$, together with attainment and
  order-characterization lemmas.
* `Papers.«arxiv-2607.15502».vertexExponent`, `Papers.«arxiv-2607.15502».cofactorExponent`,
  `Papers.«arxiv-2607.15502».skeletonExponent`: the scaling exponents $\alpha = (2n - 1)/(2n)$,
  $\gamma = (n - k)(2n - 1)/(2n^2)$, and $\beta = 1 - (n - k)/(2n^2)$, together with positivity,
  the inductive balance identity $\beta = \gamma + k/n < 1$, and $\beta(2, 1) = 7/8$.

## Source correspondence

In `main.tex` (`arXiv:2607.15502v2`):
* Section 1, definition of $\mathcal{S}_k(x, r)$:
  `discreteCubeSkeleton`, `mem_discreteCubeSkeleton`, `mem_discreteCubeSkeleton_zero`,
  `card_discreteCubeSkeleton_zero`, `mem_discreteCubeSkeleton_pred`.
* Section 1, definition of $F_{n,k}(N)$:
  `minSkeletonCard`, `exists_admissible_eq_minSkeletonCard`, `minSkeletonCard_le`,
  `minSkeletonCard_le_of_card_eq`, `le_minSkeletonCard_iff`.
* Section 1, planar square-boundary observation following `\label{thm:main}`:
  `card_discreteCubeSkeleton_two_one`.
* Section 4, scaling exponents $\gamma$ and $\beta = \gamma + k/n = 1 - (n - k)/(2n^2) < 1$:
  `vertexExponent`, `cofactorExponent`, `skeletonExponent`,
  `skeletonExponent_eq_cofactorExponent_add`, `skeletonExponent_lt_one`, `skeletonExponent_pos`,
  `skeletonExponent_two_one`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15502

/-! ### Filled discrete $k$-skeleta -/

/-- The filled axis-parallel discrete `k`-skeleton centered at `x : Fin n → ℤ` with nonnegative
integer half-side `r`, consisting of all lattice points `y : Fin n → ℤ` satisfying
`|y j - x j| ≤ r` on some `k`-element coordinate subset `J` and `|y i - x i| = r` outside `J`. -/
def discreteCubeSkeleton {n : ℕ} (k : ℕ) (x : Fin n → ℤ) (r : ℕ) : Finset (Fin n → ℤ) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun J ↦
    Fintype.piFinset fun i : Fin n ↦
      if i ∈ J then Finset.Icc (x i - (r : ℤ)) (x i + (r : ℤ))
      else ({x i - (r : ℤ), x i + (r : ℤ)} : Finset ℤ)

/-- Unfolding identity for `discreteCubeSkeleton` as a union of coordinate-product finsets over all
`k`-element subsets of `Fin n`. -/
theorem discreteCubeSkeleton_def {n : ℕ} (k : ℕ) (x : Fin n → ℤ) (r : ℕ) :
    discreteCubeSkeleton k x r =
      ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun J ↦
        Fintype.piFinset fun i : Fin n ↦
          if i ∈ J then Finset.Icc (x i - (r : ℤ)) (x i + (r : ℤ))
          else ({x i - (r : ℤ), x i + (r : ℤ)} : Finset ℤ) :=
  rfl

private theorem mem_Icc_sub_add_iff {a b : ℤ} {r : ℕ} :
    b ∈ Finset.Icc (a - (r : ℤ)) (a + (r : ℤ)) ↔ |b - a| ≤ (r : ℤ) := by
  rw [Finset.mem_Icc, abs_le]
  omega

private theorem mem_pair_sub_add_iff {a b : ℤ} {r : ℕ} :
    b ∈ ({a - (r : ℤ), a + (r : ℤ)} : Finset ℤ) ↔ |b - a| = (r : ℤ) := by
  rw [Finset.mem_insert, Finset.mem_singleton, abs_eq (Int.natCast_nonneg r)]
  omega

/-- A lattice point `y` belongs to `discreteCubeSkeleton k x r` if and only if there is a
`k`-element set `J` of coordinates on which `|y j - x j| ≤ r` while `|y i - x i| = r` on all
remaining coordinates. -/
@[simp, grind =]
theorem mem_discreteCubeSkeleton {n k : ℕ} {x y : Fin n → ℤ} {r : ℕ} :
    y ∈ discreteCubeSkeleton k x r ↔
      ∃ J : Finset (Fin n), J.card = k ∧
        (∀ j ∈ J, |y j - x j| ≤ (r : ℤ)) ∧
        ∀ i : Fin n, i ∉ J → |y i - x i| = (r : ℤ) := by
  rw [discreteCubeSkeleton_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨J, hJ, hy⟩
    rw [Finset.mem_powersetCard] at hJ
    rw [Fintype.mem_piFinset] at hy
    refine ⟨J, hJ.2, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · have hj' := hy j
      simp only [hj, ↓reduceIte] at hj'
      exact mem_Icc_sub_add_iff.mp hj'
    · have hi' := hy i
      simp only [hi, ↓reduceIte] at hi'
      exact mem_pair_sub_add_iff.mp hi'
  · rintro ⟨J, hJcard, hle, heq⟩
    refine ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · exact mem_Icc_sub_add_iff.mpr (hle i hi)
    · exact mem_pair_sub_add_iff.mpr (heq i hi)

/-- Every lattice point in `discreteCubeSkeleton k x r` lies within `ℓ∞`-distance `r` of the
center `x` in every coordinate. -/
theorem abs_sub_le_of_mem_discreteCubeSkeleton {n k : ℕ} {x y : Fin n → ℤ} {r : ℕ}
    (hy : y ∈ discreteCubeSkeleton k x r) (i : Fin n) :
    |y i - x i| ≤ (r : ℤ) := by
  rcases mem_discreteCubeSkeleton.mp hy with ⟨J, _, hle, heq⟩
  by_cases hi : i ∈ J
  · exact hle i hi
  · exact (heq i hi).le

/-- Whenever `k ≤ n`, the discrete `k`-skeleton `discreteCubeSkeleton k x r` is nonempty. -/
theorem discreteCubeSkeleton_nonempty {n k : ℕ} (hkn : k ≤ n) (x : Fin n → ℤ) (r : ℕ) :
    (discreteCubeSkeleton k x r).Nonempty := by
  have hcard : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hkn
  obtain ⟨J, -, hJcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨fun j ↦ x j + (r : ℤ), mem_discreteCubeSkeleton.mpr ⟨J, hJcard, ?_, ?_⟩⟩
  · intro j _
    simp
  · intro i _
    simp [abs_of_nonneg (Int.natCast_nonneg r)]

/-- At `k = 0`, `discreteCubeSkeleton 0 x r` is the vertex set of points satisfying
`|y i - x i| = r` in every coordinate. -/
theorem mem_discreteCubeSkeleton_zero {n : ℕ} {x y : Fin n → ℤ} {r : ℕ} :
    y ∈ discreteCubeSkeleton 0 x r ↔ ∀ i : Fin n, |y i - x i| = (r : ℤ) := by
  rw [mem_discreteCubeSkeleton]
  constructor
  · rintro ⟨J, hJ, -, heq⟩ i
    rw [Finset.card_eq_zero] at hJ
    subst hJ
    exact heq i (Finset.notMem_empty i)
  · intro hy
    exact ⟨∅, Finset.card_empty, fun _ hj ↦ (Finset.notMem_empty _ hj).elim, fun i _ ↦ hy i⟩

private theorem card_pair_sub_add (a : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    ({a - (r : ℤ), a + (r : ℤ)} : Finset ℤ).card = 2 :=
  Finset.card_pair (by omega)

/-- For positive integer half-side `1 ≤ r`, the vertex set `discreteCubeSkeleton 0 x r` in
`ℤⁿ` has cardinality `2 ^ n`. -/
theorem card_discreteCubeSkeleton_zero {n : ℕ} (x : Fin n → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    (discreteCubeSkeleton 0 x r).card = 2 ^ n := by
  have h0 : discreteCubeSkeleton 0 x r =
      Fintype.piFinset fun i : Fin n ↦ ({x i - (r : ℤ), x i + (r : ℤ)} : Finset ℤ) := by
    ext y
    simp_rw [mem_discreteCubeSkeleton_zero, Fintype.mem_piFinset, mem_pair_sub_add_iff]
  rw [h0, Fintype.card_piFinset]
  simp [card_pair_sub_add _ hr]

/-- For `1 ≤ n`, `discreteCubeSkeleton (n - 1) x r` is the lattice cube boundary consisting of
points with `|y j - x j| ≤ r` in every coordinate and `|y i - x i| = r` in at least one
coordinate. -/
theorem mem_discreteCubeSkeleton_pred {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → ℤ} {r : ℕ} :
    y ∈ discreteCubeSkeleton (n - 1) x r ↔
      (∀ j : Fin n, |y j - x j| ≤ (r : ℤ)) ∧ ∃ i : Fin n, |y i - x i| = (r : ℤ) := by
  constructor
  · intro hy
    refine ⟨abs_sub_le_of_mem_discreteCubeSkeleton hy, ?_⟩
    rcases mem_discreteCubeSkeleton.mp hy with ⟨J, hJ, -, heq⟩
    have hlt : J.card < (Finset.univ : Finset (Fin n)).card := by
      rw [hJ, Finset.card_fin]
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨i, heq i hi⟩
  · rintro ⟨hle, i₀, hi₀⟩
    refine mem_discreteCubeSkeleton.mpr ⟨Finset.univ.erase i₀, ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    · exact fun j _ ↦ hle j
    · intro i hi
      have hii₀ : i = i₀ := by
        by_contra hne
        exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
      exact hii₀ ▸ hi₀

/-! ### Planar square boundary cardinality -/

/-- For positive integer half-side `1 ≤ r`, the boundary `discreteCubeSkeleton 1 x r` of a planar
axis-parallel lattice square centered at `x : Fin 2 → ℤ` has `8 * r` lattice points. -/
theorem card_discreteCubeSkeleton_two_one (x : Fin 2 → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    (discreteCubeSkeleton 1 x r).card = 8 * r := by
  let F : Finset (Fin 2) → Finset (Fin 2 → ℤ) := fun J ↦
    Fintype.piFinset fun i : Fin 2 ↦
      if i ∈ J then Finset.Icc (x i - (r : ℤ)) (x i + (r : ℤ))
      else ({x i - (r : ℤ), x i + (r : ℤ)} : Finset ℤ)
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by
    ext J
    rw [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.subset_univ, true_and, Finset.card_eq_one, Fin.exists_fin_two]
  have hunion : discreteCubeSkeleton 1 x r = F {0} ∪ F {1} := by
    ext y
    simp only [discreteCubeSkeleton_def, hpow, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Finset.mem_union]
    rfl
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hF0 : (F {0}).card = (2 * r + 1) * 2 := by
    rw [Fintype.card_piFinset, huniv, Finset.prod_pair hne01]
    have h01 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    simp [h01, card_pair_sub_add _ hr]
    omega
  have hF1 : (F {1}).card = 2 * (2 * r + 1) := by
    rw [Fintype.card_piFinset, huniv, Finset.prod_pair hne01]
    have h10 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    simp [h10, card_pair_sub_add _ hr]
    omega
  have hinter : F {0} ∩ F {1} = discreteCubeSkeleton 0 x r := by
    ext y
    rw [Finset.mem_inter, mem_discreteCubeSkeleton_zero, Fin.forall_fin_two]
    simp only [F, Fintype.mem_piFinset, Fin.forall_fin_two, Finset.mem_singleton, Fin.isValue]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h01, hne01, mem_Icc_sub_add_iff, mem_pair_sub_add_iff]
    omega
  have hcard_inter : (F {0} ∩ F {1}).card = 4 := by
    rw [hinter, card_discreteCubeSkeleton_zero x hr]
    rfl
  have hsum := Finset.card_union_add_card_inter (F {0}) (F {1})
  rw [← hunion, hcard_inter, hF0, hF1] at hsum
  omega

/-! ### Extremal carrier cardinality $F_{n,k}(N)$ -/

/-- The minimum cardinality `minSkeletonCard n k N` of a finite carrier `B ⊆ ℤⁿ` containing a
filled discrete `k`-skeleton `discreteCubeSkeleton k x (r x)` of positive integer half-side
`1 ≤ r x` around every center `x` of some `N`-element set `S ⊆ ℤⁿ`. -/
noncomputable def minSkeletonCard (n k N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (B S : Finset (Fin n → ℤ)) (r : (Fin n → ℤ) → ℕ),
    S.card = N ∧ (∀ x ∈ S, 1 ≤ r x) ∧
    (∀ x ∈ S, discreteCubeSkeleton k x (r x) ⊆ B) ∧ B.card = m}

/-- Unfolding identity for `minSkeletonCard`. -/
theorem minSkeletonCard_def (n k N : ℕ) :
    minSkeletonCard n k N =
      sInf {m : ℕ | ∃ (B S : Finset (Fin n → ℤ)) (r : (Fin n → ℤ) → ℕ),
        S.card = N ∧ (∀ x ∈ S, 1 ≤ r x) ∧
        (∀ x ∈ S, discreteCubeSkeleton k x (r x) ⊆ B) ∧ B.card = m} :=
  rfl

/-- In positive ambient dimension `1 ≤ n`, the infimum `minSkeletonCard n k N` is attained by an
admissible pair `(B, S)` with `S.card = N` and positive integer radii `r`. -/
theorem exists_admissible_eq_minSkeletonCard {n : ℕ} (hn : 1 ≤ n) (k N : ℕ) :
    ∃ (B S : Finset (Fin n → ℤ)) (r : (Fin n → ℤ) → ℕ),
      S.card = N ∧ (∀ x ∈ S, 1 ≤ r x) ∧
      (∀ x ∈ S, discreteCubeSkeleton k x (r x) ⊆ B) ∧ B.card = minSkeletonCard n k N := by
  let i₀ : Fin n := ⟨0, hn⟩
  let emb : ℕ ↪ Fin n → ℤ :=
    ⟨fun m _ ↦ (m : ℤ), fun a b hab ↦ Int.ofNat.inj (congr_fun hab i₀)⟩
  let S₀ : Finset (Fin n → ℤ) := (Finset.range N).map emb
  let B₀ : Finset (Fin n → ℤ) := S₀.biUnion fun x ↦ discreteCubeSkeleton k x 1
  have hne : {m : ℕ | ∃ (B S : Finset (Fin n → ℤ)) (r : (Fin n → ℤ) → ℕ),
      S.card = N ∧ (∀ x ∈ S, 1 ≤ r x) ∧
      (∀ x ∈ S, discreteCubeSkeleton k x (r x) ⊆ B) ∧ B.card = m}.Nonempty :=
    ⟨B₀.card, B₀, S₀, fun _ ↦ 1, by simp [S₀], fun _ _ ↦ le_rfl,
      fun _ hx ↦ Finset.subset_biUnion_of_mem (fun y ↦ discreteCubeSkeleton k y 1) hx, rfl⟩
  exact Nat.sInf_mem hne

/-- Any finite carrier `B` containing `discreteCubeSkeleton k x (r x)` with `1 ≤ r x` for all
`x ∈ S` has cardinality at least `minSkeletonCard n k S.card`. -/
theorem minSkeletonCard_le {n k : ℕ} {B S : Finset (Fin n → ℤ)} {r : (Fin n → ℤ) → ℕ}
    (hr : ∀ x ∈ S, 1 ≤ r x) (hB : ∀ x ∈ S, discreteCubeSkeleton k x (r x) ⊆ B) :
    minSkeletonCard n k S.card ≤ B.card :=
  Nat.sInf_le ⟨B, S, r, rfl, hr, hB, rfl⟩

/-- Any finite carrier `B` containing `discreteCubeSkeleton k x (r x)` with `1 ≤ r x` for all
`x ∈ S`, where `S.card = N`, has cardinality at least `minSkeletonCard n k N`. -/
theorem minSkeletonCard_le_of_card_eq {n k N : ℕ} {B S : Finset (Fin n → ℤ)}
    {r : (Fin n → ℤ) → ℕ} (hS : S.card = N) (hr : ∀ x ∈ S, 1 ≤ r x)
    (hB : ∀ x ∈ S, discreteCubeSkeleton k x (r x) ⊆ B) :
    minSkeletonCard n k N ≤ B.card :=
  Nat.sInf_le ⟨B, S, r, hS, hr, hB, rfl⟩

/-- In positive ambient dimension `1 ≤ n`, a natural number `m` is at most `minSkeletonCard n k N`
if and only if `m ≤ B.card` for every admissible configuration `(B, S, r)` with `S.card = N`. -/
theorem le_minSkeletonCard_iff {n : ℕ} (hn : 1 ≤ n) {k N m : ℕ} :
    m ≤ minSkeletonCard n k N ↔
      ∀ (B S : Finset (Fin n → ℤ)) (r : (Fin n → ℤ) → ℕ),
        S.card = N → (∀ x ∈ S, 1 ≤ r x) →
        (∀ x ∈ S, discreteCubeSkeleton k x (r x) ⊆ B) → m ≤ B.card := by
  constructor
  · intro hm B S r hS hr hB
    exact hm.trans (minSkeletonCard_le_of_card_eq hS hr hB)
  · intro h
    obtain ⟨B, S, r, hS, hr, hB, hcard⟩ := exists_admissible_eq_minSkeletonCard hn k N
    rw [← hcard]
    exact h B S r hS hr hB

/-! ### Scaling exponents and inductive balance identity -/

/-- The cube-vertex completion exponent `(2n - 1) / (2n)` in ambient dimension `n`. -/
noncomputable def vertexExponent (n : ℕ) : ℝ := (2 * (n : ℝ) - 1) / (2 * (n : ℝ))

/-- Unfolding identity for `vertexExponent`. -/
theorem vertexExponent_def (n : ℕ) :
    vertexExponent n = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) :=
  rfl

/-- For `1 ≤ n`, the cube-vertex exponent `vertexExponent n` is strictly positive. -/
theorem vertexExponent_pos {n : ℕ} (hn : 1 ≤ n) : 0 < vertexExponent n := by
  rw [vertexExponent_def]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact div_pos (by linarith) (by linarith)

/-- The normal cofactor exponent `((n - k)(2n - 1)) / (2n^2)` for `k`-skeleta in dimension `n`. -/
noncomputable def cofactorExponent (n k : ℕ) : ℝ :=
  ((n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)

/-- Unfolding identity for `cofactorExponent`. -/
theorem cofactorExponent_def (n k : ℕ) :
    cofactorExponent n k = ((n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) :=
  rfl

/-- For `k < n`, the normal cofactor exponent `cofactorExponent n k` is strictly positive. -/
theorem cofactorExponent_pos {n k : ℕ} (hkn : k < n) : 0 < cofactorExponent n k := by
  rw [cofactorExponent_def]
  have hkn' : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hnum : 0 < ((n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  have hden : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  exact div_pos hnum hden

/-- The endpoint cardinality exponent `1 - (n - k) / (2n^2)` for discrete `k`-skeleta in
dimension `n`. -/
noncomputable def skeletonExponent (n k : ℕ) : ℝ :=
  1 - ((n : ℝ) - (k : ℝ)) / (2 * (n : ℝ) ^ 2)

/-- Unfolding identity for `skeletonExponent`. -/
theorem skeletonExponent_def (n k : ℕ) :
    skeletonExponent n k = 1 - ((n : ℝ) - (k : ℝ)) / (2 * (n : ℝ) ^ 2) :=
  rfl

/-- For `k < n`, the endpoint exponent decomposes as
`skeletonExponent n k = cofactorExponent n k + k / n`. -/
theorem skeletonExponent_eq_cofactorExponent_add {n k : ℕ} (hkn : k < n) :
    skeletonExponent n k = cofactorExponent n k + (k : ℝ) / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [skeletonExponent_def, cofactorExponent_def]
  field_simp [hn]
  ring

/-- For `k < n`, the endpoint exponent `skeletonExponent n k` is strictly less than `1`. -/
theorem skeletonExponent_lt_one {n k : ℕ} (hkn : k < n) : skeletonExponent n k < 1 := by
  rw [skeletonExponent_def]
  have hkn' : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac : 0 < ((n : ℝ) - (k : ℝ)) / (2 * (n : ℝ) ^ 2) :=
    div_pos (by linarith) (by positivity)
  linarith

/-- For `k < n`, the endpoint exponent `skeletonExponent n k` is strictly positive. -/
theorem skeletonExponent_pos {n k : ℕ} (hkn : k < n) : 0 < skeletonExponent n k := by
  rw [skeletonExponent_eq_cofactorExponent_add hkn]
  exact add_pos_of_pos_of_nonneg (cofactorExponent_pos hkn) (by positivity)

/-- For planar square boundaries (`n = 2`, `k = 1`), the endpoint exponent equals `7 / 8`. -/
@[simp, grind =]
theorem skeletonExponent_two_one : skeletonExponent 2 1 = 7 / 8 := by
  rw [skeletonExponent_def]
  norm_num

end Papers.arxiv_2607_15502
