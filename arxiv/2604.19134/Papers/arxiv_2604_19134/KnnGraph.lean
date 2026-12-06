module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2604_19134.Asymptotics
public import Papers.arxiv_2604_19134.CyclePathSearch
public import Papers.arxiv_2604_19134.SpectralLifting

/-!
# Complete Bipartite Graph $K_{n,n}$, Arc-Transitivity, and Discriminant Entries

Formalizes the canonical graph model $K_{n,n} = \mathrm{completeBipartiteGraph}\ (\mathrm{Fin}\ n)\
(\mathrm{Fin}\ n)$, its degree, symmetric arc count $|\mathcal{A}(K_{n,n})| = 2n^2 = \Theta(n^2)$,
quadratic speedup $t^*(n) = \Theta(\sqrt{|\mathcal{A}(K_{n,n})|})$, arc-transitivity (Corollary 3.5
applied to $K_{n,n}$), and the entrywise discriminant matrix $T_{\sigma_a}$ formulas from Section 5
of Sho Kubota and Kiyoto Yoshino, *Arc search in graphs via Szegedy walks* (`arXiv:2604.19134v1`,
`main_02.tex`).

## Main declarations

- **Complete bipartite graph $K_{n,n}$**: `knnGraph`, `knnGraph_def`, `knnGraph_adj`,
  `instDecidableRelKnnGraphAdj`, `knnGraph_degree`, `card_dart_knnGraph`,
  `isSameOrder_card_dart_knnGraph`, `isTheta_card_dart_knnGraph`,
  `isSameOrder_knnMeasurementTime_sqrt_card_dart`, `isTheta_knnMeasurementTime_sqrt_card_dart`.
- **Symmetry and arc-transitivity**: `knnCongrIso`, `knnCommIso`, `knnGraph_dart_cases`,
  `isArcTransitive_knnGraph`, `isSArcTransitive_knnGraph_one`,
  `knnGraph_norm_sq_szegedyWalk_singleArcSign_eq`.
- **Marked-arc endpoint projections and summation helpers**: `knnDartLeft`, `knnDartRight`,
  `knnDartLeft_knnDartRight_cases`, `inl_eq_fst_or_snd_iff`, `inr_eq_fst_or_snd_iff`,
  `sum_fin_ite_eq_real`, `sum_fin_ite_eq_complex`.
- **Discriminant matrix entries on $K_{n,n}$**: `discriminantMatrix_knnGraph_inl_inr`,
  `discriminantMatrix_knnGraph_inr_inl`, `discriminantMatrix_knnGraph_inl_inl`,
  `discriminantMatrix_knnGraph_inr_inr`, `discriminantMatrix_knnGraph_mulVec_template`.

## Source correspondence

- Section 5 (`main_02.tex`, lines 656–738) and Section 5.3 (`main_02.tex`, line 1170):
  arc-transitivity of $K_{n,n}$, entrywise structure of $T_{\sigma_a}$, and
  $|\mathcal{A}(K_{n,n})| = 2n^2 = \Theta(n^2)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Finset Matrix Filter Topology Asymptotics SimpleGraph

/-! ### 1. Complete Bipartite Graph $K_{n,n}$, Degree, Dart Count, and Symmetry -/

section KnnGraph

/-- The complete bipartite graph $K_{n,n}$ on vertex set `Fin n ⊕ Fin n` with equal partite sets of
size `n`. -/
@[nolint defsWithUnderscore]
def knnGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) :=
  completeBipartiteGraph (Fin n) (Fin n)

/-- Definitional expansion of `knnGraph`. -/
theorem knnGraph_def (n : ℕ) : knnGraph n = completeBipartiteGraph (Fin n) (Fin n) := by rfl

/-- Adjacency characterization for `knnGraph n`. -/
theorem knnGraph_adj (n : ℕ) (x y : Fin n ⊕ Fin n) :
    (knnGraph n).Adj x y ↔ (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by rfl

/-- Decidable adjacency instance for `knnGraph n`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelKnnGraphAdj (n : ℕ) : DecidableRel (knnGraph n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)))

@[simp]
theorem knnGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (knnGraph n).Adj (Sum.inl i) (Sum.inr j) := Or.inl ⟨rfl, rfl⟩

@[simp]
theorem knnGraph_adj_inr_inl (n : ℕ) (j i : Fin n) :
    (knnGraph n).Adj (Sum.inr j) (Sum.inl i) := Or.inr ⟨rfl, rfl⟩

@[simp]
theorem not_knnGraph_adj_inl_inl (n : ℕ) (i₁ i₂ : Fin n) :
    ¬(knnGraph n).Adj (Sum.inl i₁) (Sum.inl i₂) := by
  rw [knnGraph_adj]
  simp

@[simp]
theorem not_knnGraph_adj_inr_inr (n : ℕ) (j₁ j₂ : Fin n) :
    ¬(knnGraph n).Adj (Sum.inr j₁) (Sum.inr j₂) := by
  rw [knnGraph_adj]
  simp

/-- Every vertex of $K_{n,n}$ has degree `n`. -/
@[simp, grind =]
theorem knnGraph_degree (n : ℕ) (x : Fin n ⊕ Fin n) : (knnGraph n).degree x = n := by
  rw [← (knnGraph n).card_neighborFinset_eq_degree]
  cases x with
  | inl i =>
    have h : (knnGraph n).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext y; cases y <;> simp [mem_neighborFinset]
    rw [h, Finset.card_map, Finset.card_fin]
  | inr j =>
    have h : (knnGraph n).neighborFinset (Sum.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext y; cases y <;> simp [mem_neighborFinset]
    rw [h, Finset.card_map, Finset.card_fin]

/-- The number of symmetric arcs of $K_{n,n}$ is $|\mathcal{A}(K_{n,n})| = 2n^2$. -/
@[simp, grind =]
theorem card_dart_knnGraph (n : ℕ) : Fintype.card (knnGraph n).Dart = 2 * n ^ 2 := by
  rw [card_dart_eq_sum_degree (knnGraph n)]
  simp only [knnGraph_degree, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- The number of symmetric arcs $|\mathcal{A}(K_{n,n})| = 2n^2$ has asymptotic order $\Theta(n^2)$
in the sense of `IsSameOrder`. -/
theorem isSameOrder_card_dart_knnGraph :
    IsSameOrder (fun n : ℕ ↦ (Fintype.card (knnGraph n).Dart : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [isSameOrder_iff]
  refine ⟨Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩,
    1, by omega, 2, by norm_num, 2, by norm_num, fun n _ ↦ ?_⟩
  · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [card_dart_knnGraph, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    exact ⟨by positivity, by positivity⟩
  · rw [card_dart_knnGraph, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    exact ⟨le_rfl, le_rfl⟩

/-- The number of symmetric arcs $|\mathcal{A}(K_{n,n})| = 2n^2$ satisfies
$|\mathcal{A}(K_{n,n})| = \Theta(n^2)$ along `Filter.atTop`. -/
theorem isTheta_card_dart_knnGraph :
    (fun n : ℕ ↦ (Fintype.card (knnGraph n).Dart : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  isSameOrder_card_dart_knnGraph.isTheta

/-- Quadratic speedup on $K_{n,n}$: the measurement time $t^*(n)$ has asymptotic order
$\Theta(\sqrt{|\mathcal{A}(K_{n,n})|})$ in the sense of `IsSameOrder`. -/
theorem isSameOrder_knnMeasurementTime_sqrt_card_dart :
    IsSameOrder (fun n : ℕ ↦ (knnMeasurementTime n : ℝ))
      (fun n : ℕ ↦ Real.sqrt (Fintype.card (knnGraph n).Dart : ℝ)) := by
  refine isSameOrder_knnMeasurementTime.trans ?_
  rw [isSameOrder_iff]
  refine ⟨Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩,
    1, by omega, 1 / Real.sqrt 2, by positivity, 1 / Real.sqrt 2, by positivity, fun n _ ↦ ?_⟩
  · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [card_dart_knnGraph, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    exact ⟨hn', Real.sqrt_pos.mpr (by positivity)⟩
  · have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have heq : (1 / Real.sqrt 2) * Real.sqrt (Fintype.card (knnGraph n).Dart : ℝ) = (n : ℝ) := by
      rw [card_dart_knnGraph, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hnn]
      have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp
    rw [heq]
    exact ⟨le_rfl, le_rfl⟩

/-- Quadratic speedup on $K_{n,n}$ in Mathlib's `Asymptotics.IsTheta` sense:
$t^*(n) = \Theta(\sqrt{|\mathcal{A}(K_{n,n})|})$ along `Filter.atTop`. -/
theorem isTheta_knnMeasurementTime_sqrt_card_dart :
    (fun n : ℕ ↦ (knnMeasurementTime n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt (Fintype.card (knnGraph n).Dart : ℝ)) :=
  isSameOrder_knnMeasurementTime_sqrt_card_dart.isTheta

/-- Automorphism of $K_{n,n}$ induced by independent permutations `π₁, π₂ : Equiv.Perm (Fin n)` of
the two partite sets. -/
@[nolint defsWithUnderscore]
def knnCongrIso {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) : knnGraph n ≃g knnGraph n where
  toEquiv := Equiv.sumCongr π₁ π₂
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [knnGraph_adj]

/-- Automorphism of $K_{n,n}$ swapping the two partite sets via `Equiv.sumComm`. -/
@[nolint defsWithUnderscore]
def knnCommIso (n : ℕ) : knnGraph n ≃g knnGraph n where
  toEquiv := Equiv.sumComm (Fin n) (Fin n)
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [knnGraph_adj]

/-- For every arc `a : (knnGraph n).Dart`, either `a` goes from the left partite set to the right
partite set or from the right partite set to the left partite set. -/
theorem knnGraph_dart_cases {n : ℕ} (a : (knnGraph n).Dart) :
    (∃ i j : Fin n, a.fst = Sum.inl i ∧ a.snd = Sum.inr j) ∨
      (∃ j i : Fin n, a.fst = Sum.inr j ∧ a.snd = Sum.inl i) := by
  rcases a with ⟨⟨i | j, i' | j'⟩, hadj⟩
  · exact False.elim (not_knnGraph_adj_inl_inl n i i' hadj)
  · exact Or.inl ⟨i, j', rfl, rfl⟩
  · exact Or.inr ⟨j, i', rfl, rfl⟩
  · exact False.elim (not_knnGraph_adj_inr_inr n j j' hadj)

private lemma exists_knnGraph_aut_dartEquiv_inl_inr {n : ℕ} (i₀ j₀ : Fin n)
    (a : (knnGraph n).Dart) :
    ∃ g : knnGraph n ≃g knnGraph n,
      g.dartEquiv ⟨(Sum.inl i₀, Sum.inr j₀), by simp⟩ = a := by
  rcases knnGraph_dart_cases a with ⟨i, j, hfst, hsnd⟩ | ⟨j, i, hfst, hsnd⟩
  · refine ⟨knnCongrIso (Equiv.swap i₀ i) (Equiv.swap j₀ j), Dart.ext _ _ (Prod.ext ?_ ?_)⟩
    · change Sum.inl (Equiv.swap i₀ i i₀) = a.fst; rw [Equiv.swap_apply_left, hfst]
    · change Sum.inr (Equiv.swap j₀ j j₀) = a.snd; rw [Equiv.swap_apply_left, hsnd]
  · refine ⟨(knnCommIso n).comp (knnCongrIso (Equiv.swap i₀ j) (Equiv.swap j₀ i)),
      Dart.ext _ _ (Prod.ext ?_ ?_)⟩
    · change Sum.inr (Equiv.swap i₀ j i₀) = a.fst; rw [Equiv.swap_apply_left, hfst]
    · change Sum.inl (Equiv.swap j₀ i j₀) = a.snd; rw [Equiv.swap_apply_left, hsnd]

/-- The complete bipartite graph $K_{n,n}$ (`1 ≤ n`) with equal partite sets is arc-transitive. -/
theorem isArcTransitive_knnGraph {n : ℕ} (hn : 1 ≤ n) : IsArcTransitive (knnGraph n) := by
  rw [isArcTransitive_iff_exists_dartEquiv]
  refine ⟨⟨⟨(Sum.inl ⟨0, hn⟩, Sum.inr ⟨0, hn⟩), by simp⟩⟩, fun a b ↦ ?_⟩
  rcases knnGraph_dart_cases a with ⟨i₀, j₀, _, _⟩ | ⟨j₀, i₀, _, _⟩
  all_goals
    obtain ⟨g₁, hg₁⟩ := exists_knnGraph_aut_dartEquiv_inl_inr i₀ j₀ a
    obtain ⟨g₂, hg₂⟩ := exists_knnGraph_aut_dartEquiv_inl_inr i₀ j₀ b
    refine ⟨g₂.comp g₁.symm, ?_⟩
    have hinv : g₁.symm.dartEquiv a = ⟨(Sum.inl i₀, Sum.inr j₀), by simp⟩ := by
      have hs : g₁.dartEquiv.symm = g₁.symm.dartEquiv := Equiv.ext fun _ ↦ rfl
      rw [← hs]
      exact g₁.dartEquiv.symm_apply_eq.mpr hg₁.symm
    change g₂.dartEquiv (g₁.symm.dartEquiv a) = b
    rw [hinv, hg₂]

/-- For `1 ≤ n`, $K_{n,n}$ is `1`-arc-transitive in the canonical sense of PaperLib's
`SimpleGraph.IsSArcTransitive`. -/
theorem isSArcTransitive_knnGraph_one {n : ℕ} (hn : 1 ≤ n) :
    (knnGraph n).IsSArcTransitive 1 := by
  rw [← isArcTransitive_iff_isSArcTransitive_of_forall_exists_adj (knnGraph n) (fun x ↦ ?_)]
  · exact isArcTransitive_knnGraph hn
  · rcases x with i | j
    · exact ⟨Sum.inr ⟨0, hn⟩, knnGraph_adj_inl_inr n i ⟨0, hn⟩⟩
    · exact ⟨Sum.inl ⟨0, hn⟩, knnGraph_adj_inr_inl n j ⟨0, hn⟩⟩

/-- On $K_{n,n}$, the single-arc search success probability `|(U_{σ_a}^τ \mathbf{j})_a|^2` at any
step `τ` is independent of the choice of marked arc `a`. -/
theorem knnGraph_norm_sq_szegedyWalk_singleArcSign_eq
    (n : ℕ) (a b : (knnGraph n).Dart) (τ : ℕ) :
    ‖((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ τ) *ᵥ
        arcInitialState (knnGraph n)) a‖ ^ 2 =
      ‖((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) b) ^ τ) *ᵥ
        arcInitialState (knnGraph n)) b‖ ^ 2 := by
  have hn : 1 ≤ n := by
    rcases a with ⟨⟨i | j, _⟩, _⟩
    · exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
    · exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
  exact (isArcTransitive_knnGraph hn).norm_sq_szegedyWalk_singleArcSign_eq a b τ

end KnnGraph

/-! ### 2. Marked-Arc Endpoint Projections and Discriminant Matrix Entries on $K_{n,n}$ -/

section KnnDiscriminantEntries

/-- The unique left-part vertex index `i₀ : Fin n` incident to an arc `a : (knnGraph n).Dart`
(so `Sum.inl i₀ ∈ {a.fst, a.snd}`). -/
@[nolint defsWithUnderscore]
def knnDartLeft {n : ℕ} (a : (knnGraph n).Dart) : Fin n :=
  match a with
  | ⟨(Sum.inl i, _), _⟩ => i
  | ⟨(Sum.inr _, Sum.inl i), _⟩ => i
  | ⟨(Sum.inr j, Sum.inr j'), hadj⟩ => False.elim (not_knnGraph_adj_inr_inr n j j' hadj)

/-- The unique right-part vertex index `j₀ : Fin n` incident to an arc `a : (knnGraph n).Dart`
(so `Sum.inr j₀ ∈ {a.fst, a.snd}`). -/
@[nolint defsWithUnderscore]
def knnDartRight {n : ℕ} (a : (knnGraph n).Dart) : Fin n :=
  match a with
  | ⟨(_, Sum.inr j), _⟩ => j
  | ⟨(Sum.inr j, Sum.inl _), _⟩ => j
  | ⟨(Sum.inl i, Sum.inl i'), hadj⟩ => False.elim (not_knnGraph_adj_inl_inl n i i' hadj)

/-- Endpoint decomposition of an arc `a : (knnGraph n).Dart` in terms of `knnDartLeft a` and
`knnDartRight a`. -/
theorem knnDartLeft_knnDartRight_cases {n : ℕ} (a : (knnGraph n).Dart) :
    (a.fst = Sum.inl (knnDartLeft a) ∧ a.snd = Sum.inr (knnDartRight a)) ∨
      (a.fst = Sum.inr (knnDartRight a) ∧ a.snd = Sum.inl (knnDartLeft a)) := by
  rcases a with ⟨⟨i | j, i' | j'⟩, hadj⟩
  · exact False.elim (not_knnGraph_adj_inl_inl n i i' hadj)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact False.elim (not_knnGraph_adj_inr_inr n j j' hadj)

/-- Membership of a left vertex `Sum.inl i` in `{a.fst, a.snd}` reduces to
`i = knnDartLeft a`. -/
theorem inl_eq_fst_or_snd_iff {n : ℕ} (a : (knnGraph n).Dart) (i : Fin n) :
    (Sum.inl i = a.fst ∨ Sum.inl i = a.snd) ↔ i = knnDartLeft a := by
  rcases knnDartLeft_knnDartRight_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- Membership of a right vertex `Sum.inr j` in `{a.fst, a.snd}` reduces to
`j = knnDartRight a`. -/
theorem inr_eq_fst_or_snd_iff {n : ℕ} (a : (knnGraph n).Dart) (j : Fin n) :
    (Sum.inr j = a.fst ∨ Sum.inr j = a.snd) ↔ j = knnDartRight a := by
  rcases knnDartLeft_knnDartRight_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- Sum over `Fin n` of a function taking value `A` at `i₀` and `B` elsewhere (real case). -/
theorem sum_fin_ite_eq_real {n : ℕ} (i₀ : Fin n) (A B : ℝ) :
    (∑ i : Fin n, if i = i₀ then A else B) = A + ((n : ℝ) - 1) * B := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i₀.isLt)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  have herase : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then A else B) =
      ∑ _x ∈ Finset.univ.erase i₀, B :=
    Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
    nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

/-- Sum over `Fin n` of a function taking value `A` at `i₀` and `B` elsewhere (complex case). -/
theorem sum_fin_ite_eq_complex {n : ℕ} (i₀ : Fin n) (A B : ℂ) :
    (∑ i : Fin n, if i = i₀ then A else B) = A + ((n : ℂ) - 1) * B := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i₀.isLt)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  have herase : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then A else B) =
      ∑ _x ∈ Finset.univ.erase i₀, B :=
    Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
    nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

private lemma singleArcSign_inl_inr_mul {n : ℕ} (a : (knnGraph n).Dart) (i j : Fin n) :
    singleArcSign (knnGraph n) a ⟨(Sum.inl i, Sum.inr j), by simp⟩ *
        singleArcSign (knnGraph n) a ⟨(Sum.inr j, Sum.inl i), by simp⟩ =
      if i = knnDartLeft a ∧ j = knnDartRight a then -1 else 1 := by
  rcases knnDartLeft_knnDartRight_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [singleArcSign_apply, singleArcSign_apply]
    have hne2 : (⟨(Sum.inr j, Sum.inl i), by simp⟩ : (knnGraph n).Dart) ≠ a := by
      intro h; have := congrArg (fun d : (knnGraph n).Dart ↦ d.fst) h; simp [h1] at this
    have hiff1 : (⟨(Sum.inl i, Sum.inr j), by simp⟩ : (knnGraph n).Dart) = a ↔
        i = knnDartLeft a ∧ j = knnDartRight a := by
      refine ⟨fun h ↦ ?_,
        fun ⟨hi, hj⟩ ↦ Dart.ext _ _ (Prod.ext (by rw [h1, hi]) (by rw [h2, hj]))⟩
      have hf := congrArg (fun d : (knnGraph n).Dart ↦ d.fst) h
      have hs := congrArg (fun d : (knnGraph n).Dart ↦ d.snd) h
      dsimp at hf hs; rw [h1] at hf; rw [h2] at hs
      exact ⟨Sum.inl.inj hf, Sum.inr.inj hs⟩
    simp only [hne2, ↓reduceIte, mul_one, hiff1]
  · rw [singleArcSign_apply, singleArcSign_apply]
    have hne1 : (⟨(Sum.inl i, Sum.inr j), by simp⟩ : (knnGraph n).Dart) ≠ a := by
      intro h; have := congrArg (fun d : (knnGraph n).Dart ↦ d.fst) h; simp [h1] at this
    have hiff2 : (⟨(Sum.inr j, Sum.inl i), by simp⟩ : (knnGraph n).Dart) = a ↔
        i = knnDartLeft a ∧ j = knnDartRight a := by
      refine ⟨fun h ↦ ?_,
        fun ⟨hi, hj⟩ ↦ Dart.ext _ _ (Prod.ext (by rw [h1, hj]) (by rw [h2, hi]))⟩
      have hf := congrArg (fun d : (knnGraph n).Dart ↦ d.fst) h
      have hs := congrArg (fun d : (knnGraph n).Dart ↦ d.snd) h
      dsimp at hf hs; rw [h1] at hf; rw [h2] at hs
      exact ⟨Sum.inl.inj hs, Sum.inr.inj hf⟩
    simp only [hne1, ↓reduceIte, one_mul, hiff2]

/-- Left-to-right entrywise formula for $T_{\sigma_a}$ on $K_{n,n}$. -/
theorem discriminantMatrix_knnGraph_inl_inr {n : ℕ} (a : (knnGraph n).Dart) (i j : Fin n) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) (Sum.inl i) (Sum.inr j) =
      if i = knnDartLeft a ∧ j = knnDartRight a then -(1 / (n : ℂ)) else 1 / (n : ℂ) := by
  rw [discriminantMatrix_apply]
  have hadj : (knnGraph n).Adj (Sum.inl i) (Sum.inr j) := by simp
  have hsq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  simp only [hadj, ↓reduceDIte, knnGraph_degree, hsq, singleArcSign_inl_inr_mul]
  split_ifs <;> simp [neg_div]

/-- Right-to-left entrywise formula for $T_{\sigma_a}$ on $K_{n,n}$. -/
theorem discriminantMatrix_knnGraph_inr_inl {n : ℕ} (a : (knnGraph n).Dart) (j i : Fin n) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) (Sum.inr j) (Sum.inl i) =
      if i = knnDartLeft a ∧ j = knnDartRight a then -(1 / (n : ℂ)) else 1 / (n : ℂ) := by
  rw [discriminantMatrix_apply]
  have hadj : (knnGraph n).Adj (Sum.inr j) (Sum.inl i) := by simp
  have hsq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hmul_comm :
      singleArcSign (knnGraph n) a ⟨(Sum.inr j, Sum.inl i), hadj⟩ *
        singleArcSign (knnGraph n) a ⟨(Sum.inl i, Sum.inr j), hadj.symm⟩ =
      singleArcSign (knnGraph n) a ⟨(Sum.inl i, Sum.inr j), hadj.symm⟩ *
        singleArcSign (knnGraph n) a ⟨(Sum.inr j, Sum.inl i), hadj⟩ := mul_comm _ _
  simp only [hadj, ↓reduceDIte, knnGraph_degree, hsq, hmul_comm, singleArcSign_inl_inr_mul]
  split_ifs <;> simp [neg_div]

/-- Left intra-partite entries of $T_{\sigma_a}$ on $K_{n,n}$ vanish. -/
@[simp]
theorem discriminantMatrix_knnGraph_inl_inl {n : ℕ} (a : (knnGraph n).Dart) (i₁ i₂ : Fin n) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a)
      (Sum.inl i₁) (Sum.inl i₂) = 0 := by
  rw [discriminantMatrix_apply]; simp

/-- Right intra-partite entries of $T_{\sigma_a}$ on $K_{n,n}$ vanish. -/
@[simp]
theorem discriminantMatrix_knnGraph_inr_inr {n : ℕ} (a : (knnGraph n).Dart) (j₁ j₂ : Fin n) :
    discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a)
      (Sum.inr j₁) (Sum.inr j₂) = 0 := by
  rw [discriminantMatrix_apply]; simp

/-- Action of $T_{\sigma_a}$ on any bipartite vector taking value `u_L` at `inl (knnDartLeft a)`,
`u_R` at `inr (knnDartRight a)`, and `v_L, v_R` on the remaining left/right vertices. -/
theorem discriminantMatrix_knnGraph_mulVec_template {n : ℕ}
    (a : (knnGraph n).Dart) (u_L v_L u_R v_R : ℂ) :
    let w : Fin n ⊕ Fin n → ℂ := fun x ↦
      match x with
      | Sum.inl i => if i = knnDartLeft a then u_L else v_L
      | Sum.inr j => if j = knnDartRight a then u_R else v_R
    (∀ i : Fin n,
      (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ w) (Sum.inl i) =
        if i = knnDartLeft a then (-u_R + ((n : ℂ) - 1) * v_R) / (n : ℂ)
        else (u_R + ((n : ℂ) - 1) * v_R) / (n : ℂ)) ∧
    (∀ j : Fin n,
      (discriminantMatrix (knnGraph n) (singleArcSign (knnGraph n) a) *ᵥ w) (Sum.inr j) =
        if j = knnDartRight a then (-u_L + ((n : ℂ) - 1) * v_L) / (n : ℂ)
        else (u_L + ((n : ℂ) - 1) * v_L) / (n : ℂ)) := by
  intro w
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [discriminantMatrix_knnGraph_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
      discriminantMatrix_knnGraph_inl_inr, w]
    by_cases hi : i = knnDartLeft a
    · simp only [hi, true_and, ↓reduceIte]
      have hsum : (∑ x : Fin n,
          (if x = knnDartRight a then -(1 / (n : ℂ)) else 1 / (n : ℂ)) *
            (if x = knnDartRight a then u_R else v_R)) =
          ∑ x : Fin n,
            if x = knnDartRight a then -(1 / (n : ℂ)) * u_R else (1 / (n : ℂ)) * v_R :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
      rw [hsum, sum_fin_ite_eq_complex]; ring
    · simp only [hi, false_and, ↓reduceIte]
      have hsum : (∑ x : Fin n, (1 / (n : ℂ)) * (if x = knnDartRight a then u_R else v_R)) =
          ∑ x : Fin n,
            if x = knnDartRight a then (1 / (n : ℂ)) * u_R else (1 / (n : ℂ)) * v_R :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
      rw [hsum, sum_fin_ite_eq_complex]; ring
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [discriminantMatrix_knnGraph_inr_inr, zero_mul, Finset.sum_const_zero, add_zero,
      discriminantMatrix_knnGraph_inr_inl, w]
    by_cases hj : j = knnDartRight a
    · simp only [hj, and_true, ↓reduceIte]
      have hsum : (∑ x : Fin n,
          (if x = knnDartLeft a then -(1 / (n : ℂ)) else 1 / (n : ℂ)) *
            (if x = knnDartLeft a then u_L else v_L)) =
          ∑ x : Fin n,
            if x = knnDartLeft a then -(1 / (n : ℂ)) * u_L else (1 / (n : ℂ)) * v_L :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
      rw [hsum, sum_fin_ite_eq_complex]; ring
    · simp only [hj, and_false, ↓reduceIte]
      have hsum : (∑ x : Fin n, (1 / (n : ℂ)) * (if x = knnDartLeft a then u_L else v_L)) =
          ∑ x : Fin n,
            if x = knnDartLeft a then (1 / (n : ℂ)) * u_L else (1 / (n : ℂ)) * v_L :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
      rw [hsum, sum_fin_ite_eq_complex]; ring

end KnnDiscriminantEntries

end Papers.arxiv_2604_19134
