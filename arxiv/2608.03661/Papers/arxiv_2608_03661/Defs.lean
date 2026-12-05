module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Swaroop Hegde, Andrew Lott, Giorgis Petridis,
and Nagendar Reddy Ponagandla, "Refined upper bounds on Schur-like numbers", arXiv:2608.03661v1
(math.CO, math.NT; submitted 2026-08-04, updated 2026-08-05), https://arxiv.org/abs/2608.03661.
Original paper copyright (c) 2026 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.ExtremalGraphTheory.SchurNumbers

/-!
# Schur-Like Numbers and Difference-Colored Complete Graphs

This module formalizes the foundational definitions, structural properties, and Section 1–2 setup
of Swaroop Hegde, Andrew Lott, Giorgis Petridis, and Nagendar Reddy Ponagandla, *Refined upper
bounds on Schur-like numbers*, `arXiv:2608.03661v1` (all declarations in
`namespace Papers.arxiv_2608_03661`):

1. **Schur-like equations and Schur-like numbers**: monochromatic solutions to
   $x_1 + \cdots + x_{m+1} = y_1 + \cdots + y_m$ in $\{1, \ldots, N\}$ with repeated variables
   allowed, the Schur-like Ramsey predicate `IsSchurLikeRamsey m N r`, the Schur-like numbers
   `schurLikeNumber m r` ($S_m(r)$), antitonicity in $m$, monotonicity in $r$, specialization
   `S_1(r) = Nat.schurNumber r`, exact small values, and the $2$-adic coloring lower bound
   $2^r \le S_m(r)$.
2. **Difference-colored complete graphs and vertex weights**: the color classes
   $A_c \subseteq \{1, \ldots, N\}$, the difference edge coloring $\mathrm{col}(xy) = \phi(|x - y|)$
   on the complete graph on $\{1, \ldots, N + 1\}$, color-$c$ subgraphs `colorSubgraph`, signed
   walk step counters `posStepCount` and `negStepCount`, walk endpoint sets $Z_{i,j}$
   (`walkEndpointSet`) and their charge representation, color-$c$ neighborhoods $N_c^H(Z)$
   (`colorNeighborhood`), incident color degrees $d_H(u)$ (`subgraphColorDegree`) bridged to
   `SimpleGraph.EdgeLabeling.colorDegree`, and the product vertex and subset weights $w_H(u)$ and
   $w_H(U)$ (`vertexWeight`, `setWeight`).

## Main declarations

- `Papers.arxiv_2608_03661.HasMonoSchurLikeSol`, `Papers.arxiv_2608_03661.HasMonoSchurLikeSolOn`,
  `Papers.arxiv_2608_03661.IsSchurLikeRamsey`, `Papers.arxiv_2608_03661.schurLikeNumber`:
  monochromatic Schur-like solutions and Schur-like numbers $S_m(r)$.
- `Papers.arxiv_2608_03661.schurLikeNumber_one_eq_schurNumber`,
  `Papers.arxiv_2608_03661.schurLikeNumber_anti_left`,
  `Papers.arxiv_2608_03661.schurLikeNumber_mono_right`: relation to classical Schur numbers and
  monotonicity laws.
- `Papers.arxiv_2608_03661.twoAdicSchurColoring`,
  `Papers.arxiv_2608_03661.not_hasMonoSchurLikeSol_twoAdicSchurColoring`,
  `Papers.arxiv_2608_03661.two_pow_le_schurLikeNumber`: $2$-adic coloring construction and lower
  bound $2^r \le S_m(r)$.
- `Papers.arxiv_2608_03661.schurColorClass`, `Papers.arxiv_2608_03661.diffEdgeLabeling`,
  `Papers.arxiv_2608_03661.colorSubgraph`: difference-colored complete graph on
  $\{1, \ldots, N + 1\}$ and monochromatic subgraphs.
- `Papers.arxiv_2608_03661.posStepCount`, `Papers.arxiv_2608_03661.negStepCount`,
  `Papers.arxiv_2608_03661.walkEndpointSet`,
  `Papers.arxiv_2608_03661.exists_sum_eq_of_mem_walkEndpointSet`,
  `Papers.arxiv_2608_03661.colorNeighborhood`: signed-step color-$c$ walks, endpoint sets
  $Z_{i,j}$, charge representation, and color-$c$ neighborhoods.
- `Papers.arxiv_2608_03661.subgraphIncidentColors`, `Papers.arxiv_2608_03661.subgraphColorDegree`,
  `Papers.arxiv_2608_03661.subgraphColorDegree_eq_colorDegree_pullback`: incident color sets and
  color-degrees.
- `Papers.arxiv_2608_03661.vertexWeight`, `Papers.arxiv_2608_03661.setWeight`: vertex weights
  $w_H(u)$ and subset weights $w_H(U)$.

## Source correspondence

Corresponds to `Schurlike-arxiv-v1.tex` (`arXiv:2608.03661v1`):
- Section 1, `\label{eq:schurlike}` and surrounding definitions: `HasMonoSchurLikeSol`,
  `HasMonoSchurLikeSolOn`, `IsSchurLikeRamsey`, `schurLikeNumber`,
  `schurLikeNumber_one_eq_schurNumber`, `schurLikeNumber_anti_left`,
  `schurLikeNumber_mono_right`, `twoAdicSchurColoring`, `two_pow_le_schurLikeNumber`.
- Section 2, setup and `\label{eq:charge-rep}`: `schurColorClass`, `diffEdgeLabeling`,
  `colorSubgraph`, `posStepCount`, `negStepCount`, `walkEndpointSet`,
  `exists_sum_eq_of_mem_walkEndpointSet`, `colorNeighborhood`.
- Section 2, `\label{eq:weights}` and subset weights: `subgraphIncidentColors`,
  `subgraphColorDegree`, `vertexWeight`, `setWeight`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2608_03661

section SchurLike

/-- `Nat.HasMonoSchurLikeSol m N col` asserts that the coloring `col : ℕ → κ` admits a
monochromatic solution in `{1, ..., N}` (with repeated variables allowed) to the Schur-like
equation `x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`. -/
def HasMonoSchurLikeSol {κ : Type*} (m N : ℕ) (col : ℕ → κ) : Prop :=
  ∃ (c : κ) (x : Fin (m + 1) → ℕ) (y : Fin m → ℕ),
    (∀ a, x a ∈ Finset.Icc 1 N ∧ col (x a) = c) ∧
    (∀ b, y b ∈ Finset.Icc 1 N ∧ col (y b) = c) ∧
    ∑ a, x a = ∑ b, y b

/-- Definitional expansion of `Nat.HasMonoSchurLikeSol`. -/
lemma hasMonoSchurLikeSol_def {κ : Type*} (m N : ℕ) (col : ℕ → κ) :
    HasMonoSchurLikeSol m N col =
      (∃ (c : κ) (x : Fin (m + 1) → ℕ) (y : Fin m → ℕ),
        (∀ a, x a ∈ Finset.Icc 1 N ∧ col (x a) = c) ∧
        (∀ b, y b ∈ Finset.Icc 1 N ∧ col (y b) = c) ∧
        ∑ a, x a = ∑ b, y b) := rfl

@[simp, grind =]
lemma hasMonoSchurLikeSol_iff {κ : Type*} {m N : ℕ} {col : ℕ → κ} :
    HasMonoSchurLikeSol m N col ↔
      ∃ (c : κ) (x : Fin (m + 1) → ℕ) (y : Fin m → ℕ),
        (∀ a, x a ∈ Finset.Icc 1 N ∧ col (x a) = c) ∧
        (∀ b, y b ∈ Finset.Icc 1 N ∧ col (y b) = c) ∧
        ∑ a, x a = ∑ b, y b := Iff.rfl

/-- `Nat.HasMonoSchurLikeSolOn m N col` asserts that an interval coloring
`col : Finset.Icc 1 N → κ` admits a monochromatic solution in `{1, ..., N}` to
`x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`. -/
def HasMonoSchurLikeSolOn {κ : Type*} (m N : ℕ) (col : Finset.Icc 1 N → κ) : Prop :=
  ∃ (c : κ) (x : Fin (m + 1) → Finset.Icc 1 N) (y : Fin m → Finset.Icc 1 N),
    (∀ a, col (x a) = c) ∧
    (∀ b, col (y b) = c) ∧
    ∑ a, (x a : ℕ) = ∑ b, (y b : ℕ)

/-- Definitional expansion of `Nat.HasMonoSchurLikeSolOn`. -/
lemma hasMonoSchurLikeSolOn_def {κ : Type*} (m N : ℕ) (col : Finset.Icc 1 N → κ) :
    HasMonoSchurLikeSolOn m N col =
      (∃ (c : κ) (x : Fin (m + 1) → Finset.Icc 1 N) (y : Fin m → Finset.Icc 1 N),
        (∀ a, col (x a) = c) ∧
        (∀ b, col (y b) = c) ∧
        ∑ a, (x a : ℕ) = ∑ b, (y b : ℕ)) := rfl

@[simp, grind =]
lemma hasMonoSchurLikeSolOn_iff {κ : Type*} {m N : ℕ} {col : Finset.Icc 1 N → κ} :
    HasMonoSchurLikeSolOn m N col ↔
      ∃ (c : κ) (x : Fin (m + 1) → Finset.Icc 1 N) (y : Fin m → Finset.Icc 1 N),
        (∀ a, col (x a) = c) ∧
        (∀ b, col (y b) = c) ∧
        ∑ a, (x a : ℕ) = ∑ b, (y b : ℕ) := Iff.rfl

@[simp high]
lemma hasMonoSchurLikeSolOn_restrict_iff {κ : Type*} (m N : ℕ) (col : ℕ → κ) :
    HasMonoSchurLikeSolOn m N (fun z : Finset.Icc 1 N ↦ col z.1) ↔
      HasMonoSchurLikeSol m N col := by
  constructor
  · rintro ⟨c, x, y, hx, hy, hsum⟩
    exact ⟨c, fun a ↦ (x a).1, fun b ↦ (y b).1, fun a ↦ ⟨(x a).2, hx a⟩,
      fun b ↦ ⟨(y b).2, hy b⟩, hsum⟩
  · rintro ⟨c, x, y, hx, hy, hsum⟩
    exact ⟨c, fun a ↦ ⟨x a, (hx a).1⟩, fun b ↦ ⟨y b, (hy b).1⟩, fun a ↦ (hx a).2,
      fun b ↦ (hy b).2, hsum⟩

/-- For `0 < N`, universal existence of monochromatic Schur-like solutions over interval colorings
`Finset.Icc 1 N → Fin r` is equivalent to universal existence over total colorings `ℕ → Fin r`. -/
lemma forall_hasMonoSchurLikeSolOn_iff {r m N : ℕ} (hN : 0 < N) :
    (∀ col : Finset.Icc 1 N → Fin r, HasMonoSchurLikeSolOn m N col) ↔
      (∀ col : ℕ → Fin r, HasMonoSchurLikeSol m N col) := by
  constructor
  · intro h col
    exact (hasMonoSchurLikeSolOn_restrict_iff m N col).mp (h fun z ↦ col z.1)
  · intro h col
    let z₀ : Finset.Icc 1 N := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    let ψ : ℕ → Fin r := fun n ↦ if hn : n ∈ Finset.Icc 1 N then col ⟨n, hn⟩ else col z₀
    obtain ⟨c, x, y, hx, hy, hsum⟩ := h ψ
    refine ⟨c, fun a ↦ ⟨x a, (hx a).1⟩, fun b ↦ ⟨y b, (hy b).1⟩, fun a ↦ ?_, fun b ↦ ?_, hsum⟩
    · have hxa := (hx a).2
      simpa only [ψ, (hx a).1, ↓reduceDIte] using hxa
    · have hyb := (hy b).2
      simpa only [ψ, (hy b).1, ↓reduceDIte] using hyb

/-- No coloring admits a monochromatic Schur-like solution in the empty interval `{1, ..., 0}`. -/
lemma not_hasMonoSchurLikeSol_zero_right {κ : Type*} (m : ℕ) (col : ℕ → κ) :
    ¬ HasMonoSchurLikeSol m 0 col := by
  rintro ⟨_, x, _, hx, -, -⟩
  have hmem := (hx 0).1
  simp at hmem

/-- No coloring admits a monochromatic Schur-like solution in `{1}`, since `m + 1 ≠ m`. -/
lemma not_hasMonoSchurLikeSol_one_right {κ : Type*} (m : ℕ) (col : ℕ → κ) :
    ¬ HasMonoSchurLikeSol m 1 col := by
  rintro ⟨_, x, y, hx, hy, hsum⟩
  have hx1 : ∀ a, x a = 1 := fun a ↦ by
    have ha := Finset.mem_Icc.mp (hx a).1
    omega
  have hy1 : ∀ b, y b = 1 := fun b ↦ by
    have hb := Finset.mem_Icc.mp (hy b).1
    omega
  simp only [hx1, hy1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hsum
  omega

/-- No coloring admits a monochromatic Schur-like solution at `m = 0` in `{1, ..., N}`, since
`x 0 ≥ 1 > 0`. -/
lemma not_hasMonoSchurLikeSol_zero_left {κ : Type*} (N : ℕ) (col : ℕ → κ) :
    ¬ HasMonoSchurLikeSol 0 N col := by
  rintro ⟨_, x, y, hx, -, hsum⟩
  have hx0 := (Finset.mem_Icc.mp (hx 0).1).1
  change ∑ a : Fin 1, x a = ∑ b : Fin 0, y b at hsum
  rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty] at hsum
  omega

/-- Monotonicity of `Nat.HasMonoSchurLikeSol` in the interval endpoint `N`. -/
theorem HasMonoSchurLikeSol.mono_interval {κ : Type*} {m N₁ N₂ : ℕ} {col : ℕ → κ}
    (h : HasMonoSchurLikeSol m N₁ col) (hN : N₁ ≤ N₂) :
    HasMonoSchurLikeSol m N₂ col := by
  obtain ⟨c, x, y, hx, hy, hsum⟩ := h
  exact ⟨c, x, y, fun a ↦ ⟨Finset.Icc_subset_Icc_right hN (hx a).1, (hx a).2⟩,
    fun b ↦ ⟨Finset.Icc_subset_Icc_right hN (hy b).1, (hy b).2⟩, hsum⟩

/-- Monotonicity of `Nat.HasMonoSchurLikeSol` in `m`: padding both sides of a monochromatic
`m₁`-solution with `m₂ - m₁` copies of `x 0` yields a monochromatic `m₂`-solution. -/
theorem HasMonoSchurLikeSol.of_le_left {κ : Type*} {m₁ m₂ N : ℕ} {col : ℕ → κ}
    (h : HasMonoSchurLikeSol m₁ N col) (hm : m₁ ≤ m₂) :
    HasMonoSchurLikeSol m₂ N col := by
  obtain ⟨c, x, y, hx, hy, hsum⟩ := h
  let fx : ℕ → ℕ := fun i ↦ if hi : i < m₁ + 1 then x ⟨i, hi⟩ else x 0
  let fy : ℕ → ℕ := fun i ↦ if hi : i < m₁ then y ⟨i, hi⟩ else x 0
  refine ⟨c, fun a ↦ fx a.1, fun b ↦ fy b.1, fun a ↦ ?_, fun b ↦ ?_, ?_⟩
  · dsimp only [fx]
    split_ifs with ha
    · exact hx ⟨a.1, ha⟩
    · exact hx 0
  · dsimp only [fy]
    split_ifs with hb
    · exact hy ⟨b.1, hb⟩
    · exact hx 0
  · rw [Fin.sum_univ_eq_sum_range fx, Fin.sum_univ_eq_sum_range fy]
    have hm1 : m₂ + 1 = (m₁ + 1) + (m₂ - m₁) := by omega
    have hm2 : m₂ = m₁ + (m₂ - m₁) := by omega
    conv_lhs => rw [hm1, Finset.sum_range_add]
    conv_rhs => rw [hm2, Finset.sum_range_add]
    have hfx_head : ∑ i ∈ Finset.range (m₁ + 1), fx i = ∑ a : Fin (m₁ + 1), x a := by
      rw [← Fin.sum_univ_eq_sum_range fx]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [fx]
      split_ifs with ha
      · rfl
      · exact absurd a.isLt ha
    have hfy_head : ∑ i ∈ Finset.range m₁, fy i = ∑ b : Fin m₁, y b := by
      rw [← Fin.sum_univ_eq_sum_range fy]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [fy]
      split_ifs with hb
      · rfl
      · exact absurd b.isLt hb
    have hfx_tail : ∑ j ∈ Finset.range (m₂ - m₁), fx (m₁ + 1 + j) = (m₂ - m₁) * x 0 := by
      have hconst : ∀ j ∈ Finset.range (m₂ - m₁), fx (m₁ + 1 + j) = x 0 := fun j _ ↦ by
        dsimp only [fx]
        split_ifs with hlt <;> omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hfy_tail : ∑ j ∈ Finset.range (m₂ - m₁), fy (m₁ + j) = (m₂ - m₁) * x 0 := by
      have hconst : ∀ j ∈ Finset.range (m₂ - m₁), fy (m₁ + j) = x 0 := fun j _ ↦ by
        dsimp only [fy]
        split_ifs with hlt <;> omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hfx_head, hfy_head, hfx_tail, hfy_tail, hsum]

/-- Any monochromatic classical Schur triple `a + b = z` in `{1, ..., N}` yields a monochromatic
Schur-like solution for every `1 ≤ m`. -/
theorem HasMonoSchurLikeSol.of_add_eq {κ : Type*} {m N : ℕ} {col : ℕ → κ} {c : κ} {a b z : ℕ}
    (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N) (hz : z ∈ Finset.Icc 1 N)
    (hsum : a + b = z) (hca : col a = c) (hcb : col b = c) (hcz : col z = c) (hm : 1 ≤ m) :
    HasMonoSchurLikeSol m N col := by
  have h1 : HasMonoSchurLikeSol 1 N col := by
    refine ⟨c, ![a, b], ![z], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨ha, hca⟩
      · exact ⟨hb, hcb⟩
    · intro j
      fin_cases j
      exact ⟨hz, hcz⟩
    · simpa [Fin.sum_univ_two, Fin.sum_univ_one] using hsum
  exact h1.of_le_left hm

/-- Post-composing a coloring with `f : κ → κ'` preserves `Nat.HasMonoSchurLikeSol`. -/
theorem HasMonoSchurLikeSol.comp_left {κ κ' : Type*} {m N : ℕ} {col : ℕ → κ} (f : κ → κ')
    (h : HasMonoSchurLikeSol m N col) :
    HasMonoSchurLikeSol m N (f ∘ col) := by
  obtain ⟨c, x, y, hx, hy, hsum⟩ := h
  exact ⟨f c, x, y, fun a ↦ ⟨(hx a).1, congrArg f (hx a).2⟩,
    fun b ↦ ⟨(hy b).1, congrArg f (hy b).2⟩, hsum⟩

/-- Post-composing a coloring with an equivalence preserves `Nat.HasMonoSchurLikeSol`. -/
theorem hasMonoSchurLikeSol_comp_equiv_iff {κ κ' : Type*} (e : κ ≃ κ') {m N : ℕ} {col : ℕ → κ} :
    HasMonoSchurLikeSol m N (e ∘ col) ↔ HasMonoSchurLikeSol m N col := by
  constructor
  · intro h
    have h' := h.comp_left e.symm
    have heq : (e.symm ∘ (e ∘ col)) = col := funext fun n ↦ e.symm_apply_apply (col n)
    rwa [heq] at h'
  · exact HasMonoSchurLikeSol.comp_left e

/-- `Nat.IsSchurLikeRamsey m N r` states that `0 < N` and every `r`-coloring of `{1, ..., N}`
admits a monochromatic solution to `x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`. -/
def IsSchurLikeRamsey (m N r : ℕ) : Prop :=
  0 < N ∧ ∀ col : ℕ → Fin r, HasMonoSchurLikeSol m N col

/-- Definitional expansion of `Nat.IsSchurLikeRamsey`. -/
lemma isSchurLikeRamsey_def (m N r : ℕ) :
    IsSchurLikeRamsey m N r = (0 < N ∧ ∀ col : ℕ → Fin r, HasMonoSchurLikeSol m N col) := rfl

@[simp, grind =]
lemma isSchurLikeRamsey_iff {m N r : ℕ} :
    IsSchurLikeRamsey m N r ↔ 0 < N ∧ ∀ col : ℕ → Fin r, HasMonoSchurLikeSol m N col := Iff.rfl

/-- Interval-coloring characterization of `Nat.IsSchurLikeRamsey`. -/
lemma isSchurLikeRamsey_iff_icc {m N r : ℕ} :
    IsSchurLikeRamsey m N r ↔
      0 < N ∧ ∀ col : Finset.Icc 1 N → Fin r, HasMonoSchurLikeSolOn m N col :=
  and_congr_right fun hN ↦ (forall_hasMonoSchurLikeSolOn_iff hN).symm

/-- Monotonicity of `Nat.IsSchurLikeRamsey` in the interval endpoint `N`. -/
theorem IsSchurLikeRamsey.mono_interval {m N₁ N₂ r : ℕ}
    (h : IsSchurLikeRamsey m N₁ r) (hN : N₁ ≤ N₂) :
    IsSchurLikeRamsey m N₂ r :=
  ⟨lt_of_lt_of_le h.1 hN, fun col ↦ (h.2 col).mono_interval hN⟩

/-- Monotonicity of `Nat.IsSchurLikeRamsey` in `m`. -/
theorem IsSchurLikeRamsey.of_le_left {m₁ m₂ N r : ℕ}
    (h : IsSchurLikeRamsey m₁ N r) (hm : m₁ ≤ m₂) :
    IsSchurLikeRamsey m₂ N r :=
  ⟨h.1, fun col ↦ (h.2 col).of_le_left hm⟩

/-- Antitonicity of `Nat.IsSchurLikeRamsey` in the number of colors `r`. -/
theorem IsSchurLikeRamsey.anti_colors {m N r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (h : IsSchurLikeRamsey m N r₂) :
    IsSchurLikeRamsey m N r₁ := by
  refine ⟨h.1, fun col ↦ ?_⟩
  obtain ⟨c, x, y, hx, hy, hsum⟩ := h.2 (Fin.castLE hr ∘ col)
  refine ⟨col (x 0), x, y, fun a ↦ ⟨(hx a).1, ?_⟩, fun b ↦ ⟨(hy b).1, ?_⟩, hsum⟩
  · exact Fin.castLE_injective hr ((hx a).2.trans (hx 0).2.symm)
  · exact Fin.castLE_injective hr ((hy b).2.trans (hx 0).2.symm)

/-- At `m = 1`, `Nat.IsSchurLikeRamsey 1 N r` coincides with `Nat.IsSchurRamsey N r`. -/
@[simp high]
theorem isSchurLikeRamsey_one_iff {N r : ℕ} :
    IsSchurLikeRamsey 1 N r ↔ Nat.IsSchurRamsey N r := by
  rw [isSchurLikeRamsey_iff, Nat.isSchurRamsey_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun col ↦ ?_
  constructor
  · rintro ⟨c, x, y, hx, hy, hsum⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_one] at hsum
    exact ⟨x 0, x 1, y 0, (hx 0).1, (hx 1).1, (hy 0).1, hsum,
      (hx 0).2.trans (hx 1).2.symm, (hx 1).2.trans (hy 0).2.symm⟩
  · rintro ⟨a, b, z, ha, hb, hz, hsum, h1, h2⟩
    exact HasMonoSchurLikeSol.of_add_eq ha hb hz hsum (h1.trans h2) h2 rfl le_rfl

/-- Existence of finite Schur-like Ramsey thresholds for every `1 ≤ m` and `r : ℕ`. -/
theorem exists_isSchurLikeRamsey {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∃ N : ℕ, IsSchurLikeRamsey m N r := by
  obtain ⟨N, hN⟩ := Nat.exists_isSchurRamsey r
  exact ⟨N, (isSchurLikeRamsey_one_iff.mpr hN).of_le_left hm⟩

/-- The Schur-like number `Nat.schurLikeNumber m r` ($S_m(r)$): the least positive integer `N`
such that every `r`-coloring of `{1, ..., N}` admits a monochromatic solution to
`x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`. -/
noncomputable def schurLikeNumber (m r : ℕ) : ℕ :=
  sInf {N : ℕ | IsSchurLikeRamsey m N r}

/-- Definitional expansion of `Nat.schurLikeNumber`. -/
lemma schurLikeNumber_def (m r : ℕ) :
    schurLikeNumber m r = sInf {N : ℕ | IsSchurLikeRamsey m N r} := rfl

/-- Attainment of `Nat.schurLikeNumber` for `1 ≤ m`. -/
theorem isSchurLikeRamsey_schurLikeNumber {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    IsSchurLikeRamsey m (schurLikeNumber m r) r :=
  Nat.sInf_mem (show {N : ℕ | IsSchurLikeRamsey m N r}.Nonempty from exists_isSchurLikeRamsey hm r)

/-- `Nat.schurLikeNumber m r` is the least element of `{N : ℕ | IsSchurLikeRamsey m N r}` for
`1 ≤ m`. -/
theorem isLeast_schurLikeNumber {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    IsLeast {N : ℕ | IsSchurLikeRamsey m N r} (schurLikeNumber m r) :=
  ⟨isSchurLikeRamsey_schurLikeNumber hm r, fun _ hN ↦ Nat.sInf_le hN⟩

/-- Upper-bound characterization of `Nat.schurLikeNumber` for `1 ≤ m`. -/
@[simp, grind =]
theorem schurLikeNumber_le_iff {m r N : ℕ} (hm : 1 ≤ m) :
    schurLikeNumber m r ≤ N ↔ IsSchurLikeRamsey m N r :=
  ⟨fun h ↦ (isSchurLikeRamsey_schurLikeNumber hm r).mono_interval h, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `Nat.schurLikeNumber` for `1 ≤ m`. -/
theorem lt_schurLikeNumber_iff {m r N : ℕ} (hm : 1 ≤ m) :
    N < schurLikeNumber m r ↔ ¬ IsSchurLikeRamsey m N r := by
  rw [← not_le, schurLikeNumber_le_iff hm]

/-- At `m = 1`, the Schur-like number $S_1(r)$ coincides with the classical Schur number
`Nat.schurNumber r`. -/
@[simp]
theorem schurLikeNumber_one_eq_schurNumber (r : ℕ) :
    schurLikeNumber 1 r = Nat.schurNumber r := by
  rw [schurLikeNumber_def, Nat.schurNumber_def]
  simp only [isSchurLikeRamsey_one_iff]

/-- Schur-like numbers are non-increasing in `m` for fixed `r`: if `1 ≤ m₁ ≤ m₂`, then
`S_{m₂}(r) ≤ S_{m₁}(r)`. -/
theorem schurLikeNumber_anti_left {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂) (r : ℕ) :
    schurLikeNumber m₂ r ≤ schurLikeNumber m₁ r := by
  rw [schurLikeNumber_le_iff (hm₁.trans h)]
  exact (isSchurLikeRamsey_schurLikeNumber hm₁ r).of_le_left h

/-- Schur-like numbers are non-decreasing in the number of colors `r` for `1 ≤ m`. -/
theorem schurLikeNumber_mono_right {m r₁ r₂ : ℕ} (hm : 1 ≤ m) (h : r₁ ≤ r₂) :
    schurLikeNumber m r₁ ≤ schurLikeNumber m r₂ := by
  rw [schurLikeNumber_le_iff hm]
  exact (isSchurLikeRamsey_schurLikeNumber hm r₂).anti_colors h

/-- Zero-color Schur-like number: `schurLikeNumber m 0 = 1` for `1 ≤ m`. -/
@[simp]
theorem schurLikeNumber_zero_right {m : ℕ} (hm : 1 ≤ m) :
    schurLikeNumber m 0 = 1 := by
  apply le_antisymm
  · rw [schurLikeNumber_le_iff hm]
    exact ⟨Nat.one_pos, fun col ↦ Fin.elim0 (col 0)⟩
  · exact (isSchurLikeRamsey_schurLikeNumber hm 0).1

/-- One-color Schur-like number: `schurLikeNumber m 1 = 2` for `1 ≤ m`. -/
@[simp]
theorem schurLikeNumber_one_right {m : ℕ} (hm : 1 ≤ m) :
    schurLikeNumber m 1 = 2 := by
  apply le_antisymm
  · rw [schurLikeNumber_le_iff hm]
    refine ⟨by decide, fun col ↦ ?_⟩
    exact HasMonoSchurLikeSol.of_add_eq (c := 0) (a := 1) (b := 1) (z := 2)
      (by decide) (by decide) (by decide) rfl
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) hm
  · by_contra! hlt
    have hpos : 0 < schurLikeNumber m 1 := (isSchurLikeRamsey_schurLikeNumber hm 1).1
    have h1 : IsSchurLikeRamsey m 1 1 := (schurLikeNumber_le_iff hm).mp (by omega)
    exact not_hasMonoSchurLikeSol_one_right m (fun _ ↦ 0) (h1.2 (fun _ ↦ 0))

/-- Two-color classical Schur-like number: `schurLikeNumber 1 2 = 5`. -/
theorem schurLikeNumber_one_two : schurLikeNumber 1 2 = 5 := by
  rw [schurLikeNumber_one_eq_schurNumber, Nat.schurNumber_two]

end SchurLike

section TwoAdicLowerBound

/-- The truncated `2`-adic valuation coloring `n ↦ min (v_2(n)) (r - 1)` into `Fin r` (`1 ≤ r`),
coloring odd integers with `0`, integers congruent to `2` modulo `4` with `1`, and so on. -/
def twoAdicSchurColoring (r : ℕ) (hr : 1 ≤ r) (n : ℕ) : Fin r :=
  ⟨min (padicValNat 2 n) (r - 1), by omega⟩

/-- Definitional expansion of `Nat.twoAdicSchurColoring`. -/
lemma twoAdicSchurColoring_def (r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    twoAdicSchurColoring r hr n = ⟨min (padicValNat 2 n) (r - 1), by omega⟩ := rfl

/-- On `{1, ..., 2 ^ r - 1}`, `Nat.twoAdicSchurColoring r hr n` equals `padicValNat 2 n`. -/
lemma val_twoAdicSchurColoring_of_lt_two_pow {r n : ℕ} (hr : 1 ≤ r) (hn1 : 1 ≤ n)
    (hn2 : n < 2 ^ r) :
    (twoAdicSchurColoring r hr n).val = padicValNat 2 n := by
  have hdvd : 2 ^ padicValNat 2 n ∣ n :=
    ⟨n.divMaxPow 2, by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
  have hpow_lt : 2 ^ padicValNat 2 n < 2 ^ r :=
    lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) hn2
  have hlt : padicValNat 2 n < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  simp only [twoAdicSchurColoring_def]
  omega

private lemma odd_divMaxPow_of_padicValNat_eq {n k : ℕ} (hn1 : 1 ≤ n)
    (hk : padicValNat 2 n = k) :
    n.divMaxPow 2 * 2 ^ k = n ∧ (n.divMaxPow 2) % 2 = 1 := by
  refine ⟨hk ▸ Nat.divMaxPow_mul_pow_padicValNat 2 n, ?_⟩
  have hndvd : ¬ 2 ∣ n.divMaxPow 2 := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (by omega : n ≠ 0)
  have hne0 : (n.divMaxPow 2) % 2 ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  omega

/-- The `2`-adic coloring of `{1, ..., 2 ^ r - 1}` contains no monochromatic solution to
`x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m` for any `m : ℕ` and `1 ≤ r`. -/
theorem not_hasMonoSchurLikeSol_twoAdicSchurColoring {m r : ℕ} (hr : 1 ≤ r) :
    ¬ HasMonoSchurLikeSol m (2 ^ r - 1) (twoAdicSchurColoring r hr) := by
  rintro ⟨c, x, y, hx, hy, hsum⟩
  let k : ℕ := c.val
  have h2pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have hxk : ∀ a, (x a).divMaxPow 2 * 2 ^ k = x a ∧ ((x a).divMaxPow 2) % 2 = 1 := fun a ↦ by
    have hmem := Finset.mem_Icc.mp (hx a).1
    have hval := val_twoAdicSchurColoring_of_lt_two_pow hr hmem.1 (by omega)
    have hca : (twoAdicSchurColoring r hr (x a)).val = k := congrArg Fin.val (hx a).2
    exact odd_divMaxPow_of_padicValNat_eq hmem.1 (hval.symm.trans hca)
  have hyk : ∀ b, (y b).divMaxPow 2 * 2 ^ k = y b ∧ ((y b).divMaxPow 2) % 2 = 1 := fun b ↦ by
    have hmem := Finset.mem_Icc.mp (hy b).1
    have hval := val_twoAdicSchurColoring_of_lt_two_pow hr hmem.1 (by omega)
    have hcb : (twoAdicSchurColoring r hr (y b)).val = k := congrArg Fin.val (hy b).2
    exact odd_divMaxPow_of_padicValNat_eq hmem.1 (hval.symm.trans hcb)
  have hsum_mul : (∑ a, (x a).divMaxPow 2) * 2 ^ k = (∑ b, (y b).divMaxPow 2) * 2 ^ k := by
    rw [Finset.sum_mul, Finset.sum_mul]
    have hl : ∑ a, (x a).divMaxPow 2 * 2 ^ k = ∑ a, x a :=
      Finset.sum_congr rfl fun a _ ↦ (hxk a).1
    have hr' : ∑ b, (y b).divMaxPow 2 * 2 ^ k = ∑ b, y b :=
      Finset.sum_congr rfl fun b _ ↦ (hyk b).1
    rw [hl, hr', hsum]
  have hsum_div : ∑ a, (x a).divMaxPow 2 = ∑ b, (y b).divMaxPow 2 :=
    Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k) hsum_mul
  have hmod_l : (∑ a : Fin (m + 1), (x a).divMaxPow 2) % 2 = (m + 1) % 2 := by
    rw [Finset.sum_nat_mod]
    simp only [fun a ↦ (hxk a).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hmod_r : (∑ b : Fin m, (y b).divMaxPow 2) % 2 = m % 2 := by
    rw [Finset.sum_nat_mod]
    simp only [fun b ↦ (hyk b).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rw [hsum_div, hmod_r] at hmod_l
  omega

/-- Exponential `2`-adic lower bound on Schur-like numbers: `2 ^ r ≤ schurLikeNumber m r` for all
`1 ≤ m` and `r : ℕ`. -/
theorem two_pow_le_schurLikeNumber {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    2 ^ r ≤ schurLikeNumber m r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact (isSchurLikeRamsey_schurLikeNumber hm 0).1
  · have hr : 1 ≤ r := by omega
    have hlt : 2 ^ r - 1 < schurLikeNumber m r := by
      rw [lt_schurLikeNumber_iff hm]
      intro hram
      exact not_hasMonoSchurLikeSol_twoAdicSchurColoring hr (hram.2 (twoAdicSchurColoring r hr))
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    omega

end TwoAdicLowerBound

section DiffGraph

open SimpleGraph

section DiffColoredGraph

/-- The color class `A_c = {a ∈ {1, ..., N} | φ a = c}` of differences in `{1, ..., N}` assigned
color `c` by `φ`. -/
def schurColorClass (N : ℕ) {κ : Type*} (φ : ℕ → κ) (c : κ) : Set ℕ :=
  {a : ℕ | a ∈ Set.Icc 1 N ∧ φ a = c}

/-- Definitional expansion of `SimpleGraph.schurColorClass`. -/
lemma schurColorClass_def (N : ℕ) {κ : Type*} (φ : ℕ → κ) (c : κ) :
    schurColorClass N φ c = {a : ℕ | a ∈ Set.Icc 1 N ∧ φ a = c} := rfl

@[simp, grind =]
lemma mem_schurColorClass_iff {N : ℕ} {κ : Type*} {φ : ℕ → κ} {c : κ} {a : ℕ} :
    a ∈ schurColorClass N φ c ↔ (1 ≤ a ∧ a ≤ N) ∧ φ a = c := by
  simp [schurColorClass_def]

/-- The difference edge labeling `col(xy) = φ(|x - y|)` on the complete graph with vertex set
`Finset.Icc 1 (N + 1)`. -/
def diffEdgeLabeling (N : ℕ) {κ : Type*} (φ : ℕ → κ) :
    TopEdgeLabeling (Finset.Icc 1 (N + 1)) κ :=
  EdgeLabeling.mk (fun x y _ ↦ φ (Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ))))
    (fun x y _ ↦ by rw [← neg_sub, Int.natAbs_neg])

/-- Definitional expansion of `SimpleGraph.diffEdgeLabeling`. -/
lemma diffEdgeLabeling_def (N : ℕ) {κ : Type*} (φ : ℕ → κ) :
    diffEdgeLabeling N φ =
      EdgeLabeling.mk (fun x y _ ↦ φ (Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ))))
        (fun x y _ ↦ by rw [← neg_sub, Int.natAbs_neg]) := rfl

@[simp]
lemma diffEdgeLabeling_get {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (x y : Finset.Icc 1 (N + 1)) (h : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Adj x y) :
    (diffEdgeLabeling N φ).get x y h = φ (Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ))) := rfl

/-- An edge `{x, y}` of the complete graph on `Finset.Icc 1 (N + 1)` receives color `c` under
`diffEdgeLabeling N φ` iff `|x - y|` belongs to `schurColorClass N φ c`. -/
lemma diffEdgeLabeling_get_eq_iff_mem_schurColorClass {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {x y : Finset.Icc 1 (N + 1)} (h : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Adj x y)
    {c : κ} :
    (diffEdgeLabeling N φ).get x y h = c ↔
      Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) ∈ schurColorClass N φ c := by
  have hx := Finset.mem_Icc.mp x.2
  have hy := Finset.mem_Icc.mp y.2
  have hne : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr h
  rw [diffEdgeLabeling_get, mem_schurColorClass_iff]
  exact ⟨fun hc ↦ ⟨⟨by omega, by omega⟩, hc⟩, fun hc ↦ hc.2⟩

/-- The spanning `SimpleGraph` on `Finset.Icc 1 (N + 1)` consisting of the edges of subgraph `H`
whose difference color under `φ` equals `c`. -/
def colorSubgraph {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) (c : κ) :
    SimpleGraph (Finset.Icc 1 (N + 1)) :=
  H.spanningCoe ⊓ (diffEdgeLabeling N φ).labelGraph c

/-- Definitional expansion of `SimpleGraph.colorSubgraph`. -/
lemma colorSubgraph_def {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) (c : κ) :
    colorSubgraph φ H c = H.spanningCoe ⊓ (diffEdgeLabeling N φ).labelGraph c := rfl

@[simp, grind =]
lemma colorSubgraph_adj {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {x y : Finset.Icc 1 (N + 1)} :
    (colorSubgraph φ H c).Adj x y ↔
      H.Adj x y ∧ φ (Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ))) = c := by
  rw [colorSubgraph_def, inf_adj, Subgraph.spanningCoe_adj, TopEdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hadj, hne, hcol⟩
    rw [diffEdgeLabeling_get] at hcol
    exact ⟨hadj, hcol⟩
  · rintro ⟨hadj, hcol⟩
    exact ⟨hadj, hadj.ne, hcol⟩

/-- Monotonicity of `SimpleGraph.colorSubgraph` in the subgraph `H`. -/
lemma colorSubgraph_mono {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H₁ H₂ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} (h : H₁ ≤ H₂) (c : κ) :
    colorSubgraph φ H₁ c ≤ colorSubgraph φ H₂ c := by
  intro x y hadj
  rw [colorSubgraph_adj] at hadj ⊢
  exact ⟨h.2 hadj.1, hadj.2⟩

/-- Left endpoint of an edge in `colorSubgraph φ H c` belongs to `H.verts`. -/
lemma fst_mem_verts_of_colorSubgraph_adj {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {x y : Finset.Icc 1 (N + 1)} (h : (colorSubgraph φ H c).Adj x y) :
    x ∈ H.verts :=
  (colorSubgraph_adj.mp h).1.fst_mem

/-- Right endpoint of an edge in `colorSubgraph φ H c` belongs to `H.verts`. -/
lemma snd_mem_verts_of_colorSubgraph_adj {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {x y : Finset.Icc 1 (N + 1)} (h : (colorSubgraph φ H c).Adj x y) :
    y ∈ H.verts :=
  (colorSubgraph_adj.mp h).1.snd_mem

/-- For any edge `{x, y}` of `colorSubgraph φ H c`, `|x - y| ∈ schurColorClass N φ c`. -/
lemma natAbs_sub_mem_schurColorClass_of_colorSubgraph_adj {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {x y : Finset.Icc 1 (N + 1)} (h : (colorSubgraph φ H c).Adj x y) :
    Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) ∈ schurColorClass N φ c := by
  obtain ⟨hadj, hcol⟩ := colorSubgraph_adj.mp h
  exact (diffEdgeLabeling_get_eq_iff_mem_schurColorClass hadj.ne).mp hcol

/-- When `x.1 < y.1` and `x` is adjacent to `y` in `colorSubgraph φ H c`, the positive difference
`y.1 - x.1` lies in `schurColorClass N φ c`. -/
lemma sub_mem_schurColorClass_of_colorSubgraph_adj_of_lt {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {x y : Finset.Icc 1 (N + 1)} (h : (colorSubgraph φ H c).Adj x y) (hlt : x.1 < y.1) :
    y.1 - x.1 ∈ schurColorClass N φ c := by
  have hmem := natAbs_sub_mem_schurColorClass_of_colorSubgraph_adj h
  have heq : Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) = y.1 - x.1 := by omega
  rwa [heq] at hmem

/-- In an induced subgraph `H`, distinct vertices `x, y ∈ H.verts` with `φ(|x - y|) = c` are
adjacent in `colorSubgraph φ H c`. -/
lemma colorSubgraph_adj_of_isInduced {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {x y : Finset.Icc 1 (N + 1)} (hind : H.IsInduced) (hx : x ∈ H.verts) (hy : y ∈ H.verts)
    (hne : x ≠ y) (hcol : φ (Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ))) = c) :
    (colorSubgraph φ H c).Adj x y :=
  colorSubgraph_adj.mpr ⟨hind hx hy hne, hcol⟩

end DiffColoredGraph

section SignedWalks

/-- Number of positive steps (`v_{ℓ - 1} < v_ℓ`) along a walk in a graph on
`Finset.Icc 1 (N + 1)`. -/
def posStepCount {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    {u v : Finset.Icc 1 (N + 1)} : G'.Walk u v → ℕ
  | .nil => 0
  | @Walk.cons _ _ a b _ _ p => posStepCount p + if a.1 < b.1 then 1 else 0

/-- Number of negative steps (`v_ℓ < v_{ℓ - 1}`) along a walk in a graph on
`Finset.Icc 1 (N + 1)`. -/
def negStepCount {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    {u v : Finset.Icc 1 (N + 1)} : G'.Walk u v → ℕ
  | .nil => 0
  | @Walk.cons _ _ a b _ _ p => negStepCount p + if b.1 < a.1 then 1 else 0

@[simp]
lemma posStepCount_nil {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    (u : Finset.Icc 1 (N + 1)) :
    posStepCount (.nil : G'.Walk u u) = 0 := rfl

@[simp]
lemma posStepCount_cons {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    {u v w : Finset.Icc 1 (N + 1)} (h : G'.Adj u v) (p : G'.Walk v w) :
    posStepCount (Walk.cons h p) = posStepCount p + if u.1 < v.1 then 1 else 0 := rfl

@[simp]
lemma posStepCount_concat {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    {u v w : Finset.Icc 1 (N + 1)} (p : G'.Walk u v) (h : G'.Adj v w) :
    posStepCount (p.concat h) = posStepCount p + if v.1 < w.1 then 1 else 0 := by
  induction p with
  | nil => simp [Walk.concat_nil]
  | cons h' p ih =>
    rw [Walk.concat_cons, posStepCount_cons, ih, posStepCount_cons]
    omega

@[simp]
lemma negStepCount_nil {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    (u : Finset.Icc 1 (N + 1)) :
    negStepCount (.nil : G'.Walk u u) = 0 := rfl

@[simp]
lemma negStepCount_cons {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    {u v w : Finset.Icc 1 (N + 1)} (h : G'.Adj u v) (p : G'.Walk v w) :
    negStepCount (Walk.cons h p) = negStepCount p + if v.1 < u.1 then 1 else 0 := rfl

@[simp]
lemma negStepCount_concat {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    {u v w : Finset.Icc 1 (N + 1)} (p : G'.Walk u v) (h : G'.Adj v w) :
    negStepCount (p.concat h) = negStepCount p + if w.1 < v.1 then 1 else 0 := by
  induction p with
  | nil => simp [Walk.concat_nil]
  | cons h' p ih =>
    rw [Walk.concat_cons, negStepCount_cons, ih, negStepCount_cons]
    omega

@[simp]
lemma posStepCount_copy {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    {u v u' v' : Finset.Icc 1 (N + 1)} (p : G'.Walk u v) (hu : u = u') (hv : v = v') :
    posStepCount (p.copy hu hv) = posStepCount p := by
  subst_vars
  rfl

@[simp]
lemma negStepCount_copy {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    {u v u' v' : Finset.Icc 1 (N + 1)} (p : G'.Walk u v) (hu : u = u') (hv : v = v') :
    negStepCount (p.copy hu hv) = negStepCount p := by
  subst_vars
  rfl

/-- Every step of a walk is either positive or negative, so `posStepCount w + negStepCount w`
equals `w.length`. -/
lemma posStepCount_add_negStepCount_eq_length {N : ℕ} {G' : SimpleGraph (Finset.Icc 1 (N + 1))}
    {u v : Finset.Icc 1 (N + 1)} (w : G'.Walk u v) :
    posStepCount w + negStepCount w = w.length := by
  induction w with
  | nil => rfl
  | @cons a b _ h p ih =>
    have hne : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr h.ne
    rw [posStepCount_cons, negStepCount_cons, Walk.length_cons]
    split_ifs <;> omega

/-- A dart `d` of `colorSubgraph φ H c` has step difference `d.snd - d.fst ∈ A_c` (in `ℤ`) iff
`d.fst.1 < d.snd.1`. -/
lemma dart_sub_mem_image_schurColorClass_iff {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    (d : (colorSubgraph φ H c).Dart) :
    (d.snd.1 : ℤ) - (d.fst.1 : ℤ) ∈ (Nat.cast '' schurColorClass N φ c : Set ℤ) ↔
      d.fst.1 < d.snd.1 := by
  constructor
  · rintro ⟨a, ha, ha_eq⟩
    have ha1 := (mem_schurColorClass_iff.mp ha).1.1
    omega
  · intro hlt
    exact ⟨d.snd.1 - d.fst.1, sub_mem_schurColorClass_of_colorSubgraph_adj_of_lt d.adj hlt,
      by omega⟩

/-- A dart `d` of `colorSubgraph φ H c` has step difference `d.snd - d.fst ∈ -A_c` (in `ℤ`) iff
`d.snd.1 < d.fst.1`. -/
lemma dart_sub_mem_neg_image_schurColorClass_iff {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    (d : (colorSubgraph φ H c).Dart) :
    (d.snd.1 : ℤ) - (d.fst.1 : ℤ) ∈ -(Nat.cast '' schurColorClass N φ c : Set ℤ) ↔
      d.snd.1 < d.fst.1 := by
  rw [Set.mem_neg, neg_sub]
  let d' : (colorSubgraph φ H c).Dart := ⟨(d.snd, d.fst), d.adj.symm⟩
  exact dart_sub_mem_image_schurColorClass_iff d'

/-- Dart-filter characterization of `posStepCount` on `colorSubgraph φ H c`: `posStepCount w`
counts the darts `d` along `w` whose step difference `d.snd - d.fst` lies in `A_c`. -/
lemma posStepCount_eq_length_filter_darts {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    [DecidablePred fun d : (colorSubgraph φ H c).Dart ↦
      (d.snd.1 : ℤ) - (d.fst.1 : ℤ) ∈ (Nat.cast '' schurColorClass N φ c : Set ℤ)]
    {u v : Finset.Icc 1 (N + 1)} (w : (colorSubgraph φ H c).Walk u v) :
    posStepCount w =
      (w.darts.filter fun d ↦
        decide ((d.snd.1 : ℤ) - (d.fst.1 : ℤ) ∈
          (Nat.cast '' schurColorClass N φ c : Set ℤ))).length := by
  induction w with
  | nil => simp
  | @cons a b _ h p ih =>
    let d₀ : (colorSubgraph φ H c).Dart := ⟨(a, b), h⟩
    have hd₀ := dart_sub_mem_image_schurColorClass_iff d₀
    rw [posStepCount_cons, Walk.darts_cons, List.filter_cons, ih]
    by_cases hlt : a.1 < b.1
    · have hmem : (d₀.snd.1 : ℤ) - (d₀.fst.1 : ℤ) ∈
          (Nat.cast '' schurColorClass N φ c : Set ℤ) := hd₀.mpr hlt
      simp [d₀, hlt, hmem]
    · have hnmem : (d₀.snd.1 : ℤ) - (d₀.fst.1 : ℤ) ∉
          (Nat.cast '' schurColorClass N φ c : Set ℤ) := fun hm ↦ hlt (hd₀.mp hm)
      simp [d₀, hlt, hnmem]

/-- Dart-filter characterization of `negStepCount` on `colorSubgraph φ H c`: `negStepCount w`
counts the darts `d` along `w` whose step difference `d.snd - d.fst` lies in `-A_c`. -/
lemma negStepCount_eq_length_filter_darts {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    [DecidablePred fun d : (colorSubgraph φ H c).Dart ↦
      (d.snd.1 : ℤ) - (d.fst.1 : ℤ) ∈ -(Nat.cast '' schurColorClass N φ c : Set ℤ)]
    {u v : Finset.Icc 1 (N + 1)} (w : (colorSubgraph φ H c).Walk u v) :
    negStepCount w =
      (w.darts.filter fun d ↦
        decide ((d.snd.1 : ℤ) - (d.fst.1 : ℤ) ∈
          -(Nat.cast '' schurColorClass N φ c : Set ℤ))).length := by
  induction w with
  | nil => simp
  | @cons a b _ h p ih =>
    let d₀ : (colorSubgraph φ H c).Dart := ⟨(a, b), h⟩
    have hd₀ := dart_sub_mem_neg_image_schurColorClass_iff d₀
    rw [negStepCount_cons, Walk.darts_cons, List.filter_cons, ih]
    by_cases hlt : b.1 < a.1
    · have hmem : (d₀.snd.1 : ℤ) - (d₀.fst.1 : ℤ) ∈
          -(Nat.cast '' schurColorClass N φ c : Set ℤ) := hd₀.mpr hlt
      simp [d₀, hlt, hmem]
    · have hnmem : (d₀.snd.1 : ℤ) - (d₀.fst.1 : ℤ) ∉
          -(Nat.cast '' schurColorClass N φ c : Set ℤ) := fun hm ↦ hlt (hd₀.mp hm)
      simp [d₀, hlt, hnmem]

/-- The walk endpoint set $Z_{i,j} = Z(H, v, c, i, j)$: the set of vertices `x ∈ V(H)` reachable
from `v ∈ V(H)` by a color-`c` walk in `H` of length `i` with `i - j` positive steps and `j`
negative steps. -/
def walkEndpointSet {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (v : Finset.Icc 1 (N + 1)) (c : κ) (i j : ℕ) : Set (Finset.Icc 1 (N + 1)) :=
  {x ∈ H.verts | v ∈ H.verts ∧ ∃ w : (colorSubgraph φ H c).Walk v x,
    w.length = i ∧ posStepCount w = i - j ∧ negStepCount w = j}

/-- Definitional expansion of `SimpleGraph.walkEndpointSet`. -/
lemma walkEndpointSet_def {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (v : Finset.Icc 1 (N + 1)) (c : κ) (i j : ℕ) :
    walkEndpointSet φ H v c i j =
      {x ∈ H.verts | v ∈ H.verts ∧ ∃ w : (colorSubgraph φ H c).Walk v x,
        w.length = i ∧ posStepCount w = i - j ∧ negStepCount w = j} := rfl

@[simp, grind =]
lemma mem_walkEndpointSet_iff {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v x : Finset.Icc 1 (N + 1)} {c : κ} {i j : ℕ} :
    x ∈ walkEndpointSet φ H v c i j ↔
      x ∈ H.verts ∧ v ∈ H.verts ∧ ∃ w : (colorSubgraph φ H c).Walk v x,
        w.length = i ∧ posStepCount w = i - j ∧ negStepCount w = j := Iff.rfl

/-- Every vertex in `walkEndpointSet φ H v c i j` belongs to `H.verts`. -/
lemma walkEndpointSet_subset_verts {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v : Finset.Icc 1 (N + 1)} {c : κ} {i j : ℕ} :
    walkEndpointSet φ H v c i j ⊆ H.verts :=
  fun _ hx ↦ hx.1

/-- For `v ∈ H.verts`, the zero-step endpoint set $Z_{0,0}$ equals `{v}`. -/
@[simp]
lemma walkEndpointSet_zero_zero {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {v : Finset.Icc 1 (N + 1)} (hv : v ∈ H.verts) (c : κ) :
    walkEndpointSet φ H v c 0 0 = {v} := by
  ext x
  rw [mem_walkEndpointSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, w, hlen, -, -⟩
    exact (Walk.eq_of_length_eq_zero hlen).symm
  · rintro rfl
    exact ⟨hv, hv, .nil, rfl, rfl, rfl⟩

/-- Membership in `walkEndpointSet φ H v c i j` implies `j ≤ i`. -/
lemma le_of_mem_walkEndpointSet {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v x : Finset.Icc 1 (N + 1)} {c : κ} {i j : ℕ}
    (hx : x ∈ walkEndpointSet φ H v c i j) :
    j ≤ i := by
  obtain ⟨_, _, w, hlen, _, hneg⟩ := hx
  have htot := posStepCount_add_negStepCount_eq_length w
  omega

/-- Every vertex in `walkEndpointSet φ H v c i j` for `1 ≤ i` has an incident color-`c` edge in
`H`. -/
lemma exists_adj_of_mem_walkEndpointSet {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v x : Finset.Icc 1 (N + 1)} {c : κ} {i j : ℕ}
    (hi : 1 ≤ i) (hx : x ∈ walkEndpointSet φ H v c i j) :
    ∃ y ∈ H.verts, (colorSubgraph φ H c).Adj y x := by
  obtain ⟨_, _, w, hlen, -, -⟩ := hx
  cases w with
  | nil =>
    simp only [Walk.length_nil] at hlen
    omega
  | cons h p =>
    obtain ⟨y, _, hyx, _⟩ := Walk.exists_cons_eq_concat h p
    exact ⟨y, fst_mem_verts_of_colorSubgraph_adj hyx, hyx⟩

private lemma exists_sum_eq_of_walk {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {u x : Finset.Icc 1 (N + 1)} (w : (colorSubgraph φ H c).Walk u x) :
    ∃ (a : Fin (posStepCount w) → ℕ) (b : Fin (negStepCount w) → ℕ),
      (∀ k, a k ∈ schurColorClass N φ c) ∧
      (∀ k, b k ∈ schurColorClass N φ c) ∧
      x.1 + ∑ k, b k = u.1 + ∑ k, a k := by
  induction w with
  | nil =>
    exact ⟨Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, rfl⟩
  | @cons u₁ u₂ x hadj p ih =>
    obtain ⟨a', b', ha', hb', hsum⟩ := ih
    have hne : u₁.1 ≠ u₂.1 := Subtype.coe_ne_coe.mpr hadj.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : posStepCount (Walk.cons hadj p) = posStepCount p + 1 := by simp [hlt]
      have hneg : negStepCount (Walk.cons hadj p) = negStepCount p := by
        have : ¬ u₂.1 < u₁.1 := by omega
        simp [this]
      let a₀ : Fin (posStepCount p + 1) → ℕ := Fin.cons (u₂.1 - u₁.1) a'
      have ha₀ : ∀ k, a₀ k ∈ schurColorClass N φ c :=
        Fin.cases (sub_mem_schurColorClass_of_colorSubgraph_adj_of_lt hadj hlt) ha'
      have hsum₀ : x.1 + ∑ k, b' k = u₁.1 + ∑ k, a₀ k := by
        rw [Fin.sum_univ_succ]
        dsimp only [a₀]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      refine ⟨fun k ↦ a₀ ((Fin.castOrderIso hpos).toEquiv k),
        fun k ↦ b' ((Fin.castOrderIso hneg).toEquiv k), fun k ↦ ha₀ _, fun k ↦ hb' _, ?_⟩
      rwa [Equiv.sum_comp (Fin.castOrderIso hneg).toEquiv b',
        Equiv.sum_comp (Fin.castOrderIso hpos).toEquiv a₀]
    · have hpos : posStepCount (Walk.cons hadj p) = posStepCount p := by
        have : ¬ u₁.1 < u₂.1 := by omega
        simp [this]
      have hneg : negStepCount (Walk.cons hadj p) = negStepCount p + 1 := by simp [hgt]
      let b₀ : Fin (negStepCount p + 1) → ℕ := Fin.cons (u₁.1 - u₂.1) b'
      have hb₀ : ∀ k, b₀ k ∈ schurColorClass N φ c :=
        Fin.cases (sub_mem_schurColorClass_of_colorSubgraph_adj_of_lt hadj.symm hgt) hb'
      have hsum₀ : x.1 + ∑ k, b₀ k = u₁.1 + ∑ k, a' k := by
        rw [Fin.sum_univ_succ]
        dsimp only [b₀]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      refine ⟨fun k ↦ a' ((Fin.castOrderIso hpos).toEquiv k),
        fun k ↦ b₀ ((Fin.castOrderIso hneg).toEquiv k), fun k ↦ ha' _, fun k ↦ hb₀ _, ?_⟩
      rwa [Equiv.sum_comp (Fin.castOrderIso hneg).toEquiv b₀,
        Equiv.sum_comp (Fin.castOrderIso hpos).toEquiv a']

/-- Charge representation of vertices in `walkEndpointSet φ H v c i j`: every `x ∈ Z_{i,j}`
satisfies `x + b_1 + ⋯ + b_j = v + a_1 + ⋯ + a_{i - j}` for elements `a_k, b_k ∈ A_c`. -/
theorem exists_sum_eq_of_mem_walkEndpointSet {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v x : Finset.Icc 1 (N + 1)} {c : κ} {i j : ℕ}
    (hx : x ∈ walkEndpointSet φ H v c i j) :
    ∃ (a : Fin (i - j) → ℕ) (b : Fin j → ℕ),
      (∀ k, a k ∈ schurColorClass N φ c) ∧
      (∀ k, b k ∈ schurColorClass N φ c) ∧
      x.1 + ∑ k, b k = v.1 + ∑ k, a k := by
  obtain ⟨_, _, w, _, hpos, hneg⟩ := hx
  obtain ⟨a, b, ha, hb, hsum⟩ := exists_sum_eq_of_walk w
  refine ⟨fun k ↦ a ((Fin.castOrderIso hpos.symm).toEquiv k),
    fun k ↦ b ((Fin.castOrderIso hneg.symm).toEquiv k), fun k ↦ ha _, fun k ↦ hb _, ?_⟩
  rwa [Equiv.sum_comp (Fin.castOrderIso hneg.symm).toEquiv b,
    Equiv.sum_comp (Fin.castOrderIso hpos.symm).toEquiv a]

end SignedWalks

section ColorNeighborhoodAndDegree

/-- The color-`c` neighborhood $N_c^H(Z)$ of a vertex set `Z` inside `H`: the set of vertices
`y` adjacent in `colorSubgraph φ H c` to at least one `z ∈ Z`. -/
def colorNeighborhood {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) (c : κ)
    (Z : Set (Finset.Icc 1 (N + 1))) : Set (Finset.Icc 1 (N + 1)) :=
  {y : Finset.Icc 1 (N + 1) | ∃ z ∈ Z, (colorSubgraph φ H c).Adj z y}

/-- Definitional expansion of `SimpleGraph.colorNeighborhood`. -/
lemma colorNeighborhood_def {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) (c : κ)
    (Z : Set (Finset.Icc 1 (N + 1))) :
    colorNeighborhood φ H c Z =
      {y : Finset.Icc 1 (N + 1) | ∃ z ∈ Z, (colorSubgraph φ H c).Adj z y} := rfl

@[simp, grind =]
lemma mem_colorNeighborhood_iff {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {Z : Set (Finset.Icc 1 (N + 1))} {y : Finset.Icc 1 (N + 1)} :
    y ∈ colorNeighborhood φ H c Z ↔ ∃ z ∈ Z, (colorSubgraph φ H c).Adj z y := Iff.rfl

/-- Every vertex of `colorNeighborhood φ H c Z` belongs to `H.verts`. -/
lemma colorNeighborhood_subset_verts {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {Z : Set (Finset.Icc 1 (N + 1))} :
    colorNeighborhood φ H c Z ⊆ H.verts :=
  fun _ ⟨_, _, hadj⟩ ↦ snd_mem_verts_of_colorSubgraph_adj hadj

@[simp]
lemma colorNeighborhood_empty {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) (c : κ) :
    colorNeighborhood φ H c ∅ = ∅ := by
  ext y
  simp

@[simp]
lemma colorNeighborhood_singleton {N : ℕ} {κ : Type*} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) (c : κ)
    (v : Finset.Icc 1 (N + 1)) :
    colorNeighborhood φ H c {v} = (colorSubgraph φ H c).neighborSet v := by
  ext y
  simp

/-- A subset `Z` is disjoint from its color-`c` neighborhood `colorNeighborhood φ H c Z` iff `Z`
is an independent set in `colorSubgraph φ H c`. -/
lemma disjoint_colorNeighborhood_iff_isIndepSet {N : ℕ} {κ : Type*} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} {c : κ}
    {Z : Set (Finset.Icc 1 (N + 1))} :
    Disjoint Z (colorNeighborhood φ H c Z) ↔ (colorSubgraph φ H c).IsIndepSet Z := by
  rw [Set.disjoint_left]
  constructor
  · intro hdisj x hx y hy _ hadj
    exact hdisj hy ⟨x, hx, hadj⟩
  · intro hind y hy ⟨x, hx, hadj⟩
    exact hind hx hy hadj.ne hadj

/-- Set of colors in `Fin r` appearing on edges of `H` incident to `u`. -/
def subgraphIncidentColors {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) : Set (Fin r) :=
  {c : Fin r | ∃ w, (colorSubgraph φ H c).Adj u w}

/-- Definitional expansion of `SimpleGraph.subgraphIncidentColors`. -/
lemma subgraphIncidentColors_def {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) :
    subgraphIncidentColors φ H u = {c : Fin r | ∃ w, (colorSubgraph φ H c).Adj u w} := rfl

@[simp, grind =]
lemma mem_subgraphIncidentColors_iff {r N : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {u : Finset.Icc 1 (N + 1)} {c : Fin r} :
    c ∈ subgraphIncidentColors φ H u ↔ ∃ w, (colorSubgraph φ H c).Adj u w := Iff.rfl

/-- The color-degree $d_H(u)$ of a vertex `u` in `H`: the number of distinct colors incident to
`u` in `H`. -/
noncomputable def subgraphColorDegree {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) : ℕ :=
  (subgraphIncidentColors φ H u).ncard

/-- Definitional expansion of `SimpleGraph.subgraphColorDegree`. -/
lemma subgraphColorDegree_def {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) :
    subgraphColorDegree φ H u = (subgraphIncidentColors φ H u).ncard := rfl

/-- For `u ∈ H.verts`, `subgraphIncidentColors φ H u` coincides with the incident color set of
`EdgeLabeling.pullback (diffEdgeLabeling N φ) H.hom` at `⟨u, hu⟩`. -/
lemma subgraphIncidentColors_eq_incidentColorSet_pullback {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {u : Finset.Icc 1 (N + 1)} (hu : u ∈ H.verts) :
    subgraphIncidentColors φ H u =
      (EdgeLabeling.pullback (diffEdgeLabeling N φ) H.hom).incidentColorSet ⟨u, hu⟩ := by
  ext c
  rw [mem_subgraphIncidentColors_iff, EdgeLabeling.mem_incidentColorSet_iff]
  constructor
  · rintro ⟨w, hadj⟩
    obtain ⟨hadjH, hcol⟩ := colorSubgraph_adj.mp hadj
    exact ⟨⟨w, hadjH.snd_mem⟩, hadjH, hcol⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.1, colorSubgraph_adj.mpr ⟨hw, rfl⟩⟩

/-- Bridge to `SimpleGraph.EdgeLabeling.colorDegree`: for `u ∈ H.verts`,
`subgraphColorDegree φ H u` equals the local edge-coloring color degree of the pulled-back
difference labeling on `H.coe`. -/
theorem subgraphColorDegree_eq_colorDegree_pullback {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {u : Finset.Icc 1 (N + 1)} (hu : u ∈ H.verts) :
    subgraphColorDegree φ H u =
      (EdgeLabeling.pullback (diffEdgeLabeling N φ) H.hom).colorDegree ⟨u, hu⟩ := by
  rw [subgraphColorDegree_def, EdgeLabeling.colorDegree_def,
    subgraphIncidentColors_eq_incidentColorSet_pullback φ H hu]

/-- Every vertex has color-degree at most `r`. -/
lemma subgraphColorDegree_le_colors {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) :
    subgraphColorDegree φ H u ≤ r := by
  rw [subgraphColorDegree_def]
  calc (subgraphIncidentColors φ H u).ncard
      ≤ (Set.univ : Set (Fin r)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = r := by simp

/-- Monotonicity of `subgraphIncidentColors` in the subgraph `H`. -/
lemma subgraphIncidentColors_mono {r N : ℕ} {φ : ℕ → Fin r}
    {H' H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} (h : H' ≤ H)
    (u : Finset.Icc 1 (N + 1)) :
    subgraphIncidentColors φ H' u ⊆ subgraphIncidentColors φ H u :=
  fun c ⟨w, hw⟩ ↦ ⟨w, colorSubgraph_mono h c hw⟩

/-- Monotonicity of `subgraphColorDegree` in the subgraph `H`. -/
lemma subgraphColorDegree_mono {r N : ℕ} {φ : ℕ → Fin r}
    {H' H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} (h : H' ≤ H)
    (u : Finset.Icc 1 (N + 1)) :
    subgraphColorDegree φ H' u ≤ subgraphColorDegree φ H u :=
  Set.ncard_le_ncard (subgraphIncidentColors_mono h u) (Set.toFinite _)

/-- A vertex outside `H.verts` has color-degree `0` in `H`. -/
lemma subgraphColorDegree_eq_zero_of_notMem_verts {r N : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {u : Finset.Icc 1 (N + 1)} (hu : u ∉ H.verts) :
    subgraphColorDegree φ H u = 0 := by
  have hemp : subgraphIncidentColors φ H u = ∅ := by
    ext c
    simp only [mem_subgraphIncidentColors_iff, Set.mem_empty_iff_false, iff_false, not_exists]
    exact fun w hadj ↦ hu (fst_mem_verts_of_colorSubgraph_adj hadj)
  rw [subgraphColorDegree_def, hemp, Set.ncard_empty]

/-- When `H.verts` has at most one vertex, every vertex has color-degree `0` in `H`. -/
lemma subgraphColorDegree_eq_zero_of_subsingleton_verts {r N : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    (hsub : H.verts.Subsingleton) (u : Finset.Icc 1 (N + 1)) :
    subgraphColorDegree φ H u = 0 := by
  have hemp : subgraphIncidentColors φ H u = ∅ := by
    ext c
    simp only [mem_subgraphIncidentColors_iff, Set.mem_empty_iff_false, iff_false, not_exists]
    intro w hadj
    exact hadj.ne (hsub (fst_mem_verts_of_colorSubgraph_adj hadj)
      (snd_mem_verts_of_colorSubgraph_adj hadj))
  rw [subgraphColorDegree_def, hemp, Set.ncard_empty]

/-- In an induced subgraph `H` containing at least two distinct vertices `u ≠ w`, the color-degree
of `u` is at least `1`. -/
lemma subgraphColorDegree_pos_of_isInduced {r N : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {u w : Finset.Icc 1 (N + 1)} (hind : H.IsInduced) (hu : u ∈ H.verts) (hw : w ∈ H.verts)
    (hne : u ≠ w) :
    1 ≤ subgraphColorDegree φ H u := by
  let c : Fin r := φ (Int.natAbs ((u.1 : ℤ) - (w.1 : ℤ)))
  have hc : c ∈ subgraphIncidentColors φ H u :=
    ⟨w, colorSubgraph_adj_of_isInduced hind hu hw hne rfl⟩
  rw [subgraphColorDegree_def]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hc⟩

/-- Strict color-degree drop: if `H' ≤ H`, color `c` is incident to `u` in `H`, and `u` has no
color-`c` incident edges remaining in `H'`, then `d_{H'}(u) + 1 ≤ d_H(u)`. -/
theorem subgraphColorDegree_add_one_le_of_not_adj {r N : ℕ} {φ : ℕ → Fin r}
    {H' H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {u : Finset.Icc 1 (N + 1)} {c : Fin r}
    (hsub : H' ≤ H) (hc : c ∈ subgraphIncidentColors φ H u)
    (hno : ∀ w, H'.Adj u w → ¬ (colorSubgraph φ H c).Adj u w) :
    subgraphColorDegree φ H' u + 1 ≤ subgraphColorDegree φ H u := by
  have hinc : subgraphIncidentColors φ H' u ⊆ subgraphIncidentColors φ H u \ {c} := by
    rintro d ⟨w, hadj'⟩
    refine ⟨subgraphIncidentColors_mono hsub u ⟨w, hadj'⟩, ?_⟩
    rw [Set.mem_singleton_iff]
    rintro rfl
    obtain ⟨hadjH', hcol⟩ := colorSubgraph_adj.mp hadj'
    exact hno w hadjH' (colorSubgraph_adj.mpr ⟨hsub.2 hadjH', hcol⟩)
  have hfin : (subgraphIncidentColors φ H u).Finite := Set.toFinite _
  have hle := Set.ncard_le_ncard hinc hfin.sdiff
  rw [Set.ncard_sdiff_singleton_of_mem hc] at hle
  have hpos : 0 < (subgraphIncidentColors φ H u).ncard := (Set.ncard_pos hfin).mpr ⟨c, hc⟩
  rw [subgraphColorDegree_def, subgraphColorDegree_def]
  omega

end ColorNeighborhoodAndDegree

section VertexAndSetWeights

/-- The vertex weight $w_H(u) = \prod_{k=1}^{d_H(u)} \frac{1}{1 + 2 k^{1/m}}$. -/
noncomputable def vertexWeight (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) : ℝ :=
  ∏ k ∈ Finset.Icc 1 (subgraphColorDegree φ H u),
    (1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ))))

/-- Definitional expansion of `SimpleGraph.vertexWeight`. -/
lemma vertexWeight_def (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) :
    vertexWeight m φ H u =
      ∏ k ∈ Finset.Icc 1 (subgraphColorDegree φ H u),
        (1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ)))) := rfl

/-- The total weight $w_H(U) = \sum_{u \in U} w_H(u)$ of a subset `U ⊆ Finset.Icc 1 (N + 1)`. -/
noncomputable def setWeight (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (U : Set (Finset.Icc 1 (N + 1))) : ℝ := by
  classical
  exact ∑ u : Finset.Icc 1 (N + 1), if u ∈ U then vertexWeight m φ H u else 0

/-- Definitional expansion of `SimpleGraph.setWeight`. -/
lemma setWeight_def (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (U : Set (Finset.Icc 1 (N + 1))) :
    setWeight m φ H U = by
      classical
      exact ∑ u : Finset.Icc 1 (N + 1), if u ∈ U then vertexWeight m φ H u else 0 := rfl

/-- Summation formula for `SimpleGraph.setWeight` under any `DecidablePred (· ∈ U)` instance. -/
lemma setWeight_eq_sum_ite (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (U : Set (Finset.Icc 1 (N + 1))) [DecidablePred (· ∈ U)] :
    setWeight m φ H U = ∑ u : Finset.Icc 1 (N + 1), if u ∈ U then vertexWeight m φ H u else 0 := by
  rw [setWeight_def]
  congr 1
  ext u
  split_ifs <;> rfl

private lemma weightFactor_pos (m k : ℕ) :
    0 < 1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ))) := by
  have hrpow : 0 ≤ (k : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  exact one_div_pos.mpr (by linarith)

private lemma weightFactor_le_one (m k : ℕ) :
    1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ))) ≤ 1 := by
  have hrpow : 0 ≤ (k : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Strict positivity of `SimpleGraph.vertexWeight`. -/
lemma vertexWeight_pos (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) :
    0 < vertexWeight m φ H u :=
  Finset.prod_pos fun k _ ↦ weightFactor_pos m k

/-- Nonnegativity of `SimpleGraph.vertexWeight`. -/
lemma vertexWeight_nonneg (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) :
    0 ≤ vertexWeight m φ H u :=
  (vertexWeight_pos m φ H u).le

@[simp]
lemma vertexWeight_of_subgraphColorDegree_eq_zero (m : ℕ) {r N : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {u : Finset.Icc 1 (N + 1)} (h : subgraphColorDegree φ H u = 0) :
    vertexWeight m φ H u = 1 := by
  rw [vertexWeight_def, h]
  simp

/-- Every vertex weight is at most `1`. -/
lemma vertexWeight_le_one (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) :
    vertexWeight m φ H u ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ ↦ (weightFactor_pos m k).le) (fun k _ ↦ weightFactor_le_one m k)

/-- Antitonicity of `vertexWeight` with respect to `subgraphColorDegree`. -/
lemma vertexWeight_anti_of_subgraphColorDegree_le (m : ℕ) {r N : ℕ} {φ : ℕ → Fin r}
    {H' H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {u' u : Finset.Icc 1 (N + 1)}
    (hdeg : subgraphColorDegree φ H' u' ≤ subgraphColorDegree φ H u) :
    vertexWeight m φ H u ≤ vertexWeight m φ H' u' := by
  rw [vertexWeight_def, vertexWeight_def]
  exact Finset.prod_le_prod_of_subset_of_le_one₀
    (Finset.Icc_subset_Icc_right hdeg)
    (fun k _ ↦ (weightFactor_pos m k).le)
    (fun k _ _ ↦ weightFactor_le_one m k)

/-- Antitonicity of `vertexWeight` in the subgraph: if `H' ≤ H`, then `w_H(u) ≤ w_{H'}(u)`. -/
lemma vertexWeight_anti_subgraph (m : ℕ) {r N : ℕ} {φ : ℕ → Fin r}
    {H' H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph} (h : H' ≤ H)
    (u : Finset.Icc 1 (N + 1)) :
    vertexWeight m φ H u ≤ vertexWeight m φ H' u :=
  vertexWeight_anti_of_subgraphColorDegree_le m (subgraphColorDegree_mono h u)

/-- Multiplicative weight boost on color-degree drop: if `d ≤ d_H(u)` and `d_{H'}(u) + 1 ≤ d_H(u)`,
then `(1 + 2 d^{1/m}) w_H(u) ≤ w_{H'}(u)`. -/
theorem mul_vertexWeight_le_of_subgraphColorDegree_add_one_le (m : ℕ) {r N d : ℕ} {φ : ℕ → Fin r}
    {H' H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {u : Finset.Icc 1 (N + 1)}
    (hd : d ≤ subgraphColorDegree φ H u)
    (hdrop : subgraphColorDegree φ H' u + 1 ≤ subgraphColorDegree φ H u) :
    (1 + 2 * (d : ℝ) ^ (1 / (m : ℝ))) * vertexWeight m φ H u ≤ vertexWeight m φ H' u := by
  set D := subgraphColorDegree φ H u
  have hD1 : 1 ≤ D := by omega
  have hIcc : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : D ∉ Finset.Icc 1 (D - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsplit : vertexWeight m φ H u =
      (1 / (1 + 2 * (D : ℝ) ^ (1 / (m : ℝ)))) *
        ∏ k ∈ Finset.Icc 1 (D - 1), (1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ)))) := by
    rw [vertexWeight_def, show subgraphColorDegree φ H u = D from rfl, hIcc,
      Finset.prod_insert hnotMem]
  have hden_pos : 0 < 1 + 2 * (D : ℝ) ^ (1 / (m : ℝ)) := by
    have := Real.rpow_nonneg (Nat.cast_nonneg D) (1 / (m : ℝ))
    linarith
  have hfac_le : 1 + 2 * (d : ℝ) ^ (1 / (m : ℝ)) ≤ 1 + 2 * (D : ℝ) ^ (1 / (m : ℝ)) := by
    have hrpow : (d : ℝ) ^ (1 / (m : ℝ)) ≤ (D : ℝ) ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd)
        (one_div_nonneg.mpr (Nat.cast_nonneg m))
    linarith
  have hprod_le : ∏ k ∈ Finset.Icc 1 (D - 1), (1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ)))) ≤
      vertexWeight m φ H' u := by
    rw [vertexWeight_def]
    exact Finset.prod_le_prod_of_subset_of_le_one₀
      (Finset.Icc_subset_Icc_right (by omega))
      (fun k _ ↦ (weightFactor_pos m k).le)
      (fun k _ _ ↦ weightFactor_le_one m k)
  calc (1 + 2 * (d : ℝ) ^ (1 / (m : ℝ))) * vertexWeight m φ H u
      ≤ (1 + 2 * (D : ℝ) ^ (1 / (m : ℝ))) * vertexWeight m φ H u :=
        mul_le_mul_of_nonneg_right hfac_le (vertexWeight_nonneg m φ H u)
    _ = ∏ k ∈ Finset.Icc 1 (D - 1), (1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ)))) := by
        rw [hsplit, ← mul_assoc, mul_one_div_cancel hden_pos.ne', one_mul]
    _ ≤ vertexWeight m φ H' u := hprod_le

/-- Universal lower bound on `vertexWeight`: since `d_H(u) ≤ r`, every vertex has weight at least
`∏_{k = 1}^r 1 / (1 + 2 k^{1/m})`. -/
lemma prod_le_vertexWeight (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) :
    ∏ k ∈ Finset.Icc 1 r, (1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ)))) ≤ vertexWeight m φ H u := by
  rw [vertexWeight_def]
  exact Finset.prod_le_prod_of_subset_of_le_one₀
    (Finset.Icc_subset_Icc_right (subgraphColorDegree_le_colors φ H u))
    (fun k _ ↦ (weightFactor_pos m k).le)
    (fun k _ _ ↦ weightFactor_le_one m k)

@[simp]
lemma setWeight_empty (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) :
    setWeight m φ H ∅ = 0 := by
  rw [setWeight_def]
  simp

@[simp]
lemma setWeight_singleton (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (u : Finset.Icc 1 (N + 1)) :
    setWeight m φ H {u} = vertexWeight m φ H u := by
  classical
  rw [setWeight_eq_sum_ite]
  simp

@[simp]
lemma setWeight_univ (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) :
    setWeight m φ H Set.univ = ∑ u : Finset.Icc 1 (N + 1), vertexWeight m φ H u := by
  rw [setWeight_def]
  simp

/-- Nonnegativity of `SimpleGraph.setWeight`. -/
lemma setWeight_nonneg (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (U : Set (Finset.Icc 1 (N + 1))) :
    0 ≤ setWeight m φ H U := by
  classical
  rw [setWeight_eq_sum_ite]
  exact Finset.sum_nonneg fun u _ ↦ by
    split_ifs
    · exact vertexWeight_nonneg m φ H u
    · exact le_rfl

/-- `setWeight m φ H U` is strictly positive iff `U` is nonempty. -/
lemma setWeight_pos_iff (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {U : Set (Finset.Icc 1 (N + 1))} :
    0 < setWeight m φ H U ↔ U.Nonempty := by
  classical
  rw [setWeight_eq_sum_ite, Finset.sum_pos_iff_of_nonneg (fun u _ ↦ by
    split_ifs
    · exact vertexWeight_nonneg m φ H u
    · exact le_rfl)]
  constructor
  · rintro ⟨u, _, hu⟩
    by_cases hU : u ∈ U
    · exact ⟨u, hU⟩
    · simp [hU] at hu
  · rintro ⟨u, hu⟩
    exact ⟨u, Finset.mem_univ u, by simp [hu, vertexWeight_pos]⟩

@[simp]
lemma setWeight_eq_zero_iff (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {U : Set (Finset.Icc 1 (N + 1))} :
    setWeight m φ H U = 0 ↔ U = ∅ := by
  have hnn := setWeight_nonneg m φ H U
  rw [← Set.not_nonempty_iff_eq_empty, ← setWeight_pos_iff m φ H]
  constructor <;> intro h <;> linarith

/-- Monotonicity of `SimpleGraph.setWeight` in the vertex subset `U`. -/
lemma setWeight_mono (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {U₁ U₂ : Set (Finset.Icc 1 (N + 1))} (h : U₁ ⊆ U₂) :
    setWeight m φ H U₁ ≤ setWeight m φ H U₂ := by
  classical
  rw [setWeight_eq_sum_ite, setWeight_eq_sum_ite]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases h1 : u ∈ U₁
  · simp [h1, h h1]
  · by_cases h2 : u ∈ U₂ <;> simp [h1, h2, vertexWeight_nonneg]

/-- Pointwise scaled comparison of `setWeight` across two subgraphs `H₁` and `H₂`. -/
lemma mul_setWeight_le_setWeight_of_forall {m r N : ℕ} {φ : ℕ → Fin r}
    {H₁ H₂ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {U : Set (Finset.Icc 1 (N + 1))} {α : ℝ}
    (h : ∀ u ∈ U, α * vertexWeight m φ H₁ u ≤ vertexWeight m φ H₂ u) :
    α * setWeight m φ H₁ U ≤ setWeight m φ H₂ U := by
  classical
  rw [setWeight_eq_sum_ite, setWeight_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hu : u ∈ U
  · simpa [hu] using h u hu
  · simp [hu]

/-- Pointwise comparison of `setWeight` across two subgraphs `H₁` and `H₂`. -/
lemma setWeight_le_setWeight_of_forall {m r N : ℕ} {φ : ℕ → Fin r}
    {H₁ H₂ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {U : Set (Finset.Icc 1 (N + 1))}
    (h : ∀ u ∈ U, vertexWeight m φ H₁ u ≤ vertexWeight m φ H₂ u) :
    setWeight m φ H₁ U ≤ setWeight m φ H₂ U := by
  simpa only [one_mul] using
    mul_setWeight_le_setWeight_of_forall (α := 1) fun u hu ↦ by simpa only [one_mul] using h u hu

/-- Additivity of `setWeight` on disjoint subsets. -/
lemma setWeight_union_of_disjoint (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {U₁ U₂ : Set (Finset.Icc 1 (N + 1))} (hd : Disjoint U₁ U₂) :
    setWeight m φ H (U₁ ∪ U₂) = setWeight m φ H U₁ + setWeight m φ H U₂ := by
  classical
  rw [setWeight_eq_sum_ite, setWeight_eq_sum_ite, setWeight_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h1 : u ∈ U₁
  · simp [h1, Set.disjoint_left.mp hd h1]
  · by_cases h2 : u ∈ U₂ <;> simp [h1, h2]

/-- Subadditivity of `setWeight` on unions. -/
lemma setWeight_union_le (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (U₁ U₂ : Set (Finset.Icc 1 (N + 1))) :
    setWeight m φ H (U₁ ∪ U₂) ≤ setWeight m φ H U₁ + setWeight m φ H U₂ := by
  classical
  rw [setWeight_eq_sum_ite, setWeight_eq_sum_ite, setWeight_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases h1 : u ∈ U₁ <;> by_cases h2 : u ∈ U₂ <;> simp [h1, h2, vertexWeight_nonneg]

/-- Weight of a set difference `U₂ \ U₁` when `U₁ ⊆ U₂`. -/
lemma setWeight_sdiff (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {U₁ U₂ : Set (Finset.Icc 1 (N + 1))} (h : U₁ ⊆ U₂) :
    setWeight m φ H (U₂ \ U₁) = setWeight m φ H U₂ - setWeight m φ H U₁ := by
  have hunion : U₂ \ U₁ ∪ U₁ = U₂ := Set.sdiff_union_of_subset h
  have hadd := setWeight_union_of_disjoint m φ H
    (U₁ := U₂ \ U₁) (U₂ := U₁) disjoint_sdiff_self_left
  rw [hunion] at hadd
  linarith

/-- Finite union bound for `SimpleGraph.setWeight`. -/
lemma setWeight_biUnion_le {ι : Type*} (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (I : Finset ι) (f : ι → Set (Finset.Icc 1 (N + 1))) :
    setWeight m φ H (⋃ c ∈ I, f c) ≤ ∑ c ∈ I, setWeight m φ H (f c) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hunion : (⋃ c ∈ insert a s, f c) = f a ∪ ⋃ c ∈ s, f c := by
      ext u
      simp
    rw [hunion, Finset.sum_insert has]
    exact (setWeight_union_le m φ H (f a) _).trans (by gcongr)

/-- Exact finite additivity of `SimpleGraph.setWeight` over pairwise disjoint families. -/
lemma setWeight_biUnion_of_pairwiseDisjoint {ι : Type*} (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {I : Finset ι} {f : ι → Set (Finset.Icc 1 (N + 1))}
    (hd : (I : Set ι).PairwiseDisjoint f) :
    setWeight m φ H (⋃ c ∈ I, f c) = ∑ c ∈ I, setWeight m φ H (f c) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hunion : (⋃ c ∈ insert a s, f c) = f a ∪ ⋃ c ∈ s, f c := by
      ext u
      simp
    have hdisj : Disjoint (f a) (⋃ c ∈ s, f c) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
        (fun hab ↦ has (hab ▸ hb))
    have hd_s : (s : Set ι).PairwiseDisjoint f :=
      hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [hunion, setWeight_union_of_disjoint m φ H hdisj, Finset.sum_insert has, ih hd_s]

end VertexAndSetWeights

end DiffGraph

end Papers.arxiv_2608_03661
