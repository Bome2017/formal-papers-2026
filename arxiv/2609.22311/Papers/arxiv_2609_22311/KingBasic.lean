module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On the
   representation number of chessboard graphs", arXiv:2609.22311,
   https://arxiv.org/abs/2609.22311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22311.Defs
public import PaperLib.Combinatorics.WordRepresentable.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.WordRepresentable.Characterization
import Mathlib.Tactic.Linarith

/-!
# King Graphs: Word-Representability and Small/Thin Board Representation Numbers

This module formalizes Section 2.1 (`\label{king-sec}`, `chessboard_graphs_final.tex:488-519`)
and the small/thin entries of Table 1(a) (`\label{kings-results}`, lines 101–120) of Kitaev and
Pyatkin, *On the representation number of chessboard graphs* (`arXiv:2609.22311`):

- General word-representability of $\mathrm{King}_{m,n}$ for all $m, n \ge 0$ via an explicit
  acyclic shortcut-free orientation (`kingGraph_rectBoard_semiTransitivelyOrientable`,
  `kingGraph_rectBoard_isWordRepresentable`), yielding $\mathcal{R}(\mathrm{King}_{m,n}) < \infty$
  (`repNumENat_kingGraph_ne_top`, `coe_repNum_kingGraph`, `one_le_repNum_kingGraph`).
- Exact small cases $\mathcal{R}(\mathrm{King}_{1,1}) = \mathcal{R}(\mathrm{King}_{1,2}) =
  \mathcal{R}(\mathrm{King}_{2,1}) = \mathcal{R}(\mathrm{King}_{2,2}) = 1$
  (`repNumENat_kingGraph_one_one`, `repNumENat_kingGraph_one_two`, `repNumENat_kingGraph_two_one`,
  `repNumENat_kingGraph_two_two`, `repNum_kingGraph_one_one`, `repNum_kingGraph_one_two`,
  `repNum_kingGraph_two_one`, `repNum_kingGraph_two_two`) and
  $\mathcal{R}(\mathrm{King}_{1,n}) = \mathcal{R}(\mathrm{King}_{n,1}) = 2$ for $n \ge 3$
  (`kingGraph_one_n_iso_pathGraph`, `repNumENat_kingGraph_one_n`, `repNumENat_kingGraph_m_one`,
  `repNum_kingGraph_one_n`, `repNum_kingGraph_m_one`).
- Exact determination $\mathcal{R}(\mathrm{King}_{2,n}) = \mathcal{R}(\mathrm{King}_{n,2}) = 2$
  for $n \ge 3$ via the true-twin product isomorphism
  $\mathrm{King}_{2,n} \cong P_n \boxtimes K_2$ (`kingGraph_two_n_iso_trueTwinProd`,
  `isKWordRepresentable_two_kingGraph_two_n`, `king_2n_thm`, `king_2n_repNum_thm`,
  `king_m2_thm`, `king_m2_repNum_thm`).
- Lower bound $\mathcal{R}(\mathrm{King}_{3,3}) \ge 3$
  (`not_isKWordRepresentable_two_kingGraph_three_three`,
  `lem_Gr33`, `lem_Gr33_repNum`) and hence $\mathcal{R}(\mathrm{King}_{m,n}) \ge 3$ for all
  $m, n \ge 3$ (`three_le_repNumENat_kingGraph`, `three_le_repNum_kingGraph`) via the asteroidal
  triple $\{x_{1,1}, x_{1,3}, x_{3,1}\}$ in the neighborhood of $x_{2,2}$.
-/

public section

namespace Papers.arxiv_2609_22311

open Combinatorics.Chessboard SimpleGraph

/-! ### Semi-transitive orientation and word-representability of `King_{m,n}` -/

private def kingRowKey (z : ℤ × ℤ) : ℤ :=
  2 * z.2 + (z.1 + z.2) % 2

private def kingKey {m n : ℕ} (u : rectBoard m n) : ℕ :=
  (kingRowKey u.1).toNat * (m + 2) + u.1.1.toNat

private lemma kingRowKey_nonneg {m n : ℕ} (u : rectBoard m n) : 0 ≤ kingRowKey u.1 := by
  have hu := mem_rectBoard_iff.mp u.2
  unfold kingRowKey
  omega

private lemma kingKey_lt_iff {m n : ℕ} (u v : rectBoard m n) :
    kingKey u < kingKey v ↔
      kingRowKey u.1 < kingRowKey v.1 ∨ (kingRowKey u.1 = kingRowKey v.1 ∧ u.1.1 < v.1.1) := by
  have hu := mem_rectBoard_iff.mp u.2
  have hv := mem_rectBoard_iff.mp v.2
  have hru := kingRowKey_nonneg u
  have hrv := kingRowKey_nonneg v
  have hxu : u.1.1.toNat < m + 2 := by omega
  have hxv : v.1.1.toNat < m + 2 := by omega
  unfold kingKey
  constructor
  · intro hlt
    rcases lt_trichotomy (kingRowKey u.1) (kingRowKey v.1) with h1 | h2 | h3
    · exact Or.inl h1
    · refine Or.inr ⟨h2, ?_⟩
      have hto : (kingRowKey u.1).toNat = (kingRowKey v.1).toNat := congrArg Int.toNat h2
      rw [hto] at hlt
      omega
    · exfalso
      have hto : (kingRowKey v.1).toNat + 1 ≤ (kingRowKey u.1).toNat := by omega
      nlinarith
  · rintro (h1 | ⟨h2, h3⟩)
    · have hto : (kingRowKey u.1).toNat + 1 ≤ (kingRowKey v.1).toNat := by omega
      nlinarith
    · have hto : (kingRowKey u.1).toNat = (kingRowKey v.1).toNat := congrArg Int.toNat h2
      rw [hto]
      omega

private lemma kingKey_eq_iff {m n : ℕ} (u v : rectBoard m n) : kingKey u = kingKey v ↔ u = v := by
  constructor
  · intro heq
    have h1 : ¬ kingKey u < kingKey v := by omega
    have h2 : ¬ kingKey v < kingKey u := by omega
    rw [kingKey_lt_iff] at h1 h2
    have hu := mem_rectBoard_iff.mp u.2
    have hv := mem_rectBoard_iff.mp v.2
    have hr : kingRowKey u.1 = kingRowKey v.1 := by omega
    have hx : u.1.1 = v.1.1 := by omega
    unfold kingRowKey at hr
    have hy : u.1.2 = v.1.2 := by omega
    exact Subtype.ext (Prod.ext hx hy)
  · rintro rfl
    rfl

private def kingOrientation (m n : ℕ) : Digraph (rectBoard m n) where
  Adj u v := kingAdj u.1 v.1 ∧ kingKey u < kingKey v

private lemma kingOrientation_step_bounds {m n : ℕ} {u v : rectBoard m n}
    (h : (kingOrientation m n).Adj u v) :
    1 ≤ kingRowKey v.1 - kingRowKey u.1 ∧
      kingRowKey v.1 - kingRowKey u.1 ≤ 3 ∧
      u.1.2 ≤ v.1.2 ∧ v.1.2 ≤ u.1.2 + 1 := by
  rcases h with ⟨hadj, hlt⟩
  rw [kingAdj_def, abs_le, abs_le] at hadj
  rw [kingKey_lt_iff] at hlt
  unfold kingRowKey at hlt ⊢
  omega

private lemma kingOrientation_step_eq_three {m n : ℕ} {u v : rectBoard m n}
    (h : (kingOrientation m n).Adj u v) (hr : kingRowKey v.1 - kingRowKey u.1 = 3) :
    v.1.1 = u.1.1 ∧ v.1.2 = u.1.2 + 1 ∧ (u.1.1 + u.1.2) % 2 = 0 := by
  rcases h with ⟨hadj, _⟩
  rw [kingAdj_def, abs_le, abs_le] at hadj
  unfold kingRowKey at hr
  omega

private lemma kingOrientation_step_eq_one_even {m n : ℕ} {u v : rectBoard m n}
    (h : (kingOrientation m n).Adj u v) (hr : kingRowKey v.1 - kingRowKey u.1 = 1)
    (heven : (u.1.1 + u.1.2) % 2 = 0) :
    v.1.2 = u.1.2 ∧ (v.1.1 = u.1.1 + 1 ∨ v.1.1 = u.1.1 - 1) ∧
      (v.1.1 + v.1.2) % 2 = 1 := by
  rcases h with ⟨hadj, _⟩
  rw [kingAdj_def, abs_le, abs_le] at hadj
  unfold kingRowKey at hr
  omega

private lemma kingOrientation_step_eq_one_odd {m n : ℕ} {u v : rectBoard m n}
    (h : (kingOrientation m n).Adj u v) (hr : kingRowKey v.1 - kingRowKey u.1 = 1)
    (hodd : (u.1.1 + u.1.2) % 2 = 1) :
    v.1.1 = u.1.1 ∧ v.1.2 = u.1.2 + 1 ∧ (v.1.1 + v.1.2) % 2 = 0 := by
  rcases h with ⟨hadj, _⟩
  rw [kingAdj_def, abs_le, abs_le] at hadj
  unfold kingRowKey at hr
  omega

private lemma kingOrientation_path_rowKey_lower {m n : ℕ} :
    ∀ (k : ℕ) (f : ℕ → rectBoard m n),
      (∀ i < k, (kingOrientation m n).Adj (f i) (f (i + 1))) →
      (k : ℤ) ≤ kingRowKey (f k).1 - kingRowKey (f 0).1
  | 0, _, _ => by simp
  | k + 1, f, hstep => by
    have ih := kingOrientation_path_rowKey_lower k f (fun i hi ↦ hstep i (by omega))
    have hs := (kingOrientation_step_bounds (hstep k (by omega))).1
    push_cast
    omega

private lemma kingOrientation_four_step_chords {m n : ℕ} {u₀ u₁ u₂ u₃ : rectBoard m n}
    (h01 : (kingOrientation m n).Adj u₀ u₁)
    (h12 : (kingOrientation m n).Adj u₁ u₂)
    (h23 : (kingOrientation m n).Adj u₂ u₃)
    (h03 : (kingOrientation m n).Adj u₀ u₃) :
    (kingOrientation m n).Adj u₀ u₂ ∧ (kingOrientation m n).Adj u₁ u₃ := by
  have hb01 := (kingOrientation_step_bounds h01).1
  have hb12 := (kingOrientation_step_bounds h12).1
  have hb23 := (kingOrientation_step_bounds h23).1
  have hb03 := (kingOrientation_step_bounds h03).2.1
  have hr01 : kingRowKey u₁.1 - kingRowKey u₀.1 = 1 := by omega
  have hr12 : kingRowKey u₂.1 - kingRowKey u₁.1 = 1 := by omega
  have hr03 : kingRowKey u₃.1 - kingRowKey u₀.1 = 3 := by omega
  obtain ⟨hx3, hy3, hp0⟩ := kingOrientation_step_eq_three h03 hr03
  obtain ⟨hy1, hx1, hp1⟩ := kingOrientation_step_eq_one_even h01 hr01 hp0
  obtain ⟨hx2, hy2, _⟩ := kingOrientation_step_eq_one_odd h12 hr12 hp1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [kingAdj_def, abs_le, abs_le]
    refine ⟨?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    intro h
    have hy02 : u₀.1.2 = u₂.1.2 := congrArg Prod.snd h
    omega
  · rw [kingKey_lt_iff]
    exact Or.inl (by omega)
  · rw [kingAdj_def, abs_le, abs_le]
    refine ⟨?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    intro h
    have hy13 : u₁.1.2 = u₃.1.2 := congrArg Prod.snd h
    omega
  · rw [kingKey_lt_iff]
    exact Or.inl (by omega)

private lemma kingOrientation_transGen_lt {m n : ℕ} {u v : rectBoard m n}
    (h : Relation.TransGen (kingOrientation m n).Adj u v) : kingKey u < kingKey v := by
  induction h with
  | single h1 => exact h1.2
  | tail _ h2 ih => exact Nat.lt_trans ih h2.2

private lemma kingOrientation_isSemiTransitiveOrientationOf (m n : ℕ) :
    (kingOrientation m n).IsSemiTransitiveOrientationOf (kingGraph (rectBoard m n)) := by
  rw [Digraph.isSemiTransitiveOrientationOf_iff, Digraph.isOrientationOf_iff,
    Digraph.isSemiTransitive_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v huv hvu
    have h1 := huv.2
    have h2 := hvu.2
    omega
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, kingOrientation, kingGraph_adj]
    constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
      · exact h
      · exact kingAdj_symm h
    · intro hadj
      have hne : u ≠ v := fun h ↦ kingAdj_irrefl u.1 (h ▸ hadj)
      refine ⟨hne, ?_⟩
      rcases Nat.lt_trichotomy (kingKey u) (kingKey v) with hlt | heq | hgt
      · exact Or.inl ⟨hadj, hlt⟩
      · exact False.elim (hne ((kingKey_eq_iff u v).mp heq))
      · exact Or.inr ⟨kingAdj_symm hadj, hgt⟩
  · rw [Digraph.isAcyclic_iff]
    intro v hcycle
    exact Nat.lt_irrefl _ (kingOrientation_transGen_lt hcycle)
  · rw [Digraph.isShortcutFree_iff]
    intro k hk a _ hstep hshort
    let f : ℕ → rectBoard m n := fun i ↦ if hi : i < k then a ⟨i, hi⟩ else a ⟨0, by omega⟩
    have hf_step : ∀ i < k - 1, (kingOrientation m n).Adj (f i) (f (i + 1)) := by
      intro i hi
      simp only [f, show i < k by omega, show i + 1 < k by omega, ↓reduceDIte]
      exact hstep i (by omega)
    have hlow := kingOrientation_path_rowKey_lower (k - 1) f hf_step
    have hf0 : f 0 = a ⟨0, by omega⟩ := by simp [f]
    have hfk : f (k - 1) = a ⟨k - 1, by omega⟩ := by
      simp [f, show k - 1 < k by omega]
    rw [hf0, hfk] at hlow
    have hhigh := (kingOrientation_step_bounds hshort).2.1
    have hk4 : k = 4 := by omega
    subst hk4
    have hchords := kingOrientation_four_step_chords
      (hstep 0 (by omega)) (hstep 1 (by omega)) (hstep 2 (by omega)) hshort
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact hstep 0 (by omega)
    · exact hchords.1
    · exact hshort
    · exact hstep 1 (by omega)
    · exact hchords.2
    · exact hstep 2 (by omega)

/-- The king graph $\mathrm{King}_{m,n}$ admits a semi-transitive orientation for all
$m, n \ge 0$. -/
theorem kingGraph_rectBoard_semiTransitivelyOrientable (m n : ℕ) :
    (kingGraph (rectBoard m n)).SemiTransitivelyOrientable :=
  ⟨kingOrientation m n, kingOrientation_isSemiTransitiveOrientationOf m n⟩

/-- Every rectangular king graph $\mathrm{King}_{m,n}$ is word-representable. -/
theorem kingGraph_rectBoard_isWordRepresentable (m n : ℕ) :
    (kingGraph (rectBoard m n)).IsWordRepresentable :=
  (kingGraph_rectBoard_semiTransitivelyOrientable m n).isWordRepresentable

/-- The representation number of $\mathrm{King}_{m,n}$ in $\mathbb{N}_\infty$ is finite for all
$m, n \ge 0$. -/
theorem repNumENat_kingGraph_ne_top (m n : ℕ) :
    (kingGraph (rectBoard m n)).repNumENat ≠ ⊤ :=
  (kingGraph_rectBoard_isWordRepresentable m n).repNumENat_ne_top

/-- Coercion of the natural-number representation number of $\mathrm{King}_{m,n}$ to
$\mathbb{N}_\infty$. -/
theorem coe_repNum_kingGraph (m n : ℕ) :
    ((kingGraph (rectBoard m n)).repNum : ℕ∞) = (kingGraph (rectBoard m n)).repNumENat :=
  (kingGraph_rectBoard_isWordRepresentable m n).coe_repNum

/-- The natural-number representation number of $\mathrm{King}_{m,n}$ is at least `1`. -/
theorem one_le_repNum_kingGraph (m n : ℕ) :
    1 ≤ (kingGraph (rectBoard m n)).repNum :=
  (kingGraph_rectBoard_isWordRepresentable m n).one_le_repNum

/-! ### Small board cases (`1 × 1`, `1 × 2`, `2 × 1`, `2 × 2`, `1 × n`, `m × 1`) -/

private lemma kingGraph_rectBoard_eq_top {m n : ℕ} (hm : m ≤ 2) (hn : n ≤ 2) :
    kingGraph (rectBoard m n) = ⊤ := by
  ext u v
  simp only [kingGraph_adj, kingAdj_def, abs_le, top_adj, ne_eq, Subtype.ext_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hne
    have hu := mem_rectBoard_iff.mp u.2
    have hv := mem_rectBoard_iff.mp v.2
    refine ⟨hne, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- $\mathcal{R}(\mathrm{King}_{1,1}) = 1$ in $\mathbb{N}_\infty$. -/
theorem repNumENat_kingGraph_one_one :
    (kingGraph (rectBoard 1 1)).repNumENat = 1 :=
  (repNumENat_eq_one_iff _).mpr ⟨inferInstance, kingGraph_rectBoard_eq_top (by omega) (by omega)⟩

/-- $\mathcal{R}(\mathrm{King}_{1,2}) = 1$ in $\mathbb{N}_\infty$. -/
theorem repNumENat_kingGraph_one_two :
    (kingGraph (rectBoard 1 2)).repNumENat = 1 :=
  (repNumENat_eq_one_iff _).mpr ⟨inferInstance, kingGraph_rectBoard_eq_top (by omega) (by omega)⟩

/-- $\mathcal{R}(\mathrm{King}_{2,1}) = 1$ in $\mathbb{N}_\infty$. -/
theorem repNumENat_kingGraph_two_one :
    (kingGraph (rectBoard 2 1)).repNumENat = 1 :=
  (repNumENat_eq_one_iff _).mpr ⟨inferInstance, kingGraph_rectBoard_eq_top (by omega) (by omega)⟩

/-- $\mathcal{R}(\mathrm{King}_{2,2}) = 1$ in $\mathbb{N}_\infty$. -/
theorem repNumENat_kingGraph_two_two :
    (kingGraph (rectBoard 2 2)).repNumENat = 1 :=
  (repNumENat_eq_one_iff _).mpr ⟨inferInstance, kingGraph_rectBoard_eq_top (by omega) (by omega)⟩

/-- $\mathcal{R}(\mathrm{King}_{1,1}) = 1$. -/
theorem repNum_kingGraph_one_one : (kingGraph (rectBoard 1 1)).repNum = 1 := by
  simp [repNum_def, repNumENat_kingGraph_one_one]

/-- $\mathcal{R}(\mathrm{King}_{1,2}) = 1$. -/
theorem repNum_kingGraph_one_two : (kingGraph (rectBoard 1 2)).repNum = 1 := by
  simp [repNum_def, repNumENat_kingGraph_one_two]

/-- $\mathcal{R}(\mathrm{King}_{2,1}) = 1$. -/
theorem repNum_kingGraph_two_one : (kingGraph (rectBoard 2 1)).repNum = 1 := by
  simp [repNum_def, repNumENat_kingGraph_two_one]

/-- $\mathcal{R}(\mathrm{King}_{2,2}) = 1$. -/
theorem repNum_kingGraph_two_two : (kingGraph (rectBoard 2 2)).repNum = 1 := by
  simp [repNum_def, repNumENat_kingGraph_two_two]

/-- Graph isomorphism $\mathrm{King}_{1,n} \simeq_g P_n$. -/
def kingGraph_one_n_iso_pathGraph (n : ℕ) :
    kingGraph (rectBoard 1 n) ≃g pathGraph n where
  toFun u := ⟨(u.1.2 - 1).toNat, by have := mem_rectBoard_iff.mp u.2; omega⟩
  invFun i := ⟨(1, (i : ℤ) + 1), by rw [mem_rectBoard_iff]; omega⟩
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only; have := mem_rectBoard_iff.mp u.2; omega
    · dsimp only; have := mem_rectBoard_iff.mp u.2; omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    omega
  map_rel_iff' := by
    intro u v
    have hu := mem_rectBoard_iff.mp u.2
    have hv := mem_rectBoard_iff.mp v.2
    simp only [Equiv.coe_fn_mk, pathGraph_adj, kingGraph_adj, kingAdj_def, abs_le, ne_eq,
      Prod.ext_iff]
    omega

/-- $\mathcal{R}(\mathrm{King}_{1,n}) = 2$ in $\mathbb{N}_\infty$ for all $n \ge 3$. -/
theorem repNumENat_kingGraph_one_n {n : ℕ} (hn : 3 ≤ n) :
    (kingGraph (rectBoard 1 n)).repNumENat = 2 := by
  have h2 : (kingGraph (rectBoard 1 n)).IsKWordRepresentable 2 :=
    ((kingGraph_one_n_iso_pathGraph n).isKWordRepresentable_iff 2).mpr
      (isKWordRepresentable_pathGraph_two n)
  let u : rectBoard 1 n := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 1 n := ⟨(1, 3), by rw [mem_rectBoard_iff]; omega⟩
  have huv : u ≠ v := by intro h; simp [u, v] at h
  have hnadj : ¬ (kingGraph (rectBoard 1 n)).Adj u v := by
    simp [u, v, kingGraph_adj, kingAdj_def]
  exact repNumENat_eq_two_of_isKWordRepresentable_two h2 huv hnadj

/-- $\mathcal{R}(\mathrm{King}_{m,1}) = 2$ in $\mathbb{N}_\infty$ for all $m \ge 3$. -/
theorem repNumENat_kingGraph_m_one {m : ℕ} (hm : 3 ≤ m) :
    (kingGraph (rectBoard m 1)).repNumENat = 2 := by
  rw [repNumENat_kingGraph_comm, repNumENat_kingGraph_one_n hm]

/-- $\mathcal{R}(\mathrm{King}_{1,n}) = 2$ for all $n \ge 3$. -/
theorem repNum_kingGraph_one_n {n : ℕ} (hn : 3 ≤ n) :
    (kingGraph (rectBoard 1 n)).repNum = 2 := by
  simp [repNum_def, repNumENat_kingGraph_one_n hn]

/-- $\mathcal{R}(\mathrm{King}_{m,1}) = 2$ for all $m \ge 3$. -/
theorem repNum_kingGraph_m_one {m : ℕ} (hm : 3 ≤ m) :
    (kingGraph (rectBoard m 1)).repNum = 2 := by
  simp [repNum_def, repNumENat_kingGraph_m_one hm]

/-! ### Representation number of `King_{2,n}` and `King_{m,2}` -/

/-- Graph isomorphism between $\mathrm{King}_{2,n}$ and the true-twin product of $P_n$. -/
def kingGraph_two_n_iso_trueTwinProd (n : ℕ) :
    kingGraph (rectBoard 2 n) ≃g (pathGraph n).trueTwinProd where
  toFun u :=
    (⟨(u.1.1 - 1).toNat, by have := mem_rectBoard_iff.mp u.2; omega⟩,
     ⟨(u.1.2 - 1).toNat, by have := mem_rectBoard_iff.mp u.2; omega⟩)
  invFun p := ⟨((p.1 : ℤ) + 1, (p.2 : ℤ) + 1), by rw [mem_rectBoard_iff]; omega⟩
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only; have := mem_rectBoard_iff.mp u.2; omega
    · dsimp only; have := mem_rectBoard_iff.mp u.2; omega
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  map_rel_iff' := by
    intro u v
    have hu := mem_rectBoard_iff.mp u.2
    have hv := mem_rectBoard_iff.mp v.2
    simp only [Equiv.coe_fn_mk, trueTwinProd_adj, pathGraph_adj, kingGraph_adj, kingAdj_def,
      abs_le, ne_eq, Fin.ext_iff, Prod.ext_iff]
    omega

/-- $\mathrm{King}_{2,n}$ is `2`-word-representable for every $n \ge 0$. -/
theorem isKWordRepresentable_two_kingGraph_two_n (n : ℕ) :
    (kingGraph (rectBoard 2 n)).IsKWordRepresentable 2 :=
  ((kingGraph_two_n_iso_trueTwinProd n).isKWordRepresentable_iff 2).mpr
    (isKWordRepresentable_pathGraph_two n).of_trueTwin_prod

/-- $\mathcal{R}(\mathrm{King}_{2,n}) = 2$ in $\mathbb{N}_\infty$ for all $n \ge 3$. -/
theorem king_2n_thm {n : ℕ} (hn : 3 ≤ n) :
    (kingGraph (rectBoard 2 n)).repNumENat = 2 := by
  let u : rectBoard 2 n := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 2 n := ⟨(1, 3), by rw [mem_rectBoard_iff]; omega⟩
  have huv : u ≠ v := by intro h; simp [u, v] at h
  have hnadj : ¬ (kingGraph (rectBoard 2 n)).Adj u v := by
    simp [u, v, kingGraph_adj, kingAdj_def]
  exact repNumENat_eq_two_of_isKWordRepresentable_two
    (isKWordRepresentable_two_kingGraph_two_n n) huv hnadj

/-- $\mathcal{R}(\mathrm{King}_{2,n}) = 2$ for all $n \ge 3$. -/
theorem king_2n_repNum_thm {n : ℕ} (hn : 3 ≤ n) :
    (kingGraph (rectBoard 2 n)).repNum = 2 := by
  simp [repNum_def, king_2n_thm hn]

/-- $\mathcal{R}(\mathrm{King}_{m,2}) = 2$ in $\mathbb{N}_\infty$ for all $m \ge 3$. -/
theorem king_m2_thm {m : ℕ} (hm : 3 ≤ m) :
    (kingGraph (rectBoard m 2)).repNumENat = 2 := by
  rw [repNumENat_kingGraph_comm, king_2n_thm hm]

/-- $\mathcal{R}(\mathrm{King}_{m,2}) = 2$ for all $m \ge 3$. -/
theorem king_m2_repNum_thm {m : ℕ} (hm : 3 ≤ m) :
    (kingGraph (rectBoard m 2)).repNum = 2 := by
  simp [repNum_def, king_m2_thm hm]

/-! ### Lower bound $\mathcal{R}(\mathrm{King}_{3,3}) \ge 3$ -/

private def sq3 (i j : ℤ) (hi : 1 ≤ i ∧ i ≤ 3 := by omega)
    (hj : 1 ≤ j ∧ j ≤ 3 := by omega) : rectBoard 3 3 :=
  ⟨(i, j), by rw [mem_rectBoard_iff]; omega⟩

private lemma sq3_ne {i₁ j₁ i₂ j₂ : ℤ}
    {hi₁ : 1 ≤ i₁ ∧ i₁ ≤ 3} {hj₁ : 1 ≤ j₁ ∧ j₁ ≤ 3}
    {hi₂ : 1 ≤ i₂ ∧ i₂ ≤ 3} {hj₂ : 1 ≤ j₂ ∧ j₂ ≤ 3}
    (h : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    sq3 i₁ j₁ hi₁ hj₁ ≠ sq3 i₂ j₂ hi₂ hj₂ := by
  intro heq
  have hp := congrArg Subtype.val heq
  simp only [sq3, Prod.mk.injEq] at hp
  rcases h with hi | hj
  · exact hi hp.1
  · exact hj hp.2

private lemma king33_adj_of_coords {i₁ j₁ i₂ j₂ : ℤ}
    {hi₁ : 1 ≤ i₁ ∧ i₁ ≤ 3} {hj₁ : 1 ≤ j₁ ∧ j₁ ≤ 3}
    {hi₂ : 1 ≤ i₂ ∧ i₂ ≤ 3} {hj₂ : 1 ≤ j₂ ∧ j₂ ≤ 3}
    (hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂) (hdi : -1 ≤ i₁ - i₂ ∧ i₁ - i₂ ≤ 1)
    (hdj : -1 ≤ j₁ - j₂ ∧ j₁ - j₂ ≤ 1) :
    (kingGraph (rectBoard 3 3)).Adj (sq3 i₁ j₁ hi₁ hj₁) (sq3 i₂ j₂ hi₂ hj₂) := by
  simp only [kingGraph_adj, kingAdj_def, abs_le, sq3, ne_eq, Prod.mk.injEq]
  refine ⟨?_, hdi, hdj⟩
  intro h
  rcases hne with hi | hj
  · exact hi h.1
  · exact hj h.2

private lemma king33_not_adj_of_coords {i₁ j₁ i₂ j₂ : ℤ}
    {hi₁ : 1 ≤ i₁ ∧ i₁ ≤ 3} {hj₁ : 1 ≤ j₁ ∧ j₁ ≤ 3}
    {hi₂ : 1 ≤ i₂ ∧ i₂ ≤ 3} {hj₂ : 1 ≤ j₂ ∧ j₂ ≤ 3}
    (hfar : i₁ - i₂ ≤ -2 ∨ 2 ≤ i₁ - i₂ ∨ j₁ - j₂ ≤ -2 ∨ 2 ≤ j₁ - j₂) :
    ¬ (kingGraph (rectBoard 3 3)).Adj (sq3 i₁ j₁ hi₁ hj₁) (sq3 i₂ j₂ hi₂ hj₂) := by
  simp only [kingGraph_adj, kingAdj_def, abs_le, sq3, not_and]
  omega

/-- $\mathrm{King}_{3,3}$ is not `2`-word-representable: the corners $(1, 1)$, $(1, 3)$, and
$(3, 1)$ form an asteroidal triple inside the neighborhood of $(2, 2)$. -/
theorem not_isKWordRepresentable_two_kingGraph_three_three :
    ¬ (kingGraph (rectBoard 3 3)).IsKWordRepresentable 2 := by
  let v := sq3 2 2
  let a := sq3 1 1
  let b := sq3 1 3
  let c := sq3 3 1
  have hab : a ≠ b := sq3_ne (Or.inr (by omega))
  have hbc : b ≠ c := sq3_ne (Or.inl (by omega))
  have hca : c ≠ a := sq3_ne (Or.inl (by omega))
  have hva : (kingGraph (rectBoard 3 3)).Adj v a :=
    king33_adj_of_coords (Or.inl (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hvb : (kingGraph (rectBoard 3 3)).Adj v b :=
    king33_adj_of_coords (Or.inl (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hvc : (kingGraph (rectBoard 3 3)).Adj v c :=
    king33_adj_of_coords (Or.inl (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hn_ab : ¬ (kingGraph (rectBoard 3 3)).Adj a b :=
    king33_not_adj_of_coords (Or.inr (Or.inr (Or.inl (by omega))))
  have hn_bc : ¬ (kingGraph (rectBoard 3 3)).Adj b c :=
    king33_not_adj_of_coords (Or.inl (by omega))
  have hn_ca : ¬ (kingGraph (rectBoard 3 3)).Adj c a :=
    king33_not_adj_of_coords (Or.inr (Or.inl (by omega)))
  let p_ab : (kingGraph (rectBoard 3 3)).Walk a b :=
    Walk.cons (u := a) (v := sq3 1 2) (w := b)
      (king33_adj_of_coords (Or.inr (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
      (Walk.cons (u := sq3 1 2) (v := b) (w := b)
        (king33_adj_of_coords (Or.inr (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
        Walk.nil)
  let p_bc : (kingGraph (rectBoard 3 3)).Walk b c :=
    Walk.cons (u := b) (v := sq3 2 3) (w := c)
      (king33_adj_of_coords (Or.inl (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
      (Walk.cons (u := sq3 2 3) (v := sq3 3 3) (w := c)
        (king33_adj_of_coords (Or.inl (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
        (Walk.cons (u := sq3 3 3) (v := sq3 3 2) (w := c)
          (king33_adj_of_coords (Or.inr (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
          (Walk.cons (u := sq3 3 2) (v := c) (w := c)
            (king33_adj_of_coords (Or.inr (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
            Walk.nil)))
  let p_ca : (kingGraph (rectBoard 3 3)).Walk c a :=
    Walk.cons (u := c) (v := sq3 2 1) (w := a)
      (king33_adj_of_coords (Or.inl (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
      (Walk.cons (u := sq3 2 1) (v := a) (w := a)
        (king33_adj_of_coords (Or.inl (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
        Walk.nil)
  have hp_ab : ∀ u ∈ p_ab.support, u ≠ c ∧ ¬ (kingGraph (rectBoard 3 3)).Adj u c := by
    intro u hu
    simp only [p_ab, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨sq3_ne (Or.inl (by omega)), king33_not_adj_of_coords (Or.inl (by omega))⟩
    · exact ⟨sq3_ne (Or.inl (by omega)), king33_not_adj_of_coords (Or.inl (by omega))⟩
    · exact ⟨sq3_ne (Or.inl (by omega)), king33_not_adj_of_coords (Or.inl (by omega))⟩
  have hp_bc : ∀ u ∈ p_bc.support, u ≠ a ∧ ¬ (kingGraph (rectBoard 3 3)).Adj u a := by
    intro u hu
    simp only [p_bc, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact ⟨sq3_ne (Or.inr (by omega)),
        king33_not_adj_of_coords (Or.inr (Or.inr (Or.inr (by omega))))⟩
    · exact ⟨sq3_ne (Or.inr (by omega)),
        king33_not_adj_of_coords (Or.inr (Or.inr (Or.inr (by omega))))⟩
    · exact ⟨sq3_ne (Or.inl (by omega)),
        king33_not_adj_of_coords (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨sq3_ne (Or.inl (by omega)),
        king33_not_adj_of_coords (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨sq3_ne (Or.inl (by omega)),
        king33_not_adj_of_coords (Or.inr (Or.inl (by omega)))⟩
  have hp_ca : ∀ u ∈ p_ca.support, u ≠ b ∧ ¬ (kingGraph (rectBoard 3 3)).Adj u b := by
    intro u hu
    simp only [p_ca, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨sq3_ne (Or.inl (by omega)),
        king33_not_adj_of_coords (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨sq3_ne (Or.inr (by omega)),
        king33_not_adj_of_coords (Or.inr (Or.inr (Or.inl (by omega))))⟩
    · exact ⟨sq3_ne (Or.inr (by omega)),
        king33_not_adj_of_coords (Or.inr (Or.inr (Or.inl (by omega))))⟩
  exact not_isKWordRepresentable_two_of_asteroidal_neighbor
    hab hbc hca hva hvb hvc hn_ab hn_bc hn_ca p_ab hp_ab p_bc hp_bc p_ca hp_ca

/-- $\mathcal{R}(\mathrm{King}_{3,3}) \ge 3$ in $\mathbb{N}_\infty$. -/
theorem lem_Gr33 : 3 ≤ (kingGraph (rectBoard 3 3)).repNumENat :=
  three_le_repNumENat_of_not_isKWordRepresentable_two
    not_isKWordRepresentable_two_kingGraph_three_three

/-- $\mathcal{R}(\mathrm{King}_{3,3}) \ge 3$. -/
theorem lem_Gr33_repNum : 3 ≤ (kingGraph (rectBoard 3 3)).repNum := by
  have h := lem_Gr33
  rw [← coe_repNum_kingGraph 3 3] at h
  exact Nat.cast_le.mp h

/-- $\mathcal{R}(\mathrm{King}_{m,n}) \ge 3$ in $\mathbb{N}_\infty$ for all $m, n \ge 3$. -/
theorem three_le_repNumENat_kingGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    3 ≤ (kingGraph (rectBoard m n)).repNumENat :=
  le_trans lem_Gr33 (repNumENat_kingGraph_mono hm hn)

/-- $\mathcal{R}(\mathrm{King}_{m,n}) \ge 3$ for all $m, n \ge 3$. -/
theorem three_le_repNum_kingGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    3 ≤ (kingGraph (rectBoard m n)).repNum := by
  have h := three_le_repNumENat_kingGraph hm hn
  rw [← coe_repNum_kingGraph m n] at h
  exact Nat.cast_le.mp h

end Papers.arxiv_2609_22311
