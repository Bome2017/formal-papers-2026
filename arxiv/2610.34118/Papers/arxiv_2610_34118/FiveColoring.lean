module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lujia Wang, Huan Zhou, "A planar signed
   graph with circular chromatic number five", arXiv:2610.34118,
   https://arxiv.org/abs/2610.34118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Papers.arxiv_2610_34118.Defs
public import Papers.arxiv_2610_34118.Graphs

/-!
# Explicit Circular $5$-Coloring of $G_{85}$ and Planar Circular $6$-Coloring Upper Bound

This module establishes two upper bounds from Wang and Zhou under standard Lean axioms:

1. **Upper bound $\chi_c(G_{85}) \le 5$ (Theorem 1.1, Figure 5)**: defines the explicit integer
   coloring modulo $5$ of each gadget copy $\widehat{H}$ (with outer boundary colors $(0,1,3)$,
   $(1,2,3)$, $(2,0,3)$) and of the $85$-vertex signed triangulation $(G_{85}, \sigma)$, verifies
   that every negative edge joins distinct colors and every positive edge joins equal or
   consecutive colors modulo $5$, and concludes `IsCircularColoring G85 5 fiveColoring` and
   `circChromaticNum G85 ≤ 5`.
2. **Planar upper bound $\chi_c(S) \le 6$ (Introduction / Concluding remarks)**: proves by
   $5$-degeneracy greedy induction (via Euler's planar edge bound and `Fin 6` colors modulo $6$)
   that every finite simple topologically planar signed graph admits a circular $6$-coloring,
   hence satisfies `circChromaticNum S ≤ 6`.

## Main declarations

* `Papers.arxiv_2610_34118.fiveColorHHat`: explicit `Fin 5`-coloring of $\widehat{H}$
  parameterized by outer colors `(ca, cb)` (Figure 5(b)--(c)).
* `Papers.arxiv_2610_34118.fiveColorIdx`: explicit `Fin 5`-coloring of $G_{85}$ (Figure 5).
* `Papers.arxiv_2610_34118.fiveColoring`: circular $5$-coloring of $G_{85}$ in `AddCircle 5`.
* `Papers.arxiv_2610_34118.isCircularColoring_G85_five`,
  `Papers.arxiv_2610_34118.hasCircularColoring_G85_five`,
  `Papers.arxiv_2610_34118.isCircularColorable_G85`,
  `Papers.arxiv_2610_34118.circChromaticNum_G85_le_five`.
* `Papers.arxiv_2610_34118.hasCircularColoring_six_of_isTopologicallyPlanar`,
  `Papers.arxiv_2610_34118.circChromaticNum_le_six_of_isTopologicallyPlanar`.
-/

public section

namespace Papers.arxiv_2610_34118

/-! ### 1. Circular Distances for Integer Colors on `AddCircle n` -/

section IntegerCircleDist

private lemma ccwArcLen_fin_coe {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    ccwArcLen (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ))
      ((a.val : ℝ) : AddCircle (n : ℝ)) ((b.val : ℝ) : AddCircle (n : ℝ)) =
      (((b.val + n - a.val) % n : ℕ) : ℝ) := by
  have hr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : a.val < n := a.isLt
  have hb : b.val < n := b.isLt
  by_cases hle : a.val ≤ b.val
  · have hmod : (b.val + n - a.val) % n = b.val - a.val := by
      rw [show b.val + n - a.val = (b.val - a.val) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.cast_sub hle]
    have h0 : (0 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hle)
    have hlt : (b.val : ℝ) - (a.val : ℝ) < (n : ℝ) := by
      have hb' : (b.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hb
      have ha' : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
      linarith
    exact ccwArcLen_coe_sub hr h0 hlt
  · have hmod : (b.val + n - a.val) % n = b.val + n - a.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hcast : ((b.val + n - a.val : ℕ) : ℝ) = (b.val : ℝ) + (n : ℝ) - (a.val : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    have hcoe : (((b.val + n - a.val : ℕ) : ℝ) : AddCircle (n : ℝ)) =
        ((b.val : ℝ) : AddCircle (n : ℝ)) - ((a.val : ℝ) : AddCircle (n : ℝ)) := by
      rw [hcast, AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [ccwArcLen_def, ← hcoe]
    exact AddCircle.repIco_coe_of_mem hr (Nat.cast_nonneg _) (Nat.cast_lt.mpr (by omega))

private lemma dist_fin_coe_eq {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    dist ((a.val : ℝ) : AddCircle (n : ℝ)) ((b.val : ℝ) : AddCircle (n : ℝ)) =
      min (((b.val + n - a.val) % n : ℕ) : ℝ)
        ((n : ℝ) - (((b.val + n - a.val) % n : ℕ) : ℝ)) := by
  have hr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [dist_eq_min_ccwArcLen hr, ccwArcLen_fin_coe hn a b]

private lemma dist_fin_coe_ge_one {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    1 ≤ dist ((a.val : ℝ) : AddCircle (n : ℝ)) ((b.val : ℝ) : AddCircle (n : ℝ)) := by
  rw [dist_fin_coe_eq (by omega) a b]
  have ha : a.val < n := a.isLt
  have hb : b.val < n := b.isLt
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab
  set d := (b.val + n - a.val) % n
  have hd_lt : d < n := Nat.mod_lt _ (by omega)
  have hd_pos : 0 < d := by
    by_cases hle : a.val ≤ b.val
    · have hmod : d = b.val - a.val := by
        dsimp only [d]
        rw [show b.val + n - a.val = (b.val - a.val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hmod : d = b.val + n - a.val := Nat.mod_eq_of_lt (by omega)
      omega
  refine le_min ?_ ?_
  · exact_mod_cast hd_pos
  · have hle : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hd_lt
    linarith

private lemma dist_fin5_ge_one {a b : Fin 5} (hab : a ≠ b) :
    1 ≤ dist ((a.val : ℝ) : AddCircle (5 : ℝ)) ((b.val : ℝ) : AddCircle (5 : ℝ)) := by
  simpa using dist_fin_coe_ge_one (n := 5) (by decide) hab

private lemma dist_fin5_le_of_close {a b : Fin 5} (h : a = b ∨ a + 1 = b ∨ b + 1 = a) :
    dist ((a.val : ℝ) : AddCircle (5 : ℝ)) ((b.val : ℝ) : AddCircle (5 : ℝ)) ≤ (5 : ℝ) / 2 - 1 := by
  have hd : (b.val + 5 - a.val) % 5 = 0 ∨ (b.val + 5 - a.val) % 5 = 1 ∨
      (b.val + 5 - a.val) % 5 = 4 := by
    revert a b h; decide
  have heq : dist ((a.val : ℝ) : AddCircle (5 : ℝ)) ((b.val : ℝ) : AddCircle (5 : ℝ)) =
      min (((b.val + 5 - a.val) % 5 : ℕ) : ℝ)
        ((5 : ℝ) - (((b.val + 5 - a.val) % 5 : ℕ) : ℝ)) := by
    simpa using dist_fin_coe_eq (n := 5) (by decide) a b
  rw [heq]
  rcases hd with hd | hd | hd <;> rw [hd] <;> norm_num

private lemma dist_fin6_ge_one {a b : Fin 6} (hab : a ≠ b) :
    1 ≤ dist ((a.val : ℝ) : AddCircle (6 : ℝ)) ((b.val : ℝ) : AddCircle (6 : ℝ)) := by
  simpa using dist_fin_coe_ge_one (n := 6) (by decide) hab

private lemma dist_fin6_le_two {a b : Fin 6} (hab : a ≠ b + 3) :
    dist ((a.val : ℝ) : AddCircle (6 : ℝ)) ((b.val : ℝ) : AddCircle (6 : ℝ)) ≤ (6 : ℝ) / 2 - 1 := by
  have hd : (b.val + 6 - a.val) % 6 ≤ 2 ∨ 4 ≤ (b.val + 6 - a.val) % 6 := by
    revert a b hab; decide
  have heq : dist ((a.val : ℝ) : AddCircle (6 : ℝ)) ((b.val : ℝ) : AddCircle (6 : ℝ)) =
      min (((b.val + 6 - a.val) % 6 : ℕ) : ℝ)
        ((6 : ℝ) - (((b.val + 6 - a.val) % 6 : ℕ) : ℝ)) := by
    simpa using dist_fin_coe_eq (n := 6) (by decide) a b
  rw [heq]
  rcases hd with hd | hd
  · refine (min_le_left _ _).trans ?_
    have hle : (((b.val + 6 - a.val) % 6 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hd
    linarith
  · refine (min_le_right _ _).trans ?_
    have hge : (4 : ℝ) ≤ (((b.val + 6 - a.val) % 6 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith

end IntegerCircleDist

/-! ### 2. Explicit Circular $5$-Coloring of $G_{85}$ (Figure 5) -/

section G85FiveColoring

/-- Explicit `Fin 5`-coloring of the $30$-vertex gadget $\widehat{H}$ with outer boundary colors
`(w_1, w_2, w_3) = (ca, cb, 3)`:
* base vertices `0..10`: `(ca, cb, 3, 4, 1, 3, 3, 4, 4, 0, 2)`;
* red $T^-$ interior vertices `11..17`: a color in `{0, 1}` absent from the boundary triangle;
* blue $P$ interior vertices `18..23`: negation modulo $5$ of the `Q` filling `(0, 4, 2, 0, 0, 1)`;
* blue $Q$ interior vertices `24..29`: `(0, 1, 3, 0, 0, 4)`. -/
def fiveColorHHat (ca cb : Fin 5) (v : Fin 30) : Fin 5 :=
  match v.val with
  | 0  => ca
  | 1  => cb
  | 2  => 3
  | 3  => 4
  | 4  => 1
  | 5  => 3
  | 6  => 3
  | 7  => 4
  | 8  => 4
  | 9  => 0
  | 10 => 2
  | 11 => if ca = 0 then 1 else 0
  | 12 => if cb = 0 then 1 else 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => if cb = 0 then 1 else 0
  | 17 => if ca = 0 then 1 else 0
  | 18 => 0
  | 19 => 4
  | 20 => 2
  | 21 => 0
  | 22 => 0
  | 23 => 1
  | 24 => 0
  | 25 => 1
  | 26 => 3
  | 27 => 0
  | 28 => 0
  | 29 => 4
  | _  => 0

/-- Explicit `Fin 5`-coloring of the $85$-vertex graph $G_{85}$: frame vertices
`(u, v, x, y) ↦ (0, 1, 2, 3)`, and interior vertices of copies $0, 1, 2$ of $\widehat{H}$
colored by `fiveColorHHat` with `(ca, cb) = (0, 1), (1, 2), (2, 0)` respectively. -/
def fiveColorIdx (v : Fin 85) : Fin 5 :=
  if h0 : v.val < 4 then ⟨v.val, by omega⟩
  else if h1 : v.val < 31 then fiveColorHHat 0 1 ⟨v.val - 1, by omega⟩
  else if h2 : v.val < 58 then fiveColorHHat 1 2 ⟨v.val - 28, by omega⟩
  else fiveColorHHat 2 0 ⟨v.val - 55, by omega⟩

/-- The explicit circular $5$-coloring of $G_{85}$ taking integer values in `AddCircle 5`. -/
def fiveColoring : Fin 85 → AddCircle (5 : ℝ) :=
  fun v ↦ ((fiveColorIdx v).val : ℝ)

/-- Definitional expansion of `fiveColoring`. -/
theorem fiveColoring_def :
    fiveColoring = fun v : Fin 85 ↦ (((fiveColorIdx v).val : ℝ) : AddCircle (5 : ℝ)) := by rfl

/-- Evaluation of `fiveColoring` at a vertex `v : Fin 85`. -/
@[simp]
theorem fiveColoring_apply (v : Fin 85) :
    fiveColoring v = (((fiveColorIdx v).val : ℝ) : AddCircle (5 : ℝ)) := by rfl

private lemma fiveColorHHat_valid (ca cb : Fin 5)
    (hp : (ca = 0 ∧ cb = 1) ∨ (ca = 1 ∧ cb = 2) ∨ (ca = 2 ∧ cb = 0)) :
    ∀ a b : Fin 30,
      (hhSignFn a b = -1 → fiveColorHHat ca cb a ≠ fiveColorHHat ca cb b) ∧
      (hhSignFn a b = 1 →
        fiveColorHHat ca cb a = fiveColorHHat ca cb b ∨
        fiveColorHHat ca cb a + 1 = fiveColorHHat ca cb b ∨
        fiveColorHHat ca cb b + 1 = fiveColorHHat ca cb a) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma hhSignFn_values (a b : Fin 30) :
    hhSignFn a b = 0 ∨ hhSignFn a b = 1 ∨ hhSignFn a b = -1 := by
  revert a b; decide

private lemma fiveColorIdx_embedHHat_zero (a : Fin 30) :
    fiveColorIdx (embedHHat 0 a) = fiveColorHHat 0 1 a := by
  revert a; decide

private lemma fiveColorIdx_embedHHat_one (a : Fin 30) :
    fiveColorIdx (embedHHat 1 a) = fiveColorHHat 1 2 a := by
  revert a; decide

private lemma fiveColorIdx_embedHHat_two (a : Fin 30) :
    fiveColorIdx (embedHHat 2 a) = fiveColorHHat 2 0 a := by
  revert a; decide

private lemma fiveColorIdx_G85_valid {u v : Fin 85} (h : G85.ground.Adj u v) :
    (G85.edgeSign h = -1 → fiveColorIdx u ≠ fiveColorIdx v) ∧
    (G85.edgeSign h = 1 →
      fiveColorIdx u = fiveColorIdx v ∨
      fiveColorIdx u + 1 = fiveColorIdx v ∨
      fiveColorIdx v + 1 = fiveColorIdx u) := by
  rcases G85_adj_iff_cases.mp h with ⟨hne, hu, hv⟩ | ⟨c, a, b, _, hadj, rfl, rfl⟩
  · have hk : TMinus.ground.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ :=
      TMinus_adj.mpr fun heq ↦ hne (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) heq))
    have hsign : G85.edgeSign h = -1 := by
      have h1 : G85.edgeSign (embedK4_adj hk) = -1 :=
        (embedK4_edgeSign hk).trans (TMinus_edgeSign hk)
      have hku : embedK4 ⟨u.val, hu⟩ = u := Fin.ext rfl
      have hkv : embedK4 ⟨v.val, hv⟩ = v := Fin.ext rfl
      rw [G85.edgeSign_congr hku.symm hkv.symm h (embedK4_adj hk), h1]
    refine ⟨fun _ ↦ ?_, fun hp ↦ absurd (hsign.symm.trans hp) (by decide)⟩
    intro heq
    have hval : (fiveColorIdx u).val = (fiveColorIdx v).val := congrArg Fin.val heq
    simp only [fiveColorIdx, hu, hv, dite_true] at hval
    exact hne (Fin.ext hval)
  · have hsign : G85.edgeSign h = intToUnit (hhSignFn a b) := by
      rw [G85_edgeSign, g85SignFn_embedHHat]
    have hne0 : hhSignFn a b ≠ 0 := HHat_adj.mp hadj
    have hpair : ∀ (ca cb : Fin 5),
        ((ca = 0 ∧ cb = 1) ∨ (ca = 1 ∧ cb = 2) ∨ (ca = 2 ∧ cb = 0)) →
        fiveColorIdx (embedHHat c a) = fiveColorHHat ca cb a →
        fiveColorIdx (embedHHat c b) = fiveColorHHat ca cb b →
        (G85.edgeSign h = -1 → fiveColorIdx (embedHHat c a) ≠ fiveColorIdx (embedHHat c b)) ∧
        (G85.edgeSign h = 1 →
          fiveColorIdx (embedHHat c a) = fiveColorIdx (embedHHat c b) ∨
          fiveColorIdx (embedHHat c a) + 1 = fiveColorIdx (embedHHat c b) ∨
          fiveColorIdx (embedHHat c b) + 1 = fiveColorIdx (embedHHat c a)) := by
      intro ca cb hp ha_eq hb_eq
      rw [ha_eq, hb_eq]
      have hval := fiveColorHHat_valid ca cb hp a b
      rcases hhSignFn_values a b with h0 | h1 | hm1
      · exact absurd h0 hne0
      · have hs1 : G85.edgeSign h = 1 := by rw [hsign, h1, intToUnit_one]
        exact ⟨fun hm ↦ absurd (hs1.symm.trans hm) (by decide), fun _ ↦ hval.2 h1⟩
      · have hsm1 : G85.edgeSign h = -1 := by rw [hsign, hm1, intToUnit_neg_one]
        exact ⟨fun _ ↦ hval.1 hm1, fun hp' ↦ absurd (hsm1.symm.trans hp') (by decide)⟩
    fin_cases c
    · exact hpair 0 1 (Or.inl ⟨rfl, rfl⟩)
        (fiveColorIdx_embedHHat_zero a) (fiveColorIdx_embedHHat_zero b)
    · exact hpair 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (fiveColorIdx_embedHHat_one a) (fiveColorIdx_embedHHat_one b)
    · exact hpair 2 0 (Or.inr (Or.inr ⟨rfl, rfl⟩))
        (fiveColorIdx_embedHHat_two a) (fiveColorIdx_embedHHat_two b)

/-- `fiveColoring` is a valid circular $5$-coloring of $G_{85}$. -/
theorem isCircularColoring_G85_five : IsCircularColoring G85 5 fiveColoring := by
  rw [isCircularColoring_def]
  refine ⟨by norm_num, fun u v h ↦ ?_⟩
  have hv := fiveColorIdx_G85_valid h
  exact ⟨fun hs ↦ dist_fin5_ge_one (hv.1 hs), fun hs ↦ dist_fin5_le_of_close (hv.2 hs)⟩

/-- $G_{85}$ admits a circular $5$-coloring. -/
theorem hasCircularColoring_G85_five : HasCircularColoring G85 5 :=
  (hasCircularColoring_def G85 5).mpr ⟨fiveColoring, isCircularColoring_G85_five⟩

/-- $G_{85}$ is circular colorable. -/
theorem isCircularColorable_G85 : IsCircularColorable G85 :=
  (isCircularColorable_def G85).mpr ⟨5, hasCircularColoring_G85_five⟩

/-- Circular chromatic number upper bound for $G_{85}$: $\chi_c(G_{85}) \le 5$. -/
theorem circChromaticNum_G85_le_five : circChromaticNum G85 ≤ 5 :=
  circChromaticNum_le_of_hasCircularColoring hasCircularColoring_G85_five

end G85FiveColoring

/-! ### 3. Greedy Circular $6$-Coloring of Finite Simple Planar Signed Graphs -/

section PlanarSixColoring

private lemma fin6_add_three_symm {a b : Fin 6} (h : a = b + 3) : b = a + 3 := by
  revert a b h; decide

private lemma exists_fin6_coloring_of_isTopologicallyPlanar.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (S : SimpleGraph.SignedGraph V),
      Fintype.card V = n → S.ground.IsTopologicallyPlanar →
      ∃ c : V → Fin 6, ∀ ⦃x y : V⦄ (h : S.ground.Adj x y),
        (S.edgeSign h = -1 → c x ≠ c y) ∧
        (S.edgeSign h = 1 → c x ≠ c y + 3)
  | 0, V, _, _, hcard, _ => by
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨isEmptyElim, fun x ↦ isEmptyElim x⟩
  | n + 1, V, _, S, hcard, hP => by
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hP.satisfiesEulerPlanarBound.exists_degree_le_five
    let S' : SimpleGraph.SignedGraph {w : V // w ≠ v₀} := S.deleteVertex v₀
    have hcard' : Fintype.card {w : V // w ≠ v₀} = n := by
      have hsub : Fintype.card {w : V // ¬ w = v₀} = Fintype.card V - 1 := by
        simp [Fintype.card_subtype_compl, Fintype.card_unique]
      have hEq : Fintype.card {w : V // w ≠ v₀} = Fintype.card {w : V // ¬ w = v₀} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
      omega
    have hP' : S'.ground.IsTopologicallyPlanar := by
      simpa [S'] using hP.induce {w : V | w ≠ v₀}
    obtain ⟨c', hc'⟩ := exists_fin6_coloring_of_isTopologicallyPlanar n S' hcard' hP'
    let forbid : {u : V // u ∈ S.ground.neighborFinset v₀} → Fin 6 := fun u ↦
      have hadj : S.ground.Adj v₀ u.1 := (S.ground.mem_neighborFinset v₀ u.1).mp u.2
      if S.edgeSign hadj = -1 then c' ⟨u.1, hadj.ne.symm⟩ else c' ⟨u.1, hadj.ne.symm⟩ + 3
    let forbidden : Finset (Fin 6) := (S.ground.neighborFinset v₀).attach.image forbid
    have hforb_card : forbidden.card ≤ 5 :=
      (Finset.card_image_le.trans (by simp)).trans hv₀
    have hne : (Finset.univ \ forbidden).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨c₀, hc₀⟩ := hne
    have hc₀_notMem : c₀ ∉ forbidden := (Finset.mem_sdiff.mp hc₀).2
    refine ⟨fun w ↦ if hw : w = v₀ then c₀ else c' ⟨w, hw⟩, fun {x y} hxy ↦ ?_⟩
    by_cases hx : x = v₀
    · subst hx
      have hy : y ≠ x := hxy.ne.symm
      simp only [dite_true, hy, dite_false]
      have hmem : y ∈ S.ground.neighborFinset x := (S.ground.mem_neighborFinset x y).mpr hxy
      refine ⟨fun hs heq ↦ hc₀_notMem ?_, fun hs heq ↦ hc₀_notMem ?_⟩
      · refine Finset.mem_image.mpr ⟨⟨y, hmem⟩, Finset.mem_attach _ _, ?_⟩
        simp only [forbid, hs, ite_true, heq]
      · refine Finset.mem_image.mpr ⟨⟨y, hmem⟩, Finset.mem_attach _ _, ?_⟩
        have hne_sign : (1 : ℤˣ) ≠ -1 := by decide
        simp only [forbid, hs, hne_sign, ite_false, heq]
    · by_cases hy : y = v₀
      · subst hy
        simp only [hx, dite_false, dite_true]
        have hmem : x ∈ S.ground.neighborFinset y :=
          (S.ground.mem_neighborFinset y x).mpr hxy.symm
        have hsym : S.edgeSign hxy.symm = S.edgeSign hxy := S.edgeSign_symm hxy
        refine ⟨fun hs heq ↦ hc₀_notMem ?_, fun hs heq ↦ hc₀_notMem ?_⟩
        · refine Finset.mem_image.mpr ⟨⟨x, hmem⟩, Finset.mem_attach _ _, ?_⟩
          simp only [forbid, hsym, hs, ite_true, heq]
        · refine Finset.mem_image.mpr ⟨⟨x, hmem⟩, Finset.mem_attach _ _, ?_⟩
          have hne_sign : (1 : ℤˣ) ≠ -1 := by decide
          simp only [forbid, hsym, hs, hne_sign, ite_false, (fin6_add_three_symm heq).symm]
      · simp only [hx, hy, dite_false]
        have hxy' : S'.ground.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
        have hsign_eq : S'.edgeSign hxy' = S.edgeSign hxy :=
          S.edgeSign_deleteVertex v₀ hxy
        have hres := hc' hxy'
        rwa [hsign_eq] at hres

/-- Every finite simple topologically planar signed graph admits a circular $6$-coloring
(greedy coloring in $\mathbb{Z}/6\mathbb{Z}$ via $5$-degeneracy). -/
theorem hasCircularColoring_six_of_isTopologicallyPlanar {V : Type*} [Finite V]
    (S : SimpleGraph.SignedGraph V) (hP : S.ground.IsTopologicallyPlanar) :
    HasCircularColoring S 6 := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := exists_fin6_coloring_of_isTopologicallyPlanar (Fintype.card V) S rfl hP
  rw [hasCircularColoring_def]
  refine ⟨fun v ↦ ((c v).val : ℝ),
    (isCircularColoring_def _ _ _).mpr ⟨by norm_num, fun {u v} h ↦ ?_⟩⟩
  exact ⟨fun hs ↦ dist_fin6_ge_one ((hc h).1 hs), fun hs ↦ dist_fin6_le_two ((hc h).2 hs)⟩

/-- Every finite simple topologically planar signed graph satisfies $\chi_c(S) \le 6$
(Naserasr--Wang--Zhu upper bound). -/
theorem circChromaticNum_le_six_of_isTopologicallyPlanar {V : Type*} [Finite V]
    (S : SimpleGraph.SignedGraph V) (hP : S.ground.IsTopologicallyPlanar) :
    circChromaticNum S ≤ 6 :=
  circChromaticNum_le_of_hasCircularColoring
    (hasCircularColoring_six_of_isTopologicallyPlanar S hP)

end PlanarSixColoring

end Papers.arxiv_2610_34118
