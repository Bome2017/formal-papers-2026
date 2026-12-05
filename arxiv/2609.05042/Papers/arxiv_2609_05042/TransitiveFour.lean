module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "$L_2$ Turán Problems for
   Small Tournaments and Stability", arXiv:2609.05042, https://arxiv.org/abs/2609.05042.
   Original paper copyright (c) 2026 Daniel Iľkovič, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2609_05042.Defs

/-!
# Exact Out-Degree $L_2$ Turán Number of $TT_4$ and Small-Order Results for $\mathit{Reg}_5$

This module formalizes the exact resolution of the out-degree $L_2$ Turán problem for the
$4$-vertex transitive tournament $TT_4$, together with the open $L_2$ Turán conjecture, conditional
modulo-$4$ polynomial formulas, and unconditional small-order verification ($1 \le m \le 5$) for
the regular $5$-vertex tournament $\mathit{Reg}_5$, proved under standard Lean axioms:

1. **Maximum out-degree and extremal bounds for $TT_3$-free digraphs**:
   `maxOutDegree` ($\Delta^+(D) = \max_{v \in V(D)} d^+_D(v)$) and the sharp bipartite-type bounds
   $e(S) \le 2ab$ and $\|d^+_S\|_2^2 \le ab(a + b)$ (with $a = \Delta^+(S)$ and $b = |V(S)| - a$)
   for any finite loopless $TT_3$-free digraph $S$.
2. **Exact out-degree $L_2$ Turán number of $TT_4$**:
   $TT_3$-freeness of every induced out-neighborhood $D[N^+_D(v)]$ in a loopless $TT_4$-free
   digraph $D$, reduction of $\|d^+_D\|_2^2$ to the $3$-part degree-square objective
   $F(a, b, c) = a(b + c)^2 + b(a + c)^2 + c(a + b)^2$ with $a + b + c = |V(D)|$, discrete
   smoothing optimization maximizing $F(a, b, c)$ on balanced partitions, and the exact identity
   $\mathrm{ex}^+_{L_2}(m, TT_4) = \|d^+_{T_3(m)}\|_2^2$ with closed-form polynomials modulo $3$.
3. **Conjecture and small-order resolution for $\mathit{Reg}_5$**:
   the canonical open conjecture predicate `RegFiveL2TuranConjecture`
   ($\forall m \ge 1,\ \mathrm{ex}^+_{L_2}(m, \mathit{Reg}_5) = \|d^+_{T_4(m)}\|_2^2$), conditional
   exact polynomials across all four residue classes modulo $4$, and unconditional verification
   $\mathrm{ex}^+_{L_2}(m, \mathit{Reg}_5) = \|d^+_{T_4(m)}\|_2^2$ for all $1 \le m \le 5$.

## Main declarations

- `Papers.arxiv_2609_05042.maxOutDegree`,
  `Papers.arxiv_2609_05042.arcCount_le_two_mul_of_isFree_tt3`,
  `Papers.arxiv_2609_05042.outDegreeSqSum_le_of_isFree_tt3`,
  `Papers.arxiv_2609_05042.tt3_free_arcCount_and_outDegreeSqSum_le`
- `Papers.arxiv_2609_05042.isFree_tt3_induce_outNeighborSet_of_isFree_tt4`,
  `Papers.arxiv_2609_05042.threePartSqSum`,
  `Papers.arxiv_2609_05042.threePartSqSum_lt_smoothing`,
  `Papers.arxiv_2609_05042.threePartSqSum_le_outDegreeSqSum_directedTuran_three`,
  `Papers.arxiv_2609_05042.outDegreeSqSum_le_directedTuran_three_of_isFree_tt4`,
  `Papers.arxiv_2609_05042.exL2Out_transitiveTournament_four`,
  `Papers.arxiv_2609_05042.exL2Out_transitiveTournament_four_all`,
  `Papers.arxiv_2609_05042.exL2Out_transitiveTournament_four_mod_three`
- `Papers.arxiv_2609_05042.RegFiveL2TuranConjecture`,
  `Papers.arxiv_2609_05042.exL2Out_reg5Tournament_mod_four_of_conjecture`,
  `Papers.arxiv_2609_05042.exL2Out_reg5Tournament_eq_of_le_five`

## Source correspondence

- `main__5_.tex`:
  - Section 3.1, Theorem 3.1 (, lines 179–185):
    `exL2Out_transitiveTournament_four`, `exL2Out_transitiveTournament_four_all`,
    `exL2Out_transitiveTournament_four_mod_three`.
  - Section 3.1, Conjecture 3.3 (lines 199–211): `RegFiveL2TuranConjecture`,
    `exL2Out_reg5Tournament_mod_four_of_conjecture`, `exL2Out_reg5Tournament_eq_of_le_five`.
  - Section 4, Lemma 4.1 (, lines 233–265):
    `arcCount_le_two_mul_of_isFree_tt3`, `outDegreeSqSum_le_of_isFree_tt3`,
    `tt3_free_arcCount_and_outDegreeSqSum_le`.
  - Section 4, Proof of Theorem 3.1 (lines 267–386):
    `isFree_tt3_induce_outNeighborSet_of_isFree_tt4`, `threePartSqSum`,
    `bound_eq_threePartSqSum`, `threePartSqSum_smoothing_eq`, `threePartSqSum_lt_smoothing`,
    `threePartSqSum_le_outDegreeSqSum_directedTuran_three`,
    `outDegreeSqSum_le_directedTuran_three_of_isFree_tt4`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2609_05042

/-! ### 1. Maximum Out-Degree and Extremal Bounds for $TT_3$-Free Digraphs -/

section MaxOutDegreeAndTT3Free

/-- The maximum out-degree $\Delta^+(D) = \sup_{v \in V} d^+_D(v)$ of a finite digraph `D`
(equal to `0` when `V` is empty). -/
noncomputable def maxOutDegree {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup D.outDegree

/-- Definitional unfolding of `maxOutDegree`. -/
lemma maxOutDegree_def {V : Type*} [Fintype V] (D : Digraph V) :
    maxOutDegree D = Finset.univ.sup D.outDegree :=
  rfl

/-- Every vertex in a finite digraph `D` has out-degree at most `maxOutDegree D`. -/
theorem outDegree_le_maxOutDegree {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v ≤ maxOutDegree D := by
  rw [maxOutDegree_def]
  exact Finset.le_sup (f := D.outDegree) (Finset.mem_univ v)

/-- The maximum out-degree of any finite digraph `D` on `V` never exceeds `Fintype.card V`. -/
theorem maxOutDegree_le_card {V : Type*} [Fintype V] (D : Digraph V) :
    maxOutDegree D ≤ Fintype.card V := by
  rw [maxOutDegree_def]
  exact Finset.sup_le fun v _ ↦ outDegree_le_card D v

/-- On any nonempty finite vertex type `V`, some vertex achieves `maxOutDegree D`. -/
theorem exists_outDegree_eq_maxOutDegree {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, D.outDegree v = maxOutDegree D := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ D.outDegree Finset.univ_nonempty
  refine ⟨v, le_antisymm (outDegree_le_maxOutDegree D v) ?_⟩
  rw [maxOutDegree_def]
  exact Finset.sup_le fun w hw ↦ hv w hw

/-- On an empty vertex type, `maxOutDegree D = 0`. -/
theorem maxOutDegree_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (D : Digraph V) :
    maxOutDegree D = 0 := by
  simp [maxOutDegree_def]

/-- In a loopless $TT_3$-free digraph `S`, the out-neighborhood of any vertex `w` is an
independent set (contains no directed arcs). -/
private lemma not_adj_of_adj_of_adj_of_isFree_tt3 {V : Type*} {S : Digraph V}
    (hloop : S.IsLoopless) (hfree : (transitiveTournament 3).IsFree S) {w x y : V}
    (hwx : S.Adj w x) (hwy : S.Adj w y) : ¬ S.Adj x y := by
  intro hxy
  have hwx_ne : w ≠ x := hloop.ne_of_adj hwx
  have hwy_ne : w ≠ y := hloop.ne_of_adj hwy
  have hxy_ne : x ≠ y := hloop.ne_of_adj hxy
  let f : Fin 3 → V := ![w, x, y]
  have hfinj : Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  have hfmap : ∀ {i j : Fin 3}, (transitiveTournament 3).Adj i j → S.Adj (f i) (f j) := by
    intro i j hij
    rw [transitiveTournament_adj] at hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  exact (Digraph.isFree_iff.mp hfree) ⟨⟨⟨f, hfmap⟩, hfinj⟩⟩

/-- In a finite loopless $TT_3$-free digraph `S`, any out-neighbor `x` of a vertex `w` has
out-degree at most `Fintype.card V - S.outDegree w`, because all outgoing arcs from `x` must
land outside `S.outNeighborSet w`. -/
private lemma outDegree_le_card_sub_outDegree_of_adj_of_isFree_tt3 {V : Type*} [Fintype V]
    {S : Digraph V} (hloop : S.IsLoopless) (hfree : (transitiveTournament 3).IsFree S) {w x : V}
    (hwx : S.Adj w x) : S.outDegree x ≤ Fintype.card V - S.outDegree w := by
  classical
  let S' : Finset V := Finset.univ.filter fun z ↦ S.Adj w z
  have hcardS' : #S' = S.outDegree w := (S.outDegree_eq_card_filter w).symm
  have hsub : (Finset.univ.filter fun z ↦ S.Adj x z) ⊆ S'ᶜ := by
    intro z hz
    rw [Finset.mem_compl, Finset.mem_filter]
    rintro ⟨-, hwz⟩
    exact not_adj_of_adj_of_adj_of_isFree_tt3 hloop hfree hwx hwz (Finset.mem_filter.mp hz).2
  calc
    S.outDegree x = #(Finset.univ.filter fun z ↦ S.Adj x z) := S.outDegree_eq_card_filter x
    _ ≤ #(S'ᶜ) := Finset.card_le_card hsub
    _ = Fintype.card V - #S' := Finset.card_compl S'
    _ = Fintype.card V - S.outDegree w := by rw [hcardS']

/-- Arc-count bound for $TT_3$-free digraphs: if `S` is a finite loopless $TT_3$-free digraph on
`V` with maximum out-degree `a = maxOutDegree S` and `b = Fintype.card V - a`, then
`S.arcCount ≤ 2 * a * b`. -/
theorem arcCount_le_two_mul_of_isFree_tt3 {V : Type*} [Fintype V] {S : Digraph V}
    (hloop : S.IsLoopless) (hfree : (transitiveTournament 3).IsFree S) :
    S.arcCount ≤ 2 * maxOutDegree S * (Fintype.card V - maxOutDegree S) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · rw [← S.sum_outDegree_eq_arcCount]
    simp [maxOutDegree_isEmpty]
  · classical
    obtain ⟨w, hw⟩ := exists_outDegree_eq_maxOutDegree S
    let a := maxOutDegree S
    let b := Fintype.card V - a
    let S' : Finset V := Finset.univ.filter fun x ↦ S.Adj w x
    have hcardS' : #S' = a := (S.outDegree_eq_card_filter w).symm.trans hw
    have hcardC : #(S'ᶜ) = b := by rw [Finset.card_compl, hcardS']
    have hsumS' : ∑ x ∈ S', S.outDegree x ≤ a * b := by
      calc
        ∑ x ∈ S', S.outDegree x ≤ ∑ _x ∈ S', b := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hle :=
            outDegree_le_card_sub_outDegree_of_adj_of_isFree_tt3 hloop hfree
              (Finset.mem_filter.mp hx).2
          simpa [b, a, hw] using hle
        _ = #S' * b := by simp
        _ = a * b := by rw [hcardS']
    have hsumC : ∑ y ∈ S'ᶜ, S.outDegree y ≤ b * a := by
      calc
        ∑ y ∈ S'ᶜ, S.outDegree y ≤ ∑ _y ∈ S'ᶜ, a :=
          Finset.sum_le_sum fun y _ ↦ outDegree_le_maxOutDegree S y
        _ = #(S'ᶜ) * a := by simp
        _ = b * a := by rw [hcardC]
    calc
      S.arcCount = ∑ v : V, S.outDegree v := S.sum_outDegree_eq_arcCount.symm
      _ = ∑ y ∈ S'ᶜ, S.outDegree y + ∑ x ∈ S', S.outDegree x :=
        (Finset.sum_compl_add_sum S' S.outDegree).symm
      _ ≤ b * a + a * b := Nat.add_le_add hsumC hsumS'
      _ = 2 * a * b := by ring

/-- Out-degree $L_2$ bound for $TT_3$-free digraphs: if `S` is a finite loopless $TT_3$-free
digraph on `V` with maximum out-degree `a = maxOutDegree S` and `b = Fintype.card V - a`, then
`outDegreeSqSum S ≤ a * b * (a + b)`. -/
theorem outDegreeSqSum_le_of_isFree_tt3 {V : Type*} [Fintype V] {S : Digraph V}
    (hloop : S.IsLoopless) (hfree : (transitiveTournament 3).IsFree S) :
    outDegreeSqSum S ≤
      maxOutDegree S * (Fintype.card V - maxOutDegree S) *
        (maxOutDegree S + (Fintype.card V - maxOutDegree S)) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · simp [outDegreeSqSum_isEmpty, maxOutDegree_isEmpty]
  · classical
    obtain ⟨w, hw⟩ := exists_outDegree_eq_maxOutDegree S
    let a := maxOutDegree S
    let b := Fintype.card V - a
    let S' : Finset V := Finset.univ.filter fun x ↦ S.Adj w x
    have hcardS' : #S' = a := (S.outDegree_eq_card_filter w).symm.trans hw
    have hcardC : #(S'ᶜ) = b := by rw [Finset.card_compl, hcardS']
    have hsumS' : ∑ x ∈ S', S.outDegree x ^ 2 ≤ a * b ^ 2 := by
      calc
        ∑ x ∈ S', S.outDegree x ^ 2 ≤ ∑ _x ∈ S', b ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ Nat.pow_le_pow_left ?_ 2
          have hle :=
            outDegree_le_card_sub_outDegree_of_adj_of_isFree_tt3 hloop hfree
              (Finset.mem_filter.mp hx).2
          simpa [b, a, hw] using hle
        _ = #S' * b ^ 2 := by simp
        _ = a * b ^ 2 := by rw [hcardS']
    have hsumC : ∑ y ∈ S'ᶜ, S.outDegree y ^ 2 ≤ b * a ^ 2 := by
      calc
        ∑ y ∈ S'ᶜ, S.outDegree y ^ 2 ≤ ∑ _y ∈ S'ᶜ, a ^ 2 :=
          Finset.sum_le_sum fun y _ ↦ Nat.pow_le_pow_left (outDegree_le_maxOutDegree S y) 2
        _ = #(S'ᶜ) * a ^ 2 := by simp
        _ = b * a ^ 2 := by rw [hcardC]
    calc
      outDegreeSqSum S = ∑ v : V, S.outDegree v ^ 2 := outDegreeSqSum_def S
      _ = ∑ y ∈ S'ᶜ, S.outDegree y ^ 2 + ∑ x ∈ S', S.outDegree x ^ 2 :=
        (Finset.sum_compl_add_sum S' (fun v ↦ S.outDegree v ^ 2)).symm
      _ ≤ b * a ^ 2 + a * b ^ 2 := Nat.add_le_add hsumC hsumS'
      _ = a * b * (a + b) := by ring

/-- Combined arc-count and out-degree $L_2$ bounds for finite loopless $TT_3$-free digraphs:
setting `a = maxOutDegree S` and `b = Fintype.card V - a`, both `S.arcCount ≤ 2 * a * b` and
`outDegreeSqSum S ≤ a * b * (a + b)` hold simultaneously. -/
theorem tt3_free_arcCount_and_outDegreeSqSum_le {V : Type*} [Fintype V] {S : Digraph V}
    (hloop : S.IsLoopless) (hfree : (transitiveTournament 3).IsFree S) :
    S.arcCount ≤ 2 * maxOutDegree S * (Fintype.card V - maxOutDegree S) ∧
      outDegreeSqSum S ≤
        maxOutDegree S * (Fintype.card V - maxOutDegree S) *
          (maxOutDegree S + (Fintype.card V - maxOutDegree S)) :=
  ⟨arcCount_le_two_mul_of_isFree_tt3 hloop hfree,
    outDegreeSqSum_le_of_isFree_tt3 hloop hfree⟩

end MaxOutDegreeAndTT3Free

/-! ### 2. Exact Out-Degree $L_2$ Turán Number of $TT_4$ -/

section TransitiveFourTuran

/-- In any loopless $TT_4$-free digraph `D`, the subdigraph induced on the out-neighborhood
`D.outNeighborSet v` of any vertex `v` is $TT_3$-free. -/
theorem isFree_tt3_induce_outNeighborSet_of_isFree_tt4 {V : Type*} {D : Digraph V}
    (hloop : D.IsLoopless) (hfree : (transitiveTournament 4).IsFree D) (v : V) :
    (transitiveTournament 3).IsFree (D.induce (D.outNeighborSet v)) := by
  rw [Digraph.isFree_iff, Digraph.containsCopy_iff]
  rintro ⟨f⟩
  let g : Fin 4 → V := Fin.cases v (fun i ↦ (f i).1)
  have hginj : Injective g := by
    intro p q hpq
    cases p using Fin.cases with
    | zero =>
      cases q using Fin.cases with
      | zero => rfl
      | succ j => exact absurd hpq (hloop.ne_of_adj (f j).2)
    | succ i =>
      cases q using Fin.cases with
      | zero => exact absurd hpq.symm (hloop.ne_of_adj (f i).2)
      | succ j => exact congrArg Fin.succ (f.injective (Subtype.ext hpq))
  have hgmap : ∀ {p q : Fin 4}, (transitiveTournament 4).Adj p q → D.Adj (g p) (g q) := by
    intro p q hpq
    rw [transitiveTournament_adj] at hpq
    cases p using Fin.cases with
    | zero =>
      cases q using Fin.cases with
      | zero => exact absurd hpq (lt_irrefl 0)
      | succ j => exact (f j).2
    | succ i =>
      cases q using Fin.cases with
      | zero => exact absurd hpq (Nat.not_lt_zero _)
      | succ j =>
        have hij : (transitiveTournament 3).Adj i j := by
          rw [transitiveTournament_adj]
          exact Fin.succ_lt_succ_iff.mp hpq
        exact Digraph.induce_adj.mp (f.map_adj hij)
  exact (Digraph.isFree_iff.mp hfree) ⟨⟨⟨g, hgmap⟩, hginj⟩⟩

/-- Out-degree $L_2$ norm squared of a complete $3$-partite bidirected graph with part sizes
`a, b, c`: $F(a, b, c) = a(b + c)^2 + b(a + c)^2 + c(a + b)^2$. -/
def threePartSqSum (a b c : ℕ) : ℕ :=
  a * (b + c) ^ 2 + b * (a + c) ^ 2 + c * (a + b) ^ 2

/-- Definitional unfolding of `threePartSqSum`. -/
lemma threePartSqSum_def (a b c : ℕ) :
    threePartSqSum a b c = a * (b + c) ^ 2 + b * (a + c) ^ 2 + c * (a + b) ^ 2 :=
  rfl

private lemma threePartSqSum_comm_ab (a b c : ℕ) :
    threePartSqSum a b c = threePartSqSum b a c := by
  simp only [threePartSqSum_def]
  ring

private lemma threePartSqSum_comm_bc (a b c : ℕ) :
    threePartSqSum a b c = threePartSqSum a c b := by
  simp only [threePartSqSum_def]
  ring

private lemma threePartSqSum_comm_ac (a b c : ℕ) :
    threePartSqSum a b c = threePartSqSum c b a := by
  simp only [threePartSqSum_def]
  ring

/-- Algebraic factorization identifying the neighborhood-decomposition upper bound
`(m - Δ) * Δ ^ 2 + a * b * (a + b) + 4 * a * b * (m - Δ) + Δ * (m - Δ) ^ 2` (for `Δ = a + b`)
with `threePartSqSum a b (m - Δ)`. -/
theorem bound_eq_threePartSqSum {a b Δ : ℕ} (hΔ : Δ = a + b) (m : ℕ) :
    (m - Δ) * Δ ^ 2 + a * b * (a + b) + 4 * a * b * (m - Δ) + Δ * (m - Δ) ^ 2 =
      threePartSqSum a b (m - Δ) := by
  subst hΔ
  rw [threePartSqSum_def]
  ring

/-- Exact discrete difference of `threePartSqSum` under shifting one unit from `a` to `b` when
`b + 1 ≤ a`: `F(a - 1, b + 1, c) = F(a, b, c) + (a + b + 4c)(a - b - 1)`. -/
theorem threePartSqSum_smoothing_eq {a b c : ℕ} (hab : b + 1 ≤ a) :
    threePartSqSum (a - 1) (b + 1) c =
      threePartSqSum a b c + (a + b + 4 * c) * (a - b - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have ha1 : b + 1 + d - 1 = b + d := by omega
  have hab1 : b + 1 + d - b - 1 = d := by omega
  rw [ha1, hab1, threePartSqSum_def, threePartSqSum_def]
  ring

/-- Smoothing inequality for `threePartSqSum`: whenever `b + 2 ≤ a`, shifting one unit from `a`
to `b` strictly increases `threePartSqSum`:
`threePartSqSum a b c < threePartSqSum (a - 1) (b + 1) c`. -/
theorem threePartSqSum_lt_smoothing {a b c : ℕ} (hab : b + 2 ≤ a) :
    threePartSqSum a b c < threePartSqSum (a - 1) (b + 1) c := by
  rw [threePartSqSum_smoothing_eq (by omega)]
  have hpos : 0 < (a + b + 4 * c) * (a - b - 1) :=
    Nat.mul_pos (by omega) (by omega)
  omega

private lemma smoothing_step {a b c : ℕ} (hab : b + 2 ≤ a) :
    threePartSqSum a b c < threePartSqSum (a - 1) (b + 1) c ∧
      (a - 1) + (b + 1) + c = a + b + c ∧
      (a - 1) ^ 2 + (b + 1) ^ 2 + c ^ 2 < a ^ 2 + b ^ 2 + c ^ 2 := by
  refine ⟨threePartSqSum_lt_smoothing hab, by omega, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have ha1 : b + 2 + d - 1 = b + 1 + d := by omega
  rw [ha1]
  have hdiff :
      (b + 2 + d) ^ 2 + b ^ 2 + c ^ 2 =
        ((b + 1 + d) ^ 2 + (b + 1) ^ 2 + c ^ 2) + (2 * d + 2) := by
    ring
  omega

/-- Over all nonnegative integer partitions `a + b + c = m`, `threePartSqSum a b c` is maximized
by the balanced $3$-partite directed Turán graph `directedTuran m 3`. -/
theorem threePartSqSum_le_outDegreeSqSum_directedTuran_three {a b c m : ℕ}
    (hm : a + b + c = m) :
    threePartSqSum a b c ≤ outDegreeSqSum (directedTuran m 3) := by
  suffices hmain :
      ∀ k : ℕ, ∀ x y z : ℕ, x + y + z = m → x ^ 2 + y ^ 2 + z ^ 2 = k →
        threePartSqSum x y z ≤ outDegreeSqSum (directedTuran m 3) from
    hmain (a ^ 2 + b ^ 2 + c ^ 2) a b c hm rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x y z hsum hsq
    by_cases hxy : y + 2 ≤ x
    · obtain ⟨hlt, hsum', hsq'⟩ := smoothing_step (c := z) hxy
      exact hlt.le.trans (ih _ (hsq ▸ hsq') (x - 1) (y + 1) z (hsum'.trans hsum) rfl)
    by_cases hyx : x + 2 ≤ y
    · obtain ⟨hlt, hsum', hsq'⟩ := smoothing_step (c := z) hyx
      rw [threePartSqSum_comm_ab]
      refine hlt.le.trans (ih _ ?_ (y - 1) (x + 1) z (by omega) rfl)
      linarith
    by_cases hxz : z + 2 ≤ x
    · obtain ⟨hlt, hsum', hsq'⟩ := smoothing_step (c := y) hxz
      rw [threePartSqSum_comm_bc]
      refine hlt.le.trans (ih _ ?_ (x - 1) (z + 1) y (by omega) rfl)
      linarith
    by_cases hzx : x + 2 ≤ z
    · obtain ⟨hlt, hsum', hsq'⟩ := smoothing_step (c := y) hzx
      rw [threePartSqSum_comm_ac, threePartSqSum_comm_bc]
      refine hlt.le.trans (ih _ ?_ (z - 1) (x + 1) y (by omega) rfl)
      linarith
    by_cases hyz : z + 2 ≤ y
    · obtain ⟨hlt, hsum', hsq'⟩ := smoothing_step (c := x) hyz
      rw [threePartSqSum_comm_ab, threePartSqSum_comm_bc]
      refine hlt.le.trans (ih _ ?_ (y - 1) (z + 1) x (by omega) rfl)
      linarith
    by_cases hzy : y + 2 ≤ z
    · obtain ⟨hlt, hsum', hsq'⟩ := smoothing_step (c := x) hzy
      rw [threePartSqSum_comm_ac]
      refine hlt.le.trans (ih _ ?_ (z - 1) (y + 1) x (by omega) rfl)
      linarith
    -- Now `|x - y| ≤ 1`, `|x - z| ≤ 1`, `|y - z| ≤ 1`.
    let q := m / 3
    let r := m % 3
    have hdiv : m = 3 * q + r := (Nat.div_add_mod m 3).symm
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · have hxyz : x = q ∧ y = q ∧ z = q := by omega
      rcases hxyz with ⟨rfl, rfl, rfl⟩
      have hm_eq : m = 3 * q := by omega
      rw [hm_eq, outDegreeSqSum_directedTuran_three_mul, threePartSqSum_def]
      exact le_of_eq (by ring)
    · have hxyz :
          (x = q + 1 ∧ y = q ∧ z = q) ∨
            (x = q ∧ y = q + 1 ∧ z = q) ∨
            (x = q ∧ y = q ∧ z = q + 1) := by
        omega
      have hm_eq : m = 3 * q + 1 := by omega
      rw [hm_eq, outDegreeSqSum_directedTuran_three_mul_add_one]
      rcases hxyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · rw [threePartSqSum_def]
          exact le_of_eq (by ring)
    · have hxyz :
          (x = q + 1 ∧ y = q + 1 ∧ z = q) ∨
            (x = q + 1 ∧ y = q ∧ z = q + 1) ∨
            (x = q ∧ y = q + 1 ∧ z = q + 1) := by
        omega
      have hm_eq : m = 3 * q + 2 := by omega
      rw [hm_eq, outDegreeSqSum_directedTuran_three_mul_add_two]
      rcases hxyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · rw [threePartSqSum_def]
          exact le_of_eq (by ring)

/-- Decomposition bound for out-degree of a vertex inside an induced subdigraph `D.induce S`:
`D.outDegree u.1 ≤ (D.induce S).outDegree u + (Fintype.card V - Fintype.card S)`. -/
private lemma outDegree_le_induce_add_sub_card {V : Type*} [Fintype V] (D : Digraph V)
    (S : Set V) [Fintype S] (u : S) :
    D.outDegree u.1 ≤ (D.induce S).outDegree u + (Fintype.card V - Fintype.card S) := by
  classical
  let S_fin : Finset V := S.toFinset
  have hcardS : #S_fin = Fintype.card S := Set.toFinset_card S
  have hin :
      #(S_fin.filter fun w ↦ D.Adj u.1 w) = (D.induce S).outDegree u := by
    rw [(D.induce S).outDegree_eq_card_filter u]
    refine Finset.card_bij (fun w hw ↦ ⟨w, Set.mem_toFinset.mp (Finset.mem_filter.mp hw).1⟩)
      (fun w hw ↦ by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Digraph.induce_adj.mpr (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr
        ⟨Set.mem_toFinset.mpr x.2, Digraph.induce_adj.mp (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  have hout :
      #(S_finᶜ.filter fun w ↦ D.Adj u.1 w) ≤ Fintype.card V - Fintype.card S := by
    calc
      #(S_finᶜ.filter fun w ↦ D.Adj u.1 w) ≤ #(S_finᶜ) := Finset.card_filter_le _ _
      _ = Fintype.card V - #S_fin := Finset.card_compl S_fin
      _ = Fintype.card V - Fintype.card S := by rw [hcardS]
  have hpart :
      D.outDegree u.1 =
        #(S_fin.filter fun w ↦ D.Adj u.1 w) + #(S_finᶜ.filter fun w ↦ D.Adj u.1 w) := by
    rw [D.outDegree_eq_card_filter u.1]
    have h1 :
        Finset.univ.filter (fun w ↦ D.Adj u.1 w) =
          S_fin.filter (fun w ↦ D.Adj u.1 w) ∪ S_finᶜ.filter (fun w ↦ D.Adj u.1 w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
      tauto
    have hdisj :
        Disjoint (S_fin.filter fun w ↦ D.Adj u.1 w) (S_finᶜ.filter fun w ↦ D.Adj u.1 w) :=
      disjoint_compl_right.mono (Finset.filter_subset _ S_fin) (Finset.filter_subset _ S_finᶜ)
    rw [h1, Finset.card_union_of_disjoint hdisj]
  rw [hpart, hin]
  exact Nat.add_le_add_left hout _

/-- Core nonempty upper bound for loopless $TT_4$-free digraphs. -/
private lemma outDegreeSqSum_le_directedTuran_three_of_isFree_tt4_nonempty
    {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V} (hloop : D.IsLoopless)
    (hfree : (transitiveTournament 4).IsFree D) :
    outDegreeSqSum D ≤ outDegreeSqSum (directedTuran (Fintype.card V) 3) := by
  classical
  let m := Fintype.card V
  obtain ⟨v, hv⟩ := exists_outDegree_eq_maxOutDegree D
  let Δ := maxOutDegree D
  have hΔ_le : Δ ≤ m := maxOutDegree_le_card D
  let S_set : Set V := D.outNeighborSet v
  let S_fin : Finset V := S_set.toFinset
  have hcardS_fin : #S_fin = Δ := by
    have heq : S_fin = Finset.univ.filter (fun u ↦ D.Adj v u) := by
      ext u
      simp [S_fin, S_set]
    rw [heq, ← D.outDegree_eq_card_filter v, hv]
  have hcardS : Fintype.card S_set = Δ := (Set.toFinset_card S_set).symm.trans hcardS_fin
  have hcardC : #(S_finᶜ) = m - Δ := by rw [Finset.card_compl, hcardS_fin]
  let DS : Digraph S_set := D.induce S_set
  have hDS_loop : DS.IsLoopless := hloop.induce S_set
  have hDS_free : (transitiveTournament 3).IsFree DS :=
    isFree_tt3_induce_outNeighborSet_of_isFree_tt4 hloop hfree v
  let a := maxOutDegree DS
  have ha_le : a ≤ Δ := hcardS ▸ maxOutDegree_le_card DS
  let b := Δ - a
  have hΔ_ab : Δ = a + b := by omega
  have harc_DS : DS.arcCount ≤ 2 * a * b := by
    simpa [a, b, hcardS] using arcCount_le_two_mul_of_isFree_tt3 hDS_loop hDS_free
  have hsq_DS : outDegreeSqSum DS ≤ a * b * (a + b) := by
    simpa [a, b, hcardS] using outDegreeSqSum_le_of_isFree_tt3 hDS_loop hDS_free
  have hsumC : ∑ u ∈ S_finᶜ, D.outDegree u ^ 2 ≤ (m - Δ) * Δ ^ 2 := by
    calc
      ∑ u ∈ S_finᶜ, D.outDegree u ^ 2 ≤ ∑ _u ∈ S_finᶜ, Δ ^ 2 :=
        Finset.sum_le_sum fun u _ ↦ Nat.pow_le_pow_left (outDegree_le_maxOutDegree D u) 2
      _ = #(S_finᶜ) * Δ ^ 2 := by simp
      _ = (m - Δ) * Δ ^ 2 := by rw [hcardC]
  have hsumS :
      ∑ u ∈ S_fin, D.outDegree u ^ 2 ≤
        a * b * (a + b) + 4 * a * b * (m - Δ) + Δ * (m - Δ) ^ 2 := by
    have hsub_eq :
        ∑ u ∈ S_fin, D.outDegree u ^ 2 = ∑ u : S_set, D.outDegree u.1 ^ 2 :=
      Finset.sum_subtype S_fin (fun x ↦ Set.mem_toFinset) (fun x ↦ D.outDegree x ^ 2)
    rw [hsub_eq]
    calc
      ∑ u : S_set, D.outDegree u.1 ^ 2
        ≤ ∑ u : S_set, (DS.outDegree u + (m - Δ)) ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ Nat.pow_le_pow_left ?_ 2
          simpa [DS, m, hcardS] using outDegree_le_induce_add_sub_card D S_set u
      _ = ∑ u : S_set,
            (DS.outDegree u ^ 2 + 2 * (m - Δ) * DS.outDegree u + (m - Δ) ^ 2) :=
          Finset.sum_congr rfl fun u _ ↦ by ring
      _ = (∑ u : S_set, DS.outDegree u ^ 2) +
            (∑ u : S_set, 2 * (m - Δ) * DS.outDegree u) +
            (∑ _u : S_set, (m - Δ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = outDegreeSqSum DS + 2 * (m - Δ) * DS.arcCount + Δ * (m - Δ) ^ 2 := by
          rw [← outDegreeSqSum_def DS, ← Finset.mul_sum, DS.sum_outDegree_eq_arcCount]
          simp [hcardS]
      _ ≤ a * b * (a + b) + 2 * (m - Δ) * (2 * a * b) + Δ * (m - Δ) ^ 2 := by
          refine Nat.add_le_add_right (Nat.add_le_add hsq_DS ?_) _
          exact Nat.mul_le_mul_left _ harc_DS
      _ = a * b * (a + b) + 4 * a * b * (m - Δ) + Δ * (m - Δ) ^ 2 := by ring
  calc
    outDegreeSqSum D = ∑ u : V, D.outDegree u ^ 2 := outDegreeSqSum_def D
    _ = ∑ u ∈ S_finᶜ, D.outDegree u ^ 2 + ∑ u ∈ S_fin, D.outDegree u ^ 2 :=
      (Finset.sum_compl_add_sum S_fin (fun u ↦ D.outDegree u ^ 2)).symm
    _ ≤ (m - Δ) * Δ ^ 2 + (a * b * (a + b) + 4 * a * b * (m - Δ) + Δ * (m - Δ) ^ 2) :=
      Nat.add_le_add hsumC hsumS
    _ = (m - Δ) * Δ ^ 2 + a * b * (a + b) + 4 * a * b * (m - Δ) + Δ * (m - Δ) ^ 2 := by ring
    _ = threePartSqSum a b (m - Δ) := bound_eq_threePartSqSum hΔ_ab m
    _ ≤ outDegreeSqSum (directedTuran m 3) :=
      threePartSqSum_le_outDegreeSqSum_directedTuran_three (by omega)

/-- Every finite loopless $TT_4$-free digraph `D` on `V` has out-degree $L_2$ norm squared bounded
above by that of the $3$-partite directed Turán graph `directedTuran (Fintype.card V) 3`. -/
theorem outDegreeSqSum_le_directedTuran_three_of_isFree_tt4 {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) (hfree : (transitiveTournament 4).IsFree D) :
    outDegreeSqSum D ≤ outDegreeSqSum (directedTuran (Fintype.card V) 3) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · simp [outDegreeSqSum_isEmpty]
  · exact outDegreeSqSum_le_directedTuran_three_of_isFree_tt4_nonempty hloop hfree

/-- **Exact out-degree $L_2$ Turán number of $TT_4$**: for every `m ≥ 1`, the maximum out-degree
$L_2$ norm squared among $TT_4$-free loopless digraphs on `m` vertices is achieved by the
complete $3$-partite directed Turán graph `directedTuran m 3`:
$\mathrm{ex}^+_{L_2}(m, TT_4) = \|d^+_{T_3(m)}\|_2^2$. -/
theorem exL2Out_transitiveTournament_four {m : ℕ} (hm : 1 ≤ m) :
    exL2Out m (transitiveTournament 4) = outDegreeSqSum (directedTuran m 3) := by
  have hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact exL2Out_eq_of_isLoopless_of_isFree_of_le (isLoopless_directedTuran m 3)
    (isFree_directedTuran_of_isTournament (isTournament_transitiveTournament 4)
      (by decide) (by simp))
    rfl fun D hD hfree ↦ by
      have h :=
        @outDegreeSqSum_le_directedTuran_three_of_isFree_tt4_nonempty (Fin m) _ hne D hD hfree
      rwa [Fintype.card_fin] at h

/-- Unconditional version of `exL2Out_transitiveTournament_four` valid for all `m : ℕ` (including
`m = 0`, where both sides equal `0`). -/
theorem exL2Out_transitiveTournament_four_all (m : ℕ) :
    exL2Out m (transitiveTournament 4) = outDegreeSqSum (directedTuran m 3) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : exL2Out 0 (transitiveTournament 4) = 0 :=
      Nat.le_zero.mp (exL2Out_le_cube 0 (transitiveTournament 4))
    rw [h0, outDegreeSqSum_isEmpty]
  · exact exL2Out_transitiveTournament_four hm

/-- Exact polynomial evaluation `exL2Out (3 * q) (transitiveTournament 4) = 12 * q ^ 3`. -/
theorem exL2Out_transitiveTournament_four_three_mul (q : ℕ) :
    exL2Out (3 * q) (transitiveTournament 4) = 12 * q ^ 3 := by
  rw [exL2Out_transitiveTournament_four_all, outDegreeSqSum_directedTuran_three_mul]

/-- Exact polynomial evaluation
`exL2Out (3 * q + 1) (transitiveTournament 4) = 12 * q ^ 3 + 12 * q ^ 2 + 2 * q`. -/
theorem exL2Out_transitiveTournament_four_three_mul_add_one (q : ℕ) :
    exL2Out (3 * q + 1) (transitiveTournament 4) = 12 * q ^ 3 + 12 * q ^ 2 + 2 * q := by
  rw [exL2Out_transitiveTournament_four_all, outDegreeSqSum_directedTuran_three_mul_add_one]

/-- Exact polynomial evaluation
`exL2Out (3 * q + 2) (transitiveTournament 4) = 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2`. -/
theorem exL2Out_transitiveTournament_four_three_mul_add_two (q : ℕ) :
    exL2Out (3 * q + 2) (transitiveTournament 4) = 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2 := by
  rw [exL2Out_transitiveTournament_four_all, outDegreeSqSum_directedTuran_three_mul_add_two]

/-- Closed-form polynomial evaluations of `exL2Out m (transitiveTournament 4)` across all three
residue classes modulo `3`. -/
theorem exL2Out_transitiveTournament_four_mod_three (q : ℕ) :
    exL2Out (3 * q) (transitiveTournament 4) = 12 * q ^ 3 ∧
      exL2Out (3 * q + 1) (transitiveTournament 4) = 12 * q ^ 3 + 12 * q ^ 2 + 2 * q ∧
      exL2Out (3 * q + 2) (transitiveTournament 4) =
        12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2 :=
  ⟨exL2Out_transitiveTournament_four_three_mul q,
    exL2Out_transitiveTournament_four_three_mul_add_one q,
    exL2Out_transitiveTournament_four_three_mul_add_two q⟩

end TransitiveFourTuran

/-! ### 3. Open $L_2$ Turán Conjecture and Small-Order Verification for $\mathit{Reg}_5$ -/

section RegFiveConjectureAndSmallOrders

/-- Conjectured exact identity for the out-degree $L_2$ Turán number of the regular $5$-vertex
tournament $\mathit{Reg}_5$ (Iľkovič, `arXiv:2609.05042`): for every `m ≥ 1`, the complete
$4$-partite directed Turán graph `directedTuran m 4` achieves `exL2Out m reg5Tournament`, i.e.,
$\mathrm{ex}^+_{L_2}(m, \mathit{Reg}_5) = \|d^+_{T_4(m)}\|_2^2$. -/
def RegFiveL2TuranConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → exL2Out m reg5Tournament = outDegreeSqSum (directedTuran m 4)

/-- Definitional unfolding of `RegFiveL2TuranConjecture`. -/
lemma regFiveL2TuranConjecture_def :
    RegFiveL2TuranConjecture =
      ∀ m : ℕ, 1 ≤ m → exL2Out m reg5Tournament = outDegreeSqSum (directedTuran m 4) :=
  rfl

/-- Equivalence characterization of `RegFiveL2TuranConjecture`. -/
@[grind =] theorem regFiveL2TuranConjecture_iff :
    RegFiveL2TuranConjecture ↔
      ∀ m : ℕ, 1 ≤ m → exL2Out m reg5Tournament = outDegreeSqSum (directedTuran m 4) :=
  .rfl

/-- Conditional closed-form polynomial formulas for `exL2Out m reg5Tournament` across all four
residue classes modulo `4`, assuming `RegFiveL2TuranConjecture`. -/
theorem exL2Out_reg5Tournament_mod_four_of_conjecture
    (hconj : RegFiveL2TuranConjecture) (q : ℕ) :
    exL2Out (4 * q) reg5Tournament = 36 * q ^ 3 ∧
      exL2Out (4 * q + 1) reg5Tournament = 36 * q ^ 3 + 27 * q ^ 2 + 3 * q ∧
      exL2Out (4 * q + 2) reg5Tournament = 36 * q ^ 3 + 54 * q ^ 2 + 22 * q + 2 ∧
      exL2Out (4 * q + 3) reg5Tournament = 36 * q ^ 3 + 81 * q ^ 2 + 57 * q + 12 := by
  rw [regFiveL2TuranConjecture_iff] at hconj
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact Nat.le_zero.mp (exL2Out_le_cube 0 reg5Tournament)
    · rw [hconj (4 * q) (by omega), outDegreeSqSum_directedTuran_four_mul]
  · rw [hconj (4 * q + 1) (by omega), outDegreeSqSum_directedTuran_four_mul_add_one]
  · rw [hconj (4 * q + 2) (by omega), outDegreeSqSum_directedTuran_four_mul_add_two]
  · rw [hconj (4 * q + 3) (by omega), outDegreeSqSum_directedTuran_four_mul_add_three]

/-- For `m ≤ 4`, every vertex in `directedTuran m 4` has maximum possible loopless out-degree
`m - 1`, so `exL2Out m reg5Tournament = outDegreeSqSum (directedTuran m 4)` unconditionally. -/
private lemma exL2Out_reg5Tournament_eq_of_le_four {m : ℕ} (hm : m ≤ 4) :
    exL2Out m reg5Tournament = outDegreeSqSum (directedTuran m 4) := by
  have hout_turan : ∀ u : Fin m, (directedTuran m 4).outDegree u = m - 1 := by
    intro u
    rw [outDegree_directedTuran]
    have hfilt :
        (Finset.univ.filter fun v : Fin m ↦ v.val % 4 = u.val % 4) = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hv : v.val < 4 := v.isLt.trans_le hm
      have hu : u.val < 4 := u.isLt.trans_le hm
      rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hu, Fin.ext_iff]
    rw [hfilt, Finset.card_singleton]
  exact exL2Out_eq_of_isLoopless_of_isFree_of_le (isLoopless_directedTuran m 4)
    (isFree_directedTuran_of_isTournament isTournament_reg5Tournament (by decide) (by simp))
    rfl fun D hD _ ↦ by
      rw [outDegreeSqSum_def, outDegreeSqSum_def]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [hout_turan u]
      exact Nat.pow_le_pow_left
        (by simpa using outDegree_le_card_sub_one_of_isLoopless hD u) 2

/-- Two-point transitivity of `Equiv.Perm (Fin 5)`: for any `k ≠ 0` and any distinct `u ≠ v` in
`Fin 5`, some permutation maps `0 ↦ u` and `k ↦ v`. -/
private lemma exists_perm_fin_five_apply {k u v : Fin 5} (hk : k ≠ 0) (huv : u ≠ v) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0 = u ∧ σ k = v := by
  let τ₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 u
  have hv0 : τ₁.symm v ≠ 0 := by
    intro h0
    apply huv
    calc
      u = τ₁ 0 := (Equiv.swap_apply_left 0 u).symm
      _ = τ₁ (τ₁.symm v) := by rw [h0]
      _ = v := τ₁.apply_symm_apply v
  let τ₂ : Equiv.Perm (Fin 5) := Equiv.swap k (τ₁.symm v)
  refine ⟨τ₂.trans τ₁, ?_, ?_⟩
  · change τ₁ (τ₂ 0) = u
    rw [Equiv.swap_apply_of_ne_of_ne hk.symm hv0.symm, Equiv.swap_apply_left]
  · change τ₁ (τ₂ k) = v
    rw [Equiv.swap_apply_left, τ₁.apply_symm_apply]

/-- Every off-diagonal pair `(a, b) ≠ (1, 0)` on `Fin 5` can be mapped simultaneously with `(0, 1)`
into arcs of `reg5Tournament` by one of four involutions fixing `0` and `1`. -/
private lemma exists_involution_reg5_two_arcs {a b : Fin 5} (hab : a ≠ b)
    (hnot10 : ¬ (a = 1 ∧ b = 0)) :
    ∃ π : Equiv.Perm (Fin 5),
      reg5Tournament.Adj (π 0) (π 1) ∧ reg5Tournament.Adj (π a) (π b) := by
  let perms : Fin 4 → Equiv.Perm (Fin 5) :=
    ![Equiv.refl (Fin 5), Equiv.swap 2 3, Equiv.swap 2 4, Equiv.swap 3 4]
  suffices hex : ∃ i : Fin 4,
      reg5Tournament.Adj (perms i 0) (perms i 1) ∧ reg5Tournament.Adj (perms i a) (perms i b) by
    obtain ⟨i, hi⟩ := hex
    exact ⟨perms i, hi⟩
  revert hab hnot10
  fin_cases a <;> fin_cases b <;> decide

/-- Degree-square bound for `5`-vertex loopless digraphs with at most `17` arcs: if every vertex
has out-degree at most `4` and `∑ i, D.outDegree i ≤ 17`, then `outDegreeSqSum D ≤ 65`. -/
private lemma outDegreeSqSum_le_sixty_five_of_arcCount_le_seventeen {D : Digraph (Fin 5)}
    (hloop : D.IsLoopless) (harc : D.arcCount ≤ 17) :
    outDegreeSqSum D ≤ 65 := by
  have hle4 : ∀ i : Fin 5, D.outDegree i ≤ 4 := fun i ↦ by
    simpa using outDegree_le_card_sub_one_of_isLoopless hloop i
  by_cases hzero : ∃ i : Fin 5, D.outDegree i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [outDegreeSqSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi]
    have herase : ∑ j ∈ Finset.univ.erase i, D.outDegree j ^ 2 ≤ 64 := by
      calc
        ∑ j ∈ Finset.univ.erase i, D.outDegree j ^ 2
          ≤ ∑ _j ∈ Finset.univ.erase i, 4 ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left (hle4 j) 2
        _ = #(Finset.univ.erase i) * 16 := by simp
        _ = 64 := by simp [Finset.card_erase_of_mem]
    omega
  · push Not at hzero
    have hquad : ∀ x : ℕ, 1 ≤ x → x ≤ 4 → x ^ 2 + 4 ≤ 5 * x := by
      intro x hx1 hx4
      interval_cases x <;> decide
    have hsum_lin : (∑ i : Fin 5, D.outDegree i ^ 2) + 20 ≤ 5 * D.arcCount := by
      calc
        (∑ i : Fin 5, D.outDegree i ^ 2) + 20
          = ∑ i : Fin 5, (D.outDegree i ^ 2 + 4) := by
              rw [Finset.sum_add_distrib]
              simp
        _ ≤ ∑ i : Fin 5, 5 * D.outDegree i :=
            Finset.sum_le_sum fun i _ ↦
              hquad (D.outDegree i) (Nat.pos_of_ne_zero (hzero i)) (hle4 i)
        _ = 5 * ∑ i : Fin 5, D.outDegree i := (Finset.mul_sum _ _ _).symm
        _ = 5 * D.arcCount := by rw [D.sum_outDegree_eq_arcCount]
    rw [outDegreeSqSum_def]
    omega

/-- Any semicomplete loopless digraph on `Fin 5` with at least `18` arcs contains a copy of
`reg5Tournament`. -/
private lemma not_isFree_reg5_of_semicomplete_of_eighteen_le_arcCount {D : Digraph (Fin 5)}
    (hloop : D.IsLoopless) (hsemi : ∀ u v : Fin 5, u ≠ v → D.Adj u v ∨ D.Adj v u)
    (harc : 18 ≤ D.arcCount) : ¬ reg5Tournament.IsFree D := by
  classical
  let offDiag : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let M : Finset (Fin 5 × Fin 5) := offDiag.filter fun p ↦ ¬ D.Adj p.1 p.2
  have hoff_card : #offDiag = 20 := by decide
  have harc_eq : #(offDiag.filter fun p ↦ D.Adj p.1 p.2) = D.arcCount := by
    rw [D.arcCount_eq_card_filter]
    congr 1
    ext p
    simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hloop.ne_of_adj h, h⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := offDiag)
    (p := fun p : Fin 5 × Fin 5 ↦ D.Adj p.1 p.2)
  change #(offDiag.filter fun p ↦ D.Adj p.1 p.2) + #M = #offDiag at hpart
  have hM_le : #M ≤ 2 := by omega
  have hex_missing :
      ∃ p₁ p₂ : Fin 5 × Fin 5,
        p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧ p₂ ≠ (p₁.2, p₁.1) ∧
          ∀ x y : Fin 5, x ≠ y → (x, y) ≠ p₁ → (x, y) ≠ p₂ → D.Adj x y := by
    have hM_cases : #M = 0 ∨ #M = 1 ∨ #M = 2 := by omega
    rcases hM_cases with h0 | h1 | h2
    · have hM_empty : M = ∅ := Finset.card_eq_zero.mp h0
      refine ⟨(1, 0), (1, 0), by decide, by decide, by decide, fun x y hxy _ _ ↦ ?_⟩
      by_contra hnot
      have hmem : (x, y) ∈ M :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, hnot⟩
      rw [hM_empty] at hmem
      exact Finset.notMem_empty _ hmem
    · obtain ⟨p₁, hp₁⟩ := Finset.card_eq_one.mp h1
      have hp₁_mem : p₁ ∈ M := hp₁ ▸ Finset.mem_singleton_self p₁
      have hp₁_ne : p₁.1 ≠ p₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁_mem).1).2
      have hp₁_opp : p₁ ≠ (p₁.2, p₁.1) := fun h ↦ hp₁_ne (congrArg Prod.fst h)
      refine ⟨p₁, p₁, hp₁_ne, hp₁_ne, hp₁_opp, fun x y hxy hne₁ _ ↦ ?_⟩
      by_contra hnot
      have hmem : (x, y) ∈ M :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, hnot⟩
      rw [hp₁, Finset.mem_singleton] at hmem
      exact hne₁ hmem
    · obtain ⟨p₁, p₂, _, hp₁₂⟩ := Finset.card_eq_two.mp h2
      have hp₁_mem : p₁ ∈ M := hp₁₂ ▸ Finset.mem_insert_self p₁ {p₂}
      have hp₂_mem : p₂ ∈ M := hp₁₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
      have hp₁_ne : p₁.1 ≠ p₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁_mem).1).2
      have hp₂_ne : p₂.1 ≠ p₂.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂_mem).1).2
      have hp₁_nadj : ¬ D.Adj p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁_mem).2
      have hp₂_nadj : ¬ D.Adj p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂_mem).2
      have hp_opp : p₂ ≠ (p₁.2, p₁.1) := by
        intro heq
        rw [heq] at hp₂_nadj
        exact (hsemi p₁.1 p₁.2 hp₁_ne).elim hp₁_nadj hp₂_nadj
      refine ⟨p₁, p₂, hp₁_ne, hp₂_ne, hp_opp, fun x y hxy hne₁ hne₂ ↦ ?_⟩
      by_contra hnot
      have hmem : (x, y) ∈ M :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, hnot⟩
      rw [hp₁₂, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim hne₁ hne₂
  obtain ⟨p₁, p₂, hp₁_ne, hp₂_ne, hp_opp, hall⟩ := hex_missing
  obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_fin_five_apply (k := 1) (by decide) hp₁_ne.symm
  let a := τ.symm p₂.2
  let b := τ.symm p₂.1
  have hab : a ≠ b := τ.symm.injective.ne hp₂_ne.symm
  have hnot10 : ¬ (a = 1 ∧ b = 0) := by
    rintro ⟨ha1, hb0⟩
    apply hp_opp
    apply Prod.ext
    · calc
        p₂.1 = τ b := (τ.apply_symm_apply p₂.1).symm
        _ = τ 0 := by rw [hb0]
        _ = p₁.2 := hτ0
    · calc
        p₂.2 = τ a := (τ.apply_symm_apply p₂.2).symm
        _ = τ 1 := by rw [ha1]
        _ = p₁.1 := hτ1
  obtain ⟨π, hπ01, hπab⟩ := exists_involution_reg5_two_arcs hab hnot10
  let σ : Equiv.Perm (Fin 5) := π.symm.trans τ
  intro hfree
  refine (Digraph.isFree_iff.mp hfree) ⟨⟨⟨σ, fun {i j} hij ↦ ?_⟩, σ.injective⟩⟩
  have hij_ne : i ≠ j := isLoopless_reg5Tournament.ne_of_adj hij
  refine hall (σ i) (σ j) (σ.injective.ne hij_ne) ?_ ?_
  · intro heq1
    have hi : i = π 1 := by
      have h1 : τ (π.symm i) = τ 1 := (Prod.mk.inj heq1).1.trans hτ1.symm
      exact (π.apply_symm_apply i).symm.trans (congrArg π (τ.injective h1))
    have hj : j = π 0 := by
      have h0 : τ (π.symm j) = τ 0 := (Prod.mk.inj heq1).2.trans hτ0.symm
      exact (π.apply_symm_apply j).symm.trans (congrArg π (τ.injective h0))
    rw [hi, hj] at hij
    exact isTournament_reg5Tournament.isOriented.not_adj_symm hπ01 hij
  · intro heq2
    have hi : i = π b := by
      have hb : π.symm i = b := by
        dsimp only [b]
        rw [← (Prod.mk.inj heq2).1]
        exact (τ.symm_apply_apply (π.symm i)).symm
      exact (π.apply_symm_apply i).symm.trans (congrArg π hb)
    have hj : j = π a := by
      have ha : π.symm j = a := by
        dsimp only [a]
        rw [← (Prod.mk.inj heq2).2]
        exact (τ.symm_apply_apply (π.symm j)).symm
      exact (π.apply_symm_apply j).symm.trans (congrArg π ha)
    rw [hi, hj] at hij
    exact isTournament_reg5Tournament.isOriented.not_adj_symm hπab hij

/-- Upper bound on `5` vertices: every loopless $\mathit{Reg}_5$-free digraph `D : Digraph (Fin 5)`
satisfies `outDegreeSqSum D ≤ outDegreeSqSum (directedTuran 5 4) = 66`. -/
private lemma outDegreeSqSum_le_directedTuran_five_four_of_isFree_reg5 {D : Digraph (Fin 5)}
    (hloop : D.IsLoopless) (hfree : reg5Tournament.IsFree D) :
    outDegreeSqSum D ≤ outDegreeSqSum (directedTuran 5 4) := by
  have hturan5 : outDegreeSqSum (directedTuran 5 4) = 66 := by
    simpa using outDegreeSqSum_directedTuran_four_mul_add_one 1
  by_cases hnonadj : ∃ u v : Fin 5, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u
  · obtain ⟨u, v, huv, hnuv, hnvu⟩ := hnonadj
    obtain ⟨σ, hσ0, hσ4⟩ := exists_perm_fin_five_apply (k := 4) (by decide) huv
    let D' : Digraph (Fin 5) := ⟨fun i j ↦ D.Adj (σ i) (σ j)⟩
    let φ : D'.Iso D := ⟨σ, Iff.rfl⟩
    have hle_turan : D' ≤ directedTuran 5 4 := by
      intro i j hij
      change D.Adj (σ i) (σ j) at hij
      have hij_ne : i ≠ j := fun heq ↦ hloop.ne_of_adj hij (congrArg σ heq)
      rw [directedTuran_adj]
      intro hmod
      have h04 : (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) := by
        revert hij_ne hmod
        fin_cases i <;> fin_cases j <;> decide
      rcases h04 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hσ0, hσ4] at hij
        exact hnuv hij
      · rw [hσ4, hσ0] at hij
        exact hnvu hij
    rw [← outDegreeSqSum_iso_eq φ]
    exact outDegreeSqSum_mono hle_turan
  · push Not at hnonadj
    have hsemi : ∀ u v : Fin 5, u ≠ v → D.Adj u v ∨ D.Adj v u := fun u v huv ↦ by
      by_cases hadj : D.Adj u v
      · exact .inl hadj
      · exact .inr (hnonadj u v huv hadj)
    by_cases harc : D.arcCount ≤ 17
    · rw [hturan5]
      exact (outDegreeSqSum_le_sixty_five_of_arcCount_le_seventeen hloop harc).trans (by decide)
    · exact absurd hfree
        (not_isFree_reg5_of_semicomplete_of_eighteen_le_arcCount hloop hsemi (by omega))

/-- Unconditional small-order resolution of the $\mathit{Reg}_5$ $L_2$ Turán conjecture:
for all `1 ≤ m ≤ 5`, `exL2Out m reg5Tournament = outDegreeSqSum (directedTuran m 4)`. -/
theorem exL2Out_reg5Tournament_eq_of_le_five {m : ℕ} (hm₁ : 1 ≤ m) (hm₅ : m ≤ 5) :
    exL2Out m reg5Tournament = outDegreeSqSum (directedTuran m 4) := by
  interval_cases m
  · exact exL2Out_reg5Tournament_eq_of_le_four (by decide)
  · exact exL2Out_reg5Tournament_eq_of_le_four (by decide)
  · exact exL2Out_reg5Tournament_eq_of_le_four (by decide)
  · exact exL2Out_reg5Tournament_eq_of_le_four (by decide)
  · exact exL2Out_eq_of_isLoopless_of_isFree_of_le (isLoopless_directedTuran 5 4)
      (isFree_directedTuran_of_isTournament isTournament_reg5Tournament (by decide) (by simp))
      rfl fun D hD hfree ↦ outDegreeSqSum_le_directedTuran_five_four_of_isFree_reg5 hD hfree

/-- Explicit small-order values of `exL2Out m reg5Tournament` for `1 ≤ m ≤ 5`:
`(0, 2, 12, 36, 66)`. -/
theorem exL2Out_reg5Tournament_small_values :
    exL2Out 1 reg5Tournament = 0 ∧
      exL2Out 2 reg5Tournament = 2 ∧
      exL2Out 3 reg5Tournament = 12 ∧
      exL2Out 4 reg5Tournament = 36 ∧
      exL2Out 5 reg5Tournament = 66 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [exL2Out_reg5Tournament_eq_of_le_five (by decide) (by decide)]
    simpa using outDegreeSqSum_directedTuran_four_mul_add_one 0
  · rw [exL2Out_reg5Tournament_eq_of_le_five (by decide) (by decide)]
    simpa using outDegreeSqSum_directedTuran_four_mul_add_two 0
  · rw [exL2Out_reg5Tournament_eq_of_le_five (by decide) (by decide)]
    simpa using outDegreeSqSum_directedTuran_four_mul_add_three 0
  · rw [exL2Out_reg5Tournament_eq_of_le_five (by decide) (by decide)]
    simpa using outDegreeSqSum_directedTuran_four_mul 1
  · rw [exL2Out_reg5Tournament_eq_of_le_five (by decide) (by decide)]
    simpa using outDegreeSqSum_directedTuran_four_mul_add_one 1

end RegFiveConjectureAndSmallOrders

end Papers.arxiv_2609_05042
